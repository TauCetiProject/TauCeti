/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets
public import TauCeti.NumberTheory.HeckeRing.GLn.LowerTriCosets
public import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Residue
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.AdicCompletion
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Local.Factor

/-!
# Rational representatives for the Hecke double coset at a prime

Let `p` be a prime and let `K_p = GL₂(ℤ_p)`, a subgroup of `GL₂(ℚ_p)`. The double coset
`K_p diag(p, 1) K_p` is the disjoint union of the `p + 1` left cosets `x K_p` for `x` the matrices
`!![p, b; 0, 1]`, `0 ≤ b < p`, and `diag(1, p)`. The classical operator `T_p` on `Γ₁(N)`, for `p`
prime to `N`, is the sum of the slashes by the `p + 1` rational matrices `γ` of
`HeckeRing.GL2.primeRep`, namely `!![1, b; 0, p]` and `σ diag(p, 1)` with `σ ∈ Γ₀(N)` of lower row
`(N, p)`. This file compares the two families. For the rational matrices `β = p⁻¹ γ`:

* the images of the `β⁻¹` in `GL₂(ℚ_p)` represent the left cosets in `K_p diag(p, 1) K_p`
  (`TauCeti.AdelicGL2.isCosetSystem_inv_heckeRep`);
* the finite adelic matrix with component `1` at `p` and `β` at every other place lies in `K₁(N)`
  (`TauCeti.AdelicGL2.map_heckeRep_mul_ofAdicCompletionGL_mem_level1`).

These are the two facts that turn a sum over the local cosets, applied to an adelic lift, into the
classical sum of slashes.

## Main definitions

* `TauCeti.AdelicGL2.heckeRep hp σ`: the matrices `p⁻¹ γ`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, §5.2, for the
  representatives of the `T_p` double coset.
-/

public noncomputable section

open CongruenceSubgroup Function HeckeRing.GL2 IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Matrix Matrix.SpecialLinearGroup Rat.HeightOneSpectrum
open scoped MatrixGroups

namespace TauCeti

namespace AdelicGL2

variable {N p : ℕ}

-- `ℚ_p` is a `ℚ`-algebra as an adic completion of `ℚ`, the structure of the lemmas on finite
-- adeles, and as a field of characteristic zero. Use the former throughout.
attribute [-instance] DivisionRing.toRatAlgebra

/-! ### The place at `p` -/

/-- A prime `p` with `p ∤ N` is a place outside the level `N`. -/
theorem not_span_le_asIdeal_primePlace (hp : p.Prime) (hpN : p.Coprime N) :
    ¬ Ideal.span {(N : ℤ)} ≤ (primePlace hp).asIdeal := by
  rw [Ideal.span_singleton_le_iff_mem, asIdeal_primePlace, Ideal.mem_span_singleton,
    Int.natCast_dvd_natCast]
  exact (Nat.Prime.coprime_iff_not_dvd hp).mp hpN

/-- The prime `p` as a unit of a field of characteristic zero. -/
abbrev primeUnit (K : Type*) [Field K] [CharZero K] (hp : p.Prime) : Kˣ :=
  Units.mk0 (p : K) (Nat.cast_ne_zero.mpr hp.ne_zero)

/-! ### The local coset system -/

section Local

variable (hp : p.Prime)

private theorem algebraMap_natCast_eq_primeUnit :
    algebraMap ((primePlace hp).adicCompletionIntegers ℚ) ((primePlace hp).adicCompletion ℚ)
      (p : (primePlace hp).adicCompletionIntegers ℚ) =
        (primeUnit ((primePlace hp).adicCompletion ℚ) hp :
          (primePlace hp).adicCompletion ℚ) := by
  rw [map_natCast, Units.val_mk0]

/-- The rational prime `p` lies in the ideal of the place at `p`. -/
private theorem natCast_mem_asIdeal_primePlace : ((p : ℕ) : ℤ) ∈ (primePlace hp).asIdeal :=
  asIdeal_primePlace hp ▸ Ideal.mem_span_singleton_self _

/-- The left cosets of `GL₂(ℤ_p)` in `GL₂(ℤ_p) diag(p, 1) GL₂(ℤ_p)`, for any family `α` of
representatives of the residues modulo `p`. -/
private theorem isCosetSystem_diagonal_primeUnit_of_bijective
    {α : Fin p → (primePlace hp).adicCompletionIntegers ℚ}
    (hα : Bijective fun b ↦
      Ideal.Quotient.mk (Ideal.span {(p : (primePlace hp).adicCompletionIntegers ℚ)}) (α b)) :
    (HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
      ((primePlace hp).adicCompletion ℚ) (Fin 2)).IsCosetSystem
      (HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
        ((primePlace hp).adicCompletion ℚ) (Fin 2))
      (GeneralLinearGroup.diagonal ![primeUnit _ hp, 1]) fun o : Option (Fin p) ↦
        o.elim (GeneralLinearGroup.diagonal ![1, primeUnit _ hp]) fun b ↦
          transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1)
              (algebraMap _ ((primePlace hp).adicCompletion ℚ) (α b)) *
            GeneralLinearGroup.diagonal ![primeUnit _ hp, 1] := by
  have : (Ideal.span {(p : (primePlace hp).adicCompletionIntegers ℚ)}).IsMaximal := by
    rw [span_natCast_eq_maximalIdeal hp (natCast_mem_asIdeal_primePlace hp)]
    exact IsLocalRing.maximalIdeal.isMaximal _
  exact isCosetSystem_diagGL_upperTriangular (algebraMap_natCast_eq_primeUnit hp) hα

/-- **The cosets of the Hecke double coset at `p`**: for `K_p = GL₂(ℤ_p)`, the left cosets
`!![p, b; 0, 1] K_p`, `0 ≤ b < p`, and `diag(1, p) K_p` are distinct and their union is
`K_p diag(p, 1) K_p`. -/
theorem isCosetSystem_diagonal_primeUnit :
    (HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
      ((primePlace hp).adicCompletion ℚ) (Fin 2)).IsCosetSystem
      (HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
        ((primePlace hp).adicCompletion ℚ) (Fin 2))
      (GeneralLinearGroup.diagonal ![primeUnit _ hp, 1]) fun o : Option (Fin p) ↦
        o.elim (GeneralLinearGroup.diagonal ![1, primeUnit _ hp]) fun b ↦
          transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1)
              ((b : ℕ) : (primePlace hp).adicCompletion ℚ) *
            GeneralLinearGroup.diagonal ![primeUnit _ hp, 1] := by
  simpa only [map_natCast] using isCosetSystem_diagonal_primeUnit_of_bijective hp
    (bijective_mk_natCast hp (natCast_mem_asIdeal_primePlace hp))

/-- The same cosets with the representatives `!![p, -b; 0, 1]`. -/
private theorem isCosetSystem_diagonal_primeUnit_neg :
    (HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
      ((primePlace hp).adicCompletion ℚ) (Fin 2)).IsCosetSystem
      (HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
        ((primePlace hp).adicCompletion ℚ) (Fin 2))
      (GeneralLinearGroup.diagonal ![primeUnit _ hp, 1]) fun o : Option (Fin p) ↦
        o.elim (GeneralLinearGroup.diagonal ![1, primeUnit _ hp]) fun b ↦
          transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1)
              (-((b : ℕ) : (primePlace hp).adicCompletion ℚ)) *
            GeneralLinearGroup.diagonal ![primeUnit _ hp, 1] := by
  have hneg : Bijective fun b : Fin p ↦
      Ideal.Quotient.mk (Ideal.span {(p : (primePlace hp).adicCompletionIntegers ℚ)})
        (-((b : ℕ) : (primePlace hp).adicCompletionIntegers ℚ)) := by
    simpa only [Function.comp_def, Equiv.neg_apply, map_neg] using
      (Equiv.neg _).bijective.comp
        (bijective_mk_natCast hp (natCast_mem_asIdeal_primePlace hp))
  simpa only [map_neg, map_natCast] using isCosetSystem_diagonal_primeUnit_of_bijective hp hneg

end Local

/-! ### The rational representatives -/

/-- The rational matrices `p⁻¹ γ`, for `γ` running over the `p + 1` representatives
`HeckeRing.GL2.primeRep σ p` of the classical operator `T_p`. -/
def heckeRep (hp : p.Prime) (σ : SL(2, ℤ)) (o : Option (Fin p)) : GL (Fin 2) ℚ :=
  (GeneralLinearGroup.scalar (Fin 2) (primeUnit ℚ hp))⁻¹ * primeRep σ p o

/-- The defining equation of `heckeRep`. -/
theorem heckeRep_def (hp : p.Prime) (σ : SL(2, ℤ)) (o : Option (Fin p)) :
    heckeRep hp σ o =
      (GeneralLinearGroup.scalar (Fin 2) (primeUnit ℚ hp))⁻¹ * primeRep σ p o :=
  (rfl)

/-- The matrices `heckeRep` have positive determinant. -/
theorem val_det_heckeRep_pos (hp : p.Prime) (σ : SL(2, ℤ)) (o : Option (Fin p)) :
    0 < ((heckeRep hp σ o).det : ℚ) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  rw [heckeRep_def, map_mul, map_inv, Units.val_mul, val_det_primeRep hp.pos,
    GeneralLinearGroup.det_scalar, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    Units.val_mk0]
  positivity

/-- `!![1, c; 0, 1] diag(p, 1) = !![p, c; 0, 1]`. -/
private theorem coe_transvectionUnit_mul_diagonal (hp : p.Prime) (c : ℚ) :
    ((transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) c *
      GeneralLinearGroup.diagonal ![primeUnit ℚ hp, 1] : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) = !![(p : ℚ), c; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply,
      Matrix.one_apply]

/-- `(p⁻¹ !![1, b; 0, p])⁻¹` is the product of a transvection and `diag(p, 1)`. -/
private theorem inv_heckeRep_some (hp : p.Prime) (σ : SL(2, ℤ)) (b : Fin p) :
    (heckeRep hp σ (some b))⁻¹ =
      transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (-((b : ℕ) : ℚ)) *
        GeneralLinearGroup.diagonal ![primeUnit ℚ hp, 1] := by
  rw [heckeRep_def, primeRep_some, _root_.mul_inv_rev, inv_inv, inv_mul_eq_iff_eq_mul]
  refine Units.ext ?_
  rw [Units.val_mul, coe_transvectionUnit_mul_diagonal, coe_upperTriRep, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm, Matrix.natCast_apply]

/-- `(p⁻¹ !![1, b; 0, p])⁻¹ = !![p, -b; 0, 1]`. -/
private theorem coe_inv_heckeRep_some (hp : p.Prime) (σ : SL(2, ℤ)) (b : Fin p) :
    ((heckeRep hp σ (some b))⁻¹ : GL (Fin 2) ℚ) = !![(p : ℚ), -((b : ℕ) : ℚ); 0, 1] := by
  rw [inv_heckeRep_some, coe_transvectionUnit_mul_diagonal]

/-- `(p⁻¹ σ diag(p, 1))⁻¹ = diag(1, p) σ⁻¹`. -/
private theorem inv_heckeRep_none (hp : p.Prime) (σ : SL(2, ℤ)) :
    (heckeRep hp σ none)⁻¹ =
      GeneralLinearGroup.diagonal ![1, primeUnit ℚ hp] * (mapGL ℚ σ)⁻¹ := by
  have h : (scaleRep p)⁻¹ * GeneralLinearGroup.scalar (Fin 2) (primeUnit ℚ hp) =
      GeneralLinearGroup.diagonal ![1, primeUnit ℚ hp] := by
    rw [inv_mul_eq_iff_eq_mul]
    refine Units.ext ?_
    rw [Units.val_mul, coe_scaleRep p hp.pos]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.natCast_apply]
  rw [heckeRep_def, primeRep_none, _root_.mul_inv_rev, inv_inv, _root_.mul_inv_rev, mul_assoc,
    ← GeneralLinearGroup.scalar_commute (primeUnit ℚ hp) (mapGL ℚ σ)⁻¹, ← mul_assoc, h]

/-- **The inverses of the rational representatives represent the local cosets.** For every
`σ ∈ SL₂(ℤ)`, the images in `GL₂(ℚ_p)` of the matrices `(p⁻¹ γ)⁻¹`, with `γ` running over
`HeckeRing.GL2.primeRep σ p`, represent the left cosets of `GL₂(ℤ_p)` in
`GL₂(ℤ_p) diag(p, 1) GL₂(ℤ_p)`, each once. -/
theorem isCosetSystem_inv_heckeRep (hp : p.Prime) (σ : SL(2, ℤ)) :
    (HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
      ((primePlace hp).adicCompletion ℚ) (Fin 2)).IsCosetSystem
      (HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
        ((primePlace hp).adicCompletion ℚ) (Fin 2))
      (GeneralLinearGroup.diagonal ![primeUnit _ hp, 1]) fun o : Option (Fin p) ↦
        GeneralLinearGroup.map (algebraMap ℚ ((primePlace hp).adicCompletion ℚ))
          (heckeRep hp σ o)⁻¹ := by
  have hdiag (a b : ℚˣ) (a' b' : ((primePlace hp).adicCompletion ℚ)ˣ)
      (ha : algebraMap ℚ ((primePlace hp).adicCompletion ℚ) a = a')
      (hb : algebraMap ℚ ((primePlace hp).adicCompletion ℚ) b = b') :
      GeneralLinearGroup.map (algebraMap ℚ ((primePlace hp).adicCompletion ℚ))
        (GeneralLinearGroup.diagonal ![a, b]) = GeneralLinearGroup.diagonal ![a', b'] := by
    rw [map_diagGL]
    exact congrArg (GeneralLinearGroup.diagonal ·)
      (funext (Fin.forall_fin_two.mpr ⟨Units.ext ha, Units.ext hb⟩))
  have hunit : algebraMap ℚ ((primePlace hp).adicCompletion ℚ) (primeUnit ℚ hp : ℚ) =
      (primeUnit ((primePlace hp).adicCompletion ℚ) hp : (primePlace hp).adicCompletion ℚ) := by
    rw [Units.val_mk0, Units.val_mk0, map_natCast]
  have hone : algebraMap ℚ ((primePlace hp).adicCompletion ℚ) ((1 : ℚˣ) : ℚ) =
      ((1 : ((primePlace hp).adicCompletion ℚ)ˣ) : (primePlace hp).adicCompletion ℚ) := by
    rw [Units.val_one, Units.val_one, map_one]
  -- the coset of `diag(1, p) σ⁻¹` is that of `diag(1, p)`, as `σ` is integral
  have h := (isCosetSystem_diagonal_primeUnit_neg hp).mul_right
    (k := fun o ↦ o.elim (GeneralLinearGroup.map
      (algebraMap ℚ ((primePlace hp).adicCompletion ℚ)) (mapGL ℚ σ))⁻¹ fun _ ↦ 1) (by
      rintro (_ | _)
      · exact inv_mem ((primePlace hp).map_mapGL_mem_integralGL σ)
      · exact one_mem _)
  convert h using 2 with o
  cases o with
  | none =>
    rw [Option.elim_none, Option.elim_none, inv_heckeRep_none, map_mul, map_inv,
      hdiag _ _ _ _ hone hunit]
  | some b =>
    rw [Option.elim_some, Option.elim_some, mul_one, inv_heckeRep_some, map_mul,
      map_transvectionUnit, hdiag _ _ _ _ hunit hone, map_neg, map_natCast]

/-! ### Integrality away from `p` -/

/-- The matrix `(p⁻¹ γ)⁻¹` is integral of determinant `p`, and its lower row is congruent to
`(0, 1)` modulo `N`. -/
private theorem exists_inv_heckeRep_eq_map (hp : p.Prime) (hpN : p.Coprime N)
    (o : Option (Fin p)) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      ((heckeRep hp (gamma0Twist N p hpN) o)⁻¹ : GL (Fin 2) ℚ) = M.map (Int.cast : ℤ → ℚ) ∧
        M.det = p ∧ (N : ℤ) ∣ M 1 0 ∧ (N : ℤ) ∣ M 1 1 - 1 := by
  cases o with
  | none =>
    set σ := gamma0Twist N p hpN
    have h10 : σ 1 0 = (N : ℤ) := gamma0Twist_apply_one_zero hpN
    have h11 : σ 1 1 = (p : ℤ) := gamma0Twist_apply_one_one hpN
    have hdet : σ 0 0 * p - σ 0 1 * N = 1 := mul_sub_mul_eq_one_of_lowerRow h10 h11
    refine ⟨!![(p : ℤ), -σ 0 1; -(p * N : ℤ), p * σ 0 0], ?_, ?_, ⟨-p, ?_⟩, ⟨σ 0 1, ?_⟩⟩
    · rw [inv_heckeRep_none, ← map_inv, Units.val_mul, mapGL_coe_matrix, SL2_inv_expl]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h11]
    · rw [det_fin_two_of]
      linear_combination (p : ℤ) * hdet
    · simp [mul_comm]
    · simp only [of_apply, cons_val', cons_val_one, cons_val_fin_one]
      linear_combination hdet
  | some b =>
    refine ⟨!![(p : ℤ), -((b : ℕ) : ℤ); 0, 1], ?_, by simp, by simp, by simp⟩
    rw [coe_inv_heckeRep_some]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- **The rational representatives are of level `K₁(N)` away from `p`.** For `p ∤ N`, changing the
component at `p` of the finite part of `p⁻¹ γ` to `1` gives an element of `K₁(N)`. The twist `σ` is
the one with lower row `(N, p)`. -/
theorem map_heckeRep_mul_ofAdicCompletionGL_mem_level1 (hp : p.Prime) (hpN : p.Coprime N)
    (o : Option (Fin p)) :
    GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
        (heckeRep hp (gamma0Twist N p hpN) o) *
      ofAdicCompletionGL ℚ (primePlace hp)
        (GeneralLinearGroup.map (algebraMap ℚ ((primePlace hp).adicCompletion ℚ))
          (heckeRep hp (gamma0Twist N p hpN) o)⁻¹) ∈ level1 ℚ (Ideal.span {(N : ℤ)}) := by
  rw [level1_eq_iInf, Subgroup.mem_iInf]
  intro w
  rw [Subgroup.mem_comap, map_mul, map_proj_map_algebraMap]
  rcases eq_or_ne w (primePlace hp) with rfl | hw
  · rw [map_proj_ofAdicCompletionGL_self, map_inv, mul_inv_cancel]
    exact one_mem _
  · rw [map_proj_ofAdicCompletionGL_of_ne hw, mul_one]
    rw [← inv_mem_iff, ← map_inv]
    obtain ⟨M, hM, hdet, h10, h11⟩ := exists_inv_heckeRep_eq_map hp hpN o
    -- `det M = p` is a unit at `w`
    have hpw : (p : ℤ) ∉ w.asIdeal := fun h ↦ hw
      ((Rat.HeightOneSpectrum.natCast_prime_mem_asIdeal_iff_eq_primesEquiv_symm w ⟨p, hp⟩).mp h)
    have hu : IsUnit (M.map (algebraMap ℤ (w.adicCompletionIntegers ℚ))).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet]
      exact (w.isUnit_algebraMap_adicCompletionIntegers_iff (K := ℚ) (p : ℤ)).mpr hpw
    refine Subgroup.mem_map.mpr ⟨((Matrix.isUnit_iff_isUnit_det _).mpr hu).unit,
      GL2K1.mem_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [IsUnit.unit_spec, Matrix.map_apply]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr h10)
    · have h := Ideal.mem_map_of_mem (algebraMap ℤ (w.adicCompletionIntegers ℚ))
        (Ideal.mem_span_singleton.mpr h11)
      rwa [map_sub, map_one] at h
    · ext i j
      rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply, IsUnit.unit_spec, hM]
      simp

end AdelicGL2

end TauCeti
