/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InvariantLine
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.Transvection
import TauCeti.RepresentationTheory.Irreducible.Absolute.OfGL

/-!
# Subgroups of `GL₂(𝔽_p)` of order divisible by `p`

Let `p` be a prime. An element `g` of order `p` in `GL₂(𝔽_p)` is unipotent, `(g - 1) ^ 2 = 0`, so it
fixes a nonzero vector `u`, and in any basis beginning with `u` it is the transvection
`!![1, c; 0, 1]` with `c ≠ 0`. Two such elements whose fixed vectors `u` and `w` are linearly
independent become, in the basis `(u, w)`, an upper and a lower nontrivial transvection, which
generate `SL₂(𝔽_p)`; so a subgroup containing them contains `SL₂(𝔽_p)`, a normal subgroup of
`GL₂(𝔽_p)`.

This gives Serre's dichotomy for a subgroup `H` of `GL₂(𝔽_p)` with `p ∣ |H|`: either `H` contains
`SL₂(𝔽_p)`, or `H` fixes a line, that is, lies in a Borel subgroup. Indeed, if `g ∈ H` has order
`p` and fixes `u ≠ 0`, either every element of `H` preserves the line spanned by `u`, or some
`x ∈ H` moves it, and then `g` and `x g x⁻¹` have order `p` and fix the independent vectors `u`
and `x u`. Since a Borel subgroup is solvable, a subgroup of `GL₂(𝔽_p)` whose order is divisible by
`p` and which is not solvable contains `SL₂(𝔽_p)`. This is the branch of Dickson's classification of
the images of residual representations `G →* GL₂(𝔽_p)` in which `p` divides the order of the
image.

## Main results

* `Subgroup.range_toGL_le_of_orderOf_eq`: a subgroup of `GL₂(𝔽_p)` containing two elements of
  order `p` that fix linearly independent vectors contains `SL₂(𝔽_p)`.
* `MonoidHom.range_toGL_le_range_or_hasInvariantLine`: if `p` divides the order of the image of
  `ρ : G →* GL₂(𝔽_p)`, the image contains `SL₂(𝔽_p)` or `ρ` has an invariant line.
* `MonoidHom.range_toGL_le_range_of_not_isSolvable`: if moreover the image is not solvable, it
  contains `SL₂(𝔽_p)`.

## References

* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Invent.
  Math. 15 (1972), 259–331, §2.4, Proposition 15.
-/

public section

open Matrix

variable {p : ℕ} [Fact p.Prime]

namespace Subgroup

/-- An element `x` of order `p` of `GL₂(𝔽_p)` fixing the `i`-th column of `Q` is conjugate by `Q`
to a nontrivial transvection at `(i, j)`. -/
private theorem exists_inv_mul_mul_eq_toGL_transvection {x Q : GL (Fin 2) (ZMod p)}
    (hx : orderOf x = p) {i j : Fin 2} (hij : i ≠ j)
    (hfix : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ ((Q : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ
      Pi.single i 1) = (Q : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ Pi.single i 1) :
    ∃ c ≠ 0, Q⁻¹ * x * Q = SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij c) := by
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) := ((Q⁻¹ * x * Q : GL (Fin 2) (ZMod p)) :
    Matrix (Fin 2) (Fin 2) (ZMod p)) with hMdef
  have hQ : ((Q⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * Q = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  -- `x` is unipotent, hence so is its conjugate `M`.
  have hx2 : ((x : Matrix (Fin 2) (Fin 2) (ZMod p)) - 1) ^ 2 = 0 := by
    have hxp : x ^ p = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hx]
    simpa using sub_one_pow_card_eq_zero_of_pow_eq_one p (k := 1)
      (M := (x : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (by rw [pow_one, ← Units.val_pow_eq_pow_val, hxp, Units.val_one])
  have hQ' : (Q : Matrix (Fin 2) (Fin 2) (ZMod p)) * ((Q⁻¹ : GL (Fin 2) (ZMod p)) :
      Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hM1 : M - 1 = ((Q⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *
      ((x : Matrix (Fin 2) (Fin 2) (ZMod p)) - 1) * Q := by
    rw [hMdef, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, hQ]
  have hM2 : (M - 1) ^ 2 = 0 := by
    rw [hM1, sq]
    simp only [mul_assoc]
    rw [← mul_assoc (Q : Matrix (Fin 2) (Fin 2) (ZMod p)), hQ', one_mul, ← mul_assoc _ _ (Q :
      Matrix (Fin 2) (Fin 2) (ZMod p)), ← sq, hx2, zero_mul, mul_zero]
  have hMi : M *ᵥ Pi.single i 1 = Pi.single i 1 := by
    rw [hMdef, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hfix,
      mulVec_mulVec, hQ, one_mulVec]
  have hMt := eq_transvection_of_sub_one_sq_eq_zero hM2 hij hMi
  have hMeq : Q⁻¹ * x * Q =
      SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij (M i j)) := by
    ext : 1
    rw [SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.transvection_coe, ← hMdef,
      ← transvection]
    exact hMt
  refine ⟨M i j, fun hc ↦ ?_, hMeq⟩
  -- A trivial transvection would make `x = 1`, of order `1 ≠ p`.
  rw [hc, SpecialLinearGroup.transvection_coeff_zero, map_one, mul_assoc, inv_mul_eq_one,
    eq_comm, mul_eq_right] at hMeq
  rw [hMeq, orderOf_one] at hx
  exact (Fact.out : p.Prime).one_lt.ne hx

/-- **Serre's criterion for containing `SL₂(𝔽_p)`.** A subgroup `H` of `GL₂(𝔽_p)` containing two
elements `g` and `h` of order `p` that fix linearly independent vectors `u` and `w` contains
`SL₂(𝔽_p)`. -/
theorem range_toGL_le_of_orderOf_eq (H : Subgroup (GL (Fin 2) (ZMod p)))
    {g h : GL (Fin 2) (ZMod p)} (hgH : g ∈ H) (hhH : h ∈ H) (hg : orderOf g = p)
    (hh : orderOf h = p) {u w : Fin 2 → ZMod p} (huw : LinearIndependent (ZMod p) ![u, w])
    (hu : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ u = u)
    (hw : (h : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ w = w) :
    (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) (ZMod p) →* GL (Fin 2) (ZMod p)).range ≤
      H := by
  -- `Q` is the invertible matrix with columns `u` and `w`.
  let P : Matrix (Fin 2) (Fin 2) (ZMod p) := (of ![u, w])ᵀ
  have hcol : P.col = ![u, w] := by rw [col_transpose, row_of]
  have hP : IsUnit P := linearIndependent_col_iff_isUnit.1 (hcol ▸ huw)
  let Q : GL (Fin 2) (ZMod p) := hP.unit
  have hQu : (Q : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ Pi.single 0 1 = u := by
    rw [IsUnit.unit_spec, mulVec_single_one, hcol, Matrix.cons_val_zero]
  have hQw : (Q : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ Pi.single 1 1 = w := by
    rw [IsUnit.unit_spec, mulVec_single_one, hcol, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  obtain ⟨a, ha, hga⟩ := exists_inv_mul_mul_eq_toGL_transvection (Q := Q) hg zero_ne_one
    (by rw [hQu, hu])
  obtain ⟨b, hb, hhb⟩ := exists_inv_mul_mul_eq_toGL_transvection (Q := Q) hh one_ne_zero
    (by rw [hQw, hw])
  -- Conjugating `SL₂(𝔽_p)` by `Q` lands in `H`, since it does on two generators.
  let f : SpecialLinearGroup (Fin 2) (ZMod p) →* GL (Fin 2) (ZMod p) :=
    (MulAut.conj Q).toMonoidHom.comp SpecialLinearGroup.toGL
  have hf : H.comap f = ⊤ := by
    rw [eq_top_iff, ← SpecialLinearGroup.closure_transvection_pair_eq_top ha hb, closure_le]
    rintro _ (rfl | rfl)
    · simpa [f, ← hga, mul_assoc] using hgH
    · simpa [f, ← hhb, mul_assoc] using hhH
  rintro _ ⟨s, rfl⟩
  obtain ⟨t, ht⟩ : Q⁻¹ * SpecialLinearGroup.toGL s * Q ∈ (SpecialLinearGroup.toGL :
      SpecialLinearGroup (Fin 2) (ZMod p) →* GL (Fin 2) (ZMod p)).range := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker]
    simp
  have hft : t ∈ H.comap f := by
    rw [hf]
    exact mem_top t
  simpa [f, ht, mul_assoc] using hft

end Subgroup

namespace MonoidHom

variable {G : Type*} [Group G]

/-- **Serre's dichotomy.** If `p` divides the order of the image of `ρ : G →* GL₂(𝔽_p)`, then the
image contains `SL₂(𝔽_p)`, or `ρ` has an invariant line, that is, its image lies in a Borel
subgroup. -/
theorem range_toGL_le_range_or_hasInvariantLine (ρ : G →* GL (Fin 2) (ZMod p))
    (hp : p ∣ Nat.card ρ.range) :
    (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) (ZMod p) →* GL (Fin 2) (ZMod p)).range ≤
      ρ.range ∨ ρ.HasInvariantLine := by
  obtain ⟨⟨g, hgρ⟩, hg⟩ := exists_prime_orderOf_dvd_card' p hp
  rw [Subgroup.orderOf_mk] at hg
  -- `g - 1` is nilpotent, so `g` fixes a nonzero vector `u`.
  obtain ⟨u, hu0, hu⟩ : ∃ u ≠ 0, ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) - 1) *ᵥ u = 0 := by
    rw [exists_mulVec_eq_zero_iff]
    have hgp : g ^ p = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hg]
    have h2 := sub_one_pow_card_eq_zero_of_pow_eq_one p (k := 1)
      (M := (g : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (by rw [pow_one, ← Units.val_pow_eq_pow_val, hgp, Units.val_one])
    simpa [det_pow] using congrArg det h2
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hu
  by_cases hinv : ∀ x, (ρ x : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ u ∈ (ZMod p) ∙ u
  · exact Or.inr (hasInvariantLine_iff_exists_mulVec_mem_span.2 ⟨u, hu0, hinv⟩)
  simp only [not_forall] at hinv
  obtain ⟨x, hx⟩ := hinv
  -- `ρ x * g * (ρ x)⁻¹` has order `p` and fixes `ρ x u`, which is independent of `u`.
  refine Or.inl (ρ.range.range_toGL_le_of_orderOf_eq
    (mul_mem (mul_mem ⟨x, rfl⟩ hgρ) (inv_mem ⟨x, rfl⟩)) hgρ ?_ hg
    (u := (ρ x : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ u) ?_ ?_ hu)
  · rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, hg]
  · rw [linearIndependent_fin2]
    refine ⟨by simpa using hu0, fun a ha ↦ hx ?_⟩
    have ha' : a • u = (ρ x : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ u := by simpa using ha
    rw [← ha']
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self u)
  · have hinv : (((ρ x)⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ
        ((ρ x : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ u) = u := by
      rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hinv, hu]

/-- If `p` divides the order of the image of `ρ : G →* GL₂(𝔽_p)` and that image is not solvable,
then it contains `SL₂(𝔽_p)`. -/
theorem range_toGL_le_range_of_not_isSolvable (ρ : G →* GL (Fin 2) (ZMod p))
    (hp : p ∣ Nat.card ρ.range) (hρ : ¬ Group.IsSolvable ρ.range) :
    (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) (ZMod p) →* GL (Fin 2) (ZMod p)).range ≤
      ρ.range :=
  (ρ.range_toGL_le_range_or_hasInvariantLine hp).resolve_right fun h ↦ hρ h.isSolvable_range

end MonoidHom
