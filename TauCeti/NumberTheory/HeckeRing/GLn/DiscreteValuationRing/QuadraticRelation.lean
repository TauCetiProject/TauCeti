/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel
public import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Submodule.CardFinrank
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.NumberTheory.HeckeRing.Degree
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Support

/-!
# The quadratic relation in the local Hecke ring of `GL_n`

Let `R` be a discrete valuation ring with fraction field `K`, residue field `k` with `q` elements
and uniformizer `ϖ` with image `π` in `K`, and let `K₀ = GL_n(R)` with `n ≥ 2`. Write
`η_j = diag(π^{(j)}, 1^{(n - j)})` (`HeckeRing.GLn.minusculeDiag π n j`) and
`T^{(j)} = [K₀ η_j K₀]` (`HeckeRing.GLn.minusculeCoset R π n j`) in the local Hecke ring of
`(GL_n(K), K₀)`. This file proves the **quadratic relation**

`(T^{(1)})² = [K₀ diag(π², 1, …, 1) K₀] + (q + 1) T^{(2)}`

over every coefficient semiring
(`HeckeRing.GLn.single_minusculeCoset_one_mul_single_minusculeCoset_one`). For `n = 2` it is the
relation `T² = T_{π²} + (q + 1) S` between the Hecke operators at a place of a modular or
quaternionic tower; for general `n` it is the relation between the split-place operators
`T_w^{(1)}`, `T_w^{(2)}` of a definite unitary group.

The coefficients are Shimura's multiplicities. Writing `K₀ η₁ K₀ = ⊔ σ η₁ K₀`, the coefficient of
a double coset `K₀ d K₀` counts the `σ` with `(σ η₁)⁻¹ d ∈ K₀ η₁ K₀`
(`DoubleCoset.multiplicity_eq_card_filter`). Membership in `K₀ η_j K₀` is read off integrality:
`g` lies there exactly when `g` and `π g⁻¹` are integral and `det g` is `π ^ j` times a unit
(`HeckeRing.GLn.mem_doubleCoset_minusculeDiag_iff_forall_mem_range`).

* **Support.** A product `η₁ γ η₁` with `γ ∈ K₀` lies in `K₀ η₂ K₀` when the corner entry of
  `γ⁻¹` lies in the maximal ideal, and otherwise in `K₀ η₁² K₀`, where `η₁² = diag(π², 1, …, 1)`:
  then `γ = α β` with `η₁ α η₁⁻¹` and `η₁⁻¹ β η₁` integral.
* **The coefficient of `[K₀ η₁² K₀]` is one** (`HeckeRing.GLn.multiplicity_minusculeDiag_one_sq`):
  only the trivial coset `σ ∈ η₁ K₀ η₁⁻¹` contributes.
* **The coefficient of `T^{(2)}` is `q + 1`** (`HeckeRing.GLn.multiplicity_minusculeDiag_one_two`):
  the cosets `σ η₁ K₀` correspond to the hyperplanes `(σ mod ϖ) S₁` of `kⁿ`, where `S₁` is the
  hyperplane of vectors with vanishing first coordinate, and `σ` contributes exactly when
  `(σ mod ϖ) S₁` contains the subspace `S₂` of vectors with vanishing first two coordinates.
  These hyperplanes are the lines of the plane `kⁿ ⧸ S₂`, and there are `q + 1` of them
  (`TauCeti.card_submodule_le_finrank_eq_gaussianBinomial`).

Applying the degree homomorphism to the relation and the identity
`[n 1]_q² = q^(n-1) [n 1]_q + (q + 1) [n 2]_q` (`TauCeti.gaussianBinomial_one_sq`) shows that
`K₀ diag(π², 1, …, 1) K₀` is the union of `q^(n-1) [n 1]_q` left cosets
(`HeckeRing.GLn.degree_minusculeCoset_sq`).

## Main results

* `HeckeRing.GLn.mem_doubleCoset_minusculeDiag_iff_forall_mem_range`: `K₀ η_j K₀` by integrality.
* `HeckeRing.GLn.multiplicity_minusculeDiag_one_sq` and
  `HeckeRing.GLn.multiplicity_minusculeDiag_one_two`: the two nonzero structure constants of
  `T^{(1)} T^{(1)}`.
* `HeckeRing.GLn.single_minusculeCoset_one_mul_single_minusculeCoset_one`: the quadratic relation.
* `HeckeRing.GLn.degree_minusculeCoset_sq`: `K₀ diag(π², 1, …, 1) K₀` is the union of
  `q^(n-1) [n 1]_q` left cosets.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.1 (the multiplicities and the degree) and Theorem 3.24 (the case
  `n = 2` over `ℤ`).
* M. Emerton and T. Gee, *A geometric perspective on the Breuil–Mézard conjecture*, J. Inst.
  Math. Jussieu 13 (2014), §5.3, for the operators `T_w^{(j)}`.
-/

public section

open Matrix Module IsLocalRing DoubleCoset TauCeti
open scoped Pointwise HeckeCosetModule

namespace HeckeRing.GLn

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] {ϖ : R} {π : Kˣ} {n : ℕ}

section Integral

/-- **The double coset `K₀ η_j K₀` by integrality.** For `j ≤ n`, an element `g ∈ GL_n(K)` lies in
`GL_n(R) η_j GL_n(R)`, where `η_j = diag(π^{(j)}, 1^{(n - j)})`, exactly when the entries of `g`
and of `π g⁻¹` lie in `R` and `det g` is `π ^ j` times a unit of `R`. -/
theorem mem_doubleCoset_minusculeDiag_iff_forall_mem_range (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n) (g : GL (Fin n) K) :
    g ∈ doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
      (∀ a b, (g : Matrix (Fin n) (Fin n) K) a b ∈ (algebraMap R K).range) ∧
      (∀ a b, (π : K) * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b ∈
        (algebraMap R K).range) ∧
      ∃ u : Rˣ, (g : Matrix (Fin n) (Fin n) K).det = algebraMap R K u * (π : K) ^ j := by
  have hinj : Function.Injective (algebraMap R K) :=
    TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero _ hϖ (hπ ▸ π.ne_zero)
  -- the image of the scalar matrix `ϖ • 1` is `π • 1`
  have hscalar : (ϖ • (1 : Matrix (Fin n) (Fin n) R)).map (algebraMap R K) =
      (π : K) • (1 : Matrix (Fin n) (Fin n) K) := by
    ext a b
    by_cases hab : a = b <;> simp [hab, hπ]
  have hg : (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hg' : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * g = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [mem_doubleCoset_minusculeDiag_iff hϖ hπ hj]
  constructor
  · rintro ⟨A, B, hA, hAB, u, hu⟩
    -- `B` is an integral representative of `π g⁻¹`
    have hB : B.map (algebraMap R K) =
        (π : K) • ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
      have h := congrArg (fun M ↦
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * M.map (algebraMap R K)) hAB
      simp only [Matrix.map_mul, hA, hscalar, ← Matrix.mul_assoc, hg', Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one] at h
      exact h
    refine ⟨fun a b ↦ ⟨A a b, by rw [← hA, map_apply]⟩,
      fun a b ↦ ⟨B a b, by rw [← smul_eq_mul, ← Matrix.smul_apply, ← hB, map_apply]⟩,
      u⁻¹, ?_⟩
    rw [← hA, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← hπ, ← map_pow, ← map_mul,
      ← hu, mul_comm, _root_.mul_assoc, Units.mul_inv, mul_one]
  · rintro ⟨hA, hB, u, hu⟩
    choose A hA using fun a b ↦ RingHom.mem_range.mp (hA a b)
    choose B hB using fun a b ↦ RingHom.mem_range.mp (hB a b)
    have hAg : (Matrix.of A).map (algebraMap R K) = g := by
      ext a b
      simp [hA]
    have hBg : (Matrix.of B).map (algebraMap R K) =
        (π : K) • ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
      ext a b
      simp [hB]
    refine ⟨Matrix.of A, Matrix.of B, hAg, Matrix.map_injective hinj ?_, ⟨u⁻¹, ?_⟩⟩
    · dsimp only
      rw [Matrix.map_mul, hAg, hBg, hscalar, Matrix.mul_smul, hg]
    · have hdet : (Matrix.of A).det = u * ϖ ^ j := hinj (by
        rw [RingHom.map_det, RingHom.mapMatrix_apply, hAg, hu, map_mul, map_pow, hπ])
      rw [hdet, mul_comm (u : R), _root_.mul_assoc, Units.mul_inv, mul_one]

end Integral

section Elements

/-- `π⁻¹ r` lies in `R` exactly when `r` lies in the maximal ideal. -/
private theorem inv_mul_algebraMap_mem_range_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (r : R) : (π : K)⁻¹ * algebraMap R K r ∈ (algebraMap R K).range ↔ r ∈ maximalIdeal R := by
  have hinj : Function.Injective (algebraMap R K) :=
    TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero _ hϖ (hπ ▸ π.ne_zero)
  have hπ0 : (π : K) ≠ 0 := π.ne_zero
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton', RingHom.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, hinj ?_⟩
    rw [map_mul, hx, hπ]
    field_simp
  · rintro ⟨x, rfl⟩
    exact ⟨x, by rw [map_mul, hπ]; field_simp⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- The determinant of `g₁ γ g₂` for `γ ∈ GL_n(R)` is `det γ · det g₁ · det g₂`. -/
private theorem det_mul_map_mul (g₁ g₂ : GL (Fin n) K) (s : GL (Fin n) R) :
    ((g₁ * GeneralLinearGroup.map (algebraMap R K) s * g₂ : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K).det =
      algebraMap R K (GeneralLinearGroup.det s : R) *
        ((g₁ : Matrix (Fin n) (Fin n) K).det * (g₂ : Matrix (Fin n) (Fin n) K).det) := by
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, GeneralLinearGroup.val_map_apply,
    GeneralLinearGroup.val_det_apply, RingHom.map_det, RingHom.mapMatrix_apply]
  ring


omit [IsDiscreteValuationRing R] in
/-- If `(γ⁻¹)₀₀` is a unit, then `γ = α β` with `α` and `β` in `GL_n(R)` such that the first
column of `α` and the first row of `β` vanish off the diagonal. Take `β⁻¹` to be the matrix whose
first column is that of `γ⁻¹` and whose other columns are those of the identity. -/
private theorem exists_eq_mul_of_isUnit (i₀ : Fin n) (hi₀ : ∀ a : Fin n, i₀ ≤ a)
    (s : GL (Fin n) R) (hs : IsUnit (((s⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i₀ i₀)) :
    ∃ α β : GL (Fin n) R, s = α * β ∧
      (∀ a, a ≠ i₀ → (α : Matrix (Fin n) (Fin n) R) a i₀ = 0) ∧
      ∀ b, b ≠ i₀ → (β : Matrix (Fin n) (Fin n) R) i₀ b = 0 := by
  set t : Matrix (Fin n) (Fin n) R := ((s⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)
  set M : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun a b ↦ if b = i₀ then t a i₀ else (1 : Matrix (Fin n) (Fin n) R) a b
  -- `M` is lower triangular with diagonal `(t₀₀, 1, …, 1)`
  have hM : M.det = t i₀ i₀ := by
    rw [det_of_isLowerTriangular M fun a b hab ↦ ?_]
    · rw [Finset.prod_eq_single i₀ (fun b _ hb ↦ by simp [M, hb]) (by simp)]
      simp [M]
    · have hab : a < b := hab
      have hb : b ≠ i₀ := fun h ↦ (hab.trans_le (h ▸ hi₀ a)).false
      simp [M, hb, hab.ne]
  set Mu := GeneralLinearGroup.mk'' M (hM ▸ hs)
  have hMu : (Mu : Matrix (Fin n) (Fin n) R) = M := GeneralLinearGroup.val_mk'' _ _
  refine ⟨s * Mu, Mu⁻¹, by group, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · -- the first column of `s M` is `s` applied to the first column of `s⁻¹`
    have hst : (s : Matrix (Fin n) (Fin n) R) * t = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h := congrFun (congrFun hst a) i₀
    rw [Matrix.mul_apply, Matrix.one_apply_ne ha] at h
    rw [Units.val_mul, hMu, Matrix.mul_apply, ← h]
    simp [M]
  · -- the first row of `M` is `t₀₀ e₀`, so `t₀₀ (M⁻¹)₀ᵦ = (M M⁻¹)₀ᵦ = 0`
    have hMM : M * ((Mu⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := by
      rw [← hMu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h := congrFun (congrFun hMM i₀) b
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀ (fun c _ hc ↦ by simp [M, hc, Ne.symm hc])
      (by simp), Matrix.one_apply_ne (Ne.symm hb)] at h
    simp only [M, Matrix.of_apply, ite_true] at h
    exact (mul_eq_zero.mp h).resolve_left hs.ne_zero

variable (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
include hϖ hπ

/-- **The coefficient of `[K η₁² K]` in `T^{(1)} T^{(1)}`, pointwise.** For `γ ∈ GL_n(R)`,
`(γ η₁)⁻¹ η₁² ∈ K η₁ K` exactly when `γ` lies in `η₁ K η₁⁻¹`, where `η₁ = diag(π, 1, …, 1)` and
`η₁² = diag(π², 1, …, 1)`. -/
private theorem inv_mul_minusculeDiag_sq_mem_doubleCoset_iff (s : GL (Fin n) R) :
    (GeneralLinearGroup.map (algebraMap R K) s * minusculeDiag π n 1)⁻¹ *
          minusculeDiag (π ^ 2) n 1 ∈
        doubleCoset (minusculeDiag π n 1) (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
      GeneralLinearGroup.map (algebraMap R K) s ∈
        ConjAct.toConjAct (minusculeDiag π n 1) • integralGL R K (Fin n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `GL_0(K)` is trivial
    refine iff_of_true ?_ ?_
    · rw [Subsingleton.elim (_ * _) (minusculeDiag π 0 1)]
      exact mem_doubleCoset_self _ _ _
    · rw [Subsingleton.elim (GeneralLinearGroup.map (algebraMap R K) s) 1]
      exact Subgroup.one_mem _
  set σ := GeneralLinearGroup.map (algebraMap R K) s
  set η := minusculeDiag π n 1
  have hξ : minusculeDiag (π ^ 2) n 1 = η * η := by rw [pow_two, minusculeDiag_mul]
  constructor
  · intro h
    obtain ⟨-, hinv, -⟩ :=
      (mem_doubleCoset_minusculeDiag_iff_forall_mem_range hϖ hπ hn _).mp h
    refine (map_mem_conjAct_minusculeDiag_iff hϖ hπ 1 s).mpr fun a b ha hb ↦ ?_
    have hab := hinv a b
    rw [_root_.mul_inv_rev, inv_inv, ← _root_.mul_assoc, coe_minusculeDiag_inv_mul_mul_apply] at hab
    simp only [ha, show ¬ (b : ℕ) < 1 by omega, ite_true, ite_false, Units.val_one, _root_.mul_one,
      Units.val_pow_eq_pow_val, σ, GeneralLinearGroup.map_apply] at hab
    rw [← inv_mul_algebraMap_mem_range_iff hϖ hπ]
    convert hab using 1
    field_simp
  · intro h
    rw [Subgroup.mem_conjAct_smul_iff] at h
    exact mem_doubleCoset.mpr ⟨(η⁻¹ * σ * η)⁻¹, Subgroup.inv_mem _ h, 1, Subgroup.one_mem _,
      by rw [hξ]; group⟩

/-- **The coefficient of `T^{(2)}` in `T^{(1)} T^{(1)}`, pointwise.** For `n ≥ 2` and
`γ ∈ GL_n(R)`, `(γ η₁)⁻¹ η₂ ∈ K η₁ K` exactly when the entries of the first row of `γ⁻¹` outside
the first two columns lie in the maximal ideal. -/
private theorem inv_mul_minusculeDiag_two_mem_doubleCoset_iff (hn : 2 ≤ n) (s : GL (Fin n) R) :
    (GeneralLinearGroup.map (algebraMap R K) s * minusculeDiag π n 1)⁻¹ * minusculeDiag π n 2 ∈
        doubleCoset (minusculeDiag π n 1) (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
      ∀ a b : Fin n, (a : ℕ) < 1 → 2 ≤ (b : ℕ) →
        ((s⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b ∈ maximalIdeal R := by
  have hπR : (π : K) ∈ (algebraMap R K).range := ⟨ϖ, hπ⟩
  have hy : (GeneralLinearGroup.map (algebraMap R K) s * minusculeDiag π n 1)⁻¹ *
      minusculeDiag π n 2 = (minusculeDiag π n 1)⁻¹ *
        GeneralLinearGroup.map (algebraMap R K) s⁻¹ * minusculeDiag π n 2 := by
    rw [map_inv, _root_.mul_inv_rev]
  rw [mem_doubleCoset_minusculeDiag_iff_forall_mem_range hϖ hπ (by omega), hy]
  simp only [coe_minusculeDiag_inv_mul_mul_apply, GeneralLinearGroup.map_apply]
  constructor
  · rintro ⟨h, -, -⟩ a b ha hb
    have hab := h a b
    simp only [ha, show ¬ (b : ℕ) < 2 by omega, ite_true, ite_false, Units.val_one,
      _root_.mul_one] at hab
    exact (inv_mul_algebraMap_mem_range_iff hϖ hπ _).mp hab
  · intro h
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, ?_⟩
    · by_cases ha : (a : ℕ) < 1 <;> by_cases hb : (b : ℕ) < 2 <;>
        simp only [ha, hb, ite_true, ite_false, Units.val_one, inv_one, _root_.one_mul,
          _root_.mul_one]
      · rw [mul_comm, mul_inv_cancel_left₀ π.ne_zero]
        exact RingHom.mem_range_self _ _
      · exact (inv_mul_algebraMap_mem_range_iff hϖ hπ _).mpr (h a b ha (by omega))
      · exact Subring.mul_mem _ (RingHom.mem_range_self _ _) hπR
      · exact RingHom.mem_range_self _ _
    · rw [show ((minusculeDiag π n 1)⁻¹ * GeneralLinearGroup.map (algebraMap R K) s⁻¹ *
          minusculeDiag π n 2)⁻¹ = (minusculeDiag π n 2)⁻¹ *
            GeneralLinearGroup.map (algebraMap R K) s * minusculeDiag π n 1 by
          rw [map_inv]; group, coe_minusculeDiag_inv_mul_mul_apply, GeneralLinearGroup.map_apply]
      rw [← _root_.mul_assoc]
      refine Subring.mul_mem _ ?_ (by split_ifs; exacts [hπR, by simp])
      by_cases ha : (a : ℕ) < 2 <;> simp only [ha, ite_true, ite_false, Units.val_one, inv_one]
      · rw [mul_inv_cancel_left₀ π.ne_zero]
        exact RingHom.mem_range_self _ _
      · exact Subring.mul_mem _ hπR (by simp)
    · refine ⟨GeneralLinearGroup.det s⁻¹, ?_⟩
      rw [det_mul_map_mul, minusculeDiag_inv, det_minusculeDiag _ (by omega),
        det_minusculeDiag _ hn, Units.val_inv_eq_inv_val]
      field_simp

/-- If the corner entry of `γ⁻¹` lies in the maximal ideal, then `η₁ γ η₁ ∈ K η₂ K`: both
`η₁ γ η₁` and `π (η₁ γ η₁)⁻¹ = π η₁⁻¹ γ⁻¹ η₁⁻¹` are integral. -/
private theorem minusculeDiag_mul_map_mul_minusculeDiag_mem_two (hn : 2 ≤ n) (s : GL (Fin n) R)
    (h0 : ((s⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ ⟨0, by omega⟩ ∈
      maximalIdeal R) :
    minusculeDiag π n 1 * GeneralLinearGroup.map (algebraMap R K) s * minusculeDiag π n 1 ∈
      doubleCoset (minusculeDiag π n 2) (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
  have hπR : (π : K) ∈ (algebraMap R K).range := ⟨ϖ, hπ⟩
  rw [mem_doubleCoset_minusculeDiag_iff_forall_mem_range hϖ hπ hn]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, ⟨GeneralLinearGroup.det s, ?_⟩⟩
  · rw [show minusculeDiag π n 1 * GeneralLinearGroup.map (algebraMap R K) s *
          minusculeDiag π n 1 = (minusculeDiag π⁻¹ n 1)⁻¹ *
            GeneralLinearGroup.map (algebraMap R K) s * minusculeDiag π n 1 by
        rw [minusculeDiag_inv, inv_inv],
      coe_minusculeDiag_inv_mul_mul_apply, GeneralLinearGroup.map_apply]
    refine Subring.mul_mem _ (Subring.mul_mem _ ?_ (RingHom.mem_range_self _ _)) ?_
    · split_ifs
      · simpa using hπR
      · simp
    · split_ifs
      · exact hπR
      · simp
  · rw [show (minusculeDiag π n 1 * GeneralLinearGroup.map (algebraMap R K) s *
          minusculeDiag π n 1)⁻¹ = (minusculeDiag π n 1)⁻¹ *
            GeneralLinearGroup.map (algebraMap R K) s⁻¹ * minusculeDiag π⁻¹ n 1 by
        rw [map_inv, ← minusculeDiag_inv]; group,
      coe_minusculeDiag_inv_mul_mul_apply, GeneralLinearGroup.map_apply]
    by_cases ha : (a : ℕ) < 1 <;> by_cases hb : (b : ℕ) < 1 <;>
      simp only [ha, hb, ite_true, ite_false, Units.val_one, inv_one, _root_.one_mul,
        _root_.mul_one, Units.val_inv_eq_inv_val]
    · -- the corner entry: `π (π⁻¹ (γ⁻¹)₀₀ π⁻¹) = π⁻¹ (γ⁻¹)₀₀`
      rw [show a = ⟨0, by omega⟩ from Fin.ext (Nat.lt_one_iff.mp ha),
        show b = ⟨0, by omega⟩ from Fin.ext (Nat.lt_one_iff.mp hb),
        show ∀ x : K, (π : K) * ((π : K)⁻¹ * x * (π : K)⁻¹) = (π : K)⁻¹ * x from
          fun x ↦ by field_simp]
      exact (inv_mul_algebraMap_mem_range_iff hϖ hπ _).mpr h0
    · rw [mul_inv_cancel_left₀ π.ne_zero]
      exact RingHom.mem_range_self _ _
    · rw [mul_comm, _root_.mul_assoc, inv_mul_cancel₀ π.ne_zero, _root_.mul_one]
      exact RingHom.mem_range_self _ _
    · exact Subring.mul_mem _ hπR (RingHom.mem_range_self _ _)
  · rw [det_mul_map_mul, det_minusculeDiag _ (by omega)]
    ring

/-- If the first column of `α ∈ GL_n(R)` vanishes off the diagonal, then `η₁ α η₁⁻¹ ∈ GL_n(R)`:
conjugation divides the entries `α_{a0}`, `a ≠ 0`, by `π`. -/
private theorem minusculeDiag_mul_map_mul_inv_mem_integralGL (hn : 1 ≤ n) (α : GL (Fin n) R)
    (hα : ∀ a : Fin n, a ≠ ⟨0, by omega⟩ →
      (α : Matrix (Fin n) (Fin n) R) a ⟨0, by omega⟩ = 0) :
    minusculeDiag π n 1 * GeneralLinearGroup.map (algebraMap R K) α * (minusculeDiag π n 1)⁻¹ ∈
      integralGL R K (Fin n) := by
  have hπR : (π : K) ∈ (algebraMap R K).range := ⟨ϖ, hπ⟩
  rw [← inv_inv (minusculeDiag π n 1), minusculeDiag_inv]
  -- the entries of `η₁ α η₁⁻¹` lie in `R`
  suffices h : ∀ a b, (((minusculeDiag π⁻¹ n 1)⁻¹ * GeneralLinearGroup.map (algebraMap R K) α *
      minusculeDiag π⁻¹ n 1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b ∈
        (algebraMap R K).range by
    choose A hA using fun a b ↦ RingHom.mem_range.mp (h a b)
    exact inv_mul_map_mul_mem_integralGL_of_map_eq
      (TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero _ hϖ (hπ ▸ π.ne_zero))
      (A := Matrix.of A) (by ext a b; simp [hA])
  intro a b
  rw [coe_minusculeDiag_inv_mul_mul_apply, GeneralLinearGroup.map_apply]
  by_cases ha : (a : ℕ) < 1 <;> by_cases hb : (b : ℕ) < 1 <;>
    simp only [ha, hb, ite_true, ite_false, Units.val_one, inv_one, _root_.one_mul,
      _root_.mul_one, inv_inv, Units.val_inv_eq_inv_val]
  · rw [mul_comm, ← _root_.mul_assoc, inv_mul_cancel₀ π.ne_zero, _root_.one_mul]
    exact RingHom.mem_range_self _ _
  · exact Subring.mul_mem _ hπR (RingHom.mem_range_self _ _)
  · rw [show b = ⟨0, by omega⟩ from Fin.ext (Nat.lt_one_iff.mp hb),
      hα a fun h ↦ ha (by rw [h]; exact Nat.zero_lt_one), map_zero, zero_mul]
    exact Subring.zero_mem _
  · exact RingHom.mem_range_self _ _

/-- If the corner entry of `γ⁻¹` is a unit, then `η₁ γ η₁ ∈ K η₁² K`: writing `γ = α β` with the
first column of `α` and the first row of `β` vanishing off the diagonal,
`η₁ γ η₁ = (η₁ α η₁⁻¹) η₁² (η₁⁻¹ β η₁)` with both outer factors in `GL_n(R)`. -/
private theorem minusculeDiag_mul_map_mul_minusculeDiag_mem_sq (hn : 1 ≤ n) (s : GL (Fin n) R)
    (h0 : IsUnit (((s⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ ⟨0, by omega⟩)) :
    minusculeDiag π n 1 * GeneralLinearGroup.map (algebraMap R K) s * minusculeDiag π n 1 ∈
      doubleCoset (minusculeDiag (π ^ 2) n 1) (integralGL R K (Fin n))
        (integralGL R K (Fin n)) := by
  obtain ⟨α, β, rfl, hα, hβ⟩ := exists_eq_mul_of_isUnit ⟨0, by omega⟩
    (fun a ↦ Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) s h0
  have hβ' := (map_mem_conjAct_minusculeDiag_iff (K := K) hϖ hπ 1 β).mpr fun a b ha hb ↦ by
    rw [show a = ⟨0, by omega⟩ from Fin.ext (Nat.lt_one_iff.mp ha),
      hβ b fun h ↦ by rw [h] at hb; exact absurd hb (by simp)]
    exact Ideal.zero_mem _
  refine mem_doubleCoset.mpr ⟨_, minusculeDiag_mul_map_mul_inv_mem_integralGL hϖ hπ hn α hα, _,
    Subgroup.mem_conjAct_smul_iff.mp hβ', ?_⟩
  rw [pow_two, minusculeDiag_mul, map_mul]
  group

/-- **The support of `T^{(1)} T^{(1)}`, pointwise.** For `n ≥ 2` and `γ ∈ GL_n(R)`, the element
`η₁ γ η₁` lies in `K η₁² K` or in `K η₂ K`: in the second double coset when the corner entry of
`γ⁻¹` lies in the maximal ideal, and in the first otherwise. -/
private theorem minusculeDiag_mul_map_mul_minusculeDiag_mem_or_mem (hn : 2 ≤ n)
    (s : GL (Fin n) R) :
    minusculeDiag π n 1 * GeneralLinearGroup.map (algebraMap R K) s * minusculeDiag π n 1 ∈
        doubleCoset (minusculeDiag (π ^ 2) n 1) (integralGL R K (Fin n))
          (integralGL R K (Fin n)) ∨
      minusculeDiag π n 1 * GeneralLinearGroup.map (algebraMap R K) s * minusculeDiag π n 1 ∈
        doubleCoset (minusculeDiag π n 2) (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
  by_cases h0 : ((s⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ ⟨0, by omega⟩ ∈
    maximalIdeal R
  · exact .inr (minusculeDiag_mul_map_mul_minusculeDiag_mem_two hϖ hπ hn s h0)
  · exact .inl (minusculeDiag_mul_map_mul_minusculeDiag_mem_sq hϖ hπ (by omega) s
      (notMem_maximalIdeal.mp h0))

end Elements

section Count

/-- Let `f : H →* G'` be surjective and let `P ≤ H` be the preimage of the stabilizer of `x`.
Then `i ↦ f(i.out) • x` identifies `H ⧸ P` with the orbit of `x`, so the cosets whose image
satisfies `p` are counted by the points of the orbit satisfying `p`. -/
private theorem natCard_out_smul_eq {H G' α : Type*} [Group H] [Group G'] [MulAction G' α]
    (f : H →* G') (hf : Function.Surjective f) (x : α) {P : Subgroup H}
    (hP : ∀ γ, γ ∈ P ↔ f γ ∈ MulAction.stabilizer G' x) (p : α → Prop) :
    Nat.card {i : H ⧸ P // p (f i.out • x)} =
      Nat.card {y : α // y ∈ MulAction.orbit G' x ∧ p y} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun i ↦ ⟨f i.val.out • x, MulAction.mem_orbit _ _, i.property⟩) ⟨?_, ?_⟩)
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have h : f i.out • x = f j.out • x := congrArg Subtype.val hij
    suffices i = j by subst this; rfl
    rw [← QuotientGroup.out_eq' i, ← QuotientGroup.out_eq' j, QuotientGroup.eq, hP, map_mul,
      map_inv, MulAction.mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul]
  · rintro ⟨y, ⟨g, rfl⟩, hy⟩
    obtain ⟨γ, rfl⟩ := hf g
    obtain ⟨q, hq⟩ := QuotientGroup.mk_out_eq_mul P γ
    have hγ : f (QuotientGroup.mk γ : H ⧸ P).out • x = f γ • x := by
      rw [hq, map_mul, mul_smul, MulAction.mem_stabilizer_iff.mp ((hP q).mp q.property)]
    exact ⟨⟨QuotientGroup.mk γ, hγ ▸ hy⟩, Subtype.ext hγ⟩

variable (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
include hϖ hπ

/-- **`[K η₁² K]` occurs once in `T^{(1)} T^{(1)}`.** Shimura's multiplicity
`m(η₁, η₁; η₁²)` is one: the only left coset `σ η₁ K ⊆ K η₁ K` with
`(σ η₁)⁻¹ η₁² ∈ K η₁ K` is `η₁ K` itself. -/
theorem multiplicity_minusculeDiag_one_sq :
    multiplicity (integralGL R K (Fin n)) (integralGL R K (Fin n)) (integralGL R K (Fin n))
      (minusculeDiag π n 1) (minusculeDiag π n 1) (minusculeDiag (π ^ 2) n 1) = 1 := by
  set P := (ConjAct.toConjAct (minusculeDiag π n 1) • integralGL R K (Fin n)).subgroupOf
    (integralGL R K (Fin n))
  -- the condition on `σ` is `σ ∈ η₁ K η₁⁻¹`
  have hcond (γ : integralGL R K (Fin n)) :
      ((γ : GL (Fin n) K) * minusculeDiag π n 1)⁻¹ * minusculeDiag (π ^ 2) n 1 ∈
          doubleCoset (minusculeDiag π n 1) (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
        γ ∈ P := by
    obtain ⟨s, hs⟩ := γ.property
    rw [Subgroup.mem_subgroupOf, ← hs, inv_mul_minusculeDiag_sq_mem_doubleCoset_iff hϖ hπ]
  -- and `σ ∈ η₁ K η₁⁻¹` exactly for the trivial coset
  have hP (i : DecompQuotient (integralGL R K (Fin n)) (integralGL R K (Fin n))
      (minusculeDiag π n 1)) : i.out ∈ P ↔ i = QuotientGroup.mk 1 := by
    conv_rhs => rw [← QuotientGroup.out_eq' i]
    rw [QuotientGroup.eq, _root_.mul_one, inv_mem_iff]
  rw [multiplicity_eq_card_filter, Nat.card_eq_one_iff_exists]
  refine ⟨⟨QuotientGroup.mk 1, (hcond _).mpr ((hP _).mpr rfl)⟩, fun i ↦ Subtype.ext ?_⟩
  exact (hP i.val).mp ((hcond _).mp i.property)


/-- **`T^{(2)}` occurs `q + 1` times in `T^{(1)} T^{(1)}`.** For `n ≥ 2` and a residue field with
`q` elements, Shimura's multiplicity `m(η₁, η₁; η₂)` is `q + 1`. A left coset `σ η₁ K ⊆ K η₁ K`
corresponds to the hyperplane `(σ mod ϖ) S₁` of `kⁿ`, where `S₁` is the hyperplane of vectors with
vanishing first coordinate, and `(σ η₁)⁻¹ η₂ ∈ K η₁ K` exactly when that hyperplane contains the
codimension-two subspace `S₂` of vectors with vanishing first two coordinates. There are `q + 1`
such hyperplanes. -/
theorem multiplicity_minusculeDiag_one_two [Finite (ResidueField R)] (hn : 2 ≤ n) :
    multiplicity (integralGL R K (Fin n)) (integralGL R K (Fin n)) (integralGL R K (Fin n))
      (minusculeDiag π n 1) (minusculeDiag π n 1) (minusculeDiag π n 2) =
        Nat.card (ResidueField R) + 1 := by
  have := Fintype.ofFinite (ResidueField R)
  have hφ : Function.Injective (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)) :=
    GeneralLinearGroup.map_injective
      (TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero _ hϖ (hπ ▸ π.ne_zero))
  -- the reduction `GL_n(R) → GL_n(k)`, on the subgroup `GL_n(R)` of `GL_n(K)`
  set f : integralGL R K (Fin n) →* GL (Fin n) (ResidueField R) :=
    (GeneralLinearGroup.map (residue R)).comp (MonoidHom.ofInjective hφ).symm.toMonoidHom
  have hf : Function.Surjective f := (GeneralLinearGroup.map_surjective _ residue_surjective).comp
    (MonoidHom.ofInjective hφ).symm.surjective
  set S₁ := zeroPrefixSubspace (ResidueField R) n 1
  set S₂ := zeroPrefixSubspace (ResidueField R) n 2
  have hstab (γ : integralGL R K (Fin n)) :
      γ ∈ (ConjAct.toConjAct (minusculeDiag π n 1) • integralGL R K (Fin n)).subgroupOf
        (integralGL R K (Fin n)) ↔ f γ ∈ MulAction.stabilizer (GL (Fin n) (ResidueField R)) S₁ := by
    rw [Subgroup.mem_subgroupOf, ← MonoidHom.apply_ofInjective_symm hφ γ,
      map_mem_conjAct_minusculeDiag_iff_mem_stabilizer hϖ hπ]
    rfl
  -- the condition on `σ` is `S₂ ≤ (σ mod ϖ) S₁`
  have hcond (γ : integralGL R K (Fin n)) :
      ((γ : GL (Fin n) K) * minusculeDiag π n 1)⁻¹ * minusculeDiag π n 2 ∈
          doubleCoset (minusculeDiag π n 1) (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
        S₂ ≤ f γ • S₁ := by
    rw [← MonoidHom.apply_ofInjective_symm hφ γ,
      inv_mul_minusculeDiag_two_mem_doubleCoset_iff hϖ hπ hn, le_smul_zeroPrefixSubspace_iff]
    simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← map_inv,
      GeneralLinearGroup.map_apply, residue_eq_zero_iff]
  -- the cosets are counted by the hyperplanes `(σ mod ϖ) S₁` containing `S₂`
  have hcard : Nat.card {W : Submodule (ResidueField R) (Fin n → ResidueField R) //
      W ∈ MulAction.orbit (GL (Fin n) (ResidueField R)) S₁ ∧ S₂ ≤ W} =
      Nat.card {W : Submodule (ResidueField R) (Fin n → ResidueField R) //
        S₂ ≤ W ∧ finrank (ResidueField R) W = finrank (ResidueField R) S₂ + 1} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun W ↦ ?_)
    rw [GeneralLinearGroup.orbit_submodule_eq, Set.mem_ofPred_eq, finrank_zeroPrefixSubspace,
      finrank_zeroPrefixSubspace]
    exact ⟨fun h ↦ ⟨h.2, by omega⟩, fun h ↦ ⟨by omega, h.1⟩⟩
  have hcosets : multiplicity (integralGL R K (Fin n)) (integralGL R K (Fin n))
      (integralGL R K (Fin n)) (minusculeDiag π n 1) (minusculeDiag π n 1) (minusculeDiag π n 2) =
      Nat.card {i : DecompQuotient (integralGL R K (Fin n)) (integralGL R K (Fin n))
        (minusculeDiag π n 1) // S₂ ≤ f i.out • S₁} := by
    rw [multiplicity_eq_card_filter]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ hcond _)
  rw [hcosets, natCard_out_smul_eq f hf S₁ hstab (S₂ ≤ ·), hcard,
    card_submodule_le_finrank_eq_gaussianBinomial, finrank_fintype_fun_eq_card, Fintype.card_fin,
    finrank_zeroPrefixSubspace, show n - (n - 2) = 1 + 1 by omega, gaussianBinomial_succ_succ,
    gaussianBinomial_zero_right, gaussianBinomial_self, Nat.card_eq_fintype_card]
  ring

end Count

section HeckeRing

open HeckeCosetModule

/-- For `n ≥ 2` the double cosets of `η₁² = diag(π², 1, …, 1)` and `η₂ = diag(π, π, 1, …, 1)`
differ: the first entry of `π η₁⁻²` is `π⁻¹`, which is not integral. -/
private theorem minusculeCoset_sq_ne (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hn : 2 ≤ n) : minusculeCoset R (π ^ 2) n 1 ≠ minusculeCoset R π n 2 := by
  intro h
  rw [minusculeCoset_def, minusculeCoset_def, HeckeCoset.eq_iff] at h
  have hmem : minusculeDiag (π ^ 2) n 1 ∈
      doubleCoset (minusculeDiag π n 2) (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
    rw [← h]
    exact mem_doubleCoset_self _ _ _
  obtain ⟨-, hinv, -⟩ := (mem_doubleCoset_minusculeDiag_iff_forall_mem_range hϖ hπ hn _).mp hmem
  have h0 := hinv ⟨0, by omega⟩ ⟨0, by omega⟩
  rw [minusculeDiag_inv, minusculeDiag_def, diagGL_coe, diagonal_apply_eq] at h0
  simp only [Nat.lt_one_iff, ite_true, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at h0
  rw [show (π : K) * ((π : K) ^ 2)⁻¹ = (π : K)⁻¹ * algebraMap R K 1 by
      rw [map_one]; field_simp,
    inv_mul_algebraMap_mem_range_iff hϖ hπ] at h0
  exact notMem_maximalIdeal.mpr isUnit_one h0

variable [IsFractionRing R K] [Finite (ResidueField R)] (S : Type*) [Semiring S]

/-- **The quadratic relation of the split-place Hecke operators.** In the local Hecke ring of
`(GL_n(K), GL_n(R))` over any coefficient semiring, with `n ≥ 2`, uniformizer `ϖ` with image `π`
in `K`, and residue field with `q` elements, the operator `T^{(1)} = [K diag(π, 1, …, 1) K]`
satisfies

`(T^{(1)})² = [K diag(π², 1, …, 1) K] + (q + 1) T^{(2)}`,

where `T^{(2)} = [K diag(π, π, 1, …, 1) K]`. For `n = 2` this is `T² = T_{π²} + (q + 1) S`. -/
theorem single_minusculeCoset_one_mul_single_minusculeCoset_one (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hn : 2 ≤ n) :
    single S (minusculeCoset R π n 1) 1 * single S (minusculeCoset R π n 1) 1 =
      single S (minusculeCoset R (π ^ 2) n 1) 1 +
        single S (minusculeCoset R π n 2) ((Nat.card (ResidueField R) : S) + 1) := by
  classical
  have hrep (π' : Kˣ) (j : ℕ) : ((minusculeCoset R π' n j).rep : GL (Fin n) K) ∈
      doubleCoset (minusculeDiag π' n j) (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
    rw [minusculeCoset_def]
    exact HeckeCoset.rep_mk_mem_doubleCoset (⟨minusculeDiag π' n j, Submonoid.mem_top _⟩ :
      (⊤ : Submonoid (GL (Fin n) K)))
  have hne := minusculeCoset_sq_ne hϖ hπ hn
  have hmul : HeckeCosetModule.single S (minusculeCoset R π n 1) 1 *
      HeckeCosetModule.single S (minusculeCoset R π n 1) 1 =
      structureConstants S (integralGL R K (Fin n)) (integralGL R K (Fin n))
        (integralGL R K (Fin n)) (minusculeCoset R π n 1).rep (minusculeCoset R π n 1).rep := by
    rw [single_mul_single]
    exact (one_smul S _).trans (one_smul S _)
  rw [hmul]
  ext D
  rw [structureConstants_apply, HeckeCosetModule.add_apply, HeckeCosetModule.single_apply,
    HeckeCosetModule.single_apply,
    multiplicity_doubleCoset_congr_first _ _ _ _ _ (hrep π 1),
    multiplicity_doubleCoset_congr_second _ _ _ _ _ (hrep π 1)]
  by_cases h1 : minusculeCoset R (π ^ 2) n 1 = D
  · rw [ite_eq_left h1, ite_eq_right fun h ↦ hne (h1.trans h.symm), add_zero, ← h1,
      multiplicity_doubleCoset_congr _ _ (hrep (π ^ 2) 1),
      multiplicity_minusculeDiag_one_sq hϖ hπ, Nat.cast_one]
  rw [ite_eq_right h1, zero_add]
  by_cases h2 : minusculeCoset R π n 2 = D
  · rw [ite_eq_left h2, ← h2, multiplicity_doubleCoset_congr _ _ (hrep π 2),
      multiplicity_minusculeDiag_one_two hϖ hπ hn, Nat.cast_add, Nat.cast_one]
  -- every other double coset has multiplicity zero
  rw [ite_eq_right h2]
  suffices hm : multiplicity (integralGL R K (Fin n)) (integralGL R K (Fin n))
      (integralGL R K (Fin n)) (minusculeDiag π n 1) (minusculeDiag π n 1) D.rep = 0 by
    rw [hm, Nat.cast_zero]
  by_contra hD
  obtain ⟨w, hw, k, hk, hDw⟩ := mem_doubleCoset.mp (multiplicity_ne_zero_iff.mp hD)
  obtain ⟨a, ha, _, ⟨s, rfl⟩, rfl⟩ := mem_doubleCoset.mp hw
  have hmem : (D.rep : GL (Fin n) K) ∈ doubleCoset (minusculeDiag π n 1 *
      GeneralLinearGroup.map (algebraMap R K) s * minusculeDiag π n 1)
        (integralGL R K (Fin n)) (integralGL R K (Fin n)) :=
    mem_doubleCoset.mpr ⟨a, ha, k, hk, by rw [hDw]; group⟩
  rcases minusculeDiag_mul_map_mul_minusculeDiag_mem_or_mem hϖ hπ hn s with h | h
  · refine h1 ?_
    rw [← HeckeCoset.mk_rep D, minusculeCoset_def]
    exact (HeckeCoset.mk_eq_mk_of_mem (by rwa [← doubleCoset_eq_of_mem h])).symm
  · refine h2 ?_
    rw [← HeckeCoset.mk_rep D, minusculeCoset_def]
    exact (HeckeCoset.mk_eq_mk_of_mem (by rwa [← doubleCoset_eq_of_mem h])).symm

/-- **The number of left cosets in `K diag(π², 1, …, 1) K`.** For `n ≥ 2` and a residue field with
`q` elements, the double coset of `diag(π², 1, …, 1)` under `K = GL_n(R)` is the union of
`q^(n - 1) [n 1]_q` left cosets. For `n = 2` and `q = 3` this is `12`. -/
theorem degree_minusculeCoset_sq (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (hn : 2 ≤ n) :
    (minusculeCoset R (π ^ 2) n 1).degree =
      Nat.card (ResidueField R) ^ (n - 1) * gaussianBinomial (Nat.card (ResidueField R)) n 1 := by
  -- apply the degree homomorphism to the quadratic relation
  have h := congrArg (LeftCosetModule.deg ⊤ (integralGL R K (Fin n)) ℕ)
    (single_minusculeCoset_one_mul_single_minusculeCoset_one ℕ hϖ hπ hn)
  rw [map_mul, map_add, LeftCosetModule.deg_single, LeftCosetModule.deg_single,
    LeftCosetModule.deg_single, degree_minusculeCoset hϖ hπ (by omega),
    degree_minusculeCoset hϖ hπ hn, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsq := gaussianBinomial_one_sq (Nat.card (ResidueField R)) m
  rw [Nat.add_sub_cancel]
  linarith

end HeckeRing

end HeckeRing.GLn
