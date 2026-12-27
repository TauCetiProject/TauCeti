/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.BackwardError.Residual
public import TauCeti.Analysis.Matrix.SkeelCondition
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Algebra.BigOperators.Fin

/-!
# Backward error of triangular solves

Forward substitution solves a lower triangular system `T x = b` row by row: row `i` computes
`xᵢ = (bᵢ - ∑_(j<i) tᵢⱼ xⱼ) / tᵢᵢ`. In floating-point arithmetic each row is a computed residual
quotient (`TauCeti.IsComputedResidualQuotient`), its inner sum evaluated in any order; for a unit
lower triangular matrix the division is omitted, and back substitution for an upper triangular
`U` is forward substitution with the indices reversed by `Fin.rev`.

If no diagonal entry of the matrix is zero, then under the standard model with unit roundoff `u` and
`n u < 1` the computed solution `x̂` solves a nearby system exactly: `(T + E) x̂ = b` with
`|eᵢⱼ| ≤ γ_(i+1) |tᵢⱼ| ≤ γₙ |tᵢⱼ|`, where `γ_k = k u / (1 - k u)`. The bound is `γᵢ` in the unit
case and `γ_(n-i)` for back substitution. With Skeel's condition numbers this gives, if
`cond(T) γₙ < 1`, the forward error bound `‖x - x̂‖∞ ≤ cond(T, x) γₙ / (1 - cond(T) γₙ) · ‖x‖∞`.

## Main definitions

* `TauCeti.IsRoundedForwardSubstitution`, `TauCeti.IsRoundedUnitForwardSubstitution`,
  `TauCeti.IsRoundedBackSubstitution`: the computed solutions of the three triangular solves.

## Main results

* `TauCeti.IsRoundedForwardSubstitution.exists_backwardError`: the backward error of forward
  substitution.
* `TauCeti.IsRoundedUnitForwardSubstitution.exists_backwardError`: the unit lower triangular
  case, without divisions.
* `TauCeti.IsRoundedBackSubstitution.exists_backwardError`: the backward error of back
  substitution.
* `TauCeti.IsRoundedForwardSubstitution.unitRoundoff_nonneg`,
  `TauCeti.IsRoundedBackSubstitution.unitRoundoff_nonneg`: `0 ≤ u` as soon as there is a row.
* `TauCeti.IsRoundedForwardSubstitution.norm_sub_le`,
  `TauCeti.IsRoundedBackSubstitution.norm_sub_le`: the forward error bounds.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, Lemma 8.4 and
  Theorem 8.5, p. 154, and the proof of Theorem 9.4, p. 175.
* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Theorem 17.1,
  pp. 122–123.
* Related prior formalization in [lean-NASC](https://github.com/bjbraams/lean-NASC)
  (Apache 2.0), commit `609a366`, not ported: the backward error of forward substitution with a
  fixed evaluation order and the uniform `γₙ` bound,
  `NASC.IsRoundedForwardSubstitution.exists_add_mulVec_eq`
  (`NASC/FloatingPoint/RoundingError.lean`).
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {rnd : ℝ → ℝ} {u : ℝ} {n : ℕ}

/-- `x` is computed from `T x = b` by forward substitution: row `i` is a computed residual
quotient `(bᵢ - ∑_{j<i} tᵢⱼ xⱼ) / tᵢᵢ`, its inner sum in any order. -/
def IsRoundedForwardSubstitution (rnd : ℝ → ℝ) (u : ℝ) {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (b x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, IsComputedResidualQuotient rnd u (b i)
    (fun j : Fin i ↦ T i (Fin.castLE i.isLt.le j)) (fun j ↦ x (Fin.castLE i.isLt.le j))
    (T i i) (x i)

/-- `x` is computed from `T x = b` by forward substitution for a unit lower triangular `T`,
without divisions: row `i` is a computed residual `bᵢ - ∑_{j<i} tᵢⱼ xⱼ`. -/
def IsRoundedUnitForwardSubstitution (rnd : ℝ → ℝ) (u : ℝ) {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, IsComputedResidual rnd u (b i)
    (fun j : Fin i ↦ T i (Fin.castLE i.isLt.le j)) (fun j ↦ x (Fin.castLE i.isLt.le j)) (x i)

/-- `x` is computed from `U x = b` by back substitution: forward substitution on the matrix and
vectors with reversed indices. -/
def IsRoundedBackSubstitution (rnd : ℝ → ℝ) (u : ℝ) {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (b x : Fin n → ℝ) : Prop :=
  IsRoundedForwardSubstitution rnd u (U.submatrix Fin.rev Fin.rev) (b ∘ Fin.rev) (x ∘ Fin.rev)

/-- Unfolding `IsRoundedForwardSubstitution`. -/
theorem isRoundedForwardSubstitution_iff {T : Matrix (Fin n) (Fin n) ℝ} {b x : Fin n → ℝ} :
    IsRoundedForwardSubstitution rnd u T b x ↔ ∀ i : Fin n, IsComputedResidualQuotient rnd u
      (b i) (fun j : Fin i ↦ T i (Fin.castLE i.isLt.le j)) (fun j ↦ x (Fin.castLE i.isLt.le j))
      (T i i) (x i) :=
  Iff.rfl

/-- The unit roundoff of a computed forward substitution with at least one row is nonnegative,
because the division of that row has a relative error at most `u`. -/
theorem IsRoundedForwardSubstitution.unitRoundoff_nonneg {T : Matrix (Fin n) (Fin n) ℝ}
    {b x : Fin n → ℝ} (h : IsRoundedForwardSubstitution rnd u T b x) (i : Fin n) : 0 ≤ u :=
  let ⟨_, _, hdiv⟩ := isComputedResidualQuotient_iff.1 (h i)
  hdiv.nonneg

/-- The unit roundoff of a computed back substitution with at least one row is nonnegative. -/
theorem IsRoundedBackSubstitution.unitRoundoff_nonneg {U : Matrix (Fin n) (Fin n) ℝ}
    {b x : Fin n → ℝ} (h : IsRoundedBackSubstitution rnd u U b x) (i : Fin n) : 0 ≤ u :=
  IsRoundedForwardSubstitution.unitRoundoff_nonneg h i

/-- Unfolding `IsRoundedUnitForwardSubstitution`. -/
theorem isRoundedUnitForwardSubstitution_iff {T : Matrix (Fin n) (Fin n) ℝ} {b x : Fin n → ℝ} :
    IsRoundedUnitForwardSubstitution rnd u T b x ↔ ∀ i : Fin n, IsComputedResidual rnd u (b i)
      (fun j : Fin i ↦ T i (Fin.castLE i.isLt.le j)) (fun j ↦ x (Fin.castLE i.isLt.le j)) (x i) :=
  Iff.rfl

/-- Unfolding `IsRoundedBackSubstitution`. -/
theorem isRoundedBackSubstitution_iff {U : Matrix (Fin n) (Fin n) ℝ} {b x : Fin n → ℝ} :
    IsRoundedBackSubstitution rnd u U b x ↔
      IsRoundedForwardSubstitution rnd u (U.submatrix Fin.rev Fin.rev) (b ∘ Fin.rev)
        (x ∘ Fin.rev) :=
  Iff.rfl

/-- Row perturbations of a lower triangular system: if row `i` of `T x = b` holds after
multiplying `tᵢⱼ` by `1 + θᵢⱼ` (`j < i`) and `tᵢᵢ` by `1 + θ₀ᵢ`, all within `g i`, then
`(T + E) x = b` with `|eᵢⱼ| ≤ g i |tᵢⱼ|`. -/
private theorem exists_add_mulVec_eq_of_rows {T : Matrix (Fin n) (Fin n) ℝ} {b x : Fin n → ℝ}
    {g : Fin n → ℝ} (hT : T.IsLowerTriangular)
    (h : ∀ i : Fin n, ∃ (θ₀ : ℝ) (θ : Fin i → ℝ), |θ₀| ≤ g i ∧ (∀ j, |θ j| ≤ g i) ∧
      T i i * x i * (1 + θ₀) = b i -
        ∑ j, T i (Fin.castLE i.isLt.le j) * x (Fin.castLE i.isLt.le j) * (1 + θ j)) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, (T + E) *ᵥ x = b ∧ ∀ i j, |E i j| ≤ g i * |T i j| := by
  choose θ₀ θ hθ₀ hθ heq using h
  -- the factor on `tᵢⱼ`: `θᵢⱼ` below the diagonal, `θ₀ᵢ` on and above it
  let φ : Fin n → Fin n → ℝ := fun i j ↦ if hj : (j : ℕ) < i then θ i ⟨j, hj⟩ else θ₀ i
  refine ⟨Matrix.of fun i j ↦ T i j * φ i j, funext fun i ↦ ?_, fun i j ↦ ?_⟩
  · set f : Fin n → ℝ := fun j ↦ T i j * x j * (1 + φ i j)
    have hrow : ((T + Matrix.of fun i j ↦ T i j * φ i j) *ᵥ x) i = ∑ j, f j := by
      simp only [mulVec, dotProduct, f]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.add_apply, of_apply]; ring
    have hzero : ∀ j ∈ Finset.univ, j ∉ Finset.Iic i → f j = 0 := fun j _ hj ↦ by
      simp [f, hT (lt_of_not_ge (by simpa using hj))]
    -- split off the diagonal term; the terms below it are the sum over `Fin i`
    rw [hrow, ← Finset.sum_subset (Finset.subset_univ _) hzero, ← Finset.insert_Iio,
      Finset.sum_insert Finset.notMem_Iio_self, ← Fin.sum_castLE_eq_sum_Iio]
    simp only [f, φ, Fin.val_castLE, Fin.is_lt, lt_irrefl, dite_true, dite_false]
    rw [heq i]
    ring
  · rw [of_apply, abs_mul, mul_comm (g i)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simp only [φ]
    split_ifs
    exacts [hθ _ _, hθ₀ _]

/-- **Backward error of forward substitution.** For `T` lower triangular with nonzero diagonal
and `n u < 1`, a computed solution `x` of `T x = b` satisfies `(T + E) x = b` with
`|eᵢⱼ| ≤ γ_(i+1) |tᵢⱼ|`, hence `|eᵢⱼ| ≤ γₙ |tᵢⱼ|`. -/
theorem IsRoundedForwardSubstitution.exists_backwardError {T : Matrix (Fin n) (Fin n) ℝ}
    {b x : Fin n → ℝ} (h : IsRoundedForwardSubstitution rnd u T b x) (hT : T.IsLowerTriangular)
    (hdiag : ∀ i, T i i ≠ 0) (hn : (n : ℝ) * u < 1) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, (T + E) *ᵥ x = b ∧
      (∀ i j, |E i j| ≤ roundingGamma u ((i : ℕ) + 1) * |T i j|) ∧
      ∀ i j, |E i j| ≤ roundingGamma u n * |T i j| := by
  have hk : ∀ i : Fin n, (((i : ℕ) + 1 : ℕ) : ℝ) * u < 1 := fun i ↦
    natCast_mul_lt_one_of_le i.isLt hn
  obtain ⟨E, hE, hbound⟩ := exists_add_mulVec_eq_of_rows (g := fun i ↦ roundingGamma u (i + 1))
    hT fun i ↦ (h i).exists_eq (hdiag i) (hk i)
  refine ⟨E, hE, hbound, fun i j ↦ (hbound i j).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (roundingGamma_mono (h.unitRoundoff_nonneg i) i.isLt hn)
    (abs_nonneg _)

/-- **Backward error of unit lower triangular substitution.** For `T` lower triangular with unit
diagonal and `n u < 1`, a computed solution `x` of `T x = b`, without divisions, satisfies
`(T + E) x = b` with `|eᵢⱼ| ≤ γᵢ |tᵢⱼ|`. -/
theorem IsRoundedUnitForwardSubstitution.exists_backwardError {T : Matrix (Fin n) (Fin n) ℝ}
    {b x : Fin n → ℝ} (h : IsRoundedUnitForwardSubstitution rnd u T b x)
    (hT : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1) (hn : (n : ℝ) * u < 1) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, (T + E) *ᵥ x = b ∧
      ∀ i j, |E i j| ≤ roundingGamma u i * |T i j| := by
  refine exists_add_mulVec_eq_of_rows hT fun i ↦ ?_
  obtain ⟨θ₀, θ, hθ₀, hθ, heq⟩ := (h i).exists_eq (natCast_mul_lt_one_of_le i.isLt.le hn)
  exact ⟨θ₀, θ, hθ₀, hθ, by rw [hdiag, one_mul, heq]⟩

/-- **Backward error of back substitution.** For `U` upper triangular with nonzero diagonal and
`n u < 1`, a computed solution `x` of `U x = b` satisfies `(U + E) x = b` with
`|eᵢⱼ| ≤ γ_(n-i) |uᵢⱼ|`, hence `|eᵢⱼ| ≤ γₙ |uᵢⱼ|`. -/
theorem IsRoundedBackSubstitution.exists_backwardError {U : Matrix (Fin n) (Fin n) ℝ}
    {b x : Fin n → ℝ} (h : IsRoundedBackSubstitution rnd u U b x) (hU : U.IsUpperTriangular)
    (hdiag : ∀ i, U i i ≠ 0) (hn : (n : ℝ) * u < 1) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, (U + E) *ᵥ x = b ∧
      (∀ i j, |E i j| ≤ roundingGamma u (n - i) * |U i j|) ∧
      ∀ i j, |E i j| ≤ roundingGamma u n * |U i j| := by
  have hT : (U.submatrix Fin.rev Fin.rev).IsLowerTriangular := fun i j hij ↦
    hU (Fin.rev_lt_rev.2 hij)
  obtain ⟨E, hE, hbound, hbound'⟩ :=
    IsRoundedForwardSubstitution.exists_backwardError h hT (fun i ↦ hdiag _) hn
  refine ⟨E.submatrix Fin.rev Fin.rev, funext fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · -- reindex the reversed system back by `Fin.rev`
    have hsub : U.submatrix Fin.rev Fin.rev + E =
        (U + E.submatrix Fin.rev Fin.rev).submatrix Fin.rev Fin.revPerm := by
      ext k l
      simp [Fin.rev_rev]
    have := congrFun (submatrix_mulVec_equiv (U + E.submatrix Fin.rev Fin.rev) (x ∘ Fin.rev)
      Fin.rev Fin.revPerm) (Fin.rev i)
    rw [← hsub, hE] at this
    simpa [Fin.rev_rev, Function.comp_def] using this.symm
  · have := hbound (Fin.rev i) (Fin.rev j)
    simp only [Fin.val_rev, submatrix_apply, Fin.rev_rev] at this
    rwa [show n - ((i : ℕ) + 1) + 1 = n - i by omega] at this
  · simpa using hbound' (Fin.rev i) (Fin.rev j)

section ForwardError

open scoped Matrix.Norms.Operator

/-- Skeel's forward error bound for a perturbed system `(A + E) x' = b` of `A x = b` with
`det A ≠ 0` and `|eᵢⱼ| ≤ γₙ |aᵢⱼ|`. -/
private theorem norm_sub_le_of_add_mulVec_eq {A E : Matrix (Fin n) (Fin n) ℝ}
    {b x x' : Fin n → ℝ} (hdet : A.det ≠ 0) (hx : A *ᵥ x = b) (hE : (A + E) *ᵥ x' = b)
    (hbound : ∀ i j, |E i j| ≤ roundingGamma u n * |A i j|)
    (hcond : skeelCondMat A * roundingGamma u n < 1) :
    ‖x - x'‖ ≤
      skeelCond A x * roundingGamma u n / (1 - skeelCondMat A * roundingGamma u n) * ‖x‖ := by
  rw [mul_comm (skeelCond A x), mul_comm (skeelCondMat A)]
  exact norm_sub_le_skeelCond ((isUnit_iff_isUnit_det A).2 hdet.isUnit) hx hE hbound
    (by rwa [mul_comm])

/-- **Forward error of forward substitution.** If `T x = b` for `T` lower triangular with
nonzero diagonal, `n u < 1` and `cond(T) γₙ < 1`, a computed solution `x'` satisfies
`‖x - x'‖∞ ≤ cond(T, x) γₙ / (1 - cond(T) γₙ) · ‖x‖∞`. -/
theorem IsRoundedForwardSubstitution.norm_sub_le {T : Matrix (Fin n) (Fin n) ℝ}
    {b x x' : Fin n → ℝ} (h : IsRoundedForwardSubstitution rnd u T b x')
    (hT : T.IsLowerTriangular) (hdiag : ∀ i, T i i ≠ 0) (hx : T *ᵥ x = b)
    (hn : (n : ℝ) * u < 1) (hcond : skeelCondMat T * roundingGamma u n < 1) :
    ‖x - x'‖ ≤
      skeelCond T x * roundingGamma u n / (1 - skeelCondMat T * roundingGamma u n) * ‖x‖ := by
  obtain ⟨E, hE, -, hbound⟩ := h.exists_backwardError hT hdiag hn
  exact norm_sub_le_of_add_mulVec_eq (hT.det_ne_zero_iff.2 hdiag) hx hE hbound hcond

/-- **Forward error of back substitution.** If `U x = b` for `U` upper triangular with nonzero
diagonal, `n u < 1` and `cond(U) γₙ < 1`, a computed solution `x'` satisfies
`‖x - x'‖∞ ≤ cond(U, x) γₙ / (1 - cond(U) γₙ) · ‖x‖∞`. -/
theorem IsRoundedBackSubstitution.norm_sub_le {U : Matrix (Fin n) (Fin n) ℝ}
    {b x x' : Fin n → ℝ} (h : IsRoundedBackSubstitution rnd u U b x')
    (hU : U.IsUpperTriangular) (hdiag : ∀ i, U i i ≠ 0) (hx : U *ᵥ x = b)
    (hn : (n : ℝ) * u < 1) (hcond : skeelCondMat U * roundingGamma u n < 1) :
    ‖x - x'‖ ≤
      skeelCond U x * roundingGamma u n / (1 - skeelCondMat U * roundingGamma u n) * ‖x‖ := by
  obtain ⟨E, hE, -, hbound⟩ := h.exists_backwardError hU hdiag hn
  exact norm_sub_le_of_add_mulVec_eq (hU.det_ne_zero_iff.2 hdiag) hx hE hbound hcond

end ForwardError

end TauCeti
