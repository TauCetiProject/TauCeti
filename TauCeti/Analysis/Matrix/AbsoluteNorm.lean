/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Normed.Module.Seminorm.Absolute
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Componentwise forward error bounds in absolute norms

Let `A` be an invertible real matrix, `A x = b` and `(A + ΔA) y = b + Δb`, where `|ΔA| ≤ ε E` and
`|Δb| ≤ ε f` entrywise for some `ε ≥ 0`. Then entrywise
`|x - y| ≤ ε (|A⁻¹| E |x| + |A⁻¹| f) + ε |A⁻¹| E |x - y|`
(`Matrix.abs_sub_le_of_componentwise`). A norm `N` on `n → ℝ` with `N |v| = N v`, an absolute norm
(`Seminorm.IsAbsolute`), is monotone in the absolute values of the coordinates, so the entrywise
inequality gives
`N (x - y) ≤ ε / (1 - ε M) · N (|A⁻¹| E |x| + |A⁻¹| f)`
for every constant `M` with `ε M < 1` and `N (|A⁻¹| E v) ≤ M N v` for all `v ≥ 0`
(`Seminorm.IsAbsolute.apply_sub_le_of_componentwise`). This holds for seminorms as well.

When `N` is a norm, the induced operator norm of `T = |A⁻¹| E` gives `N (T v) ≤ ‖T‖ N v`.
The forward error bound with `M = ‖T‖` additionally requires `ε ‖T‖ < 1`. This is
`Matrix.norm_symm_sub_le_of_componentwise`, in which the norm is that of a normed space `F`
identified with `n → ℝ` by a linear equivalence. The `ℓᵖ` norms, `1 ≤ p ≤ ∞`, are the case
`Matrix.norm_toLp_sub_le_of_componentwise`. The case of the maximum norm and the largest absolute
row sum, and Skeel's condition numbers, are in `TauCeti.Analysis.Matrix.SkeelCondition`.

## Main results

* `Matrix.abs_sub_le_of_componentwise`: the entrywise inequality.
* `Seminorm.IsAbsolute.apply_sub_le_of_componentwise`: the bound for an absolute seminorm.
* `Matrix.norm_symm_sub_le_of_componentwise`: the bound with the induced operator norm.
* `Matrix.norm_toLp_sub_le_of_componentwise`: the bound in the `ℓᵖ` norms.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, Theorem 7.4 and
  (7.9), p. 135.
-/

public section

open scoped ENNReal

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace Matrix

variable {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
  {A ΔA E : Matrix n n R} {x y b Δb f : n → R} {ε : R}

-- Adapted from the proof of Matrix.norm_sub_le_of_componentwise in
-- TauCeti.Analysis.Matrix.SkeelCondition at addc90d2418. That maximum-norm bound now follows
-- from the absolute seminorm bound below.
/-- **Entrywise forward error inequality.** Let `A` be invertible, `A x = b` and
`(A + ΔA) y = b + Δb`, where `|ΔA| ≤ ε E` and `|Δb| ≤ ε f` entrywise. Then
`|x - y| ≤ ε (|A⁻¹| E |x| + |A⁻¹| f) + ε |A⁻¹| E |x - y|` entrywise. -/
theorem abs_sub_le_of_componentwise (hA : IsUnit A) (hx : A *ᵥ x = b)
    (hy : (A + ΔA) *ᵥ y = b + Δb) (hΔA : ∀ i j, |ΔA i j| ≤ ε * E i j)
    (hΔb : ∀ i, |Δb i| ≤ ε * f i) :
    |x - y| ≤ ε • ((A⁻¹.map abs * E) *ᵥ |x| + A⁻¹.map abs *ᵥ f) +
      ε • ((A⁻¹.map abs * E) *ᵥ |x - y|) := by
  have he : x - y = A⁻¹ *ᵥ (b - A *ᵥ y) := by
    rw [← hx, ← mulVec_sub, nonsing_inv_mulVec_mulVec ((isUnit_iff_isUnit_det A).mp hA)]
  have hres : |b - A *ᵥ y| ≤ (ε • E) *ᵥ (|x| + |x - y|) + ε • f := by
    have hr : b - A *ᵥ y = ΔA *ᵥ y - Δb := by
      rw [add_mulVec] at hy
      rw [sub_eq_sub_iff_add_eq_add, ← hy, add_comm]
    have hy' : |y| ≤ |x| + |x - y| := fun i ↦ by
      simpa using abs_sub (x i) (x i - y i)
    rw [hr]
    apply le_trans (b := |ΔA *ᵥ y| + |Δb|) (fun i ↦ abs_sub _ _)
    refine add_le_add ((abs_mulVec_le _ _).trans ?_) hΔb
    -- Each coordinate of a matrix-vector product is a dot product with the corresponding row.
    have hE : ΔA.map abs *ᵥ |y| ≤ (ε • E) *ᵥ |y| := fun i ↦
      dotProduct_le_dotProduct_of_nonneg_right (fun j ↦ by simpa using hΔA i j) (abs_nonneg y)
    exact hE.trans (mulVec_mono (fun i j ↦ by simpa using (abs_nonneg _).trans (hΔA i j)) hy')
  calc |x - y| = |A⁻¹ *ᵥ (b - A *ᵥ y)| := by rw [← he]
    _ ≤ A⁻¹.map abs *ᵥ |b - A *ᵥ y| := abs_mulVec_le _ _
    _ ≤ A⁻¹.map abs *ᵥ ((ε • E) *ᵥ (|x| + |x - y|) + ε • f) :=
        mulVec_mono (fun i j ↦ by simp) hres
    _ = _ := by
        simp only [mulVec_add, mulVec_smul, smul_mulVec, mulVec_mulVec, smul_add]
        abel

end Matrix

open Matrix

variable {A ΔA E : Matrix n n ℝ} {x y b Δb f : n → ℝ} {ε : ℝ}

/-- **Componentwise forward error bound in an absolute norm** (Higham, Theorem 7.4). Let `N` be an
absolute seminorm on `n → ℝ`. Let `A` be invertible, `A x = b` and `(A + ΔA) y = b + Δb`, where
`|ΔA| ≤ ε E` and `|Δb| ≤ ε f` entrywise for some `ε ≥ 0`. If `N (|A⁻¹| E v) ≤ M N v` for every
`v ≥ 0` and `ε M < 1`, then `N (x - y) ≤ ε / (1 - ε M) · N (|A⁻¹| E |x| + |A⁻¹| f)`. -/
theorem Seminorm.IsAbsolute.apply_sub_le_of_componentwise {N : Seminorm ℝ (n → ℝ)}
    (hN : N.IsAbsolute) (hA : IsUnit A) (hε₀ : 0 ≤ ε) (hx : A *ᵥ x = b)
    (hy : (A + ΔA) *ᵥ y = b + Δb) (hΔA : ∀ i j, |ΔA i j| ≤ ε * E i j)
    (hΔb : ∀ i, |Δb i| ≤ ε * f i) {M : ℝ}
    (hM : ∀ v : n → ℝ, 0 ≤ v → N ((A⁻¹.map abs * E) *ᵥ v) ≤ M * N v) (hε : ε * M < 1) :
    N (x - y) ≤ ε / (1 - ε * M) * N ((A⁻¹.map abs * E) *ᵥ |x| + A⁻¹.map abs *ᵥ f) := by
  have h : N (x - y) ≤
      ε * N ((A⁻¹.map abs * E) *ᵥ |x| + A⁻¹.map abs *ᵥ f) + ε * (M * N (x - y)) := by
    refine (hN.apply_le_of_abs_le
      ((abs_sub_le_of_componentwise hA hx hy hΔA hΔb).trans (le_abs_self _))).trans <|
      (map_add_le_add N _ _).trans ?_
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hε₀]
    gcongr
    simpa only [hN.map_abs] using hM _ (abs_nonneg (x - y))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

namespace Matrix

/-- **Componentwise forward error bound in an absolute norm and its operator norm** (Higham,
Theorem 7.4). Let the normed space `F` be identified with `n → ℝ` by the linear equivalence `e`, so
that `v ↦ ‖e.symm v‖` is a norm on `n → ℝ`, and suppose that this norm is absolute. Let `A` be
invertible, `A x = b` and `(A + ΔA) y = b + Δb`, where `|ΔA| ≤ ε E` and `|Δb| ≤ ε f` entrywise for
some `ε ≥ 0`. If `T` is the operator on `F` given by the matrix `|A⁻¹| E` and `ε ‖T‖ < 1`, then
`‖x - y‖ ≤ ε / (1 - ε ‖T‖) · ‖|A⁻¹| E |x| + |A⁻¹| f‖` in this norm. -/
theorem norm_symm_sub_le_of_componentwise {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃ₗ[ℝ] (n → ℝ)) (he : ((normSeminorm ℝ F).comp e.symm.toLinearMap).IsAbsolute)
    (hA : IsUnit A) (hε₀ : 0 ≤ ε) (hx : A *ᵥ x = b) (hy : (A + ΔA) *ᵥ y = b + Δb)
    (hΔA : ∀ i j, |ΔA i j| ≤ ε * E i j) (hΔb : ∀ i, |Δb i| ≤ ε * f i) {T : F →L[ℝ] F}
    (hT : ∀ u, e (T u) = (A⁻¹.map abs * E) *ᵥ e u) (hε : ε * ‖T‖ < 1) :
    ‖e.symm (x - y)‖ ≤
      ε / (1 - ε * ‖T‖) * ‖e.symm ((A⁻¹.map abs * E) *ᵥ |x| + A⁻¹.map abs *ᵥ f)‖ := by
  have h := he.apply_sub_le_of_componentwise hA hε₀ hx hy hΔA hΔb (M := ‖T‖) (by
    intro v _
    have hv : e.symm ((A⁻¹.map abs * E) *ᵥ v) = T (e.symm v) := by
      rw [e.symm_apply_eq, hT, e.apply_symm_apply]
    simpa [hv] using T.le_opNorm (e.symm v)) hε
  simpa only [Seminorm.comp_apply, coe_normSeminorm, LinearEquiv.coe_toLinearMap] using h

/-- **Componentwise forward error bound in the `ℓᵖ` norm**, `1 ≤ p ≤ ∞` (Higham, Theorem 7.4). Let
`A` be invertible, `A x = b` and `(A + ΔA) y = b + Δb`, where `|ΔA| ≤ ε E` and `|Δb| ≤ ε f`
entrywise for some `ε ≥ 0`. If `ε ‖ |A⁻¹| E ‖ₚ < 1`, where the norm of the matrix is its operator
norm on `ℓᵖ`, then
`‖x - y‖ₚ ≤ ε / (1 - ε ‖ |A⁻¹| E ‖ₚ) · ‖ |A⁻¹| E |x| + |A⁻¹| f ‖ₚ`. -/
theorem norm_toLp_sub_le_of_componentwise (p : ℝ≥0∞) [Fact (1 ≤ p)] (hA : IsUnit A)
    (hε₀ : 0 ≤ ε) (hx : A *ᵥ x = b) (hy : (A + ΔA) *ᵥ y = b + Δb)
    (hΔA : ∀ i j, |ΔA i j| ≤ ε * E i j) (hΔb : ∀ i, |Δb i| ≤ ε * f i)
    (hε : ε * ‖(toLpLin p p (A⁻¹.map abs * E)).toContinuousLinearMap‖ < 1) :
    ‖WithLp.toLp p (x - y)‖ ≤
      ε / (1 - ε * ‖(toLpLin p p (A⁻¹.map abs * E)).toContinuousLinearMap‖) *
        ‖WithLp.toLp p ((A⁻¹.map abs * E) *ᵥ |x| + A⁻¹.map abs *ᵥ f)‖ := by
  simpa using norm_symm_sub_le_of_componentwise (WithLp.linearEquiv p ℝ (n → ℝ))
    (Seminorm.isAbsolute_piLp p) hA hε₀ hx hy hΔA hΔb
    (T := (toLpLin p p (A⁻¹.map abs * E)).toContinuousLinearMap) (fun u ↦ by simp) hε

end Matrix
