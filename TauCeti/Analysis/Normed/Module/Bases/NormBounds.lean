/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Coefficient bounds from a basis

Elementary bounds on a module with a basis:

* `Module.Basis.norm_apply_le_mul_sum_norm_repr`: a linear map whose basis-vector images have norm
  at most a constant is bounded by that constant times the `ℓ¹` sum of the coefficient norms. No
  norm or finite-dimensionality assumption on the source is needed.
* `Module.Basis.seminorm_le_sum_mul_norm_equivFun`: for a finite basis over a seminormed ring, any
  seminorm is bounded above by the sum of its values on the basis vectors times the supremum
  coordinate norm `‖b.equivFun x‖`.
* `Module.Basis.norm_equivFun_symm_lt`: for a finite real basis of vectors of norm at most `1`, the
  points `∑ d, z d • b d` with `0 ≤ z d ≤ ε` have norm less than `ρ` when `ε` times the number of
  basis vectors is less than `ρ`.
-/

public section

namespace Module.Basis

/-- A linear map whose basis-vector images have norm at most `C` is bounded by `C` times
the coefficient norm sum. -/
theorem norm_apply_le_mul_sum_norm_repr {𝕜 ι A E : Type*} [NormedField 𝕜]
    [AddCommMonoid A] [Module 𝕜 A] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (b : Basis ι 𝕜 A) (f : A →ₗ[𝕜] E) {C : ℝ}
    (hf : ∀ i, ‖f (b i)‖ ≤ C) (x : A) :
    ‖f x‖ ≤ C * (b.repr x).sum (fun _ r => ‖r‖) := by
  classical
  conv_lhs => rw [← b.linearCombination_repr x,
    Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finsupp.sum, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hf i) (norm_nonneg (b.repr x i))

/-- Any seminorm on a module with a finite basis over a seminormed ring is bounded above by the sum
of its values on the basis vectors times the supremum coordinate norm `‖b.equivFun x‖`. -/
theorem seminorm_le_sum_mul_norm_equivFun {R V ι F : Type*} [SeminormedRing R]
    [AddCommGroup V] [Module R V] [Fintype ι] [FunLike F V ℝ] [SeminormClass F R V]
    (b : Basis ι R V) (p : F) (x : V) :
    p x ≤ (∑ i, p (b i)) * ‖b.equivFun x‖ := by
  calc
    p x = p (∑ i, b.repr x i • b i) := by rw [b.sum_repr]
    _ ≤ ∑ i, p (b.repr x i • b i) :=
      Finset.le_sum_of_subadditive _ (map_zero p).le (map_add_le_add p) _ _
    _ = ∑ i, ‖b.repr x i‖ * p (b i) := by simp only [map_smul_eq_mul]
    _ ≤ ∑ i, ‖b.equivFun x‖ * p (b i) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (norm_le_pi_norm (b.equivFun x) i) (apply_nonneg p _)
    _ = (∑ i, p (b i)) * ‖b.equivFun x‖ := by rw [← Finset.mul_sum, mul_comm]

/-- The points `∑ d, z d • b d` with `0 ≤ z d ≤ ε` have norm less than `ρ`, if the vectors `b d`
have norm at most `1` and `ε` times their number is less than `ρ`. -/
theorem norm_equivFun_symm_lt {D V : Type*} [Fintype D]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] (b : Basis D ℝ V)
    (hb_norm : ∀ d, ‖b d‖ ≤ 1) {ρ ε : ℝ} (hρ : ε * Fintype.card D < ρ)
    {z : D → ℝ} (hz : z ∈ Set.Icc 0 fun _ ↦ ε) :
    ‖b.equivFun.symm z‖ < ρ := by
  rw [b.equivFun_symm_apply]
  refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt (Finset.sum_le_sum (g := fun _ ↦ ε)
    fun d _ ↦ ?_) (by simpa [mul_comm] using hρ))
  have h0 : 0 ≤ z d := hz.1 d
  rw [norm_smul, Real.norm_of_nonneg h0]
  exact (mul_le_of_le_one_right h0 (hb_norm d)).trans (hz.2 d)

end Module.Basis
