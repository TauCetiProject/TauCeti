/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Constructing normalized bumps

The weak boundedness property (`TauCeti.HasWeakBoundedness`) bounds a bilinear form on normalized
bumps (`TauCeti.IsNormalizedBump`) only. This file produces them:

* `TauCeti.IsNormalizedBump.inv_smul_of_norm_iteratedFDeriv_le`: if a Schwartz function has
  topological support in `ball x₀ R`, `R > 0`, and derivatives of order `k ≤ N` at most
  `C * R ^ (-k)` on this support, it is `C` times a normalized bump of order `N`.
* `TauCeti.IsNormalizedBump.inv_smul_of_eq_mul`: if `ψ` is a normalized bump of order `N` at `y` of
  scale `R`, and the derivatives of `g` of order `i ≤ N` are at most `B * R ^ (-i)` on `ball y R`,
  then a Schwartz function equal to `g * ψ` is `2 ^ N * B` times a normalized bump.
* `TauCeti.IsNormalizedBump.inv_smul_of_eq_sub_mul`: if `ψ` is a normalized bump of order `N` at `y`
  of scale `R ≤ r`, and `f` is differentiable on `ball y R` with derivatives of order
  `1 ≤ i ≤ max N 1` at most `A * r ^ (-i)` there, then a Schwartz function equal to
  `(f - f y) * ψ` is `2 ^ N * A * (R / r)` times a normalized bump.

## References

* G. David, J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. 120 (1984), 371–397.
-/

public section

open Metric Set SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace TauCeti.IsNormalizedBump

variable {φ ψ θ : 𝓢(V, ℂ)} {N : ℕ} {x₀ y : V} {R : ℝ}

/-- If `φ` has topological support in `ball x₀ R`, `R > 0`, and its derivatives of order `k ≤ N` are
at most `C * R ^ (-k)` on this support, then `C⁻¹ • φ` is a normalized bump of order `N` at `x₀` of
scale `R`. -/
theorem inv_smul_of_norm_iteratedFDeriv_le {C : ℝ} (hR : 0 < R) (hφ : tsupport φ ⊆ ball x₀ R)
    (hC : ∀ k ≤ N, ∀ x ∈ tsupport φ, ‖iteratedFDeriv ℝ k φ x‖ ≤ C * R ^ (-(k : ℤ))) :
    IsNormalizedBump (C⁻¹ • φ) N x₀ R := by
  refine ⟨hR, (tsupport_smul_subset_right (fun _ : V ↦ C⁻¹) φ).trans hφ, fun k hk x ↦ ?_⟩
  rw [FunLike.coe_smul, iteratedFDeriv_const_smul_apply (φ.smooth k).contDiffAt, norm_smul]
  by_cases hx : x ∈ tsupport φ
  · have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 N.zero_le x hx)
    rw [Real.norm_of_nonneg (inv_nonneg.2 hC0)]
    calc C⁻¹ * ‖iteratedFDeriv ℝ k φ x‖ ≤ C⁻¹ * (C * R ^ (-(k : ℤ))) := by
          gcongr; exact hC k hk x hx
      _ = C⁻¹ * C * R ^ (-(k : ℤ)) := (mul_assoc _ _ _).symm
      _ ≤ R ^ (-(k : ℤ)) := mul_le_of_le_one_left (by positivity) inv_mul_le_one
  · rw [Function.notMem_support.1 fun h ↦ hx (support_iteratedFDeriv_subset k h), norm_zero,
      mul_zero]
    positivity

/-- Let `ψ` be a normalized bump of order `N` at `y` of scale `R`, and let the derivatives of `g` of
order `i ≤ N` be at most `B * R ^ (-i)` on `ball y R`. If the Schwartz function `θ` is `g * ψ`, then
`(2 ^ N * B)⁻¹ • θ` is a normalized bump of order `N` at `y` of scale `R`. No smoothness of `g` is
assumed: where `ψ` is not zero, it follows from that of `θ`. -/
theorem inv_smul_of_eq_mul (hψ : IsNormalizedBump ψ N y R) {g : V → ℂ} {B : ℝ}
    (hB : ∀ i ≤ N, ∀ u ∈ ball y R, ‖iteratedFDeriv ℝ i g u‖ ≤ B * R ^ (-(i : ℤ)))
    (hθ : ∀ u, θ u = g u * ψ u) : IsNormalizedBump ((2 ^ N * B)⁻¹ • θ) N y R := by
  have hR := hψ.radius_pos
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0 N.zero_le y (mem_ball_self hR))
  have hsupp : tsupport θ ⊆ ball y R := by
    rw [funext hθ]
    exact (tsupport_mul_subset_right (f := g)).trans hψ.tsupport_subset
  -- The bound is a closed condition, so it is enough to prove it where `θ`, hence `ψ`, is not zero.
  refine .inv_smul_of_norm_iteratedFDeriv_le hR hsupp fun m hm ↦
    closure_minimal (t := {u | ‖iteratedFDeriv ℝ m θ u‖ ≤ 2 ^ N * B * R ^ (-(m : ℤ))})
      (fun u hu ↦ ?_)
      (isClosed_le ((θ.smooth m).continuous_iteratedFDeriv le_rfl).norm continuous_const)
  have hS : IsOpen {v | ψ v ≠ 0} := isOpen_ne_fun ψ.continuous continuous_const
  have huS : u ∈ {v | ψ v ≠ 0} := fun h : ψ u = 0 ↦ hu (by rw [hθ, h, mul_zero])
  have hub : u ∈ ball y R := hsupp (subset_tsupport _ hu)
  have hg : ContDiffOn ℝ m g {v | ψ v ≠ 0} :=
    ((θ.smooth m).contDiffOn.mul ((ψ.smooth m).contDiffOn.inv fun _ h ↦ h)).congr
      fun v (hv : ψ v ≠ 0) ↦ by
        change g v = θ v * (ψ v)⁻¹
        rw [hθ, mul_inv_cancel_right₀ hv]
  change ‖iteratedFDeriv ℝ m θ u‖ ≤ _
  rw [funext hθ, ← iteratedFDerivWithin_of_isOpen m hS huS]
  calc _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i g u‖ * ‖iteratedFDeriv ℝ (m - i) ψ u‖ := by
        simpa only [iteratedFDerivWithin_of_isOpen _ hS huS] using
          norm_iteratedFDerivWithin_mul_le hg (ψ.smooth m).contDiffOn hS.uniqueDiffOn huS le_rfl
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (B * R ^ (-(m : ℤ))) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have him : i ≤ m := Finset.mem_range_succ_iff.1 hi
        calc _ ≤ (m.choose i : ℝ) * (B * R ^ (-(i : ℤ))) * R ^ (-((m - i : ℕ) : ℤ)) := by
              gcongr
              · exact hB i (him.trans hm) u hub
              · exact hψ.norm_iteratedFDeriv_le _ ((m.sub_le i).trans hm) u
          _ = (m.choose i : ℝ) * (B * (R ^ (-(i : ℤ)) * R ^ (-((m - i : ℕ) : ℤ)))) := by ring
          _ = _ := by rw [← zpow_add₀ hR.ne']; congr 4; omega
    _ = 2 ^ m * B * R ^ (-(m : ℤ)) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    _ ≤ _ := by gcongr; exact one_le_two

/-- Let `ψ` be a normalized bump of order `N` at `y` of scale `R ≤ r`, and let `f` be differentiable
on `ball y R`, with derivatives of order `1 ≤ i ≤ max N 1` at most `A * r ^ (-i)` there. If the
Schwartz function `θ` is `(f - f y) * ψ`, then `(2 ^ N * A * (R / r))⁻¹ • θ` is a normalized bump of
order `N` at `y` of scale `R`. -/
theorem inv_smul_of_eq_sub_mul (hψ : IsNormalizedBump ψ N y R) {f : V → ℂ} {A r : ℝ} (hr : R ≤ r)
    (hf : DifferentiableOn ℝ f (ball y R))
    (hA : ∀ i ≠ 0, i ≤ max N 1 → ∀ u ∈ ball y R, ‖iteratedFDeriv ℝ i f u‖ ≤ A * r ^ (-(i : ℤ)))
    (hθ : ∀ u, θ u = (f u - f y) * ψ u) :
    IsNormalizedBump ((2 ^ N * A * (R / r))⁻¹ • θ) N y R := by
  have hR := hψ.radius_pos
  have hr0 : 0 < r := hR.trans_le hr
  have hy : y ∈ ball y R := mem_ball_self hR
  have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hA 1 one_ne_zero (le_max_right _ _) y hy)) (by positivity)
  rw [mul_assoc]
  refine hψ.inv_smul_of_eq_mul (g := fun u ↦ f u - f y) (fun i hi u hu ↦ ?_) hθ
  -- At order `0` this is the mean value inequality, otherwise it is `(R / r) ^ i ≤ R / r`.
  obtain rfl | hi0 := eq_or_ne i 0
  · have h := (convex_ball y R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (C := A * r⁻¹)
      (fun z hz ↦ hf.differentiableAt (isOpen_ball.mem_nhds hz))
      (fun z hz ↦ by simpa using hA 1 one_ne_zero (le_max_right _ _) z hz) hy hu
    rw [norm_iteratedFDeriv_zero]
    calc _ ≤ A * r⁻¹ * R := h.trans (by gcongr; exact (mem_ball_iff_norm.1 hu).le)
      _ = _ := by simp [div_eq_mul_inv, mul_comm R, mul_assoc]
  · rw [iteratedFDeriv_sub_const_apply (Nat.one_le_iff_ne_zero.2 hi0)]
    calc _ ≤ A * r ^ (-(i : ℤ)) := hA i hi0 (hi.trans (le_max_left _ _)) u hu
      _ = A * (R / r) ^ i * R ^ (-(i : ℤ)) := by
        simp only [zpow_neg, zpow_natCast, div_pow]; field_simp
      _ ≤ _ := by gcongr; exact pow_le_of_le_one (by positivity) ((div_le_one hr0).2 hr) hi0

end TauCeti.IsNormalizedBump
