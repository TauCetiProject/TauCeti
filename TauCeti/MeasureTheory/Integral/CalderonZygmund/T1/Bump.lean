/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Constructing normalized bumps

The weak boundedness property (`TauCeti.HasWeakBoundedness`) bounds a bilinear form on normalized
bumps (`TauCeti.IsNormalizedBump`) only. This file produces them:

* `TauCeti.IsNormalizedBump.inv_smul_of_norm_iteratedFDeriv_le`: if a Schwartz function has
  topological support in `ball x₀ R`, `R > 0`, and derivatives of order `k ≤ N` at most
  `C * R ^ (-k)` on this support, it is `C` times a normalized bump of order `N`.
* `TauCeti.IsNormalizedBump.inv_smul_of_le`: a normalized bump of order `N` of scale `R` is
  `(R' / R) ^ N` times a normalized bump of order `N` of any scale `R' ≥ R`.
* `TauCeti.IsNormalizedBump.inv_smul_of_eq_mul`: if `ψ` is a normalized bump of order `N` at `y` of
  scale `R`, and the derivatives of `g` of order `i ≤ N` are at most `B * R ^ (-i)` on `ball y R`,
  then a Schwartz function equal to `g * ψ` is `2 ^ N * B` times a normalized bump.
* `TauCeti.IsNormalizedBump.inv_smul_of_eq_sub_mul`: if `ψ` is a normalized bump of order `N` at `y`
  of scale `R ≤ r`, and `f` is differentiable on `ball y R` with derivatives of order
  `1 ≤ i ≤ max N 1` at most `A * r ^ (-i)` there, then a Schwartz function equal to
  `(f - f y) * ψ` is `2 ^ N * A * (R / r)` times a normalized bump.
* `ContDiffBump.exists_isNormalizedBump_inv_smul_cutoffAt`: for a `ContDiffBump` `φ` at `0` on a
  finite-dimensional space, an order `N` and `l > φ.rOut`, the cutoffs `φ (s⁻¹ • (· - y))`, `s > 0`,
  are normalized bumps of order `N` at `y` of scale `l * s`, up to a constant that does not depend
  on `y` and `s`.
* `TauCeti.IsNormalizedBump.compSubConstCLM_dilate`: if `φ` is a normalized bump of order `N` at
  `x₀` of scale `R`, and `c ≠ 0`, then `u ↦ φ (c • (u - y))` is a normalized bump of order `N` at
  `y + c⁻¹ • x₀` of scale `|c|⁻¹ * R`.
* `SchwartzMap.exists_isNormalizedBump_inv_smul`: a Schwartz function with topological support in
  `ball x₀ R`, `R > 0`, is a constant times a normalized bump of any given order at `x₀` of
  scale `R`.

In the proof of the `T(1)` theorem the form is applied to `(f - f y) * χ`, where `f` is a normalized
bump and `χ` is a cutoff at `y` of a smaller scale. By these lemmas such a function is a normalized
bump up to an explicit constant, so the weak boundedness property bounds the form on it.

For a bilinear form `B` with the weak boundedness property of order `N`, and `χ`, `g` with compact
support, `TauCeti.HasWeakBoundedness.exists_norm_apply_le_of_eq_mul` bounds the values `B θ g`
uniformly in all Schwartz functions `θ = φ * χ`, where `φ` is a function whose derivatives of order
`i ≤ N` have norm at most `1` everywhere. In the proof of the `T(1)` theorem the bumps at all points
and scales are the translated dilates `u ↦ η (2 ^ j • (u - y))` of one function `η`. The bound
`TauCeti.HasWeakBoundedness.exists_norm_apply_le_of_eq_mul`, with `φ` a normalized bump of scale at
least `1` and `χ` equal to `1` near the support of `g`, is the local part of the form at the large
scales.

## References

* G. David, J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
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

/-- A normalized bump of order `N` of scale `R` is, up to the constant `(R' / R) ^ N`, a normalized
bump at the same point of any larger scale `R'`. -/
theorem inv_smul_of_le {R' : ℝ} (h : IsNormalizedBump φ N x₀ R) (hR : R ≤ R') :
    IsNormalizedBump (((R' / R) ^ N)⁻¹ • φ) N x₀ R' := by
  have hR0 := h.radius_pos
  have hR0' : 0 < R' := hR0.trans_le hR
  refine .inv_smul_of_norm_iteratedFDeriv_le hR0' (h.tsupport_subset.trans (ball_subset_ball hR))
    fun k hk x _ ↦ (h.norm_iteratedFDeriv_le k hk x).trans ?_
  calc R ^ (-(k : ℤ)) = (R' / R) ^ k * R' ^ (-(k : ℤ)) := by
        simp only [zpow_neg, zpow_natCast, div_pow]; field_simp
    _ ≤ _ := by gcongr; exact (one_le_div hR0).2 hR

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
  have huS : u ∈ {v | ψ v ≠ 0} := by
    rw [mem_ofPred_eq]
    intro h
    exact Function.mem_support.1 hu (by rw [hθ, h, mul_zero])
  have hub : u ∈ ball y R := hsupp (subset_tsupport _ hu)
  have hg : ContDiffOn ℝ m g {v | ψ v ≠ 0} :=
    ((θ.smooth m).contDiffOn.mul ((ψ.smooth m).contDiffOn.inv fun _ h ↦ h)).congr
      fun v hv ↦ by simp [hθ, mul_inv_cancel_right₀ (mem_ofPred.1 hv)]
  rw [mem_ofPred_eq, funext hθ]
  calc _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i g u‖ * ‖iteratedFDeriv ℝ (m - i) ψ u‖ := by
        simpa only [smul_eq_mul] using
          norm_iteratedFDeriv_smul_le_of_isOpen hS hg (ψ.smooth m).contDiffOn huS le_rfl
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (B * R ^ (-(m : ℤ))) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have him : i ≤ m := Finset.mem_range_succ_iff.1 hi
        calc _ ≤ (m.choose i : ℝ) * (B * R ^ (-(i : ℤ))) * R ^ (-((m - i : ℕ) : ℤ)) := by
              gcongr
              · exact hB i (him.trans hm) u hub
              · exact hψ.norm_iteratedFDeriv_le _ ((m.sub_le i).trans hm) u
          _ = (m.choose i : ℝ) * (B * (R ^ (-(i : ℤ)) * R ^ (-((m - i : ℕ) : ℤ)))) := by ring
          _ = _ := by
            rw [← zpow_add₀ hR.ne', show -(i : ℤ) + -((m - i : ℕ) : ℤ) = -(m : ℤ) by omega]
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

/-- Let `φ` be a normalized bump of order `N` at `x₀` of scale `R`, and let `c ≠ 0`. Then
`u ↦ φ (c • (u - y))` is a normalized bump of order `N` at `y + c⁻¹ • x₀` of scale `|c|⁻¹ * R`. -/
theorem compSubConstCLM_dilate (h : IsNormalizedBump φ N x₀ R) {c : ℝ} (hc : c ≠ 0) (y : V) :
    IsNormalizedBump ((φ.dilate hc).compSubConstCLM ℂ y) N (y + c⁻¹ • x₀) (|c|⁻¹ * R) := by
  have hc' : 0 < |c|⁻¹ := inv_pos.2 (abs_pos.2 hc)
  have hφ : ⇑((φ.dilate hc).compSubConstCLM ℂ y) = fun u ↦ φ (c • (u - y)) := by
    ext u; simp
  refine ⟨mul_pos hc' h.radius_pos, fun u hu ↦ ?_, fun k hk u ↦ ?_⟩
  · rw [hφ] at hu
    have hu' := h.tsupport_subset (tsupport_comp_subset_preimage φ
      (f := fun u ↦ c • (u - y)) (by fun_prop) hu)
    have he : u - (y + c⁻¹ • x₀) = c⁻¹ • (c • (u - y) - x₀) := by
      rw [smul_sub, inv_smul_smul₀ hc, sub_sub]
    rw [mem_ball_iff_norm] at hu' ⊢
    rw [he, norm_smul, norm_inv, Real.norm_eq_abs]
    gcongr
  · rw [funext (compSubConstCLM_apply (𝕜 := ℂ) (φ.dilate hc) y), iteratedFDeriv_comp_sub,
      iteratedFDeriv_dilate, norm_smul, norm_pow, Real.norm_eq_abs]
    calc _ ≤ |c| ^ k * R ^ (-(k : ℤ)) := by gcongr; exact h.norm_iteratedFDeriv_le k hk _
      _ = _ := by rw [mul_zpow, inv_zpow, zpow_neg (|c|), inv_inv, zpow_natCast]

end TauCeti.IsNormalizedBump

/-- Let `φ` be a `ContDiffBump` at `0` on a finite-dimensional space. For every order `N` and every
`l > φ.rOut` there is a constant `C > 0` such that, for all `y` and all `s > 0`, the cutoff
`φ (s⁻¹ • (· - y))` times `C⁻¹` is a normalized bump of order `N` at `y` of scale `l * s`. -/
theorem ContDiffBump.exists_isNormalizedBump_inv_smul_cutoffAt [FiniteDimensional ℝ V]
    (φ : ContDiffBump (0 : V)) (N : ℕ) {l : ℝ} (hl : φ.rOut < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : V) {s : ℝ} (hs : 0 < s),
      TauCeti.IsNormalizedBump (C⁻¹ • φ.cutoffAt y hs.ne') N y (l * s) := by
  have hl0 : 0 < l := φ.rOut_pos.trans hl
  choose M _ hM using φ.exists_norm_iteratedFDeriv_cutoffAt_le
  obtain ⟨C, hC⟩ := ((Finset.range (N + 1)).image fun m ↦ M m * l ^ m).exists_le
  refine ⟨max C 1, by positivity, fun y s hs ↦ .inv_smul_of_norm_iteratedFDeriv_le (by positivity)
    ((φ.tsupport_cutoffAt_subset_closedBall y hs).trans (closedBall_subset_ball ?_))
    fun m hm u _ ↦ ?_⟩
  · rw [mul_comm]; gcongr
  · calc _ ≤ M m * s ^ (-(m : ℤ)) := hM m y hs u
      _ = M m * l ^ m * (l * s) ^ (-(m : ℤ)) := by
        simp only [zpow_neg, zpow_natCast, mul_pow]; field_simp
      _ ≤ _ := by
        gcongr
        exact (hC _ (Finset.mem_image_of_mem _ (Finset.mem_range_succ_iff.2 hm))).trans
          (le_max_left _ _)

/-- A Schwartz function `θ` with topological support in `ball x₀ R`, `R > 0`, is up to a constant a
normalized bump of any order `N` at `x₀` of scale `R`. -/
theorem SchwartzMap.exists_isNormalizedBump_inv_smul (θ : 𝓢(V, ℂ)) (N : ℕ) {x₀ : V} {R : ℝ}
    (hR : 0 < R) (hθ : tsupport θ ⊆ ball x₀ R) :
    ∃ C : ℝ, 0 < C ∧ TauCeti.IsNormalizedBump (C⁻¹ • θ) N x₀ R := by
  have h0 (k : ℕ) : 0 ≤ SchwartzMap.seminorm ℝ 0 k θ * R ^ k :=
    mul_nonneg (apply_nonneg _ _) (by positivity)
  refine ⟨1 + ∑ k ∈ Finset.range (N + 1), SchwartzMap.seminorm ℝ 0 k θ * R ^ k,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ ↦ h0 k),
    .inv_smul_of_norm_iteratedFDeriv_le hR hθ fun k hk x _ ↦ ?_⟩
  calc _ ≤ SchwartzMap.seminorm ℝ 0 k θ := θ.norm_iteratedFDeriv_le_seminorm ℝ k x
    _ = SchwartzMap.seminorm ℝ 0 k θ * R ^ k * R ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel_right₀ (by positivity)]
    _ ≤ _ := by
      gcongr
      exact (Finset.single_le_sum (fun k _ ↦ h0 k) (Finset.mem_range_succ_iff.2 hk)).trans
        (le_add_of_nonneg_left zero_le_one)

/-- Let the bilinear form `B` have the weak boundedness property of order `N`, and let `χ` and `g`
be Schwartz functions with compact support. Then there is `C` such that `‖B θ g‖ ≤ C` for every
Schwartz function `θ = φ * χ`, where `φ : V → ℂ` is a function whose derivatives of order `i ≤ N`
have norm at most `1` everywhere. A normalized bump of order `N` of scale `R ≥ 1`, at any point, is
such a `φ`, and so is a constant of norm at most `1`. -/
theorem TauCeti.HasWeakBoundedness.exists_norm_apply_le_of_eq_mul [FiniteDimensional ℝ V]
    {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {N : ℕ} {C_W : ℝ}
    (hB : TauCeti.HasWeakBoundedness B N C_W) {χ g : 𝓢(V, ℂ)} (hχ : HasCompactSupport χ)
    (hg : HasCompactSupport g) :
    ∃ C : ℝ, ∀ {φ : V → ℂ} {θ : 𝓢(V, ℂ)}, (∀ i ≤ N, ∀ u, ‖iteratedFDeriv ℝ i φ u‖ ≤ 1) →
      (∀ u, θ u = φ u * χ u) → ‖B θ g‖ ≤ C := by
  obtain ⟨S, hS1, hS⟩ := (hχ.isCompact.union hg.isCompact).isBounded.subset_ball_lt 1 0
  have hS0 : 0 < S := one_pos.trans hS1
  obtain ⟨a, ha, haχ⟩ := χ.exists_isNormalizedBump_inv_smul N hS0 (subset_union_left.trans hS)
  obtain ⟨b, hb, hbg⟩ := g.exists_isNormalizedBump_inv_smul N hS0 (subset_union_right.trans hS)
  refine ⟨2 ^ N * S ^ N * a * b * (C_W * S ^ Module.finrank ℝ V), fun {φ θ} hφ hθ ↦ ?_⟩
  have h := haχ.inv_smul_of_eq_mul (θ := a⁻¹ • θ) (g := φ) (B := S ^ N) (fun i hi u _ ↦ ?_)
    fun u ↦ by rw [smul_apply, smul_apply, hθ, mul_smul_comm]
  · rw [smul_smul, ← mul_inv] at h
    exact hB.norm_le_of_inv_smul (by positivity) hb h hbg
  · calc _ ≤ 1 := hφ i hi u
      _ ≤ S ^ N * S ^ (-(i : ℤ)) := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (by positivity)]
        gcongr
        exact hS1.le
