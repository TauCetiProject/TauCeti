/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.AntiSelfDual
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Integral
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.PotentialEstimate

/-!
# The coarse bound on the anti-self-dual curvature at large parameter

Let `M` be a closed symplectic four-manifold with a compatible metric, and let `χ` be the normalized
spinor and `F` the curvature of a solution of the Seiberg–Witten equations perturbed by `r ω`, in
the form of `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.AntiSelfDual`. The curvature equation
bounds the self-dual part of `F` by `(r / (4 √2)) w₊ + C`, where `w₊ = max (1 - |φ|²) 0` and
`φ = P χ` is the component on the canonical line. This file proves the companion bound of Taubes on
the anti-self-dual part,

`|F⁻| ≤ (r / (4 √2)) (1 + C / √r) w₊ + C` on all of `M`,

with `C` independent of `r` and of the solution.

This is the first bound on `F⁻` in Taubes's argument. The refined bound, without the factor
`1 + C / √r` (`TauCeti.SeibergWitten.exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le`),
assumes that the energy of the solution in a ball of radius `σ` is at most a multiple of `σ²`. That
density bound comes from Taubes's monotonicity inequality, which in turn needs a bound on `F⁻` whose
leading constant is `1 / (4 √2)`. The coarse bound breaks the circle: besides the equations it uses
only the `L¹` bound `r ∫ |1 - |χ|²| ≤ A`, which for solutions is
`TauCeti.SeibergWitten.mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`.

## The argument

The function `q = √(|F⁻|² + 1) - (r / (4 √2)) (1 - |χ|²)` satisfies
`-Δ q + (r / 2) |χ|² q ≤ K r + c q`
(`TauCeti.SeibergWitten.neg_laplaceBeltrami_add_mul_le_of_addOneForm_smulRightOneForm`).

1. *`q ≤ C √r`.* Since `K r ≤ K r |χ|² + K r |1 - |χ|²|`, subtracting the constant `2 K` from `q`
   leaves the source `K r |1 - |χ|²|`, of size `r` but with bounded integral. A smooth convex
   truncation removes the negative part of `q - 2 K`, and the potential estimate
   `TauCeti.Manifold.exists_forall_le_of_neg_laplaceBeltrami_le` at the scale `ρ = r^(-1/4)` gives
   the bound. The integral of the truncation, which enters this estimate, is of size
   `(1 + sup q) / r`, by integrating the differential inequality.
2. *Comparison.* The vector equation shows that `N (1 - |χ|²)`, for `N = 2 C √r`, is a supersolution
   up to an error of size `N |χ|²`. At a maximum of `q - N (1 - |χ|²)`, either `|χ|² ≤ 1 / 2`, and
   the first step shows that this difference is not positive, or `|χ|² ≥ 1 / 2`, and the potential
   `(r / 2) |χ|²` bounds it by a constant.

The two steps concern functions on `M` only, and are stated in this form in
`TauCeti.SeibergWitten.exists_forall_le_mul_sqrt_mul_one_sub_add`.

## Main results

* `TauCeti.SeibergWitten.exists_forall_le_mul_sqrt_mul_one_sub_add`: the bound
  `q ≤ C √r (1 - s) + C'` for subsolutions whose potential `(r / 2) s` may degenerate on a set of
  volume `O(1 / r)`.
* `TauCeti.SeibergWitten.exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_integral_le`:
  the coarse bound on `|F⁻|`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

noncomputable section

open Bundle CovariantDerivative MeasureTheory Module Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.SeibergWitten

/-- Smoothness supplies the Riemannian bundle continuity used to define the volume. -/
local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)

section Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

/-- The primitive of the smooth transition lies below its tangent lines at the origin. -/
private theorem smoothTransitionIntegral_le_mul {t : ℝ} (ht : 0 ≤ t) :
    smoothTransitionIntegral t ≤ t * Real.smoothTransition t := by
  have h := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le
    continuous_smoothTransitionIntegral.continuousOn
    differentiable_smoothTransitionIntegral.differentiableOn (C := Real.smoothTransition t)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [deriv_smoothTransitionIntegral]
      exact Real.smoothTransition.monotone hx.2.le) 0 (left_mem_Icc.2 ht) t (right_mem_Icc.2 ht) ht
  rw [smoothTransitionIntegral_of_nonpos le_rfl, sub_zero, sub_zero] at h
  linarith

omit [I.Boundaryless] [CompactSpace M] [IsRiemannianManifold I M] [MeasurableSpace M]
  [BorelSpace M] in
/-- The truncation `p = T(q - 2 K)` of a function `q` with `-Δ q + (r / 2) s q ≤ K r + c q`
satisfies an inequality with a source concentrated where `s` differs from `1`. -/
private theorem neg_laplaceBeltrami_truncation_le {K c r : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hr : 0 < r) {s q : M → ℝ} (hq : ContMDiff I 𝓘(ℝ) 2 q) (hs0 : ∀ x, 0 ≤ s x)
    (hle : ∀ x, -Manifold.laplaceBeltrami I q x + r / 2 * s x * q x ≤ K * r + c * q x) (x : M) :
    -Manifold.laplaceBeltrami I (fun y ↦ smoothTransitionIntegral (q y - 2 * K)) x ≤
      K * (r * |1 - s x|) + c * smoothTransitionIntegral (q x - 2 * K) + c * (1 + 2 * K) -
        r / 2 * (s x * smoothTransitionIntegral (q x - 2 * K)) := by
  have hT : ContDiff ℝ 2 fun t ↦ smoothTransitionIntegral (t - 2 * K) :=
    (contDiff_smoothTransitionIntegral (n := 2)).comp (contDiff_id.sub contDiff_const)
  have hd : deriv (fun t ↦ smoothTransitionIntegral (t - 2 * K)) =
      fun t ↦ Real.smoothTransition (t - 2 * K) := by
    funext t
    rw [deriv_comp_sub_const, deriv_smoothTransitionIntegral]
  have hΔ := Manifold.laplaceBeltrami_comp_of_contMDiffAt (x := x) hT.contDiffAt (hq x)
  simp only [Function.comp_def, hd] at hΔ
  have hd₂ : 0 ≤ deriv (fun t ↦ Real.smoothTransition (t - 2 * K)) (q x) := by
    rw [deriv_comp_sub_const]
    exact Real.smoothTransition.monotone.deriv_nonneg
  have hgrad := mul_nonneg hd₂ (sq_nonneg ‖Manifold.mgradient I q x‖)
  set t := q x - 2 * K with ht_def
  have hT0 := smoothTransitionIntegral_nonneg t
  have habs : 0 ≤ K * (r * |1 - s x|) := by positivity
  rw [hΔ]
  rcases le_or_gt t 0 with ht | ht
  · rw [smoothTransitionIntegral_of_nonpos ht, Real.smoothTransition.zero_of_nonpos ht] at *
    have : 0 ≤ c * (1 + 2 * K) := by positivity
    linarith
  set S := Real.smoothTransition t
  have hS0 : 0 ≤ S := Real.smoothTransition.nonneg _
  have hS1 : S ≤ 1 := Real.smoothTransition.le_one _
  have hqt : q x = t + 2 * K := by rw [ht_def]; ring
  have h₁ : -Manifold.laplaceBeltrami I q x ≤
      K * (r * |1 - s x|) + c * q x - r / 2 * (s x * t) := by
    have h := hle x
    have h' : K * r * (1 - s x) ≤ K * r * |1 - s x| := by gcongr; exact le_abs_self _
    rw [hqt] at h ⊢
    linarith
  have h₂ : r / 2 * (s x * smoothTransitionIntegral t) ≤ r / 2 * (s x * (t * S)) := by
    have := hs0 x
    gcongr
    exact smoothTransitionIntegral_le_mul ht.le
  have h₃ : S * (K * (r * |1 - s x|) + c * q x) ≤ 1 * (K * (r * |1 - s x|) + c * q x) := by
    have : 0 ≤ q x := by linarith
    gcongr
  have h₄ : c * q x ≤ c * smoothTransitionIntegral t + c * (1 + 2 * K) := by
    rw [← mul_add]
    gcongr
    linarith [sub_one_le_smoothTransitionIntegral t]
  linarith [mul_le_mul_of_nonneg_left h₁ hS0]

/-- The absorption step for the supremum `S` of the truncated function, with `R = √r`. -/
private theorem le_mul_of_potential_bound {C K c D E A P S R : ℝ} (hC : 0 < C) (hc : 0 ≤ c)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hS : 0 ≤ S) (hP0 : 0 ≤ P) (hR1 : 1 ≤ R)
    (hR : 2 * (C * (c + 2 * (c + 1) * A)) ≤ R) (hP : P ≤ (4 * E + 2 * (S * A)) / R ^ 2)
    (h : S ≤ C * ((K * R ^ 2 + c * S + D) * R⁻¹ + R * (E + c * P) + P)) :
    S ≤ 2 * (C * (K + D + E + (c + 1) * (4 * E))) * R := by
  have hR0 : 0 < R := by linarith
  have hRinv : R⁻¹ ≤ R := (inv_le_one_of_one_le₀ hR1).trans hR1
  -- The terms linear in `S` have the coefficient `C (c + 2 (c + 1) A) / R ≤ 1 / 2`.
  have hPR : (R * c + 1) * P ≤ (c + 1) * (4 * E + 2 * (S * A)) * R⁻¹ := by
    calc (R * c + 1) * P ≤ (R * c + R) * ((4 * E + 2 * (S * A)) / R ^ 2) := by gcongr
      _ = _ := by field_simp
  have hhalf : C * (c + 2 * (c + 1) * A) * R⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hR0]
    linarith
  have h₁ : S ≤ C * ((K + E) * R + D * R⁻¹ + (c + 1) * (4 * E) * R⁻¹) +
      S * (C * (c + 2 * (c + 1) * A) * R⁻¹) := by
    calc S ≤ C * ((K * R ^ 2 + c * S + D) * R⁻¹ + R * (E + c * P) + P) := h
      _ = C * ((K + E) * R + (c * S + D) * R⁻¹ + (R * c + 1) * P) := by field_simp; ring
      _ ≤ C * ((K + E) * R + (c * S + D) * R⁻¹ +
          (c + 1) * (4 * E + 2 * (S * A)) * R⁻¹) := by gcongr
      _ = _ := by ring
  have h₂ : C * ((K + E) * R + D * R⁻¹ + (c + 1) * (4 * E) * R⁻¹) ≤
      C * ((K + E) * R + D * R + (c + 1) * (4 * E) * R) := by gcongr
  linarith [mul_le_mul_of_nonneg_left hhalf hS]

/-- The potential estimate in dimension four at the scale `ρ = R ^ (-1 / 2)`. -/
private theorem exists_forall_le_potential (hE : finrank ℝ E = 4) :
    ∃ C > 0, ∀ R : ℝ, 0 < R → ∀ (u g : M → ℝ) (m : ℝ), ContMDiff I 𝓘(ℝ) 2 u → (∀ x, 0 ≤ u x) →
      Integrable g (riemannianVolume I M) → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ m) →
      (∀ x, -Manifold.laplaceBeltrami I u x ≤ g x) → ∀ x,
        u x ≤ C * (m * R⁻¹ + R * ∫ y, g y ∂riemannianVolume I M +
          ∫ y, u y ∂riemannianVolume I M) := by
  obtain ⟨C, hC, hpot⟩ :=
    Manifold.exists_forall_le_of_neg_laplaceBeltrami_le (I := I) (M := M) (by omega)
  refine ⟨C, hC, fun R hR u g m hu hu0 hg hg0 hgm hle x ↦ ?_⟩
  have h := hpot (R ^ (-(1 / 2) : ℝ)) (by positivity) u g m hu hu0 hg hg0 hgm hle x
  have h₁ : (R ^ (-(1 / 2) : ℝ)) ^ 2 = R⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_neg_one]
    norm_num
  have h₂ : (R ^ (-(1 / 2) : ℝ)) ^ (2 - (finrank ℝ E : ℝ)) = R := by
    rw [hE, ← Real.rpow_mul hR.le]
    norm_num
  rwa [h₁, h₂] at h

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The source of the inequality for the truncation is integrable, with a bound on its integral
which is uniform in `r`. -/
private theorem integral_source_le {K c r A D : ℝ} (hK : 0 ≤ K) {s p : M → ℝ} (hs : Continuous s)
    (hp : Continuous p) (hint : r * ∫ x, |1 - s x| ∂riemannianVolume I M ≤ A) :
    Integrable (fun y ↦ K * (r * |1 - s y|) + c * p y + D) (riemannianVolume I M) ∧
      ∫ y, (K * (r * |1 - s y|) + c * p y + D) ∂riemannianVolume I M ≤
        K * A + D * (riemannianVolume I M).real univ + c * ∫ y, p y ∂riemannianVolume I M := by
  have hcont {f : M → ℝ} (hf : Continuous f) : Integrable f (riemannianVolume I M) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hi₁ : Integrable (fun y ↦ K * (r * |1 - s y|)) (riemannianVolume I M) :=
    hcont (by fun_prop)
  have hi₂ : Integrable (fun y ↦ c * p y) (riemannianVolume I M) := hcont (by fun_prop)
  have hi₁₂ : Integrable (fun y ↦ K * (r * |1 - s y|) + c * p y) (riemannianVolume I M) :=
    hi₁.add hi₂
  refine ⟨hi₁₂.add (integrable_const D), ?_⟩
  rw [integral_add hi₁₂ (integrable_const D), integral_add hi₁ hi₂,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hint hK]

omit [IsRiemannianManifold I M] in
/-- Integrating the inequality for the truncation `p` shows that its integral is
`O((1 + S) / r)`, where `S` bounds `p`. -/
private theorem integral_truncation_le {K c r A D S : ℝ} (hK : 0 ≤ K) (hr : 0 < r)
    (hrc : 4 * c ≤ r) (hS : 0 ≤ S) {s p : M → ℝ} (hs : Continuous s) (hp : ContMDiff I 𝓘(ℝ) 2 p)
    (hp0 : ∀ y, 0 ≤ p y) (hpS : ∀ y, p y ≤ S)
    (hint : r * ∫ x, |1 - s x| ∂riemannianVolume I M ≤ A)
    (hle : ∀ y, -Manifold.laplaceBeltrami I p y ≤
      K * (r * |1 - s y|) + c * p y + D - r / 2 * (s y * p y)) :
    ∫ y, p y ∂riemannianVolume I M ≤
      (4 * (K * A + D * (riemannianVolume I M).real univ) + 2 * (S * A)) / r := by
  have hcont {f : M → ℝ} (hf : Continuous f) : Integrable f (riemannianVolume I M) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  obtain ⟨hi, hsource⟩ := integral_source_le (I := I) (c := c) (D := D) hK hs hp.continuous hint
  have hisp : Integrable (fun y ↦ s y * p y) (riemannianVolume I M) :=
    hcont (hs.mul hp.continuous)
  have hsc : Integrable (fun y ↦ |1 - s y|) (riemannianVolume I M) := hcont (by fun_prop)
  have h₁ : ∫ y, -Manifold.laplaceBeltrami I p y ∂riemannianVolume I M ≤
      ∫ y, (K * (r * |1 - s y|) + c * p y + D - r / 2 * (s y * p y)) ∂riemannianVolume I M :=
    integral_mono (hcont (Manifold.continuous_laplaceBeltrami hp).neg)
      (hi.sub (hisp.const_mul (r / 2))) hle
  rw [integral_sub hi (hisp.const_mul (r / 2)),
    integral_neg, Manifold.integral_laplaceBeltrami_eq_zero hp
      (HasCompactSupport.of_compactSpace p), neg_zero, integral_const_mul] at h₁
  have h₂ : ∫ y, p y ∂riemannianVolume I M ≤ ∫ y, s y * p y ∂riemannianVolume I M +
      S * ∫ y, |1 - s y| ∂riemannianVolume I M := by
    rw [← integral_const_mul, ← integral_add hisp (hsc.const_mul _)]
    refine integral_mono (hcont hp.continuous) (hisp.add (hsc.const_mul _)) fun y ↦ ?_
    have h₃ : (1 - s y) * p y ≤ |1 - s y| * S :=
      mul_le_mul (le_abs_self _) (hpS y) (hp0 y) (abs_nonneg _)
    simp only
    linarith
  rw [le_div_iff₀ hr]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (half_pos hr).le
  have h₄ := mul_le_mul_of_nonneg_left hint hS
  have h₅ := mul_le_mul_of_nonneg_right hrc
    (integral_nonneg hp0 : 0 ≤ ∫ y, p y ∂riemannianVolume I M)
  linarith

/-- **The `O(√r)` bound.** On a closed Riemannian four-manifold, let `0 ≤ s ≤ 2` with
`r ∫ |1 - s| ≤ A`, and let `-Δ q + (r / 2) s q ≤ K r + c q`. Then `q ≤ C √r` for large `r`, with `C`
independent of `r`, `s` and `q`. -/
private theorem exists_forall_le_mul_sqrt (hE : finrank ℝ E = 4) {K c A : ℝ} (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hA : 0 ≤ A) :
    ∃ C > 0, ∃ r₀, 1 ≤ r₀ ∧ ∀ r, r₀ ≤ r → ∀ s q : M → ℝ, Continuous s → ContMDiff I 𝓘(ℝ) 2 q →
      (∀ x, 0 ≤ s x) → (∀ x, s x ≤ 2) → r * ∫ x, |1 - s x| ∂riemannianVolume I M ≤ A →
      (∀ x, -Manifold.laplaceBeltrami I q x + r / 2 * s x * q x ≤ K * r + c * q x) →
      ∀ x, q x ≤ C * √r := by
  obtain ⟨C, hC, hpot⟩ := exists_forall_le_potential (I := I) (M := M) hE
  set D := c * (1 + 2 * K)
  have hD : 0 ≤ D := by positivity
  set v := (riemannianVolume I M).real univ
  have : 0 ≤ v := measureReal_nonneg
  set L := K * A + D * v
  have hL : 0 ≤ L := by positivity
  set W := C * (c + 2 * (c + 1) * A)
  refine ⟨2 * (C * (K + D + L + (c + 1) * (4 * L))) + 1 + 2 * K, by positivity,
    max (max 1 (4 * c)) ((2 * W) ^ 2), (le_max_left _ _).trans (le_max_left _ _),
    fun r hr s q hs hq hs0 hs2 hint hle x ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hrc : 4 * c ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hr0 : 0 < r := by linarith
  have hR1 : 1 ≤ √r := Real.one_le_sqrt.2 hr1
  have hR0 : 0 < √r := by linarith
  have hRr : √r ^ 2 = r := Real.sq_sqrt hr0.le
  -- The truncation `p` of `q`, its maximum `S` and its integral `P`.
  set p : M → ℝ := fun y ↦ smoothTransitionIntegral (q y - 2 * K)
  have hp : ContMDiff I 𝓘(ℝ) 2 p :=
    ((contDiff_smoothTransitionIntegral (n := 2)).comp
      (contDiff_id.sub contDiff_const : ContDiff ℝ 2 fun t : ℝ ↦ t - 2 * K)).contMDiff.comp hq
  have hp0 (y : M) : 0 ≤ p y := smoothTransitionIntegral_nonneg _
  have hpΔ (y : M) : -Manifold.laplaceBeltrami I p y ≤
      K * (r * |1 - s y|) + c * p y + D - r / 2 * (s y * p y) :=
    neg_laplaceBeltrami_truncation_le hK hc hr0 hq hs0 hle y
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩ hp.continuous.continuousOn
  have hmax (y : M) : p y ≤ p x₀ := hx₀ (mem_univ y)
  have habs (y : M) : |1 - s y| ≤ 1 := abs_le.2 ⟨by linarith [hs2 y], by linarith [hs0 y]⟩
  obtain ⟨hi, hsource⟩ := integral_source_le (I := I) (c := c) (D := D) hK hs hp.continuous hint
  have hP : ∫ y, p y ∂riemannianVolume I M ≤ (4 * L + 2 * (p x₀ * A)) / √r ^ 2 := by
    rw [hRr]
    exact integral_truncation_le hK hr0 hrc (hp0 x₀) hs hp hp0 hmax hint hpΔ
  have hS := hpot √r hR0 p (fun y ↦ K * (r * |1 - s y|) + c * p y + D)
    (K * √r ^ 2 + c * p x₀ + D) hp hp0 hi (fun y ↦ by have := hp0 y; positivity)
    (fun y ↦ by
      rw [hRr]
      have h₁ := mul_le_mul_of_nonneg_left (habs y) (mul_nonneg hK hr0.le)
      have h₂ := mul_le_mul_of_nonneg_left (hmax y) hc
      linarith)
    (fun y ↦ (hpΔ y).trans (sub_le_self _ (by have := hp0 y; have := hs0 y; positivity))) x₀
  have hbound := le_mul_of_potential_bound hC hc hD hL (hp0 x₀)
    (integral_nonneg hp0) hR1 (Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hr)) hP
    (hS.trans (by gcongr))
  have hqp : q x ≤ p x + (1 + 2 * K) := by
    linarith [sub_one_le_smoothTransitionIntegral (q x - 2 * K)]
  have h1K : (1 + 2 * K) * 1 ≤ (1 + 2 * K) * √r := by gcongr
  linarith [hmax x]

/-- **The coarse bound through the zeros of the spinor.** Let `M` be a closed Riemannian
four-manifold. In the application `s = |χ|²`. For large `r`, let `0 ≤ s ≤ 2` satisfy the `L¹` bound
`r ∫ |1 - s| ≤ A` and `Δ s ≥ -(r / 2) (1 - s) s - 2 Λ s`, and let `q` satisfy
`-Δ q + (r / 2) s q ≤ K r + c q`. Then

`q ≤ C √r (1 - s) + C'` on all of `M`,

where `C` and `C'` do not depend on `r`, `s` and `q`. No bound on `q` is assumed. The potential of
`q` may vanish where the source has size `r`; what is used about this region is that its volume is
`O(1 / r)`. -/
theorem exists_forall_le_mul_sqrt_mul_one_sub_add (hE : finrank ℝ E = 4) {K c Λ A : ℝ}
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ C' ≥ 0, ∃ r₀, 1 ≤ r₀ ∧ ∀ r, r₀ ≤ r → ∀ s q : M → ℝ, ContMDiff I 𝓘(ℝ) 2 s →
      ContMDiff I 𝓘(ℝ) 2 q → (∀ x, 0 ≤ s x) → (∀ x, s x ≤ 2) →
      r * ∫ x, |1 - s x| ∂riemannianVolume I M ≤ A →
      (∀ x, -(r / 2 * (1 - s x) * s x) - 2 * Λ * s x ≤ Manifold.laplaceBeltrami I s x) →
      (∀ x, -Manifold.laplaceBeltrami I q x + r / 2 * s x * q x ≤ K * r + c * q x) →
      ∀ x, q x ≤ C * √r * (1 - s x) + C' := by
  obtain ⟨C₁, hC₁, r₀, hr₀, hsup⟩ :=
    exists_forall_le_mul_sqrt (I := I) (M := M) hE hK hc (le_max_right A 0)
  set K' := K + c * C₁ + 8 * Λ * C₁
  have hK' : 0 ≤ K' := by positivity
  refine ⟨2 * C₁, by positivity, 4 * K', by positivity, r₀, hr₀,
    fun r hr s q hs hq hs0 hs2 hint hsΔ hle x ↦ ?_⟩
  have hr1 : 1 ≤ r := hr₀.trans hr
  have hRr : √r ≤ r := (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
  have hq₁ := hsup r hr s q hs.continuous hq hs0 hs2
    (hint.trans (le_max_left _ _)) hle
  -- Compare at a maximum point `y` of `q + 2 C₁ √r (s - 1)`.
  set N := 2 * C₁ * √r
  have hN : 0 ≤ N := by positivity
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩
    (hq.continuous.add (continuous_const.mul hs.continuous) :
      Continuous fun y ↦ q y + N * s y).continuousOn
  have hxy : q x + N * s x ≤ q y + N * s y := hy (mem_univ x)
  suffices hqy : q y + N * s y - N ≤ 4 * K' by linarith
  have hmax := Manifold.laplaceBeltrami_add_mul_nonpos_of_isLocalMax (hq y) (hs y)
    BoundarylessManifold.isInteriorPoint (hy.isLocalMax Filter.univ_mem)
  rcases le_or_gt (s y) (1 / 2) with hsy | hsy
  · -- Where `s` is small the bound `q ≤ C₁ √r` suffices.
    have := mul_le_mul_of_nonneg_left hsy hN
    linarith [hq₁ y]
  -- Elsewhere the potential controls `q + N (s - 1)`.
  rcases le_or_gt (q y + N * s y - N) 0 with hneg | hpos
  · exact hneg.trans (by positivity)
  have hkey : r / 2 * s y * (q y + N * s y - N) ≤ K' * r := by
    have h₁ := mul_le_mul_of_nonneg_left (hsΔ y) hN
    have h₂ : c * q y ≤ c * C₁ * r := by
      rw [mul_assoc]
      gcongr
      exact (hq₁ y).trans (by gcongr)
    have h₃ : 2 * Λ * N * s y ≤ 8 * Λ * C₁ * r := by
      calc 2 * Λ * N * s y ≤ 2 * Λ * N * 2 := by gcongr; exact hs2 y
        _ = 8 * Λ * C₁ * √r := by ring
        _ ≤ _ := by gcongr
    linarith [hle y]
  have h₄ : r / 2 * (1 / 2) * (q y + N * s y - N) ≤ r / 2 * s y * (q y + N * s y - N) := by
    gcongr
  have hr0 : 0 < r := by linarith
  refine le_of_mul_le_mul_left ?_ hr0
  linarith

end Scalar

section Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {c : Π y : M, TangentSpace I y →L[ℝ] V y →L[ℝ] V y} {J P : Π y : M, V y →L[ℝ] V y}

/-- **Taubes's coarse bound on the anti-self-dual curvature.** Let `M` be a closed oriented
Riemannian four-manifold and `V` a bundle of Clifford modules over `M` with a smooth metric
connection `∇` compatible with the Clifford multiplication, a parallel complex structure `J`
commuting with it, and a field `P` of orthogonal projections, such as the projection to the
canonical line. Then there are constants `C` and `r₀` such that for every `r ≥ r₀` the following
holds. Let `∇' = ∇ + θ ⊗ J`, with `F = dθ`, and let `χ` solve `D' χ = 0` and
`F + ⋆F = (r / 4) σ_χ + ζ`, where `ζ` and `d d* ζ` are bounded by `Λ r`. Suppose that `|χ|² ≤ 2`,
that the vector equation holds up to `Λ |χ|`, and that `r ∫ |1 - |χ|²| ≤ A`. Then

`|F⁻| ≤ (r / (4 √2)) (1 + C / √r) max (1 - |P χ|²) 0 + C` on all of `M`.

The constants do not depend on `r`, `θ`, `ζ` and `χ`. Unlike in
`TauCeti.SeibergWitten.exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le`, no bound on the
energy of `χ` in small balls is assumed. -/
theorem exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_integral_le
    (o : Manifold.Orientation I M (Fin (2 + 2)))
    (hcov : cov.IsMetricCompatible)
    (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
    (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
    (hskew : ∀ x (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
    (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hJskew : ∀ x (s t : V x), ⟪J x s, t⟫ = -⟪s, J x t⟫)
    (hJJ : ∀ x (s : V x), J x (J x s) = -s)
    (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hJp : ∀ x, cov.hom cov J x = 0)
    (hPadj : ∀ x (s t : V x), ⟪P x s, t⟫ = ⟪s, P x t⟫) (hPP : ∀ x (s : V x), P x (P x s) = P x s)
    {A C_R Cᵥ Λ : ℝ} (hC_R : 0 ≤ C_R) (hCᵥ : 0 ≤ Cᵥ) (hΛ : 0 ≤ Λ)
    (hRT : ∀ x (u w z : TangentSpace I x),
      ‖(leviCivitaConnection I M).curvatureTensor x u w z‖ ≤ C_R * ‖u‖ * ‖w‖ * ‖z‖)
    (hR : ∀ x (u w : TangentSpace I x) (t : V x),
      ‖cov.curvatureTensor x u w t‖ ≤ Cᵥ * ‖u‖ * ‖w‖ * ‖t‖) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r, r₀ ≤ r →
      ∀ (θ : SmoothForm I M ℝ 1) (ζ : SmoothForm I M ℝ 2) (χ : Π y : M, V y),
      CMDiff ∞ (T% χ) →
      (∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0) →
      (∀ x (u w : TangentSpace I x),
        (mextDerivₗ I 1 θ + SmoothForm.hodgeStar o rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
          r / 4 * cliffordTwoForm c J χ x u w + ζ.val x ![u, w]) →
      (∀ x (u w : TangentSpace I x), |ζ.val x ![u, w]| ≤ Λ * r * ‖u‖ * ‖w‖) →
      (∀ x (u w : TangentSpace I x),
        |(mextDerivₗ I 1 (SmoothForm.codifferential o rfl ζ)).val x ![u, w]| ≤
          Λ * r * ‖u‖ * ‖w‖) →
      (∀ x, ‖χ x‖ ^ 2 ≤ 2) →
      (haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
       ∀ x, ‖(cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (leviCivitaConnection I M) χ x +
          (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P x (χ x))‖ ≤ Λ * ‖χ x‖) →
      r * ∫ x, |1 - ‖χ x‖ ^ 2| ∂riemannianVolume I M ≤ A →
      ∀ x, √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.antiSelfDualPart o (mextDerivₗ I 1 θ)).val x)
          ((SmoothForm.antiSelfDualPart o (mextDerivₗ I 1 θ)).val x)) ≤
        r / (4 * √2) * (1 + C / √r) * max (1 - ‖P x (χ x)‖ ^ 2) 0 + C := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ _ _ x ↦ isEmptyElim x⟩
  obtain ⟨C, hC, C', hC', r₀, hr₀, hbound⟩ :=
    exists_forall_le_mul_sqrt_mul_one_sub_add (I := I) (M := M)
      (o.fact_finrank_tangentSpace x₀).out
      (K := 1 + Λ + √6 * (Cᵥ + Λ) + 16 * √6 * C_R * (√6 / 2 * (1 / 2 + Λ) + 1)) (by positivity)
      (c := 16 * √6 * C_R) (by positivity) hΛ
  refine ⟨4 * √2 * C + C', by positivity, r₀, by linarith,
    fun r hr θ ζ χ hχ hD hF hζ hdζ hχ₂ hW hint x ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  have : 0 < √r := Real.sqrt_pos.2 hr0
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set φ := SmoothForm.antiSelfDualPart o (mextDerivₗ I 1 θ)
  have hs : ContMDiff I 𝓘(ℝ) 2 fun y ↦ ‖χ y‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using (hχ.inner_bundle hχ).of_le (by simp)
  have hq : ContMDiff I 𝓘(ℝ) 2 fun y ↦
      √(alternatingFormInner (TangentSpace I y) 2 (φ.val y) (φ.val y) + 1) -
        r / (4 * √2) * (1 - ‖χ y‖ ^ 2) :=
    ((φ.isSmoothForm.contMDiff_sqrt_alternatingFormInner_add one_pos).of_le (by simp)).sub
      (contMDiff_const.mul (contMDiff_const.sub hs))
  have hle := hbound r hr _ _ hs hq (fun y ↦ sq_nonneg _) hχ₂ hint
    (fun y ↦ neg_mul_sub_mul_le_laplaceBeltrami_norm_sq (hcov.addOneForm_smulRightOneForm θ hJskew)
      (hPadj y) (hPP y) hr0 hχ (hW y))
    (fun y ↦ neg_laplaceBeltrami_add_mul_le_of_addOneForm_smulRightOneForm o hcov hcomp hcd hskew
      hcl hJskew hJJ hJc hJs hJp (hPadj y) (hPP y) hC_R hCᵥ hΛ (hRT y) (hR y) hr0 hχ hD hF (hζ y)
      (hdζ y) (hχ₂ y) (hW y) fun _ ↦ rfl) x
  have hmono : √(alternatingFormInner (TangentSpace I x) 2 (φ.val x) (φ.val x)) ≤
      √(alternatingFormInner (TangentSpace I x) 2 (φ.val x) (φ.val x) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  -- `P` is an orthogonal projection, so `1 - |χ|² ≤ 1 - |P χ|²`.
  have hw : 1 - ‖χ x‖ ^ 2 ≤ max (1 - ‖P x (χ x)‖ ^ 2) 0 := by
    refine le_max_of_le_left (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) _)
    exact LinearMap.IsSymmetricProjection.norm_apply_le (p := (P x).toLinearMap)
      ⟨LinearMap.ext (hPP x), hPadj x⟩ (χ x)
  have : 0 ≤ max (1 - ‖P x (χ x)‖ ^ 2) 0 := le_max_right _ _
  have hcoef : r / (4 * √2) + C * √r = r / (4 * √2) * (1 + 4 * √2 * C / √r) := by
    field_simp
    linear_combination 4 * √2 * C * Real.mul_self_sqrt hr0.le
  calc _ ≤ (r / (4 * √2) + C * √r) * (1 - ‖χ x‖ ^ 2) + C' := by linarith
    _ ≤ (r / (4 * √2) + C * √r) * max (1 - ‖P x (χ x)‖ ^ 2) 0 + C' := by gcongr
    _ ≤ _ := by
        rw [hcoef]
        gcongr
        · linarith
        · linarith [show 0 ≤ 4 * √2 * C by positivity]

end Global

end TauCeti.SeibergWitten
