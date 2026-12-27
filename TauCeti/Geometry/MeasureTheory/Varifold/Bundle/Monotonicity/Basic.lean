/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.MeasureTheory.Density
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation.Mass
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Distance.Extended
import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Monotonicity.Divergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Subdivision

/-!
# The monotonicity formula for varifolds on a Riemannian manifold

Let `V` be a `k`-varifold on a Riemannian manifold `M`, `x ∈ M`, `κ ∈ ℝ`, and let `ρ₀` be such that
the ball `B_ρ₀(x)` is a normal ball, the sectional curvatures at its points of the planes containing
the radial direction are at most `κ`, and `√κ ρ₀ ≤ π / 2`. This file proves that for
`σ ≤ ρ ≤ ρ₀`

`σ⁻ᵏ ‖V‖(B_σ(x)) ≤ ρ⁻ᵏ ‖V‖(B_ρ(x)) + ∫_σ^ρ t⁻ᵏ (‖δV‖(B_t(x)) + k √κ ‖V‖(B_t(x))) dt`,

and that `ρ ↦ e^{(Λ + k √κ) ρ} ρ⁻ᵏ ‖V‖(B_ρ(x))` is non-decreasing on `(0, ρ₀)` when
`‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for `0 < t < ρ₀`. Here `√κ = 0` for `κ ≤ 0`, so that under
nonpositive curvature the mass ratios of a stationary varifold are non-decreasing.

The manifold need not be connected. Its Riemannian distance is the extended distance `edist`, which
is infinite between different components, and `B_t(x)` is `Metric.eball x (ENNReal.ofReal t)`. The
distance from `x` enters the hypothesis on the curvature as `fun y ↦ (edist x y).toReal`, whose
gradient is the radial direction on the normal ball. In a metric space `Metric.eball_ofReal` turns
these balls into `Metric.ball x t`.

## Proof

Let `r` be the distance from `x`. The first variation is tested with `ψ(r) r ∇r`, where `ψ` is a
`C¹` approximation of `r ↦ ∫_{max(r, a)}^b t⁻ᵏ⁻¹ dt`, for `0 < a < b ≤ ρ₀`. By the lower bound
`div_S (r ∇r) ≥ k (1 - √κ r)` of `Varifold/Bundle/Monotonicity/Divergence.lean`, the divergence of
this field along a `k`-plane is at least `a⁻ᵏ 1_{r < a} - b⁻ᵏ 1_{r < b}` up to a curvature term.
This gives

`a⁻ᵏ ‖V‖(B_a(x)) ≤ b⁻ᵏ ‖V‖(B_b(x)) + (‖δV‖(B_b(x)) + k √κ ‖V‖(B_b(x))) ∫_a^b t⁻ᵏ dt`,

the statement with the integrand replaced by an upper bound. Summing over the intervals of finer and
finer subdivisions gives the integral inequality
(`TauCeti.intervalIntegral.le_add_integral_mul_of_forall_le`), and the exponential form follows by
Grönwall's inequality.

## Main results

* `TauCeti.grassmannBundle.monotonicity_inequality`: the integral inequality, in `[0, ∞]`, and
  `TauCeti.grassmannBundle.inv_pow_mul_weight_real_ball_le`, the same between real numbers.
* `TauCeti.grassmannBundle.monotoneOn_exp_mul_densityRatio`: the monotonicity of
  `e^{(Λ + k √κ) ρ} ‖V‖(B_ρ(x)) / (ω_k ρᵏ)`.
* `TauCeti.grassmannBundle.IsStationary.monotoneOn_exp_mul_densityRatio` and
  `TauCeti.grassmannBundle.IsStationary.monotoneOn_densityRatio`: the case of a stationary varifold,
  and of a stationary varifold where the radial sectional curvatures are nonpositive.

## References

* C. Scharrer, *Some geometric inequalities for varifolds on Riemannian manifolds based on
  monotonicity identities*, Ann. Global Anal. Geom. (2022), arXiv 2105.13211v2, Lemma 3.3 and
  Remark 3.4.
* L. Simon, *Lectures on Geometric Measure Theory*, §17 and §40.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Set
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

namespace TauCeti.grassmannBundle

/-! ### The radial profile -/

/-- `k ∫_c^d t⁻ᵏ⁻¹ dt = c⁻ᵏ - d⁻ᵏ`. -/
private theorem mul_integral_inv_pow_succ (k : ℕ) {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) :
    k * ∫ t in c..d, (t ^ (k + 1))⁻¹ = (c ^ k)⁻¹ - (d ^ k)⁻¹ := by
  have hpos {t : ℝ} (ht : t ∈ uIcc c d) : 0 < t :=
    hc.trans_le (by rw [uIcc_of_le hcd] at ht; exact ht.1)
  have hderiv (t : ℝ) (ht : t ∈ uIcc c d) :
      HasDerivAt (fun t : ℝ ↦ -(t ^ k)⁻¹) (k * (t ^ (k + 1))⁻¹) t := by
    have ht0 := (hpos ht).ne'
    convert ((hasDerivAt_pow k t).inv (pow_ne_zero k ht0)).neg using 1
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      field_simp
      ring
  have hcont : ContinuousOn (fun t : ℝ ↦ k * (t ^ (k + 1))⁻¹) (uIcc c d) :=
    continuousOn_const.mul ((continuousOn_pow _).inv₀ fun t ht ↦ pow_ne_zero _ (hpos ht).ne')
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

/-- A continuous approximation `g` of `t⁻ᵏ⁻¹ 1_{[a, b]}`, equal to `t⁻ᵏ⁻¹` on a slightly smaller
interval `[a₁, b₁]` and zero outside `[a, c]`, where `c < b`. -/
private theorem exists_profileDensity (k : ℕ) {a b η : ℝ} (ha : 0 < a) (hab : a < b) (hη : 0 < η) :
    ∃ (g : ℝ → ℝ) (a₁ b₁ c : ℝ), a < a₁ ∧ a₁ < b₁ ∧ b₁ < c ∧ c < b ∧
      (a ^ k)⁻¹ - η / 2 < (a₁ ^ k)⁻¹ ∧ (b₁ ^ k)⁻¹ < (b ^ k)⁻¹ + η / 2 ∧ Continuous g ∧
      (∀ t, 0 ≤ g t) ∧ (∀ t ≤ a, g t = 0) ∧ (∀ t ≥ c, g t = 0) ∧
      (∀ t ≥ a, g t ≤ (t ^ (k + 1))⁻¹) ∧ ∀ t ∈ Icc a₁ b₁, g t = (t ^ (k + 1))⁻¹ := by
  have hcont {t : ℝ} (ht : 0 < t) : ContinuousAt (fun t : ℝ ↦ (t ^ k)⁻¹) t :=
    (continuousAt_id.pow k).inv₀ (pow_ne_zero k ht.ne')
  obtain ⟨a₁, ha₁, haa₁, ha₁m⟩ := (((hcont ha).eventually
    (lt_mem_nhds (sub_lt_self _ (half_pos hη)))).filter_mono nhdsWithin_le_nhds |>.and
      (Ioo_mem_nhdsGT (show a < (a + b) / 2 by linarith))).exists
  obtain ⟨b₁, hb₁, hb₁m, hb₁b⟩ := (((hcont (ha.trans hab)).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hη)))).filter_mono nhdsWithin_le_nhds |>.and
      (Ioo_mem_nhdsLT (show (a + b) / 2 < b by linarith))).exists
  obtain ⟨c, hb₁c, hcb⟩ := exists_between hb₁b
  -- The cut-off `χ`, equal to `1` on `[a₁, b₁]` and supported in `[a, c]`.
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_Iic (a := a) |>.union (isClosed_Ici (a := c))) (isClosed_Icc (a := a₁) (b := b₁))
    (disjoint_left.2 fun t ht ht' ↦ ht.elim (fun h ↦ (haa₁.trans_le ht'.1).not_ge h)
      fun h ↦ (ht'.2.trans_lt hb₁c).not_ge h)
  have hmax (t : ℝ) : 0 < max t a := lt_max_of_lt_right ha
  refine ⟨fun t ↦ χ t * (max t a ^ (k + 1))⁻¹, a₁, b₁, c, haa₁, ha₁m.trans hb₁m, hb₁c, hcb, ha₁,
    hb₁, χ.continuous.mul (((continuous_id.max continuous_const).pow _).inv₀ fun t ↦
      pow_ne_zero _ (hmax t).ne'), fun t ↦ mul_nonneg (hχ t).1 (by have := hmax t; positivity),
    fun t ht ↦ by simp [hχ0 (Or.inl ht)], fun t ht ↦ by simp [hχ0 (Or.inr ht)], fun t ht ↦ ?_,
    fun t ht ↦ by simp [hχ1 ht, max_eq_left (haa₁.le.trans ht.1)]⟩
  have : 0 < t := ha.trans_le ht
  simp only [max_eq_left ht]
  exact mul_le_of_le_one_left (by positivity) (hχ t).2

/-- The profile `r ↦ ∫_r^c g`. -/
private def profile (g : ℝ → ℝ) (c r : ℝ) : ℝ := ∫ t in r..c, g t

section Profile

variable {k : ℕ} {g : ℝ → ℝ} {a b c r s : ℝ}

private theorem hasDerivAt_profile (hg : Continuous g) : HasDerivAt (profile g c) (-g r) r :=
  intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable r c)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private theorem contDiff_profile (hg : Continuous g) : ContDiff ℝ 1 (profile g c) := by
  refine contDiff_one_iff_deriv.2 ⟨fun r ↦ (hasDerivAt_profile hg).differentiableAt, ?_⟩
  rw [show deriv (profile g c) = fun r ↦ -g r from funext fun r ↦ (hasDerivAt_profile hg).deriv]
  exact hg.neg

private theorem profile_eq_zero (hgc : ∀ t ≥ c, g t = 0) (hr : c ≤ r) : profile g c r = 0 := by
  rw [profile, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦
    hgc t (by rw [uIcc_of_ge hr] at ht; exact ht.1)]
  simp

private theorem profile_eq_of_le (hg : Continuous g) (hga : ∀ t ≤ a, g t = 0) (hr : r ≤ a) :
    profile g c r = profile g c a := by
  rw [profile, profile, ← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable r a) (hg.intervalIntegrable a c),
    intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦
      hga t (by rw [uIcc_of_le hr] at ht; exact ht.2)]
  simp

private theorem profile_nonneg (hg0 : ∀ t, 0 ≤ g t) (hgc : ∀ t ≥ c, g t = 0) :
    0 ≤ profile g c r := by
  rcases le_total r c with hr | hr
  · exact intervalIntegral.integral_nonneg hr fun t _ ↦ hg0 t
  · exact (profile_eq_zero hgc hr).ge

/-- `r ∫_r^c g ≤ ∫_a^b t⁻ᵏ dt`, because `s g(t) ≤ t⁻ᵏ` for `s = max r a ≤ t`. -/
private theorem profile_mul_le (ha : 0 < a) (hac : a ≤ c) (hcb : c ≤ b) (hg : Continuous g)
    (hg0 : ∀ t, 0 ≤ g t) (hga : ∀ t ≤ a, g t = 0) (hgc : ∀ t ≥ c, g t = 0)
    (hgle : ∀ t ≥ a, g t ≤ (t ^ (k + 1))⁻¹) :
    profile g c r * r ≤ ∫ t in a..b, (t ^ k)⁻¹ := by
  have hab := hac.trans hcb
  have hwi : ContinuousOn (fun t : ℝ ↦ (t ^ k)⁻¹) (uIcc a b) := fun t ht ↦
    ((continuousAt_id.pow k).inv₀ (pow_ne_zero k (ha.trans_le
      (by rw [uIcc_of_le hab] at ht; exact ht.1)).ne')).continuousWithinAt
  have hw0 : ∀ t ∈ Icc a b, 0 ≤ (t ^ k)⁻¹ := fun t ht ↦ by
    have := ha.trans_le ht.1; positivity
  rcases le_total c r with hrc | hrc
  · rw [profile_eq_zero hgc hrc, zero_mul]
    exact intervalIntegral.integral_nonneg hab hw0
  set s := max r a
  have hs : a ≤ s := le_max_right _ _
  have hsc : s ≤ c := max_le hrc hac
  have hs0 : 0 < s := ha.trans_le hs
  have hψs : profile g c r = profile g c s := by
    rcases le_total r a with h | h
    · rw [profile_eq_of_le hg hga h, show s = a from max_eq_right h]
    · rw [show s = r from max_eq_left h]
  have hsub : uIcc s c ⊆ uIcc a b := by
    rw [uIcc_of_le hsc, uIcc_of_le hab]
    exact Icc_subset_Icc hs hcb
  calc profile g c r * r ≤ profile g c s * s := by
        rw [hψs]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (profile_nonneg hg0 hgc)
    _ = ∫ t in s..c, g t * s := by rw [profile, intervalIntegral.integral_mul_const]
    _ ≤ ∫ t in s..c, (t ^ k)⁻¹ := by
        refine intervalIntegral.integral_mono_on hsc ((hg.intervalIntegrable s c).mul_const s)
          (hwi.mono hsub).intervalIntegrable fun t ht ↦ ?_
        have ht0 : 0 < t := hs0.trans_le ht.1
        calc g t * s ≤ (t ^ (k + 1))⁻¹ * t :=
              mul_le_mul (hgle t (hs.trans ht.1)) ht.1 hs0.le (by positivity)
          _ = (t ^ k)⁻¹ := by rw [pow_succ]; field_simp
    _ ≤ ∫ t in a..b, (t ^ k)⁻¹ := by
        refine intervalIntegral.integral_mono_interval hs hsc hcb ?_ hwi.intervalIntegrable
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hw0 t (Ioc_subset_Icc_self ht)

/-- If `g` is `t⁻ᵏ⁻¹` on `[s, b]`, then `k ∫_r^c g ≥ s⁻ᵏ - b⁻ᵏ` for `r ≤ s`. -/
private theorem sub_le_mul_profile (hs : 0 < s) (hrs : r ≤ s) (hsb : s ≤ b) (hbc : b ≤ c)
    (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (hg1 : ∀ t ∈ Icc s b, g t = (t ^ (k + 1))⁻¹) :
    (s ^ k)⁻¹ - (b ^ k)⁻¹ ≤ k * profile g c r := by
  rw [← mul_integral_inv_pow_succ k hs hsb]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
  calc ∫ t in s..b, (t ^ (k + 1))⁻¹ = ∫ t in s..b, g t :=
        intervalIntegral.integral_congr fun t ht ↦
          (hg1 t (by rwa [uIcc_of_le hsb] at ht)).symm
    _ ≤ ∫ t in r..c, g t := intervalIntegral.integral_mono_interval hrs hsb hbc
        (ae_of_all _ hg0) (hg.intervalIntegrable r c)

end Profile

/-- A `C¹` approximation `ψ` of `r ↦ ∫_{max(r, a)}^b t⁻ᵏ⁻¹ dt`, for which `k ψ(r) + r ψ'(r)` is at
least `a⁻ᵏ - b⁻ᵏ - η` for `r ≤ a` and at least `- b⁻ᵏ - η` everywhere, and
`r ψ(r) ≤ ∫_a^b t⁻ᵏ dt`. -/
private theorem exists_radialProfile (k : ℕ) {a b η : ℝ} (ha : 0 < a) (hab : a < b) (hη : 0 < η) :
    ∃ (ψ : ℝ → ℝ) (c : ℝ), a < c ∧ c < b ∧ ContDiff ℝ 1 ψ ∧ (∀ r ≤ a, ψ r = ψ a) ∧
      (∀ r ≥ c, ψ r = 0) ∧ (∀ r, 0 ≤ ψ r) ∧ (∀ r, deriv ψ r ≤ 0) ∧
      (∀ r, ψ r * r ≤ ∫ t in a..b, (t ^ k)⁻¹) ∧
      (∀ r ≤ a, (a ^ k)⁻¹ - (b ^ k)⁻¹ - η ≤ k * ψ r + r * deriv ψ r) ∧
      ∀ r > a, -(b ^ k)⁻¹ - η ≤ k * ψ r + r * deriv ψ r := by
  obtain ⟨g, a₁, b₁, c, haa₁, hab₁, hb₁c, hcb, ha₁, hb₁, hg, hg0, hga, hgc, hgle, hg1⟩ :=
    exists_profileDensity k ha hab hη
  have hac : a < c := haa₁.trans (hab₁.trans hb₁c)
  have ha₁0 : 0 < a₁ := ha.trans haa₁
  have hd (r : ℝ) : deriv (profile g c) r = -g r := (hasDerivAt_profile hg).deriv
  have hlow {r s : ℝ} (hrs : r ≤ s) (hs : a₁ ≤ s) (hsb : s ≤ b₁) :
      (s ^ k)⁻¹ - (b₁ ^ k)⁻¹ ≤ k * profile g c r :=
    sub_le_mul_profile (ha₁0.trans_le hs) hrs hsb hb₁c.le hg hg0 fun t ht ↦
      hg1 t ⟨hs.trans ht.1, ht.2⟩
  refine ⟨profile g c, c, hac, hcb, contDiff_profile hg, fun r ↦ profile_eq_of_le hg hga,
    fun r ↦ profile_eq_zero hgc, fun r ↦ profile_nonneg hg0 hgc, fun r ↦ by simp [hd, hg0 r],
    fun r ↦ profile_mul_le ha hac.le hcb.le hg hg0 hga hgc hgle, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have := hlow (hr.trans haa₁.le) le_rfl hab₁.le
    rw [hd, hga r hr, neg_zero, mul_zero, add_zero]
    linarith
  · have hr0 : 0 < r := ha.trans hr
    have hrg : r * g r ≤ (r ^ k)⁻¹ := by
      calc r * g r ≤ r * (r ^ (k + 1))⁻¹ := mul_le_mul_of_nonneg_left (hgle r hr.le) hr0.le
        _ = (r ^ k)⁻¹ := by rw [pow_succ]; field_simp
    rw [hd, mul_neg]
    rcases le_total b₁ r with h | h
    · have h1 : (r ^ k)⁻¹ ≤ (b₁ ^ k)⁻¹ := by
        have := ha₁0.trans hab₁
        gcongr
      have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (profile_nonneg (r := r) hg0 hgc)
      linarith
    · rcases le_total a₁ r with h' | h'
      · linarith [hlow le_rfl h' h]
      · have h1 : (r ^ k)⁻¹ ≤ (a ^ k)⁻¹ := by gcongr
        linarith [hlow h' le_rfl hab₁.le]

/-! ### The test field -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {k : ℕ} {x : M} {U : Set (TangentSpace I x)} {ρ₀ κ a b c : ℝ} {ψ : ℝ → ℝ}

local notation "G" => grassmannBundle E (TangentSpace I : M → Type _)

omit [ChartedSpace H M] in
private theorem toReal_edist_lt {y : M} (hy : y ∈ eball x (.ofReal a)) : (edist x y).toReal < a :=
  ENNReal.toReal_lt_of_lt_ofReal (mem_eball'.1 hy)

omit [ChartedSpace H M] in
private theorem closedEBall_subset_eball_ofReal (hb : 0 < b) (hcb : c < b) :
    closedEBall x (.ofReal c) ⊆ eball x (.ofReal b) := fun _ hy ↦
  (mem_closedEBall.1 hy).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hb).2 hcb)

variable (I) in
/-- The radial test field `ψ(r) r ∇r = ½ ψ(r) ∇r²`, where `r` is the distance from `x`. It vanishes
at the points at infinite distance from `x`, near which `(edist x y).toReal` is zero. -/
private def radialField (ψ : ℝ → ℝ) (x : M) : (y : M) → TangentSpace I y :=
  (fun y ↦ ψ (edist x y).toReal / 2) • mgradient I fun y ↦ (edist x y).toReal ^ 2

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem radialField_eq_zero (hψc : ∀ r ≥ c, ψ r = 0) {y : M}
    (hy : y ∉ eball x (.ofReal c)) : radialField I ψ x y = 0 := by
  rw [mem_eball'] at hy
  rcases eq_or_ne (edist x y) ⊤ with htop | htop
  · have hopen : IsOpen (eball x ⊤)ᶜ := isClosed_eball_top.isOpen_compl
    have heq : (fun y ↦ (edist x y).toReal ^ 2) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds (by simp [edist_comm y, htop])] with z hz
      rw [mem_compl_iff, mem_eball', not_lt, top_le_iff] at hz
      simp [hz]
    simp [radialField, heq.mgradient_eq]
  · rw [ENNReal.lt_ofReal_iff_toReal_lt htop, not_lt] at hy
    simp [radialField, hψc _ hy]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem tsupport_radialField_subset (hψc : ∀ r ≥ c, ψ r = 0) :
    tsupport (α := E) (radialField I ψ x) ⊆ closedEBall x (.ofReal c) := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_closedEBall
  by_contra hyc
  exact hy (radialField_eq_zero hψc fun hy' ↦ hyc (eball_subset_closedEBall hy'))

section NormalBall

variable (h : IsNormalDomain I M x U) (hU : ball 0 ρ₀ ⊆ U)
include h hU

private theorem contMDiffAt_profile (hψ : ContDiff ℝ 1 ψ) (ha : 0 < a) (hψa : ∀ r ≤ a, ψ r = ψ a)
    {y : M} (hy : y ∈ eball x (.ofReal ρ₀)) :
    ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ ψ (edist x y).toReal / 2) y := by
  rcases eq_or_ne y x with rfl | hne
  · -- The profile is constant near the centre.
    refine (contMDiffAt_const (c := ψ a / 2)).congr_of_eventuallyEq ?_
    filter_upwards [eball_mem_nhds y (ENNReal.ofReal_pos.2 ha)] with z hz
    rw [hψa _ (toReal_edist_lt hz).le]
  · exact (hψ.div_const 2).contMDiff.contMDiffAt.comp y
      ((h.contMDiffAt_toReal_edist hU hy hne).of_le (by simp))

private theorem contMDiffAt_toReal_edist_sq {y : M} (hy : y ∈ eball x (.ofReal ρ₀)) :
    ContMDiffAt I 𝓘(ℝ) (1 + 1) (fun y ↦ (edist x y).toReal ^ 2) y :=
  ((h.contMDiffOn_toReal_edist_sq hU).contMDiffAt (isOpen_eball.mem_nhds hy)).of_le (by simp)

private theorem contMDiff_radialField (hψ : ContDiff ℝ 1 ψ) (ha : 0 < a) (hρ₀ : 0 < ρ₀)
    (hcρ : c < ρ₀) (hψa : ∀ r ≤ a, ψ r = ψ a) (hψc : ∀ r ≥ c, ψ r = 0) :
    ContMDiff I I.tangent 1 fun y ↦ (⟨y, radialField I ψ x y⟩ : TangentBundle I M) := by
  intro y
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  by_cases hy : y ∈ eball x (.ofReal ρ₀)
  · exact (contMDiffAt_profile h hU hψ ha hψa hy).smul_section
      (contMDiffAt_mgradient (contMDiffAt_toReal_edist_sq h hU hy))
  · -- Outside the closed ball of radius `c` the field vanishes on a neighbourhood.
    have hz : ContMDiffAt I I.tangent 1
        (fun y ↦ (⟨y, (0 : TangentSpace I y)⟩ : TangentBundle I M)) y :=
      (contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)) y
    refine hz.congr_of_eventuallyEq ?_
    have hyc : y ∉ closedEBall x (.ofReal c) := fun hy' ↦
      hy (closedEBall_subset_eball_ofReal hρ₀ hcρ hy')
    filter_upwards [isClosed_closedEBall.isOpen_compl.mem_nhds hyc] with z hz
    rw [radialField_eq_zero hψc fun hz' ↦ hz (eball_subset_closedEBall hz')]

private theorem norm_radialField_le {C : ℝ} (hC : 0 ≤ C) (hcρ : c < ρ₀)
    (hψc : ∀ r ≥ c, ψ r = 0) (hψ0 : ∀ r, 0 ≤ ψ r) (hψC : ∀ r, ψ r * r ≤ C) (y : M) :
    ‖radialField I ψ x y‖ ≤ C := by
  by_cases hy : y ∈ eball x (.ofReal ρ₀)
  · have hn := h.norm_mgradient_toReal_edist_sq hU hy
    calc ‖radialField I ψ x y‖ = ψ (edist x y).toReal / 2 * (2 * (edist x y).toReal) := by
          rw [radialField, Pi.smul_apply', norm_smul, hn,
            Real.norm_of_nonneg (div_nonneg (hψ0 _) zero_le_two)]
      _ = ψ (edist x y).toReal * (edist x y).toReal := by ring
      _ ≤ C := hψC _
  · rw [radialField_eq_zero hψc fun hy' ↦
      hy (eball_subset_eball (ENNReal.ofReal_le_ofReal hcρ.le) hy'), norm_zero]
    exact hC

/-- The derivative of the profile along the image of `∇r²` under a contraction `P` of the tangent
space, for instance the orthogonal projection to a plane, is at least `r ψ'(r)`. -/
private theorem mul_deriv_le_mvfderiv_profile (hψ : ContDiff ℝ 1 ψ) (hψ' : ∀ r, deriv ψ r ≤ 0)
    {q : M} (hq : q ∈ eball x (.ofReal ρ₀)) {P : TangentSpace I q →L[ℝ] TangentSpace I q}
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖) :
    (edist x q).toReal * deriv ψ (edist x q).toReal ≤
      mvfderiv I (fun y ↦ ψ (edist x y).toReal / 2) q
        (P (mgradient I (fun y ↦ (edist x y).toReal ^ 2) q)) := by
  rcases eq_or_ne q x with rfl | hne
  · have h0 : mgradient I (fun y ↦ (edist q y).toReal ^ 2) q = 0 :=
      norm_eq_zero.1 ((h.norm_mgradient_toReal_edist_sq hU hq).trans (by simp))
    rw [h0, map_zero, map_zero, edist_self, ENNReal.toReal_zero, zero_mul]
  have hd := (h.contMDiffAt_toReal_edist hU hq hne).mdifferentiableAt (by simp)
  have h2 : mgradient I (fun y ↦ (edist x y).toReal ^ 2) q =
      deriv (fun t : ℝ ↦ t ^ 2) (edist x q).toReal • mgradient I (fun y ↦ (edist x y).toReal) q :=
    mgradient_comp_deriv (differentiableAt_pow 2) hd
  have h1 : mgradient I (fun y ↦ ψ (edist x y).toReal / 2) q =
      (deriv ψ (edist x q).toReal / 2) • mgradient I (fun y ↦ (edist x y).toReal) q :=
    mgradient_comp_hasDerivAt (g := fun t ↦ ψ t / 2)
      ((hψ.differentiable one_ne_zero _).hasDerivAt.div_const 2) hd
  have hu : ‖mgradient I (fun y ↦ (edist x y).toReal) q‖ = 1 :=
    h.norm_mgradient_toReal_edist hU hq hne
  rw [← inner_mgradient, h1, h2, map_smul, real_inner_smul_left, real_inner_smul_right]
  generalize mgradient I (fun y ↦ (edist x y).toReal) q = u at hu ⊢
  have hPu : ⟪u, P u⟫_ℝ ≤ 1 := by
    calc ⟪u, P u⟫_ℝ ≤ ‖u‖ * ‖P u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * ‖u‖ := by gcongr; exact hP u
      _ = 1 := by rw [hu, mul_one]
  have hle : (edist x q).toReal * deriv ψ (edist x q).toReal ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (hψ' _)
  calc (edist x q).toReal * deriv ψ (edist x q).toReal
      ≤ (edist x q).toReal * deriv ψ (edist x q).toReal * ⟪u, P u⟫_ℝ := by
        simpa using mul_le_mul_of_nonpos_left hPu hle
    _ = _ := by simp; ring

variable (hK : ∀ q ∈ eball x (.ofReal ρ₀), q ≠ x → ∀ a : TangentSpace I q,
    LinearIndependent ℝ ![a, mgradient I (fun y ↦ (edist x y).toReal) q] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) q a
        (mgradient I (fun y ↦ (edist x y).toReal) q) ≤ κ)
  (hκρ : √κ * ρ₀ ≤ π / 2)
include hK hκρ

/-- The divergence of the test field along a `k`-plane is at least
`k ψ(r) + r ψ'(r) - k √κ C`, when `ψ(r) r ≤ C`. -/
private theorem le_tangentialDivergence_radialField {C : ℝ} (hψ : ContDiff ℝ 1 ψ) (ha : 0 < a)
    (hψa : ∀ r ≤ a, ψ r = ψ a) (hψ0 : ∀ r, 0 ≤ ψ r) (hψ' : ∀ r, deriv ψ r ≤ 0)
    (hψC : ∀ r, ψ r * r ≤ C) {p : G k}
    (hp : proj p ∈ eball x (.ofReal ρ₀)) :
    k * ψ (edist x (proj p)).toReal +
        (edist x (proj p)).toReal * deriv ψ (edist x (proj p)).toReal - k * √κ * C ≤
      tangentialDivergence I (radialField I ψ x) p := by
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have hd := contMDiffAt_toReal_edist_sq h hU hp
  have hdiv := mul_one_sub_le_tangentialDivergence_mgradient_toReal_edist_sq h hU hK hp
    ((mul_le_mul_of_nonneg_left (toReal_edist_lt hp).le (Real.sqrt_nonneg κ)).trans hκρ)
  have hder := mul_deriv_le_mvfderiv_profile h hU hψ hψ' (q := p.val.proj)
    (by rwa [← proj_apply]) (P := p.val.snd)
    (ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.1
      (Euclidean.grassmannian.isStarProjection (mem_grassmannBundle.mp p.property))).norm_apply_le
  rw [radialField, tangentialDivergence_smul_function I p
    ((contMDiffAt_profile h hU hψ ha hψa hp).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_mgradient hd).mdifferentiableAt one_ne_zero)]
  rw [proj_apply] at hdiv ⊢
  have h1 := mul_le_mul_of_nonneg_left hdiv
    (div_nonneg (hψ0 (edist x p.val.proj).toReal) zero_le_two)
  have h2 := mul_le_mul_of_nonneg_left (hψC (edist x p.val.proj).toReal)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Real.sqrt_nonneg κ))
  linarith

/-- The divergence of the test field along a `k`-plane is at least `a⁻ᵏ 1_{r < a}` minus
`(b⁻ᵏ + η + k √κ C) 1_{r < b}`. -/
private theorem indicator_sub_indicator_le_tangentialDivergence_radialField {C η : ℝ}
    (hψ : ContDiff ℝ 1 ψ) (ha : 0 < a) (hab : a < b) (hcb : c < b) (hb : b ≤ ρ₀)
    (hψa : ∀ r ≤ a, ψ r = ψ a) (hψc : ∀ r ≥ c, ψ r = 0) (hψ0 : ∀ r, 0 ≤ ψ r)
    (hψ' : ∀ r, deriv ψ r ≤ 0) (hψC : ∀ r, ψ r * r ≤ C)
    (hlow : ∀ r ≤ a, (a ^ k)⁻¹ - (b ^ k)⁻¹ - η ≤ k * ψ r + r * deriv ψ r)
    (hlow' : ∀ r > a, -(b ^ k)⁻¹ - η ≤ k * ψ r + r * deriv ψ r) (p : G k) :
    (proj ⁻¹' eball x (.ofReal a)).indicator (fun _ ↦ (a ^ k)⁻¹) p -
      (proj ⁻¹' eball x (.ofReal b)).indicator (fun _ ↦ (b ^ k)⁻¹ + η + k * √κ * C) p ≤
        tangentialDivergence I (radialField I ψ x) p := by
  have hsub {s t : ℝ} (hst : s ≤ t) : (proj ⁻¹' eball x (.ofReal s) : Set (G k)) ⊆
      proj ⁻¹' eball x (.ofReal t) :=
    preimage_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal hst))
  by_cases hpb : p ∈ (proj ⁻¹' eball x (.ofReal b) : Set (G k))
  · have hdiv := le_tangentialDivergence_radialField h hU hK hκρ hψ ha hψa hψ0 hψ' hψC (p := p)
      (hsub hb hpb)
    rw [indicator_of_mem hpb]
    by_cases hpa : p ∈ (proj ⁻¹' eball x (.ofReal a) : Set (G k))
    · rw [indicator_of_mem hpa]
      linarith [hlow _ (toReal_edist_lt hpa).le]
    · rw [indicator_of_notMem hpa]
      rw [mem_preimage, mem_eball', ENNReal.lt_ofReal_iff_toReal_lt (mem_eball'.1 hpb).ne_top,
        not_lt] at hpa
      rcases hpa.eq_or_lt with h' | h'
      · have h1 := hlow _ h'.ge
        have : 0 < (a ^ k)⁻¹ := by positivity
        linarith
      · linarith [hlow' _ h']
  · rw [indicator_of_notMem (notMem_subset (hsub hab.le) hpb), indicator_of_notMem hpb, sub_zero,
      tangentialDivergence_eq_zero_of_notMem_tsupport I p fun hp ↦
        hpb (closedEBall_subset_eball_ofReal (ha.trans hab) hcb
          (tsupport_radialField_subset hψc hp))]

variable [MeasurableSpace M] [BorelSpace M]
  {V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)}

/-- The inequality on one interval, up to `η ‖V‖(B_b)`. -/
private theorem inv_pow_mul_weight_real_ball_le_add_mul_add [IsFiniteMeasureOnCompacts V] {η : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hab : a < b) (hb : b ≤ ρ₀) (hm : weight V (eball x (.ofReal b)) ≠ ⊤)
    (hδ : firstVariationMass I V (eball x (.ofReal b)) ≠ ⊤) :
    (a ^ k)⁻¹ * (weight V).real (eball x (.ofReal a)) ≤
      ((b ^ k)⁻¹ + η + k * √κ * ∫ t in a..b, (t ^ k)⁻¹) * (weight V).real (eball x (.ofReal b)) +
        (∫ t in a..b, (t ^ k)⁻¹) * (firstVariationMass I V (eball x (.ofReal b))).toReal := by
  set C := ∫ t in a..b, (t ^ k)⁻¹
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hab.le fun t ht ↦ by
    have := ha.trans_le ht.1; positivity
  obtain ⟨ψ, c, -, hcb, hψ, hψa, hψc, hψ0, hψ', hψC, hlow, hlow'⟩ :=
    exists_radialProfile k ha hab hη
  have hb0 := ha.trans hab
  have hcρ := hcb.trans_le hb
  have hX := contMDiff_radialField h hU hψ ha (hb0.trans_le hb) hcρ hψa hψc
  have hsupp := tsupport_radialField_subset (I := I) (x := x) hψc
  have hXc : HasCompactSupport (β := E) (radialField I ψ x) :=
    (h.isCompact_closedEBall ((closedBall_subset_ball hcρ).trans hU)).of_isClosed_subset
      (isClosed_tsupport _) hsupp
  have hupper := abs_firstVariation_le_mul_firstVariationMass (V := V) hδ hX hXc
    (hsupp.trans (closedEBall_subset_eball_ofReal hb0 hcb)) (c := C.toNNReal)
    (by simpa only [Real.coe_toNNReal C hC] using norm_radialField_le h hU hC hcρ hψc hψ0 hψC)
  have hB (t : ℝ) : MeasurableSet (proj ⁻¹' eball x (.ofReal t) : Set (G k)) :=
    measurable_proj measurableSet_eball
  have hVB (t : ℝ) : V.real (proj ⁻¹' eball x (.ofReal t)) =
      (weight V).real (eball x (.ofReal t)) := by
    rw [measureReal_def, measureReal_def, weight_apply measurableSet_eball]
  have hint {t : ℝ} (ht : t ≤ b) (u : ℝ) :
      Integrable ((proj ⁻¹' eball x (.ofReal t)).indicator fun _ ↦ u) V := by
    refine (integrable_indicator_iff (hB t)).2 (integrableOn_const ?_)
    rw [← weight_apply measurableSet_eball]
    exact ne_top_of_le_ne_top hm (measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal ht)))
  have hlower := integral_mono ((hint hab.le (a ^ k)⁻¹).sub
    (hint le_rfl ((b ^ k)⁻¹ + η + k * √κ * C))) (integrable_tangentialDivergence I V hX hXc)
      (indicator_sub_indicator_le_tangentialDivergence_radialField h hU hK hκρ hψ ha hab hcb hb
        hψa hψc hψ0 hψ' hψC hlow hlow')
  rw [integral_sub' (hint hab.le _) (hint le_rfl _), integral_indicator_const _ (hB a),
    integral_indicator_const _ (hB b), hVB, hVB, smul_eq_mul, smul_eq_mul,
    ← firstVariation_def] at hlower
  have := hlower.trans ((le_abs_self _).trans hupper)
  rw [Real.coe_toNNReal C hC] at this
  linarith

/-- **The inequality on one interval.** For `0 < a < b ≤ ρ₀`,
`a⁻ᵏ ‖V‖(B_a) ≤ b⁻ᵏ ‖V‖(B_b) + (‖δV‖(B_b) + k √κ ‖V‖(B_b)) ∫_a^b t⁻ᵏ dt`. -/
private theorem inv_pow_mul_weight_real_ball_le_add_mul (ha : 0 < a) (hab : a < b) (hb : b ≤ ρ₀)
    (hm : weight V (eball x (.ofReal b)) ≠ ⊤)
    (hδ : firstVariationMass I V (eball x (.ofReal b)) ≠ ⊤) :
    (a ^ k)⁻¹ * (weight V).real (eball x (.ofReal a)) ≤
      (b ^ k)⁻¹ * (weight V).real (eball x (.ofReal b)) +
        ((firstVariationMass I V (eball x (.ofReal b))).toReal +
          k * √κ * (weight V).real (eball x (.ofReal b))) * ∫ t in a..b, (t ^ k)⁻¹ := by
  -- Replace `V` by its part over `B_b`, which is a finite measure.
  let V' := V.restrict (proj ⁻¹' eball x (.ofReal b))
  have : IsFiniteMeasure V' := ⟨by
    rw [Measure.restrict_apply_univ, ← weight_apply measurableSet_eball]; exact hm.lt_top⟩
  have hw {t : ℝ} (ht : t ≤ b) :
      weight V' (eball x (.ofReal t)) = weight V (eball x (.ofReal t)) := by
    rw [weight_restrict measurableSet_eball, Measure.restrict_apply measurableSet_eball,
      inter_eq_left.2 (eball_subset_eball (ENNReal.ofReal_le_ofReal ht))]
  have hf : firstVariationMass I V' (eball x (.ofReal b)) =
      firstVariationMass I V (eball x (.ofReal b)) :=
    firstVariationMass_restrict V Subset.rfl
  rw [← hf] at hδ ⊢
  rw [← hw le_rfl] at hm
  simp only [measureReal_def, ← hw hab.le, ← hw le_rfl]
  simp only [← measureReal_def]
  set C := ∫ t in a..b, (t ^ k)⁻¹
  have hlim : Tendsto (fun η : ℝ ↦
      ((b ^ k)⁻¹ + η + k * √κ * C) * (weight V').real (eball x (.ofReal b)) +
      C * (firstVariationMass I V' (eball x (.ofReal b))).toReal) (𝓝[>] 0)
      (𝓝 (((b ^ k)⁻¹ + 0 + k * √κ * C) * (weight V').real (eball x (.ofReal b)) +
        C * (firstVariationMass I V' (eball x (.ofReal b))).toReal)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun η hη ↦
    inv_pow_mul_weight_real_ball_le_add_mul_add h hU hK hκρ hη ha hab hb hm hδ)).trans_eq ?_
  ring

/-! ### The monotonicity formula -/

/-- **The Riemannian monotonicity inequality**, between real numbers. Under the hypotheses of
`TauCeti.grassmannBundle.monotonicity_inequality`, if the mass and the total first variation of
`B_ρ(x)` are finite, for instance if `ρ < ρ₀` and `V` is finite on compact sets with locally bounded
first variation, then

`σ⁻ᵏ ‖V‖(B_σ(x)) ≤ ρ⁻ᵏ ‖V‖(B_ρ(x)) + ∫_σ^ρ t⁻ᵏ (‖δV‖(B_t(x)) + k √κ ‖V‖(B_t(x))) dt`. -/
theorem inv_pow_mul_weight_real_ball_le {σ ρ : ℝ} (hσρ : σ ≤ ρ) (hρ : ρ ≤ ρ₀)
    (hm : weight V (eball x (.ofReal ρ)) ≠ ⊤)
    (hδ : firstVariationMass I V (eball x (.ofReal ρ)) ≠ ⊤) :
    (σ ^ k)⁻¹ * (weight V).real (eball x (.ofReal σ)) ≤
      (ρ ^ k)⁻¹ * (weight V).real (eball x (.ofReal ρ)) +
        ∫ t in σ..ρ, (t ^ k)⁻¹ * ((firstVariationMass I V (eball x (.ofReal t))).toReal +
          k * √κ * (weight V).real (eball x (.ofReal t))) := by
  have hempty {t : ℝ} (ht : t ≤ 0) : eball x (.ofReal t) = ∅ := by
    rw [ENNReal.ofReal_of_nonpos ht, eball_zero]
  rcases le_or_gt σ 0 with hσ | hσ
  · -- The left-hand side is zero, and the right-hand side is nonnegative.
    have h1 (t : ℝ) : 0 ≤ (t ^ k)⁻¹ * (weight V).real (eball x (.ofReal t)) := by
      rcases le_or_gt t 0 with ht | ht
      · simp [hempty ht]
      · positivity
    have h2 (t : ℝ) : 0 ≤ (t ^ k)⁻¹ * ((firstVariationMass I V (eball x (.ofReal t))).toReal +
        k * √κ * (weight V).real (eball x (.ofReal t))) := by
      rcases le_or_gt t 0 with ht | ht
      · simp [hempty ht]
      · positivity
    rw [hempty hσ, measureReal_empty, mul_zero]
    exact add_nonneg (h1 ρ) (intervalIntegral.integral_nonneg hσρ fun t _ ↦ h2 t)
  have hδ' {t : ℝ} (ht : t ≤ ρ) : firstVariationMass I V (eball x (.ofReal t)) ≠ ⊤ :=
    ne_top_of_le_ne_top hδ
      (firstVariationMass_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal ht)))
  have hw {t : ℝ} (ht : t ≤ ρ) : weight V (eball x (.ofReal t)) ≠ ⊤ :=
    ne_top_of_le_ne_top hm (measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal ht)))
  simp_rw [mul_comm (_ ^ k : ℝ)⁻¹ (_ + _)]
  refine intervalIntegral.le_add_integral_mul_of_forall_le
    (f := fun t ↦ (t ^ k)⁻¹ * (weight V).real (eball x (.ofReal t))) (w := fun t ↦ (t ^ k)⁻¹)
    (A := fun t ↦ (firstVariationMass I V (eball x (.ofReal t))).toReal +
      k * √κ * (weight V).real (eball x (.ofReal t))) hσρ (fun s _ t ht hst ↦ ?_)
    (ContinuousOn.intervalIntegrable_of_Icc hσρ
      ((continuousOn_pow k).inv₀ fun t ht ↦ pow_ne_zero k (hσ.trans_le ht.1).ne'))
    fun s hs t ht hst ↦ inv_pow_mul_weight_real_ball_le_add_mul h hU hK hκρ (hσ.trans_le hs.1) hst
      (ht.2.trans hρ) (hw ht.2) (hδ' ht.2)
  have h1 := ENNReal.toReal_mono (hδ' ht.2)
    (firstVariationMass_mono (I := I) (V := V)
      (eball_subset_eball (x := x) (ENNReal.ofReal_le_ofReal hst)))
  have h2 : (weight V).real (eball x (.ofReal s)) ≤ (weight V).real (eball x (.ofReal t)) :=
    measureReal_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal hst)) (hw ht.2)
  dsimp only
  gcongr

omit h hU hK hκρ [IsRiemannianManifold I M] [I.Boundaryless] [BorelSpace M] in
/-- The integral between real numbers is at most the lower integral. -/
private theorem ofReal_integral_le_lintegral {σ s : ℝ} (hσ : 0 < σ) (hs : σ ≤ s)
    (hm : weight V (eball x (.ofReal s)) ≠ ⊤)
    (hδ : firstVariationMass I V (eball x (.ofReal s)) ≠ ⊤) :
    ENNReal.ofReal (∫ t in σ..s, (t ^ k)⁻¹ *
      ((firstVariationMass I V (eball x (.ofReal t))).toReal +
      k * √κ * (weight V).real (eball x (.ofReal t)))) ≤
      ∫⁻ t in Ioc σ s, ENNReal.ofReal (t ^ k)⁻¹ * (firstVariationMass I V (eball x (.ofReal t)) +
        ENNReal.ofReal (k * √κ) * weight V (eball x (.ofReal t))) := by
  rw [intervalIntegral.integral_of_le hs]
  set F : ℝ → ℝ := fun t ↦ (t ^ k)⁻¹ * ((firstVariationMass I V (eball x (.ofReal t))).toReal +
    k * √κ * (weight V).real (eball x (.ofReal t)))
  by_cases hFi : Integrable F (volume.restrict (Ioc σ s))
  swap
  · simp [integral_undef hFi]
  have hF0 : 0 ≤ᵐ[volume.restrict (Ioc σ s)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have := hσ.trans ht.1
    simp only [F, Pi.zero_apply]
    positivity
  rw [ofReal_integral_eq_lintegral_ofReal hFi hF0]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ le_of_eq ?_
  have ht0 := hσ.trans ht.1
  have hδt : firstVariationMass I V (eball x (.ofReal t)) ≠ ⊤ :=
    ne_top_of_le_ne_top hδ
      (firstVariationMass_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal ht.2)))
  have hwt : weight V (eball x (.ofReal t)) ≠ ⊤ :=
    ne_top_of_le_ne_top hm (measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal ht.2)))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg
    (by positivity), ENNReal.ofReal_toReal hδt, ENNReal.ofReal_mul (by positivity),
    ofReal_measureReal hwt]

omit h hU hK hκρ [IsRiemannianManifold I M] [I.Boundaryless] [BorelSpace M] in
/-- If `‖δV‖(B_s) = ∞` for some `σ < s < ρ`, the integral over `(σ, ρ)` is infinite. -/
private theorem lintegral_eq_top_of_firstVariationMass_eq_top {σ s ρ : ℝ} (hσ : 0 < σ)
    (hs : s ∈ Ioo σ ρ) (hs' : firstVariationMass I V (eball x (.ofReal s)) = ⊤) :
    ∫⁻ t in Ioo σ ρ, ENNReal.ofReal (t ^ k)⁻¹ * (firstVariationMass I V (eball x (.ofReal t)) +
      ENNReal.ofReal (k * √κ) * weight V (eball x (.ofReal t))) = ⊤ := by
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Ioo s ρ, ⊤ := by
        rw [setLIntegral_const, Real.volume_Ioo, ENNReal.top_mul (by simp [hs.2])]
    _ ≤ ∫⁻ t in Ioo s ρ, ENNReal.ofReal (t ^ k)⁻¹ * (firstVariationMass I V (eball x (.ofReal t)) +
          ENNReal.ofReal (k * √κ) * weight V (eball x (.ofReal t))) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        have ht0 : 0 < t := hσ.trans (hs.1.trans ht.1)
        have : firstVariationMass I V (eball x (.ofReal t)) = ⊤ :=
          top_unique (hs' ▸ firstVariationMass_mono
            (eball_subset_eball (ENNReal.ofReal_le_ofReal ht.1.le)))
        rw [this, top_add, ENNReal.mul_top (by simpa using pow_pos ht0 k)]
    _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo_left hs.1.le)

/-- **The Riemannian monotonicity inequality.** Let the ball `B_ρ₀(x)` be a normal ball (the tangent
ball of radius `ρ₀` lies in a normal domain), let the sectional curvatures at its points of the
planes containing the radial direction be at most `κ`, and let `√κ ρ₀ ≤ π / 2`, which holds for
every `ρ₀` if `κ ≤ 0`. Then for every `k`-varifold `V` and `σ ≤ ρ ≤ ρ₀`

`σ⁻ᵏ ‖V‖(B_σ(x)) ≤ ρ⁻ᵏ ‖V‖(B_ρ(x)) + ∫_σ^ρ t⁻ᵏ (‖δV‖(B_t(x)) + k √κ ‖V‖(B_t(x))) dt`.

If `V` does not have locally bounded first variation, the right-hand side may be infinite. -/
theorem monotonicity_inequality {σ ρ : ℝ} (hσρ : σ ≤ ρ) (hρ : ρ ≤ ρ₀) :
    ENNReal.ofReal (σ ^ k)⁻¹ * weight V (eball x (.ofReal σ)) ≤
      ENNReal.ofReal (ρ ^ k)⁻¹ * weight V (eball x (.ofReal ρ)) +
        ∫⁻ t in Ioo σ ρ, ENNReal.ofReal (t ^ k)⁻¹ *
          (firstVariationMass I V (eball x (.ofReal t)) +
            ENNReal.ofReal (k * √κ) * weight V (eball x (.ofReal t))) := by
  rcases le_or_gt σ 0 with hσ | hσ
  · simp [ENNReal.ofReal_of_nonpos hσ]
  rcases hσρ.eq_or_lt with rfl | hσρ
  · exact le_self_add
  have hρ0 := hσ.trans hσρ
  have hρk : ENNReal.ofReal (ρ ^ k)⁻¹ ≠ 0 := by simpa using pow_pos hρ0 k
  rcases eq_or_ne (weight V (eball x (.ofReal ρ))) ⊤ with hm | hm
  · simp [hm, ENNReal.mul_top hρk]
  by_cases hfin : ∃ s ∈ Ioo σ ρ, firstVariationMass I V (eball x (.ofReal s)) = ⊤
  · obtain ⟨s, hs, hs'⟩ := hfin
    rw [lintegral_eq_top_of_firstVariationMass_eq_top hσ hs hs', add_top]
    exact le_top
  push Not at hfin
  set J := ∫⁻ t in Ioo σ ρ, ENNReal.ofReal (t ^ k)⁻¹ *
    (firstVariationMass I V (eball x (.ofReal t)) +
      ENNReal.ofReal (k * √κ) * weight V (eball x (.ofReal t)))
  have hw {t : ℝ} (ht : t ≤ ρ) : weight V (eball x (.ofReal t)) ≠ ⊤ :=
    ne_top_of_le_ne_top hm (measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal ht)))
  -- Apply the inequality between real numbers on `[σ, s]` and let `s` increase to `ρ`.
  have key (s : ℝ) (hs : s ∈ Ioo σ ρ) : ENNReal.ofReal (σ ^ k)⁻¹ * weight V (eball x (.ofReal σ)) ≤
      ENNReal.ofReal (s ^ k)⁻¹ * weight V (eball x (.ofReal ρ)) + J := by
    have hs0 := hσ.trans hs.1
    rw [← ofReal_measureReal (hw hσρ.le), ← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_le_ofReal (inv_pow_mul_weight_real_ball_le h hU hK hκρ (V := V) hs.1.le
      (hs.2.le.trans hρ) (hw hs.2.le) (hfin s hs))).trans (ENNReal.ofReal_add_le.trans ?_)
    rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal (hw hs.2.le)]
    gcongr
    · exact hs.2.le
    · exact (ofReal_integral_le_lintegral hσ hs.1.le (hw hs.2.le) (hfin s hs)).trans
        (lintegral_mono_set (Ioc_subset_Ioo_right hs.2))
  have hlim : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (s ^ k)⁻¹ * weight V (eball x (.ofReal ρ)) + J)
      (𝓝[<] ρ) (𝓝 (ENNReal.ofReal (ρ ^ k)⁻¹ * weight V (eball x (.ofReal ρ)) + J)) := by
    have hc : ContinuousAt (fun s : ℝ ↦ (s ^ k)⁻¹) ρ :=
      (continuousAt_id.pow k).inv₀ (pow_ne_zero k hρ0.ne')
    exact ((ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hc.tendsto)
      (Or.inr hm)).add_const J).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsLT hσρ) key)

section Exponential

variable {Λ : ℝ≥0}

/-- The monotonicity of the exponentially weighted mass ratio, between real numbers. -/
private theorem exp_mul_inv_pow_mul_weight_real_ball_le (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ ρ₀)
    (hm : weight V (eball x (.ofReal b)) ≠ ⊤)
    (hδ : ∀ t ∈ Icc a b, firstVariationMass I V (eball x (.ofReal t)) ≤
      Λ * weight V (eball x (.ofReal t))) :
    Real.exp ((Λ + k * √κ) * a) * ((a ^ k)⁻¹ * (weight V).real (eball x (.ofReal a))) ≤
      Real.exp ((Λ + k * √κ) * b) * ((b ^ k)⁻¹ * (weight V).real (eball x (.ofReal b))) := by
  set L : ℝ := Λ + k * √κ
  set f : ℝ → ℝ := fun ρ ↦ (ρ ^ k)⁻¹ * (weight V).real (eball x (.ofReal ρ))
  have hw {t : ℝ} (ht : t ≤ b) : weight V (eball x (.ofReal t)) ≠ ⊤ :=
    ne_top_of_le_ne_top hm (measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal ht)))
  have hδb : firstVariationMass I V (eball x (.ofReal b)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hm) (hδ b ⟨hab, le_rfl⟩)
  have hint {A : ℝ → ℝ} (hA : MonotoneOn A (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b) :
      IntervalIntegrable (fun t ↦ (t ^ k)⁻¹ * A t) volume s b := by
    have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
    have hc : ContinuousOn (fun t : ℝ ↦ (t ^ k)⁻¹) (Icc s b) :=
      (continuousOn_pow k).inv₀ fun t ht ↦ pow_ne_zero k (ha.trans_le (hsub ht).1).ne'
    simpa only [mul_comm] using (hA.mono (by rwa [uIcc_of_le hs.2])).intervalIntegrable_mul
      (hc.intervalIntegrable_of_Icc hs.2)
  have hwmono : MonotoneOn (fun t ↦ (weight V).real (eball x (.ofReal t))) (Icc a b) :=
    fun s _ t ht hst ↦
      measureReal_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal hst)) (hw ht.2)
  have hδmono : MonotoneOn
      (fun t ↦ (firstVariationMass I V (eball x (.ofReal t))).toReal) (Icc a b) :=
    fun s _ t ht hst ↦ ENNReal.toReal_mono (ne_top_of_le_ne_top hδb
      (firstVariationMass_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal ht.2))))
        (firstVariationMass_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal hst)))
  have hwmono' : MonotoneOn (fun t ↦ k * √κ * (weight V).real (eball x (.ofReal t))) (Icc a b) :=
    fun s hs t ht hst ↦ mul_le_mul_of_nonneg_left (hwmono hs ht hst) (by positivity)
  have hstep (s : ℝ) (hs : s ∈ Icc a b) : f s ≤ f b + ∫ t in s..b, L * f t := by
    refine (inv_pow_mul_weight_real_ball_le h hU hK hκρ hs.2 hb hm hδb).trans
      (add_le_add_right (intervalIntegral.integral_mono_on hs.2
        (hint (hδmono.add hwmono') hs) ((hint hwmono hs).const_mul L)
          fun t ht ↦ ?_) _)
    have ht0 : 0 < t := ha.trans_le (hs.1.trans ht.1)
    calc (t ^ k)⁻¹ * ((firstVariationMass I V (eball x (.ofReal t))).toReal +
          k * √κ * (weight V).real (eball x (.ofReal t)))
        ≤ (t ^ k)⁻¹ * (Λ * (weight V).real (eball x (.ofReal t)) +
            k * √κ * (weight V).real (eball x (.ofReal t))) := by
          gcongr
          simpa [measureReal_def] using ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.coe_ne_top (hw ht.2)) (hδ t ⟨hs.1.trans ht.1, ht.2⟩)
      _ = L * f t := by simp only [L, f]; ring
  have ha' : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hgr := le_mul_exp_integral_of_le_add_integral_mul_rev (u := f) (β := fun _ ↦ L)
    (integrableOn_const measure_Icc_lt_top.ne) (.of_forall fun _ ↦ by positivity)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 ((hint hwmono ha').const_mul L))
    (ae_restrict_of_forall_mem measurableSet_Icc hstep) ha' (hstep a ha')
  rw [intervalIntegral.integral_const, smul_eq_mul] at hgr
  calc Real.exp (L * a) * f a ≤ Real.exp (L * a) * (f b * Real.exp ((b - a) * L)) := by gcongr
    _ = Real.exp (L * b) * f b := by
        rw [mul_left_comm, ← Real.exp_add, mul_comm]
        congr 2
        ring

/-- **Monotonicity of the density ratio.** Under the hypotheses of
`TauCeti.grassmannBundle.monotonicity_inequality`, if `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for
`0 < t < ρ₀`, then `ρ ↦ e^{(Λ + k √κ) ρ} ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` is non-decreasing on
`(0, ρ₀)`. -/
theorem monotoneOn_exp_mul_densityRatio
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass I V (eball x (.ofReal t)) ≤
      Λ * weight V (eball x (.ofReal t))) :
    MonotoneOn (fun ρ ↦ ENNReal.ofReal (Real.exp ((Λ + k * √κ) * ρ)) *
      (weight V).densityRatio k x ρ) (Ioo 0 ρ₀) := by
  have heq {s : ℝ} (hs : 0 < s) (hw : weight V (eball x (.ofReal s)) ≠ ⊤) :
      ENNReal.ofReal (Real.exp ((Λ + k * √κ) * s)) * (weight V).densityRatio k x s =
        ENNReal.ofReal (Real.exp ((Λ + k * √κ) * s) *
          ((s ^ k)⁻¹ * (weight V).real (eball x (.ofReal s)))) / unitBallVolume k := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (by positivity),
      ofReal_measureReal hw, ENNReal.ofReal_inv_of_pos (pow_pos hs k), ENNReal.ofReal_pow hs.le,
      Measure.densityRatio_def]
    simp only [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (unitBallVolume_ne_zero k))
      (Or.inl (unitBallVolume_ne_top k))]
    ring
  intro a ha b hb hab
  dsimp only
  rcases eq_or_ne (weight V (eball x (.ofReal b))) ⊤ with hm | hm
  · -- The right-hand side is infinite.
    rw [Measure.densityRatio_def (weight V) k x b, hm, ENNReal.top_div_of_ne_top
      (ENNReal.mul_ne_top (unitBallVolume_ne_top k) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)),
      ENNReal.mul_top (by simp [Real.exp_pos])]
    exact le_top
  rw [heq ha.1 (ne_top_of_le_ne_top hm (measure_mono
    (eball_subset_eball (ENNReal.ofReal_le_ofReal hab)))), heq hb.1 hm]
  exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
    (exp_mul_inv_pow_mul_weight_real_ball_le h hU hK hκρ ha.1 hab hb.2.le hm fun t ht ↦
      hδ t ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩)) _

/-- **Monotonicity for stationary varifolds.** Under the hypotheses of
`TauCeti.grassmannBundle.monotonicity_inequality`, if `V` is stationary, then
`ρ ↦ e^{k √κ ρ} ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` is non-decreasing on `(0, ρ₀)`. -/
theorem IsStationary.monotoneOn_exp_mul_densityRatio (hV : IsStationary I V) :
    MonotoneOn (fun ρ ↦ ENNReal.ofReal (Real.exp (k * √κ * ρ)) *
      (weight V).densityRatio k x ρ) (Ioo 0 ρ₀) := by
  simpa using grassmannBundle.monotoneOn_exp_mul_densityRatio h hU hK hκρ (V := V) (Λ := 0)
    fun t _ ↦ by simp [hV.firstVariationMass_eq_zero]

omit hK hκρ in
/-- **Monotonicity for stationary varifolds under nonpositive curvature.** If the radial sectional
curvatures on the normal ball `B_ρ₀(x)` are nonpositive and `V` is stationary, then the mass ratio
`ρ ↦ ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` is non-decreasing on `(0, ρ₀)`, as in Euclidean space. -/
theorem IsStationary.monotoneOn_densityRatio
    (hK : ∀ q ∈ eball x (.ofReal ρ₀), q ≠ x → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun y ↦ (edist x y).toReal) q] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) q
          a (mgradient I (fun y ↦ (edist x y).toReal) q) ≤ 0)
    (hV : IsStationary I V) :
    MonotoneOn (fun ρ ↦ (weight V).densityRatio k x ρ) (Ioo 0 ρ₀) := by
  simpa using hV.monotoneOn_exp_mul_densityRatio h hU hK
    (by rw [Real.sqrt_zero, zero_mul]; positivity)

end Exponential

end NormalBall

end TauCeti.grassmannBundle
