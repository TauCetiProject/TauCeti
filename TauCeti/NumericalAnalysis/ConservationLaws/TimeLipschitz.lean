/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.NumericalAnalysis.ConservationLaws.RankineHugoniot
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Distribution.DuBoisReymond.Primitive
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.Topology.Algebra.Support.Prod

/-!
# Lipschitz continuity in time of weak solutions of conservation laws

Let `u` be a weak solution of `∂ₜu + ∂ₓf(u) = 0` on `(0, ∞) × ℝ`, with values in a Banach space,
whose flux `f` is `L`-Lipschitz on a set that contains the values of `u`. If `x ↦ u(t, x)` has
variation at most `C` for almost every `t > 0`, then `∫ ‖u(t, x) - u(s, x)‖ dx ≤ C L |t - s|` for
almost all times `s, t > 0`: a bound on the variation in space gives Lipschitz continuity in time,
in `L¹`. For a single jump from `a` to `b` of speed `σ` with `|σ| = L` and `C = ‖b - a‖`, both
sides are `|σ| ‖b - a‖ |t - s|`.

The equation is tested with products `χ(t) ψ(x)`. For fixed `ψ` this gives, for almost every `t`,
`∫ ψ u(t) = ∫ ψ u₀ + ∫₀ᵗ ∫ ψ' f(u(τ)) dx dτ`, so that `u(t) - u(s)` is the weak derivative of
`-H` with `H(x) = ∫ₛᵗ f(u(τ, x)) dτ`. The variation of the average `H` is at most the average of the
variations, hence at most `C L |t - s|`, and the `L¹` norm of a weak derivative is at most the
variation. The last step uses only translates by rational numbers of a sequence of mollifiers as
test functions `ψ`, so one null set of times suffices. In the proof `H` is defined by an integral
that converges for almost every `x` only, and its variation is taken along the set of these `x`.

## Main results

* `TauCeti.lintegral_sub_le_of_isWeakConservationLaw`: the estimate above.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Applied Mathematical Sciences 152, Springer, 2015, Remark 7.9 and Theorem 7.10, p. 345.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Convolution

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Variation of averages and mollification -/

/-- **The variation of an average is at most the average of the variations**, along one finite
sequence of points. -/
private theorem sum_edist_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ → E} {a : ℕ → ℝ} (hF : ∀ i, Integrable (fun z ↦ F z (a i)) μ) (n : ℕ) :
    ∑ i ∈ Finset.range n, edist (∫ z, F z (a (i + 1)) ∂μ) (∫ z, F z (a i) ∂μ) ≤
      ∫⁻ z, ∑ i ∈ Finset.range n, edist (F z (a (i + 1))) (F z (a i)) ∂μ := by
  rw [lintegral_finsetSum' _ fun i _ ↦ (hF (i + 1)).aestronglyMeasurable.edist
    (hF i).aestronglyMeasurable]
  exact Finset.sum_le_sum fun i _ ↦ edist_integral_le_lintegral_edist (hF (i + 1)) (hF i)

omit [NormedSpace ℝ E] in
/-- A function of bounded variation along a set `S` of full measure is locally integrable. -/
private theorem locallyIntegrable_of_eVariationOn_ne_top {H : ℝ → E} {S : Set ℝ}
    (hS : ∀ᵐ x, x ∈ S) (hH : eVariationOn H S ≠ ∞) : LocallyIntegrable H := by
  obtain ⟨x₀, hx₀⟩ := hS.exists
  -- `H` is continuous along `S` outside a countable set `N`, as its variation function is.
  set N := {x ∈ S | ¬ContinuousWithinAt H S x}
  have hN : N.Countable := by
    have h := (variationOnFromTo.monotoneOn (BoundedVariationOn.locallyBoundedVariationOn hH)
      hx₀).countable_not_continuousWithinAt
    refine h.mono ?_
    rintro x ⟨hxS, hx⟩
    exact ⟨hxS, fun h' ↦
      hx ((BoundedVariationOn.continuousWithinAt_variationOnFromTo_iff hH hx₀ hxS).1 h')⟩
  obtain ⟨T, hTsub, hTm, hT⟩ := exists_measurable_superset_of_null
    (ae_iff.1 (hS.and (hN.ae_notMem volume)))
  have hTc : ContinuousOn H Tᶜ := fun x hx ↦ by
    have hx' : x ∈ S ∧ x ∉ N := by
      by_contra h
      exact hx (hTsub h)
    refine (not_not.1 fun h ↦ hx'.2 ⟨hx'.1, h⟩ : ContinuousWithinAt H S x).mono fun y hy ↦ ?_
    by_contra h
    exact hy (hTsub fun h' ↦ h h'.1)
  have hm : AEStronglyMeasurable H volume := by
    have h := hTc.aestronglyMeasurable (μ := volume) hTm.compl
    rwa [Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hT)] at h
  refine (locallyIntegrable_const (‖H x₀‖ + (eVariationOn H S).toReal)).mono hm ?_
  filter_upwards [hS] with x hx
  refine ((norm_le_norm_add_norm_sub' (H x) (H x₀)).trans ?_).trans (le_abs_self _)
  gcongr
  rw [← dist_eq_norm]
  exact BoundedVariationOn.dist_le hH hx hx₀

/-- **Mollification does not increase pointwise variation**, even when the variation of `H` is taken
only along a set `S` of full measure. -/
private theorem eVariationOn_normed_convolution_le (ρ : ContDiffBump (0 : ℝ)) {H : ℝ → E}
    {S : Set ℝ} (hS : ∀ᵐ x, x ∈ S) :
    eVariationOn (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) univ ≤
      eVariationOn H S := by
  by_cases htop : eVariationOn H S = ∞
  · exact htop ▸ le_top
  have hH := locallyIntegrable_of_eVariationOn_ne_top hS htop
  refine iSup_le ?_
  rintro ⟨n, a, ha, -⟩
  have hint (x : ℝ) : Integrable fun z ↦ ρ.normed volume z • H (x - z) :=
    (ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.continuous_normed hH x)
  have hmass : ∫⁻ z, ‖ρ.normed volume z‖ₑ = 1 := by
    simp_rw [Real.eNorm_of_nonneg (ρ.nonneg_normed _)]
    rw [← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed
      (.of_forall ρ.nonneg_normed), ρ.integral_normed, ENNReal.ofReal_one]
  -- For almost every `z`, all the translates `a i - z` lie in `S`.
  have hz : ∀ᵐ z : ℝ, ∀ i, a i - z ∈ S :=
    ae_all_iff.2 fun i ↦ (quasiMeasurePreserving_sub_left volume (a i)).ae hS
  calc
    _ ≤ ∫⁻ z, ∑ i ∈ Finset.range n, edist (ρ.normed volume z • H (a (i + 1) - z))
          (ρ.normed volume z • H (a i - z)) :=
        sum_edist_integral_le_lintegral (F := fun z x ↦ ρ.normed volume z • H (x - z))
          (fun i ↦ hint (a i)) n
    _ ≤ ∫⁻ z, ‖ρ.normed volume z‖ₑ * eVariationOn H S := by
        refine lintegral_mono_ae (hz.mono fun z hz ↦ ?_)
        simp_rw [edist_smul₀, ENNReal.smul_def, smul_eq_mul, ← Finset.mul_sum]
        exact mul_le_mul_right (eVariationOn.sum_le (u := fun i ↦ a i - z)
          (fun i j hij ↦ sub_le_sub_right (ha hij) z) hz) _
    _ = eVariationOn H S := by
        rw [lintegral_mul_const'' _ ρ.continuous_normed.aemeasurable.eNorm, hmass, one_mul]

/-- The integral over the line of the norm of the derivative is at most the variation. -/
private theorem lintegral_enorm_deriv_le_eVariationOn_univ (g : ℝ → E) :
    ∫⁻ x, ‖deriv g x‖ₑ ≤ eVariationOn g univ := by
  have hU : (univ : Set ℝ) = ⋃ k : ℕ, Icc (-(k : ℝ)) k := by
    refine (iUnion_eq_univ_iff.2 fun x ↦ ?_).symm
    obtain ⟨k, hk⟩ := exists_nat_ge |x|
    exact ⟨k, abs_le.1 hk⟩
  rw [← setLIntegral_univ, hU, setLIntegral_iUnion_of_directed _ (Monotone.directed_le
    fun i j hij ↦ Icc_subset_Icc (by gcongr) (by gcongr)), ← hU]
  exact iSup_le fun k ↦ (lintegral_enorm_deriv_le_eVariationOn _ _ _).trans
    (eVariationOn.mono _ (subset_univ _))

/-- The bump of radii `1 / (n + 1)` and `2 / (n + 1)`. -/
private def bump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (n + 1)
  rOut := 2 / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; norm_num

/-- A sequence of `C¹` mollifiers, with supports shrinking to `0`. -/
private def mollifier (n : ℕ) : ℝ → ℝ := (bump n).normed volume

/-- The mollifiers are `C¹`. -/
private theorem contDiff_mollifier (n : ℕ) : ContDiff ℝ 1 (mollifier n) :=
  (bump n).contDiff_normed (n := 1)

/-- The mollifiers have compact support. -/
private theorem hasCompactSupport_mollifier (n : ℕ) : HasCompactSupport (mollifier n) :=
  (bump n).hasCompactSupport_normed

/-- **The `L¹` norm of a weak derivative is at most the pointwise variation**, taken along a set `S`
of full measure. Here `w` is the weak derivative of `-H`, tested against the translates of the
mollifiers by rational numbers only. -/
private theorem lintegral_enorm_le_eVariationOn [CompleteSpace E] {w H : ℝ → E}
    (hw : LocallyIntegrable w)
    (h : ∀ (n : ℕ) (q : ℚ), ∫ y, mollifier n (q - y) • w y =
      ∫ y, deriv (fun y ↦ mollifier n (q - y)) y • H y)
    {S : Set ℝ} (hS : ∀ᵐ x, x ∈ S) :
    ∫⁻ x, ‖w x‖ₑ ≤ eVariationOn H S := by
  by_cases htop : eVariationOn H S = ∞
  · exact htop ▸ le_top
  have hH := locallyIntegrable_of_eVariationOn_ne_top hS htop
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := E)
  have hcw (n : ℕ) : Continuous (mollifier n ⋆[L, volume] w) :=
    (hasCompactSupport_mollifier n).continuous_convolution_left L
      (contDiff_mollifier n).continuous hw
  have hcH (n : ℕ) : Continuous (deriv (mollifier n) ⋆[L, volume] H) :=
    (hasCompactSupport_mollifier n).deriv.continuous_convolution_left L
      ((contDiff_mollifier n).continuous_deriv le_rfl) hH
  -- The identity holds at every point, by continuity.
  have hpt (n : ℕ) : mollifier n ⋆[L, volume] w = -(deriv (mollifier n) ⋆[L, volume] H) := by
    refine (hcw n).ext_on Rat.denseRange_cast (hcH n).neg ?_
    rintro _ ⟨q, rfl⟩
    simp only [convolution_eq_swap, Pi.neg_apply, L, ContinuousLinearMap.lsmul_apply]
    rw [h n q, ← integral_neg]
    congr with y
    rw [← neg_smul, deriv_comp_const_sub]
  have hn (n : ℕ) : ∫⁻ x, ‖(mollifier n ⋆[L, volume] w) x‖ₑ ≤ eVariationOn H S := by
    have hd (x : ℝ) : ‖(mollifier n ⋆[L, volume] w) x‖ₑ =
        ‖deriv (mollifier n ⋆[L, volume] H) x‖ₑ := by
      rw [hpt, Pi.neg_apply, eNorm_neg, ((hasCompactSupport_mollifier n).hasDerivAt_convolution_left
        L (contDiff_mollifier n) hH x).deriv]
    simp_rw [hd]
    exact (lintegral_enorm_deriv_le_eVariationOn_univ _).trans
      (eVariationOn_normed_convolution_le (bump n) hS)
  have hlim : ∀ᵐ x, Tendsto (fun n ↦ (mollifier n ⋆[L, volume] w) x) atTop (𝓝 (w x)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := bump) (K := 2)
      ?_ (.of_forall fun n ↦ ?_) hw
    · exact tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ) |>.comp (tendsto_add_atTop_nat 1)
        |>.congr fun n ↦ by simp [bump]
    · simp only [bump]
      exact le_of_eq (by ring)
  calc
    _ = ∫⁻ x, liminf (fun n ↦ ‖(mollifier n ⋆[L, volume] w) x‖ₑ) atTop :=
        lintegral_congr_ae (hlim.mono fun x hx ↦ (hx.eNorm.liminf_eq).symm)
    _ ≤ liminf (fun n ↦ ∫⁻ x, ‖(mollifier n ⋆[L, volume] w) x‖ₑ) atTop :=
        lintegral_liminf_le fun n ↦ (hcw n).eNorm.measurable
    _ ≤ eVariationOn H S := liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨n, hn'⟩ := hb.exists
        exact hn'.trans (hn n)

/-! ### Space-time averages of bounded functions -/

section Bounded

/-- On a time interval `(s, t]` with `s ≥ 0`, the product measure is at most that of the half
plane. -/
private theorem prod_restrict_Ioc_le {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    (volume.restrict (Ioc s t)).prod volume ≤
      (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) :=
  Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs)) le_rfl)
    le_rfl

variable {v : ℝ → ℝ → E} {B : ℝ}
  (hv : AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Ioi 0)).prod volume))
  (hB : ∀ᵐ z ∂((volume.restrict (Ioi 0)).prod volume), ‖v z.1 z.2‖ ≤ B)

include hv hB

/-- The product of a bounded function on the half plane and of an integrable function of `x` is
integrable on a strip `(s, t] × ℝ`. -/
private theorem integrable_smul_prod {ψ : ℝ → ℝ} (hψ : Integrable ψ) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : Integrable (fun p : ℝ × ℝ ↦ ψ p.2 • v p.1 p.2)
      ((volume.restrict (Ioc s t)).prod volume) := by
  have hle := prod_restrict_Ioc_le hs t
  refine ((hψ.norm.comp_snd (volume.restrict (Ioc s t))).mul_const B).mono'
    ((hψ.comp_snd (volume.restrict (Ioc s t))).aestronglyMeasurable.smul (hv.mono_measure hle)) ?_
  filter_upwards [ae_mono hle hB] with p hp
  rw [norm_smul]
  gcongr

omit [NormedSpace ℝ E] in
/-- At almost every time, the slice `v t` is locally integrable. -/
private theorem ae_locallyIntegrable :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)), LocallyIntegrable (v t) := by
  filter_upwards [hv.prodMk_left, Measure.ae_ae_of_ae_prod hB] with t h1 h2
  exact (locallyIntegrable_const B).mono h1 (h2.mono fun x hx ↦ hx.trans (le_abs_self B))

omit [NormedSpace ℝ E] in
/-- For almost every `x`, the function `τ ↦ v τ x` is integrable and bounded on `(s, t]`. -/
private theorem ae_integrable_slice {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    ∀ᵐ x, Integrable (fun τ ↦ v τ x) (volume.restrict (Ioc s t)) ∧
      ∀ᵐ τ ∂(volume.restrict (Ioc s t)), ‖v τ x‖ ≤ B := by
  have hle := prod_restrict_Ioc_le hs t
  have hB' := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := volume.restrict (Ioc s t))).quasiMeasurePreserving.ae (ae_mono hle hB)
  filter_upwards [(hv.mono_measure hle).prod_swap.prodMk_left, Measure.ae_ae_of_ae_prod hB']
    with x h1 h2
  exact ⟨.of_bound h1 B h2, h2⟩

/-- Exchange of the integrals over time and space of the flux term, over the interval `(s, t]`. -/
private theorem integral_sub_integral_eq_integral_slice {k : ℝ → ℝ} (hk : Integrable k) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ τ in (0)..t, ∫ x, k x • v τ x) - ∫ τ in (0)..s, ∫ x, k x • v τ x =
      ∫ x, k x • ∫ τ in Ioc s t, v τ x := by
  have hint {r : ℝ} (hr : 0 ≤ r) : IntervalIntegrable (fun τ ↦ ∫ x, k x • v τ x) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).2
      (integrable_smul_prod hv hB hk le_rfl r).integral_prod_left
  rw [intervalIntegral.integral_interval_sub_left (hint (hs.trans hst)) (hint hs),
    intervalIntegral.integral_of_le hst]
  simp_rw [← integral_smul]
  exact integral_integral_swap (integrable_smul_prod hv hB hk hs t)

omit hv hB in
/-- The time integral `x ↦ ∫ₛᵗ v τ x dτ`, along the set of the points `x` where the integral
converges, has variation at most `V (t - s)` if almost every slice `v τ` has variation at most
`V`. -/
private theorem eVariationOn_integral_slice_le {s : ℝ} (hs : 0 ≤ s) (t : ℝ) {V : ℝ≥0∞}
    (hV : ∀ᵐ τ ∂(volume.restrict (Ioi 0)), eVariationOn (v τ) univ ≤ V) :
    eVariationOn (fun x ↦ ∫ τ in Ioc s t, v τ x)
      {x | Integrable (fun τ ↦ v τ x) (volume.restrict (Ioc s t))} ≤
        V * ENNReal.ofReal (t - s) := by
  refine iSup_le ?_
  rintro ⟨n, a, ha, haS⟩
  refine (sum_edist_integral_le_lintegral (F := fun τ x ↦ v τ x) haS n).trans ?_
  have hV' : ∀ᵐ τ ∂(volume.restrict (Ioc s t)), eVariationOn (v τ) univ ≤ V :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs)) le_rfl) hV
  calc
    _ ≤ ∫⁻ _ in Ioc s t, V := lintegral_mono_ae (hV'.mono fun τ hτ ↦
        (eVariationOn.sum_le ha fun i ↦ mem_univ (a i)).trans hτ)
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc]

end Bounded

/-! ### The weak equation in time -/

section Weak

variable {f : E → E} {u₀ : ℝ → E} {u : ℝ → ℝ → E}

/-- The weak equation for a product `χ(t) ψ(x)` of test functions in time and in space. -/
private theorem integral_prod_test_eq_zero (hu : IsWeakConservationLaw f u₀ u) {χ ψ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) :
    (∫ t in Ioi 0, ∫ x, (deriv χ t • ψ x • u t x + χ t • deriv ψ x • f (u t x))) +
      χ 0 • ∫ x, ψ x • u₀ x = 0 := by
  have hφ : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ χ p.1 * ψ p.2 :=
    (hχ.comp contDiff_fst).mul (hψ.comp contDiff_snd)
  have hd1 (t x : ℝ) : fderiv ℝ (fun p : ℝ × ℝ ↦ χ p.1 * ψ p.2) (t, x) (1, 0) =
      deriv χ t * ψ x := by
    rw [← (hasDerivAt_slice_left (hφ.differentiable one_ne_zero (t, x))).deriv]
    exact deriv_mul_const_field (u := χ) (ψ x)
  have hd2 (t x : ℝ) : fderiv ℝ (fun p : ℝ × ℝ ↦ χ p.1 * ψ p.2) (t, x) (0, 1) =
      χ t * deriv ψ x := by
    rw [← (hasDerivAt_slice_right (hφ.differentiable one_ne_zero (t, x))).deriv]
    exact deriv_const_mul_field (v := ψ) (χ t)
  simpa only [hd1, hd2, mul_smul, integral_smul] using
    (isWeakConservationLaw_iff.1 hu).2.2.2 _ hφ (hasCompactSupport_fst_mul_snd hχc hψc)

/-- **The time-integrated weak equation.** For a test function `ψ` in space and almost every
`t > 0`, `∫ ψ u(t) = ∫ ψ u₀ + ∫₀ᵗ ∫ ψ' f(u(τ)) dx dτ`. -/
private theorem ae_integral_smul_eq {B : ℝ} (hu : IsWeakConservationLaw f u₀ u)
    (hfu : AEStronglyMeasurable (Function.uncurry fun t x ↦ f (u t x))
      ((volume.restrict (Ioi 0)).prod volume))
    (hB : ∀ᵐ z ∂((volume.restrict (Ioi 0)).prod volume), ‖f (u z.1 z.2)‖ ≤ B)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∫ x, ψ x • u t x =
      (∫ x, ψ x • u₀ x) + ∫ τ in (0)..t, ∫ x, deriv ψ x • f (u τ x) := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE, intervalIntegral]
  obtain ⟨-, hum, ⟨M, hM⟩, -⟩ := isWeakConservationLaw_iff.1 hu
  have hcover : Ioi (0 : ℝ) = ⋃ k : ℕ, Ioo 0 ((k : ℝ) + 1) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioo, exists_and_left, iff_self_and]
    exact fun _ ↦ (exists_nat_gt x).imp fun k hk ↦ hk.trans (lt_add_one _)
  rw [hcover, ae_restrict_iUnion_iff]
  intro k
  set T : ℝ := k + 1
  have hT : 0 < T := by positivity
  have hψi := hψ.continuous.integrable_of_hasCompactSupport (μ := volume) hψc
  have hψi' := (hψ.continuous_deriv le_rfl).integrable_of_hasCompactSupport (μ := volume)
    hψc.deriv
  have h1 := integrable_smul_prod hum hM hψi le_rfl T
  have h2 := integrable_smul_prod hfu hB hψi' le_rfl T
  refine ae_eq_const_add_primitive hT (h1.integral_prod_left.mono_measure
    (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)) (h2.integral_prod_left.mono_measure
    (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)) fun χ hχ hχc hχT ↦ ?_
  have h := integral_prod_test_eq_zero hu (hχ.of_le (by simp)) hχc hψ hψc
  rw [← h]
  congr 1
  -- For `t ≥ T` the integrand vanishes; for almost every `t < T` the inner integral splits.
  have hzero (t : ℝ) (ht : T ≤ t) : χ t = 0 ∧ deriv χ t = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport fun h' ↦ (hχT h').not_ge ht,
      image_eq_zero_of_notMem_tsupport fun h' ↦ (hχT (tsupport_deriv_subset h')).not_ge ht⟩
  refine Eq.trans (integral_congr_ae ?_) (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    measurableSet_Ioi Ioo_subset_Ioi_self fun t ht ↦ by
      simp [hzero t (not_lt.1 fun h' ↦ ht.2 ⟨ht.1, h'⟩)]).symm
  refine (ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) ?_)
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with t ht1 ht2
  rw [← integral_smul, ← integral_smul]
  exact (integral_add (ht1.smul _) (ht2.smul _)).symm

/-- The flux of a weak solution with values in a set on which `f` is Lipschitz is measurable and
essentially bounded. -/
private theorem aestronglyMeasurable_flux {K : Set E} {L : ℝ≥0} (hf : LipschitzOnWith L f K)
    (hu : IsWeakConservationLaw f u₀ u)
    (huK : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ x, u t x ∈ K) :
    AEStronglyMeasurable (Function.uncurry fun t x ↦ f (u t x))
      ((volume.restrict (Ioi 0)).prod volume) ∧
    ∃ B, ∀ᵐ z ∂((volume.restrict (Ioi 0)).prod volume), ‖f (u z.1 z.2)‖ ≤ B := by
  classical
  obtain ⟨-, hum, ⟨M, hM⟩, -⟩ := isWeakConservationLaw_iff.1 hu
  have : NeBot (ae (volume.restrict (Ioi (0 : ℝ)))) := ae_neBot.2 (by simp)
  obtain ⟨t₀, ht₀⟩ := huK.exists
  have hmem : ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Ioi 0)).prod volume), u z.1 z.2 ∈ K :=
    (Measure.quasiMeasurePreserving_fst.ae huK).mono fun z hz ↦ hz z.2
  constructor
  · -- Change `u` on a null set, to get a map into `K`.
    let w (p : ℝ × ℝ) : K := if h : u p.1 p.2 ∈ K then ⟨u p.1 p.2, h⟩ else ⟨u t₀ 0, ht₀ 0⟩
    have hw : AEStronglyMeasurable w ((volume.restrict (Ioi 0)).prod volume) := by
      rw [← Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff]
      refine hum.congr (hmem.mono fun z hz ↦ ?_)
      simp [w, hz, Function.uncurry]
    refine (hf.continuousOn.domRestrict.comp_aestronglyMeasurable hw).congr
      (hmem.mono fun z hz ↦ ?_)
    simp [w, hz, Function.uncurry]
  · refine ⟨‖f (u t₀ 0)‖ + L * (M + ‖u t₀ 0‖), ?_⟩
    filter_upwards [hM, hmem] with z hz hz0
    have h1 := hf.dist_le_mul _ hz0 _ (ht₀ 0)
    rw [dist_eq_norm, dist_eq_norm] at h1
    calc
      _ ≤ ‖f (u t₀ 0)‖ + ‖f (u z.1 z.2) - f (u t₀ 0)‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖f (u t₀ 0)‖ + L * ‖u z.1 z.2 - u t₀ 0‖ := by gcongr
      _ ≤ _ := by gcongr; exact (norm_sub_le _ _).trans (by gcongr)

end Weak

/-- **Lipschitz continuity in time of weak solutions.** Let `u` be a weak solution of
`∂ₜu + ∂ₓf(u) = 0` which at almost every time has values in a set `K` on which `f` is
`L`-Lipschitz, and variation in space at most `C`. Then
`∫ ‖u(t, x) - u(s, x)‖ dx ≤ C L |t - s|` for almost all `s, t > 0`. -/
theorem lintegral_sub_le_of_isWeakConservationLaw [CompleteSpace E] {f : E → E} {K : Set E}
    {L : ℝ≥0} (hf : LipschitzOnWith L f K) {u₀ : ℝ → E} {u : ℝ → ℝ → E}
    (hu : IsWeakConservationLaw f u₀ u) (huK : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ x, u t x ∈ K)
    {C : ℝ} (hC : ∀ᵐ t ∂(volume.restrict (Ioi 0)), eVariationOn (u t) univ ≤ ENNReal.ofReal C) :
    ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∫⁻ x, ‖u t x - u s x‖ₑ ≤ ENNReal.ofReal (C * L * |t - s|) := by
  have hconst (r : ℝ) : ENNReal.ofReal (C * L * |r|) =
      L * ENNReal.ofReal C * ENNReal.ofReal |r| := by
    rw [mul_comm C, ENNReal.ofReal_mul' (abs_nonneg r), ENNReal.ofReal_mul L.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
  simp_rw [hconst]
  obtain ⟨hfu, B, hB⟩ := aestronglyMeasurable_flux hf hu huK
  obtain ⟨-, hum, ⟨M, hM⟩, -⟩ := isWeakConservationLaw_iff.1 hu
  have hfV : ∀ᵐ τ ∂(volume.restrict (Ioi 0)),
      eVariationOn (fun x ↦ f (u τ x)) univ ≤ L * ENNReal.ofReal C := by
    filter_upwards [huK, hC] with τ hτK hτC
    exact (hf.comp_eVariationOn_le fun x _ ↦ hτK x).trans (by gcongr)
  have hψ (n : ℕ) (q : ℚ) : ContDiff ℝ 1 fun y ↦ mollifier n (q - y) :=
    (contDiff_mollifier n).comp (contDiff_const.sub contDiff_id)
  have hψc (n : ℕ) (q : ℚ) : HasCompactSupport fun y ↦ mollifier n (q - y) :=
    (hasCompactSupport_mollifier n).comp_homeomorph (Homeomorph.subLeft (q : ℝ))
  -- Outside one null set of times, the time-integrated equation holds for countably many test
  -- functions.
  let P (t : ℝ) : Prop := ∀ (n : ℕ) (q : ℚ),
    ∫ x, mollifier n (q - x) • u t x = (∫ x, mollifier n (q - x) • u₀ x) +
      ∫ τ in (0)..t, ∫ x, deriv (fun y ↦ mollifier n (q - y)) x • f (u τ x)
  have hid : ∀ᵐ t ∂(volume.restrict (Ioi 0)), P t :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun q ↦ ae_integral_smul_eq hu hfu hB (hψ n q) (hψc n q)
  have key {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
      (hus : LocallyIntegrable (u s)) (hut : LocallyIntegrable (u t)) (his : P s) (hit : P t) :
      ∫⁻ x, ‖u t x - u s x‖ₑ ≤ L * ENNReal.ofReal C * ENNReal.ofReal (t - s) := by
    refine (lintegral_enorm_le_eVariationOn (hut.sub hus) (fun n q ↦ ?_)
      ((ae_integrable_slice hfu hB hs t).mono fun x hx ↦ hx.1)).trans
      (eVariationOn_integral_slice_le hs t hfV)
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (hut.integrable_smul_left_of_hasCompactSupport (hψ n q).continuous (hψc n q))
      (hus.integrable_smul_left_of_hasCompactSupport (hψ n q).continuous (hψc n q)), hit, his,
      add_sub_add_left_eq_sub]
    exact integral_sub_integral_eq_integral_slice hfu hB (((hψ n q).continuous_deriv
      le_rfl).integrable_of_hasCompactSupport (hψc n q).deriv) hs hst
  have hgood := (ae_locallyIntegrable hum hM).and (hid.and (ae_restrict_mem measurableSet_Ioi))
  filter_upwards [hgood] with s ⟨hus, his, hs⟩
  filter_upwards [hgood] with t ⟨hut, hit, ht⟩
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.2 hst)]
    exact key (le_of_lt hs) hst hus hut his hit
  · rw [abs_of_nonpos (sub_nonpos.2 hts), neg_sub]
    simp_rw [← eDist_eq_eNorm_sub, edist_comm (u t _), eDist_eq_eNorm_sub]
    exact key (le_of_lt ht) hts hut hus hit his

end TauCeti
