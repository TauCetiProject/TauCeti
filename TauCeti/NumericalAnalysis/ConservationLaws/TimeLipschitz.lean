/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.NumericalAnalysis.ConservationLaws.RankineHugoniot
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Distribution.DuBoisReymond.Primitive
import TauCeti.Analysis.Convolution.Variation
import TauCeti.MeasureTheory.Integral.Bochner.Variation
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn
import TauCeti.MeasureTheory.Measure.Prod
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
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Rational translates of shrinking mollifiers -/

/-- A sequence of `C¹` mollifiers, with supports shrinking to `0`. -/
private abbrev mollifier (n : ℕ) : ℝ → ℝ :=
  (ContDiffBump.shrinking (c := (0 : ℝ)) two_pos n).normed volume

/-- The translated mollifiers are `C¹`. -/
private theorem contDiff_mollifier_sub (n : ℕ) (q : ℚ) :
    ContDiff ℝ 1 fun y ↦ mollifier n (q - y) :=
  ((ContDiffBump.shrinking (c := (0 : ℝ)) two_pos n).contDiff_normed (n := 1)).comp
    (contDiff_const.sub contDiff_id)

/-- The translated mollifiers have compact support. -/
private theorem hasCompactSupport_mollifier_sub (n : ℕ) (q : ℚ) :
    HasCompactSupport fun y ↦ mollifier n (q - y) :=
  (ContDiffBump.shrinking (c := (0 : ℝ)) two_pos n).hasCompactSupport_normed.comp_homeomorph
    (Homeomorph.subLeft (q : ℝ))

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
  exact (hψ.comp_snd (volume.restrict (Ioc s t))).smul_bdd B (hv.mono_measure hle)
    (ae_mono hle hB)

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
  filter_upwards [(hv.mono_measure hle).prodMk_right,
    Measure.ae_ae_snd_of_ae_prod _ _ (ae_mono hle hB)] with x h1 h2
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
  obtain ⟨-, hum, ⟨M, hM⟩, -⟩ := isWeakConservationLaw_iff.1 hu
  have : NeBot (ae (volume.restrict (Ioi (0 : ℝ)))) := ae_neBot.2 (by simp)
  obtain ⟨t₀, ht₀⟩ := huK.exists
  have hmem : ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Ioi 0)).prod volume), u z.1 z.2 ∈ K :=
    (Measure.quasiMeasurePreserving_fst.ae huK).mono fun z hz ↦ hz z.2
  constructor
  · exact hf.continuousOn.comp_aestronglyMeasurable hum hmem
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
  simp_rw [mul_comm C (L : ℝ), ENNReal.ofReal_mul' (abs_nonneg _),
    ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  obtain ⟨hfu, B, hB⟩ := aestronglyMeasurable_flux hf hu huK
  obtain ⟨-, hum, ⟨M, hM⟩, -⟩ := isWeakConservationLaw_iff.1 hu
  have hfV : ∀ᵐ τ ∂(volume.restrict (Ioi 0)),
      eVariationOn (fun x ↦ f (u τ x)) univ ≤ L * ENNReal.ofReal C := by
    filter_upwards [huK, hC] with τ hτK hτC
    exact (hf.comp_eVariationOn_le fun x _ ↦ hτK x).trans (by gcongr)
  -- One null set suffices for the countable family of test functions.
  let P (t : ℝ) : Prop := ∀ (n : ℕ) (q : ℚ),
    ∫ x, mollifier n (q - x) • u t x = (∫ x, mollifier n (q - x) • u₀ x) +
      ∫ τ in (0)..t, ∫ x, deriv (fun y ↦ mollifier n (q - y)) x • f (u τ x)
  have hid : ∀ᵐ t ∂(volume.restrict (Ioi 0)), P t :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun q ↦ ae_integral_smul_eq hu hfu hB
      (contDiff_mollifier_sub n q) (hasCompactSupport_mollifier_sub n q)
  have key {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
      (hus : LocallyIntegrable (u s)) (hut : LocallyIntegrable (u t)) (his : P s) (hit : P t) :
      ∫⁻ x, ‖u t x - u s x‖ₑ ≤ L * ENNReal.ofReal C * ENNReal.ofReal (t - s) := by
    have hV := ae_mono (Measure.restrict_mono
      ((Ioc_subset_Ioi_self : Ioc s t ⊆ Ioi s).trans (Ioi_subset_Ioi hs)) le_rfl) hfV
    refine (lintegral_enorm_le_eVariationOn_of_mollifier_tests
      (φ := ContDiffBump.shrinking two_pos) (K := 2)
      (ContDiffBump.tendsto_rOut_shrinking two_pos)
      (.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn two_pos n).le)
      (hut.sub hus) (fun n q ↦ ?_) ((ae_integrable_slice hfu hB hs t).mono fun x hx ↦ hx.1)).trans
      ((eVariationOn_integral_le_lintegral (F := fun τ x ↦ f (u τ x))
        (μ := volume.restrict (Ioc s t))
        (S := {x | Integrable (fun τ ↦ f (u τ x)) (volume.restrict (Ioc s t))})
        (fun _ hx ↦ hx)).trans ?_)
    · have hψ := contDiff_mollifier_sub n q
      have hc := hasCompactSupport_mollifier_sub n q
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub (hut.integrable_smul_left_of_hasCompactSupport hψ.continuous hc)
        (hus.integrable_smul_left_of_hasCompactSupport hψ.continuous hc), hit, his,
        add_sub_add_left_eq_sub]
      exact integral_sub_integral_eq_integral_slice hfu hB
        ((hψ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv) hs hst
    · refine (lintegral_mono_ae (Eventually.mono hV fun τ hτ ↦
        (eVariationOn.mono _ (subset_univ _)).trans hτ)).trans_eq ?_
      rw [setLIntegral_const, Real.volume_Ioc]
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
