/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Continuity of parametric integrals with compactly supported integrand

Mathlib's `continuousOn_integral_of_compact_support` gives continuity of a parametric integral on
a set. This file records its global form: a jointly continuous integrand which vanishes unless the
integration variable lies in a fixed compact set has a continuous parametric integral, against any
measure which is finite on compact sets. So does the integral of a function against a jointly
continuous kernel with values in the unit circle. It also
records that the indicator function of a
bounded interval `[a, b)` is integrable against a measure finite on compact sets, that the integral
of `|f|` over a set splits along the sign of `f`, that an integral over a set splits along finitely
many disjoint measurable subsets, that an almost everywhere positive function has positive
integral, as does a nonnegative function continuous within a set at a point adherent to
its interior where it is positive, bounds for the integral of the reciprocal of a function bounded
below by a positive constant, the bound `∫_s ψ² ≤ K² |B|` for a function bounded by `K` and
supported in a closed ball `B`, the bound `∫ ‖f‖ ≤ K |s|` for a function bounded by `K` on a set
`s` of finite measure and vanishing off it, integrability against a measure finite on compact sets
and the bound `‖∫ h dμ‖ ≤ C μ(X)` against a finite measure `μ` carried by a set on which `h` is
continuous (and the set compact) or bounded by `C`, the integral
of `Φ x (f₀ x)` for an almost everywhere zero extension `f₀` of `f` from `s` and an integrand `Φ`
vanishing at `0`, the identity
`∫ 1_s • f = ∫_s f` for a measurable set `s`, the pairing
`∫ h φ = ∫_B (φ - c) h` of a function `h` of integral zero vanishing off `B`, and that a
continuous square-integrable function `h` with `∫ conj (h x) * h x = 0` vanishes, against a
measure positive on nonempty open sets.
It also bounds the integral over a measurable set `S` by integrals over unions with disjoint sets,
that a pointwise bound `m ≤ K σ` on `[a, a + K]` (`K ≥ 0`) gives `m ≤ ∫_a^{a+K} σ`, that a
pointwise bound `0 ≤ f ≤ c₁ g₁ + c₂ g₂` integrates to the same bound for the integrals, that a
bound `f ≤ c₁ g₁ + c₂ g₂` with `g₂` controlled through its lower integral gives the corresponding
bound for the integrals, and turns a bound
on the Lebesgue integral of a nonnegative function into integrability and a bound on its Bochner
integral. Finally, the set integrals of any two functions over any set differ by at most
their `L¹` distance.

## Main statements

* `TauCeti.continuous_integral_of_compact_support`: the parametric integral of a jointly
  continuous integrand which vanishes unless `r ∈ K`, for compact `K`, is continuous.
* `TauCeti.continuousOn_setIntegral_of_isCompact_of_subset`: if an integrand is jointly
  continuous on a parameter set times a measurable compact `K`, integrating over any
  fixed subset of `K` of finite measure is continuous on the parameter set.
* `TauCeti.continuous_integral_mul_circle`: the integral `x ↦ ∫ f(y) k(x, y) dμ(y)` of a function
  `f` against a jointly continuous `Circle`-valued kernel `k` is continuous.
* `TauCeti.integrable_indicator_Ico_one`: the indicator function of `[a, b)` is integrable.
* `MeasureTheory.Measure.integral_sign_sub_sub_sign_sub_div_two`: the integral of the half
  difference of two shifted signs gives the open interval mass with half weight at each endpoint.
* `TauCeti.setIntegral_abs_eq_sub`: the integral of `|f|` over `s` is the integral of `f` over the
  part of `s` where `f ≥ 0` minus its integral over the rest of `s`.
* `TauCeti.setIntegral_image_eq_sum`: the integral over `g '' s` splits along finitely many
  pairwise disjoint pieces covering `s \ Z` when `g` is injective on `s` and `g '' (s ∩ Z)` is
  null.
* `TauCeti.setIntegral_pos_of_ae_pos`: an integrable function that is almost everywhere positive
  on a set of positive measure has positive integral over it.
* `TauCeti.div_le_setIntegral_inv`, `TauCeti.setIntegral_inv_le_div` and
  `TauCeti.setIntegral_inv_pos`: if `λ ≤ a ≤ M` almost everywhere on a set `s`, with `λ > 0`, then
  `μ(s) / M ≤ ∫_s a⁻¹`; on a set of finite measure, `a ≥ λ` alone gives `∫_s a⁻¹ ≤ μ(s) / λ`, and
  `∫_s a⁻¹ > 0` when `μ s > 0`.
* `TauCeti.abs_setIntegral_inv_mul_le`: if `λ ≤ a` almost everywhere on `s`, with `λ > 0`, then
  `|∫_s a⁻¹ G| ≤ λ⁻¹ ∫_s |G|` for every `G` integrable on `s`.
* `TauCeti.le_setIntegral_Icc_add_of_le_mul`: if `m ≤ K σ` on `[a, a + K]`, with `K ≥ 0`, then
  `m ≤ ∫_a^{a+K} σ`.
* `TauCeti.setIntegral_le_mul_add_mul_of_le`: a pointwise bound `0 ≤ f ≤ c₁ g₁ + c₂ g₂` on a set
  integrates to `∫_s f ≤ c₁ ∫_s g₁ + c₂ ∫_s g₂`.
* `TauCeti.integral_le_mul_add_mul_of_lintegral_ofReal_le`: an almost everywhere bound
  `f ≤ c₁ g₁ + c₂ g₂` with `c₂ ≥ 0` and `∫⁻ g₂ ≤ E` integrates to `∫ f ≤ c₁ ∫ g₁ + c₂ E`.
* `TauCeti.setIntegral_sq_le_of_support_subset_closedBall`: a function bounded by `K` on a closed
  ball `B` and vanishing off it has `∫_s ψ² ≤ K² |B|` over every set `s`.
* `TauCeti.integral_norm_le_of_forall_compl_eq_zero`: a function bounded by `K` on a set `s` of
  finite measure and vanishing off it has `∫ ‖f‖ ≤ K |s|`.
* `TauCeti.integrable_of_continuousOn_of_measure_compl_eq_zero`,
  `TauCeti.norm_integral_le_of_measure_compl_eq_zero`: a function continuous on a compact set `K`
  is integrable against every measure finite on compact sets and carried by `K`, and a function
  bounded by `C` on a set `s` integrates against a finite measure `μ` carried by `s` to at most
  `C μ(X)`.
* `TauCeti.integral_eq_setIntegral_of_ae_eq_indicator`: if `f₀` is almost everywhere the zero
  extension `1_s f` and `Φ x 0 = 0`, then `∫ Φ x (f₀ x) = ∫_s Φ x (f x)`.
* `TauCeti.integral_indicator_one_smul`: for measurable `s`, `∫ 1_s • f = ∫_s f`.
  `TauCeti.integral_indicatorConstLp_one_smul` is the same for the `Lᵖ` class `𝟙_s`.
* `TauCeti.integral_mul_eq_setIntegral_sub_mul`: if `h` vanishes off `B` and has integral zero,
  then `∫ h φ = ∫_B (φ - c) h` for every constant `c`.
* `TauCeti.setIntegral_le_setIntegral_add_setIntegral`: if `f ≤ g` almost everywhere on `S` off
  `T`, with `f` nonnegative on `T` and `g` nonnegative on `S`, then `∫_S f ≤ ∫_S g + ∫_T f`.
* `TauCeti.integrableOn_sin_of_measure_ne_top`,
  `TauCeti.integrableOn_exp_ofReal_mul_I_of_measure_ne_top`: the sine and the unit-circle
  exponential `exp (t x I)` are integrable on a set of finite measure.
* `MeasureTheory.setIntegral_eq_setIntegral_sdiff_iUnion_add_sum`: an integral over `T` splits along
  finitely many pairwise disjoint measurable subsets of `T` and the rest of `T`.
* `MeasureTheory.setIntegral_Ioc_add_setIntegral_Ioc`: the integrals over the adjacent intervals
  `(a, b]` and `(b, c]` add up to the integral over `(a, c]`, against any measure.
* `MeasureTheory.setIntegral_prod_eq_setIntegral_prod_univ_indicator`: the integral over a rectangle
  `S × B` of a function of the second coordinate is the integral over the strip `S × β` of its
  product with the indicator of `B`.
* `MeasureTheory.IntegrableOn.hasSum_setIntegral_Ioc`: along an unbounded monotone sequence `u`,
  the integrals over the intervals `(u n, u (n + 1)]` add up to the integral over `(u 0, ∞)`.
* `MeasureTheory.setIntegral_sub_const`: on a set `s` of finite measure,
  `∫_s (f - c) = ∫_s f - μ(s) • c`.
* `MeasureTheory.setIntegral_mul_le_mul_setIntegral_abs`: the pairing of an integrable `f` on `Ω`
  with a function `g` bounded by `S` on `V ⊆ Ω` is at most `S ∫_Ω |f|`.
* `MeasureTheory.setLIntegral_enorm_sq_le_ofReal`: a bound on the Bochner integral of `‖f‖ ^ 2`
  over `A` bounds the Lebesgue integral of `‖f‖ₑ ^ 2`.
* `MeasureTheory.integrableOn_and_setIntegral_le_of_setLIntegral_ofReal_le`: a function nonnegative
  on `Ω ⊆ S` whose Lebesgue integral over `S` is at most `ENNReal.ofReal E` is integrable on `Ω`
  with Bochner integral at most `E`.
* `MeasureTheory.integrableOn_and_setIntegral_le_of_nonneg_of_setLIntegral_ofReal_le`: the
  same with pointwise nonnegativity on an arbitrary `Ω ⊆ S`.
* `MeasureTheory.integral_conj_mul_self`: the integral of `conj (f x) * f x` is the real integral
  of `‖f x‖²`.
* `Continuous.eq_zero_of_integral_conj_mul_self_eq_zero`: a continuous square-integrable function
  `h` with `∫ conj (h x) * h x = 0` vanishes.
* `MeasureTheory.norm_setIntegral_le_add_of_disjoint`: the integral over `S` is bounded by the
  integrals over `H ∪ (S ∪ T)`, `H` and `T`, for disjoint `H`, `S`, `T`.
* `MeasureTheory.edist_setIntegral_le_eLpNorm_sub`: on every set, the set integrals of any two
  functions differ by at most their `L¹` distance.
* `ContinuousOn.integrableOn_insertNth_Icc`: continuity on a closed box `Set.Icc a b` gives
  integrability on every coordinate slice `x i = c` (`c ∈ Set.Icc (a i) (b i)`) against any
  measure finite on compact sets.
* `ContinuousWithinAt.setIntegral_pos_of_mem_closure_interior`: a nonnegative integrable function
  on `s` that is continuous within `s` and positive at a point adherent to the interior of `s` has
  positive integral over `s`.
-/

public section

open MeasureTheory Function Set
open scoped ENNReal

/-- An integrable nonnegative function majorizing one on a set bounds its real measure. -/
theorem MeasureTheory.Integrable.measureReal_le_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f : α → ℝ} (hf : Integrable f μ)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ f x) (h1 : ∀ x ∈ s, 1 ≤ f x) : μ.real s ≤ ∫ x, f x ∂μ :=
  ENNReal.toReal_le_of_le_ofReal (integral_nonneg_of_ae h0) (hf.measure_le_integral h0 h1)

/-- An almost-everywhere upper bound by an indicator bounds the integral by the real
measure of the set. Only the set must have finite measure, and it need not be measurable. -/
theorem MeasureTheory.integral_le_measureReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f : α → ℝ} (hs : μ s ≠ ∞)
    (h : ∀ᵐ x ∂μ, f x ≤ s.indicator (1 : α → ℝ) x) : ∫ x, f x ∂μ ≤ μ.real s := by
  let g (x : α) := min (f x) (s.indicator (1 : α → ℝ) x)
  have heq : f =ᵐ[μ] g := h.mono fun _ hx ↦ (min_eq_left hx).symm
  rw [integral_congr_ae heq]
  apply (ENNReal.ofReal_le_iff_le_toReal hs).1
  apply integral_le_measure
  · intro x hx
    simpa only [g, indicator_of_mem hx, Pi.one_apply] using
      (min_le_right (f x) (s.indicator (1 : α → ℝ) x))
  · intro x hx
    simpa only [g, indicator_of_notMem hx] using
      (min_le_right (f x) (s.indicator (1 : α → ℝ) x))

namespace TauCeti

/-- The parametric integral `s ↦ ∫ r, F s r` of a jointly continuous integrand which vanishes
unless `r ∈ K`, for compact `K`, is continuous. -/
theorem continuous_integral_of_compact_support {X Y E : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : X → Y → E} {K : Set Y} (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (hK : IsCompact K) (hFc : Continuous (uncurry F)) (hF : ∀ s r, F s r ≠ 0 → r ∈ K) :
    Continuous fun s => ∫ r, F s r ∂μ :=
  continuousOn_univ.mp <| continuousOn_integral_of_compact_support hK hFc.continuousOn
    fun s r _ hr => by_contra fun h => hr (hF s r h)

/-- A parametric set integral over a finite-measure subset `S ⊆ K` is continuous when `K` is
measurable and compact and the integrand is jointly continuous on the parameter set times `K`. -/
theorem continuousOn_setIntegral_of_isCompact_of_subset {P N F : Type*}
    [TopologicalSpace P] [TopologicalSpace N] [MeasurableSpace N] [OpensMeasurableSpace N]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure N} {A : Set P} {S K : Set N}
    {f : P → N → F} (hK : IsCompact K) (hKm : MeasurableSet K) (hSK : S ⊆ K) (hS : μ S ≠ ∞)
    (hf : ContinuousOn (uncurry f) (A ×ˢ K)) :
    ContinuousOn (fun t ↦ ∫ x in S, f t x ∂μ) A := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν : Measure K := (μ.restrict S).comap Subtype.val
  have hν : ν univ = μ S := by
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun _ hs ↦ hKm.subtype_image hs) _ MeasurableSet.univ, image_univ, Subtype.range_coe,
      Measure.restrict_apply hKm, inter_eq_right.mpr hSK]
  have : IsFiniteMeasure ν := ⟨hν ▸ hS.lt_top⟩
  have hmap : Continuous (fun p : P × K ↦ (p.1, p.2.val)) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hcont : ContinuousOn (uncurry fun (t : P) (x : K) ↦ f t x) (A ×ˢ univ) :=
    hf.comp hmap.continuousOn (fun p hp ↦ ⟨hp.1, p.2.property⟩)
  refine (continuousOn_integral_of_compact_support (μ := ν) isCompact_univ hcont
    (fun _ _ _ hx ↦ (hx (mem_univ _)).elim)).congr ?_
  intro t _
  simp only [ν, integral_subtype_comap hKm, Measure.restrict_restrict hKm,
    inter_eq_right.mpr hSK]

/-- Integrating any function `f` against a jointly continuous kernel with values in the unit circle
gives a continuous function. -/
theorem continuous_integral_mul_circle {X Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} {k : X → Y → Circle} (hk : Continuous fun p : X × Y ↦ (k p.1 p.2 : ℂ))
    (f : Y → ℂ) : Continuous fun x ↦ ∫ y, f y * k x y ∂μ := by
  have hkx (x : X) : Continuous fun y ↦ (k x y : ℂ) :=
    hk.comp (continuous_const.prodMk continuous_id)
  by_cases hf : Integrable f μ
  · refine continuous_of_dominated (bound := fun y ↦ ‖f y‖) (fun x ↦ ?_) (fun x ↦ ?_) hf.norm ?_
    · exact hf.aestronglyMeasurable.mul (hkx x).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y ↦ by simp
    · exact Filter.Eventually.of_forall fun y ↦
        continuous_const.mul (hk.comp (continuous_id.prodMk continuous_const))
  · -- dividing by the kernel would make `f` integrable
    refine continuous_const.congr fun x ↦ (integral_undef fun h ↦ hf ?_).symm
    refine (h.mul_bdd (c := 1) ((hkx x).inv₀ fun y ↦ Circle.coe_ne_zero _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by simp)).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    exact mul_inv_cancel_right₀ (Circle.coe_ne_zero _) (f y)

/-- The indicator function of a bounded interval `[a, b)` is integrable against a measure finite on
compact sets. -/
theorem integrable_indicator_Ico_one {α R : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [LinearOrder α] [ClosedIciTopology α] [OpensMeasurableSpace α] [CompactIccSpace α]
    [SeminormedAddCommGroup R] [One R] {μ : Measure α} [IsFiniteMeasureOnCompacts μ] (a b : α) :
    Integrable ((Ico a b).indicator (1 : α → R)) μ :=
  (integrableOn_const ((measure_mono Ico_subset_Icc_self).trans_lt
    isCompact_Icc.measure_lt_top).ne).integrable_indicator measurableSet_Ico

/-- The integral of `|f|` over a set `s` is the integral of `f` over the part of `s` where `f` is
nonnegative minus the integral of `f` over the part where it is negative. -/
theorem setIntegral_abs_eq_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {s : Set α} (hf : IntegrableOn f s μ) :
    ∫ x in s, |f x| ∂μ = ∫ x in s ∩ {x | 0 ≤ f x}, f x ∂μ - ∫ x in s \ {x | 0 ≤ f x}, f x ∂μ := by
  have hneg : {x | f x < 0} ∩ s = s \ {x | 0 ≤ f x} := by
    ext x
    simp [and_comm]
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_pos_sub_neg hf, ← setIntegral_neg_eq_setIntegral_nonpos hf.1,
    Measure.restrict_restrict₀ (aestronglyMeasurable_const.nullMeasurableSet_le hf.1),
    Measure.restrict_restrict₀ (hf.1.nullMeasurableSet_lt aestronglyMeasurable_const),
    inter_comm _ s, hneg]

/-- Perturbing `g` by a constant `c` changes the `L¹` distance over `S` to `f` by at most
the `L¹` norm of `c`. -/
theorem integral_norm_add_const_sub_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [SeminormedAddCommGroup E] {S : Set α} {g f : α → E} (c : E)
    (hgf : IntegrableOn (fun t ↦ g t - f t) S μ) :
    (∫ t in S, ‖g t + c - f t‖ ∂μ) ≤ (∫ t in S, ‖g t - f t‖ ∂μ) + ∫ _ in S, ‖c‖ ∂μ := by
  by_cases hc : IntegrableOn (fun _ ↦ c) S μ
  · simpa only [add_sub_right_comm] using hgf.integral_norm_add_le hc
  · have hnot : ¬IntegrableOn (fun t ↦ ‖g t + c - f t‖) S μ := by
      intro h1
      have hgf' : IntegrableOn (fun t ↦ ‖g t - f t‖) S μ :=
        hgf.congr'_eNorm hgf.aestronglyMeasurable.norm (.of_forall fun t ↦ (eNorm_norm _).symm)
      refine hc ⟨aestronglyMeasurable_const, lt_of_le_of_lt (lintegral_mono fun t ↦ ?_)
        (h1.add hgf').2⟩
      rw [← ofReal_norm, ← ofReal_norm, Pi.add_apply,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact ENNReal.ofReal_le_ofReal <| by
        simpa [sub_sub_sub_cancel_right] using norm_sub_le (g t + c - f t) (g t - f t)
    rw [integral_undef hnot]
    exact add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
      (integral_nonneg fun _ ↦ norm_nonneg _)

/-- If finitely many pairwise disjoint pieces `P i` cover `s \ Z`, `g` is injective on `s`, and
the seam image `g '' (s ∩ Z)` is null, then the integral over `g '' s` splits as the sum of the
integrals over `g '' (P i ∩ s)`. -/
theorem setIntegral_image_eq_sum {E M F ι : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Fintype ι] {P : ι → Set M} {Z : Set M} {g : M → E} {s : Set M}
    (hcover : s \ Z ⊆ ⋃ i, P i) (hdisj : Pairwise (Disjoint on P)) (hg : InjOn g s)
    (μ : Measure E) (hZ : μ (g '' (s ∩ Z)) = 0) {C : E → F} (hC : IntegrableOn C (g '' s) μ)
    (hT : ∀ i, NullMeasurableSet (g '' (P i ∩ s)) μ) :
    ∫ y in g '' s, C y ∂μ = ∑ i, ∫ y in g '' (P i ∩ s), C y ∂μ := by
  have hpair : Pairwise (AEDisjoint μ on fun i ↦ g '' (P i ∩ s)) := fun i k hik ↦
    (((hdisj hik).mono inter_subset_left inter_subset_left).image hg inter_subset_right
      inter_subset_right).aedisjoint
  have hsub : (⋃ i, g '' (P i ∩ s)) ⊆ g '' s :=
    iUnion_subset fun i ↦ image_mono inter_subset_right
  have hdiff : g '' s \ ⋃ i, g '' (P i ∩ s) ⊆ g '' (s ∩ Z) := by
    rintro _ ⟨⟨x, hxs, rfl⟩, hnot⟩
    refine ⟨x, ⟨hxs, ?_⟩, rfl⟩
    by_contra hxZ
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ⟨hxs, hxZ⟩)
    exact hnot (mem_iUnion.mpr ⟨i, x, ⟨hi, hxs⟩, rfl⟩)
  have hae : (⋃ i, g '' (P i ∩ s)) =ᵐ[μ] g '' s :=
    ae_eq_set.mpr ⟨measure_mono_null (sdiff_eq_empty.mpr hsub).subset (by simp),
      measure_mono_null hdiff hZ⟩
  rw [setIntegral_congr_set hae.symm, integral_iUnion_ae hT hpair (hC.mono_set hsub), tsum_fintype]

/-- The sine is integrable on a set of finite measure. -/
theorem integrableOn_sin_of_measure_ne_top {ν : Measure ℝ} {s : Set ℝ} (hs : ν s ≠ ∞) :
    IntegrableOn (fun x : ℝ ↦ Real.sin x) s ν := by
  have : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.mpr hs
  exact Integrable.of_bound (by fun_prop) 1
    (ae_of_all _ fun x ↦ by simpa using Real.abs_sin_le_one x)

/-- The unit-circle exponential `x ↦ exp (t x I)` is integrable on a set of finite measure. -/
theorem integrableOn_exp_ofReal_mul_I_of_measure_ne_top {ν : Measure ℝ} {s : Set ℝ} (t : ℝ)
    (hs : ν s ≠ ∞) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I)) s ν := by
  have : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.mpr hs
  exact Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
    simpa using (Complex.norm_exp_ofReal_mul_I (t * x)).le)

/-- A function which is almost everywhere positive on a set `s` of positive measure, and
integrable there, has positive integral over `s`. -/
theorem setIntegral_pos_of_ae_pos {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f : α → ℝ} (hs₀ : μ s ≠ 0) (hf : IntegrableOn f s μ)
    (hpos : ∀ᵐ t ∂μ.restrict s, 0 < f t) : 0 < ∫ t in s, f t ∂μ :=
  (integral_nonneg_of_ae (hpos.mono fun _ ht ↦ ht.le)).lt_of_ne fun h ↦ hs₀ <|
    Measure.restrict_eq_zero.mp <|
      TauCeti.MeasureTheory.measure_eq_zero_of_integral_eq_zero_of_ae_pos hpos hf h.symm

section Reciprocal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} {a : α → ℝ} {lam M : ℝ}

/-- If `λ ≤ a ≤ M` almost everywhere on a set `s`, with `λ > 0`, then `∫_s a⁻¹ ≥ μ(s) / M`. -/
theorem div_le_setIntegral_inv (hlam : 0 < lam) (ha : AEStronglyMeasurable a (μ.restrict s))
    (haM : ∀ᵐ t ∂μ.restrict s, lam ≤ a t ∧ a t ≤ M) :
    μ.real s / M ≤ ∫ t in s, (a t)⁻¹ ∂μ := by
  by_cases hs : μ s = ∞
  · rw [measureReal_def, hs, ENNReal.toReal_top, zero_div]
    exact integral_nonneg_of_ae (haM.mono fun _ ht ↦ inv_nonneg.2 (hlam.le.trans ht.1))
  · have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
    have h := integral_mono_ae (integrable_const M⁻¹)
      (Integrable.of_bound ha.aemeasurable.inv.aestronglyMeasurable _
        ((haM.mono fun _ ht ↦ ht.1).norm_inv_le_inv hlam))
      (haM.mono fun _ ht ↦ inv_anti₀ (hlam.trans_le ht.1) ht.2)
    rwa [setIntegral_const, smul_eq_mul, ← div_eq_mul_inv] at h

/-- If `a ≥ λ > 0` almost everywhere on a set `s` of finite measure, then
`∫_s a⁻¹ ≤ μ(s) / λ`. -/
theorem setIntegral_inv_le_div (hs : μ s ≠ ∞) (hlam : 0 < lam)
    (hlama : ∀ᵐ t ∂μ.restrict s, lam ≤ a t) :
    ∫ t in s, (a t)⁻¹ ∂μ ≤ μ.real s / lam := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  by_cases hi : Integrable (fun t => (a t)⁻¹) (μ.restrict s)
  · have h := integral_mono_ae hi (integrable_const lam⁻¹)
      (hlama.mono fun _ ht => inv_anti₀ hlam ht)
    rwa [setIntegral_const, smul_eq_mul, ← div_eq_mul_inv] at h
  · rw [integral_undef hi]
    exact div_nonneg measureReal_nonneg hlam.le

/-- If `a ≥ λ > 0` almost everywhere on a set `s` of positive finite measure, then
`∫_s a⁻¹ > 0`. -/
theorem setIntegral_inv_pos (hs₀ : μ s ≠ 0) (hs : μ s ≠ ∞) (hlam : 0 < lam)
    (ha : AEStronglyMeasurable a (μ.restrict s)) (hlama : ∀ᵐ t ∂μ.restrict s, lam ≤ a t) :
    0 < ∫ t in s, (a t)⁻¹ ∂μ :=
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  setIntegral_pos_of_ae_pos hs₀ (Integrable.of_bound ha.aemeasurable.inv.aestronglyMeasurable _
    (hlama.norm_inv_le_inv hlam)) (hlama.mono fun _ ht => inv_pos.2 (hlam.trans_le ht))

/-- If `a ≥ λ > 0` almost everywhere on `s`, then `|∫_s a⁻¹ G| ≤ λ⁻¹ ∫_s |G|` for every `G`
integrable on `s`. -/
theorem abs_setIntegral_inv_mul_le (hlam : 0 < lam) (hlama : ∀ᵐ t ∂μ.restrict s, lam ≤ a t)
    {G : α → ℝ} (hG : IntegrableOn G s μ) :
    |∫ t in s, (a t)⁻¹ * G t ∂μ| ≤ lam⁻¹ * ∫ t in s, |G t| ∂μ := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hG.abs.const_mul _) ?_
  filter_upwards [hlama.norm_inv_le_inv hlam] with t ht
  rw [norm_mul, Real.norm_eq_abs (G t)]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

end Reciprocal

/-- If `m ≤ K σ(r)` for every `r ∈ [a, a + K]`, with `K ≥ 0` and `σ` integrable there, then `m` is
at most the integral of `σ` over `[a, a + K]`. -/
theorem le_setIntegral_Icc_add_of_le_mul {σ : ℝ → ℝ} {a K m : ℝ} (hK : 0 ≤ K)
    (hσ : IntegrableOn σ (Icc a (a + K))) (hm : ∀ r ∈ Icc a (a + K), m ≤ K * σ r) :
    m ≤ ∫ r in Icc a (a + K), σ r := by
  rcases hK.eq_or_lt with rfl | hK
  · simpa using hm a (by simp)
  · have h := setIntegral_ge_of_const_le_real measurableSet_Icc (by simp)
      (fun r hr ↦ (div_le_iff₀' hK).2 (hm r hr)) hσ
    simpa [hK.le, hK.ne'] using h

/-- **Integrating a bound by a combination of two functions.** If `0 ≤ f ≤ c₁ g₁ + c₂ g₂` on a
set `s`, with `g₁` and `g₂` integrable on `s`, then `∫_s f ≤ c₁ ∫_s g₁ + c₂ ∫_s g₂`. -/
theorem setIntegral_le_mul_add_mul_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f g₁ g₂ : α → ℝ} {c₁ c₂ : ℝ} (hf : ∀ x ∈ s, 0 ≤ f x)
    (hg₁ : IntegrableOn g₁ s μ) (hg₂ : IntegrableOn g₂ s μ)
    (h : ∀ x ∈ s, f x ≤ c₁ * g₁ x + c₂ * g₂ x) :
    ∫ x in s, f x ∂μ ≤ c₁ * (∫ x in s, g₁ x ∂μ) + c₂ * ∫ x in s, g₂ x ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hg₁.const_mul c₁) (hg₂.const_mul c₂)]
  exact setIntegral_mono_of_nonneg hf h ((hg₁.const_mul c₁).add (hg₂.const_mul c₂))

/-- **Integrating a bound whose second part is only controlled in lower integral.** If
`f ≤ c₁ g₁ + c₂ g₂` almost everywhere with `f` and `g₁` integrable, `c₂ ≥ 0`, and the lower
integral of `g₂` is at most `E ≥ 0`, then `∫ f ≤ c₁ ∫ g₁ + c₂ E`. No integrability of `g₂` is
needed. -/
theorem integral_le_mul_add_mul_of_lintegral_ofReal_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g₁ g₂ : α → ℝ} {c₁ c₂ E : ℝ} (hc₂ : 0 ≤ c₂)
    (hf : Integrable f μ) (hg₁ : Integrable g₁ μ)
    (h : ∀ᵐ x ∂μ, f x ≤ c₁ * g₁ x + c₂ * g₂ x) (hE0 : 0 ≤ E)
    (hE : ∫⁻ x, ENNReal.ofReal (g₂ x) ∂μ ≤ ENNReal.ofReal E) :
    ∫ x, f x ∂μ ≤ c₁ * (∫ x, g₁ x ∂μ) + c₂ * E := by
  have hsub : ∫ x, (f x - c₁ * g₁ x) ∂μ ≤ c₂ * E := by
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc₂ hE0)).1 ?_
    calc ENNReal.ofReal (∫ x, (f x - c₁ * g₁ x) ∂μ)
        ≤ ∫⁻ x, ENNReal.ofReal (f x - c₁ * g₁ x) ∂μ :=
          TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
      _ ≤ ∫⁻ x, ENNReal.ofReal c₂ * ENNReal.ofReal (g₂ x) ∂μ :=
          lintegral_mono_ae <| h.mono fun x hx ↦ by
            rw [← ENNReal.ofReal_mul hc₂]
            exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mpr hx)
      _ = ENNReal.ofReal c₂ * ∫⁻ x, ENNReal.ofReal (g₂ x) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal c₂ * ENNReal.ofReal E := by gcongr
      _ = ENNReal.ofReal (c₂ * E) := (ENNReal.ofReal_mul hc₂).symm
  rw [integral_sub hf (hg₁.const_mul c₁), integral_const_mul] at hsub
  linarith

/-- A function bounded by `K` on a set `s` of finite measure and vanishing off it has
`∫ ‖f‖ ≤ K |s|`. -/
theorem integral_norm_le_of_forall_compl_eq_zero {X E : Type*} [MeasurableSpace X]
    {mu : Measure X} [SeminormedAddCommGroup E] {f : X → E} {s : Set X} {K : ℝ}
    (hs : mu s < ∞) (hfK : ∀ x ∈ s, ‖f x‖ ≤ K) (hf0 : ∀ x ∉ s, f x = 0) :
    ∫ x, ‖f x‖ ∂mu ≤ K * mu.real s := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hf0 x hx, norm_zero]]
  exact (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hs
    fun x hx => (norm_norm (f x)).trans_le (hfK x hx))

open Metric in
/-- A function bounded by `K` on a closed ball and vanishing off it has `∫_s ψ² ≤ K² |B|` over
every set `s`, where `B` is the closed ball. -/
theorem setIntegral_sq_le_of_support_subset_closedBall {E : Type*} [PseudoMetricSpace E]
    [ProperSpace E] [MeasurableSpace E] {mu : Measure E}
    [IsFiniteMeasureOnCompacts mu] {s : Set E} {ψ : E → ℝ} {x₀ : E} {R K : ℝ}
    (hψs : support ψ ⊆ closedBall x₀ R) (hψK : ∀ x ∈ closedBall x₀ R, ‖ψ x‖ ≤ K) :
    ∫ x in s, ψ x ^ 2 ∂mu ≤ K ^ 2 * mu.real (closedBall x₀ R) := by
  have h1 : ∫ x in s, ‖ψ x ^ 2‖ ∂mu ≤ K ^ 2 * (mu.restrict s).real (closedBall x₀ R) :=
    integral_norm_le_of_forall_compl_eq_zero
      ((Measure.restrict_apply_le s _).trans_lt measure_closedBall_lt_top)
      (fun x hx ↦ by
        simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hψK x hx) 2)
      (fun x hx ↦ by simp [notMem_support.1 fun hx' ↦ hx (hψs hx')])
  calc ∫ x in s, ψ x ^ 2 ∂mu = ∫ x in s, ‖ψ x ^ 2‖ ∂mu := by simp [Real.norm_eq_abs]
    _ ≤ K ^ 2 * (mu.restrict s).real (closedBall x₀ R) := h1
    _ ≤ K ^ 2 * mu.real (closedBall x₀ R) := by
        gcongr
        exact ENNReal.toReal_mono measure_closedBall_lt_top.ne (Measure.restrict_apply_le s _)

/-- A function continuous on a compact set `K` is integrable against every measure finite on
compact sets and carried by `K`. -/
theorem integrable_of_continuousOn_of_measure_compl_eq_zero {X F : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K) (hμK : μ Kᶜ = 0) {h : X → F}
    (hh : ContinuousOn h K) : Integrable h μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμK)]
  exact hh.integrableOn_compact hK

/-- A function bounded by `C` on a set `s` integrates against a finite measure `μ` carried by `s`
to at most `C μ(X)`. -/
theorem norm_integral_le_of_measure_compl_eq_zero {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} [IsFiniteMeasure μ] {s : Set X}
    (hμs : μ sᶜ = 0) {h : X → F} {C : ℝ} (hC : ∀ x ∈ s, ‖h x‖ ≤ C) :
    ‖∫ x, h x ∂μ‖ ≤ C * μ.real univ :=
  norm_integral_le_of_norm_le_const <| Filter.mem_of_superset (mem_ae_iff.2 hμs) hC

/-- If `f₀` is almost everywhere the zero extension `1_s f` of `f` and `Φ x 0 = 0` for every
`x`, then the integral of `Φ x (f₀ x)` over the whole space is the integral of `Φ x (f x)`
over `s`. -/
theorem integral_eq_setIntegral_of_ae_eq_indicator {X E G : Type*} [MeasurableSpace X] [Zero E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure X} {s : Set X}
    (hs : NullMeasurableSet s μ) {f f₀ : X → E} (Φ : X → E → G) (hΦ : ∀ x, Φ x 0 = 0)
    (h : f₀ =ᵐ[μ] s.indicator f) :
    ∫ x, Φ x (f₀ x) ∂μ = ∫ x in s, Φ x (f x) ∂μ := by
  rw [← integral_indicator₀ hs]
  refine integral_congr_ae (h.mono fun x hx => ?_)
  by_cases hx' : x ∈ s <;> simp [hx, hx', hΦ]

/-- Integrating against the indicator of a measurable set, with values in any scalars acting on
the target, is integrating over that set: `∫ 1_s • f = ∫_s f`. -/
theorem integral_indicator_one_smul {α 𝕜 E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MonoidWithZero 𝕜] [MulActionWithZero 𝕜 E] {μ : Measure α} {f : α → E}
    {s : Set α} (hs : MeasurableSet s) :
    ∫ x, s.indicator (fun _ ↦ (1 : 𝕜)) x • f x ∂μ = ∫ x in s, f x ∂μ := by
  simp_rw [← indicator_smul_apply_left, one_smul]
  exact integral_indicator hs

/-- Integrating against the `Lᵖ` indicator class of a measurable set of finite measure is
integrating over that set: `∫ 𝟙_s • f = ∫_s f`. -/
theorem integral_indicatorConstLp_one_smul {α 𝕜 E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing 𝕜] [Module 𝕜 E] {μ : Measure α}
    {p : ℝ≥0∞} {f : α → E} {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    ∫ x, indicatorConstLp p hs hμs (1 : 𝕜) x • f x ∂μ = ∫ x in s, f x ∂μ := by
  rw [← integral_indicator_one_smul (𝕜 := 𝕜) hs]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := (1 : 𝕜))]
    with x hx
  rw [hx]

/-- If `h` vanishes off `B` and has integral zero, its pairing with `φ` only sees `φ - c` on `B`,
for any constant `c`: `∫ h φ = ∫_B (φ - c) h`. -/
theorem integral_mul_eq_setIntegral_sub_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {B : Set α} {h : α → ℝ}
    (hh : Integrable h (μ.restrict B)) (hsupp : ∀ᵐ x ∂μ, x ∉ B → h x = 0)
    (hmean : ∫ x, h x ∂μ = 0) (φ : α → ℝ) (c : ℝ) :
    ∫ x, h x * φ x ∂μ = ∫ x in B, (φ x - c) * h x ∂μ := by
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := B)
    (by filter_upwards [hsupp] with x hx hxB; rw [hx hxB, zero_mul])]
  by_cases hint : Integrable (fun x ↦ (φ x - c) * h x) (μ.restrict B)
  · calc ∫ x in B, h x * φ x ∂μ = ∫ x in B, ((φ x - c) * h x + c * h x) ∂μ :=
          integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      _ = _ := by
          rw [integral_add hint (hh.const_mul c), integral_const_mul,
            (setIntegral_eq_integral_of_ae_compl_eq_zero hsupp).trans hmean, mul_zero, add_zero]
  · have hnot : ¬Integrable (fun x ↦ h x * φ x) (μ.restrict B) := fun h1 ↦
      hint <| (h1.sub (hh.const_mul c)).congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    rw [integral_undef hnot, integral_undef hint]

/-- If `f ≤ g` almost everywhere on `S` off `T`, with `f` almost everywhere nonnegative and
integrable on `T` and `g` almost everywhere nonnegative and integrable on `S`, then
`∫_S f ≤ ∫_S g + ∫_T f`. -/
theorem setIntegral_le_setIntegral_add_setIntegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} {S T : Set X} (hf0 : 0 ≤ᵐ[μ.restrict T] f)
    (hg0 : 0 ≤ᵐ[μ.restrict S] g) (hfi : IntegrableOn f T μ) (hgi : IntegrableOn g S μ)
    (hgf : ∀ᵐ z ∂μ.restrict S, z ∉ T → f z ≤ g z) :
    ∫ z in S, f z ∂μ ≤ (∫ z in S, g z ∂μ) + ∫ z in T, f z ∂μ := by
  by_cases hfS : IntegrableOn f S μ
  · set A : Set X := {z | g z < f z}
    have hA : NullMeasurableSet A (μ.restrict S) := hgi.1.nullMeasurableSet_lt hfS.1
    have hind : Integrable (A.indicator f) (μ.restrict S) := hfS.indicator₀ hA
    have hle : (μ.restrict S).restrict A ≤ μ.restrict T := Measure.le_iff.mpr fun E hE ↦ by
      calc ((μ.restrict S).restrict A) E
          = (μ.restrict S) (E ∩ A) := Measure.restrict_apply₀' hA
        _ ≤ (μ.restrict S) (E ∩ T) + (μ.restrict S) ((E ∩ A) \ T) := by
            calc (μ.restrict S) (E ∩ A)
                ≤ (μ.restrict S) ((E ∩ T) ∪ ((E ∩ A) \ T)) :=
                  measure_mono fun z hz ↦ by by_cases hzT : z ∈ T <;> simp [hz.1, hz.2, hzT]
              _ ≤ _ := measure_union_le _ _
        _ = (μ.restrict S) (E ∩ T) := by
            have h0 : (μ.restrict S) ((E ∩ A) \ T) = 0 :=
              measure_mono_null (fun z hz ↦ by
                have hgt : g z < f z := hz.1.2
                exact fun h ↦ hgt.not_ge (h hz.2)) hgf
            rw [h0, add_zero]
        _ ≤ μ (E ∩ T) := Measure.restrict_apply_le S _
        _ = (μ.restrict T) E := (Measure.restrict_apply hE).symm
    calc ∫ z in S, f z ∂μ ≤ ∫ z in S, (g z + A.indicator f z) ∂μ := by
          refine integral_mono_ae hfS (hgi.add hind) ?_
          filter_upwards [hg0] with z hzg
          by_cases hz : z ∈ A
          · rw [indicator_of_mem hz]
            exact le_add_of_nonneg_left hzg
          · rw [indicator_of_notMem hz, add_zero]
            exact not_lt.mp hz
      _ = (∫ z in S, g z ∂μ) + ∫ z in S, A.indicator f z ∂μ := integral_add hgi hind
      _ = (∫ z in S, g z ∂μ) + ∫ z in A, f z ∂(μ.restrict S) := by rw [integral_indicator₀ hA]
      _ ≤ (∫ z in S, g z ∂μ) + ∫ z in T, f z ∂μ :=
          add_le_add le_rfl (integral_mono_measure hle hf0 hfi)
  · rw [integral_undef hfS]
    exact add_nonneg (integral_nonneg_of_ae hg0) (integral_nonneg_of_ae hf0)

end TauCeti

/-- The integral of `conj (f x) * f x` is the real integral of `‖f x‖²`. -/
theorem MeasureTheory.integral_conj_mul_self {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (f : X → 𝕜) (μ : Measure X) :
    ∫ x, starRingEnd 𝕜 (f x) * f x ∂μ = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
  simp_rw [RCLike.conj_mul, ← RCLike.ofReal_pow, integral_ofReal]

/-- A continuous square-integrable function `h` with `∫ conj (h x) * h x = 0` vanishes, against a
measure positive on nonempty open sets. -/
theorem Continuous.eq_zero_of_integral_conj_mul_self_eq_zero {X 𝕜 : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [RCLike 𝕜] {μ : Measure X}
    [μ.IsOpenPosMeasure] {h : X → 𝕜} (hc : Continuous h) (hL : MemLp h 2 μ)
    (h0 : ∫ x, starRingEnd 𝕜 (h x) * h x ∂μ = 0) : h = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  have hpos := MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (μ := μ) (f :=
    fun x => ‖h x‖ ^ 2)
    (x := x) (by fun_prop) (hL.integrable_norm_pow two_ne_zero) (fun _ => by positivity)
    (by simpa using hx)
  rw [integral_conj_mul_self, RCLike.ofReal_eq_zero] at h0
  exact hpos.ne' h0

namespace MeasureTheory

/-- If `a < b` and `μ [a, b]` is finite, the integral of half the difference of the shifted
signs gives the mass of `(a, b)` plus half the mass of each endpoint. -/
theorem Measure.integral_sign_sub_sub_sign_sub_div_two (μ : Measure ℝ) {a b : ℝ} (hab : a < b)
    (hμ : μ (Icc a b) ≠ ∞) :
    (∫ x, (Real.sign (b - x) - Real.sign (a - x)) / 2 ∂μ) =
      μ.real (Ioo a b) + (μ.real {a} + μ.real {b}) / 2 := by
  simp_rw [Real.sign_sub_sub_sign_sub_div_two hab]
  have hi {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Icc a b) :
      Integrable (s.indicator (1 : ℝ → ℝ)) μ :=
    (integrableOn_const (measure_ne_top_of_subset hsub hμ)).integrable_indicator hs
  have ha := hi (measurableSet_singleton a) (singleton_subset_iff.mpr ⟨le_rfl, hab.le⟩)
  have hb := hi (measurableSet_singleton b) (singleton_subset_iff.mpr ⟨hab.le, le_rfl⟩)
  rw [integral_add (hi measurableSet_Ioo Ioo_subset_Icc_self) ?_, integral_div,
    integral_add ha hb, integral_indicator_one measurableSet_Ioo,
    integral_indicator_one (measurableSet_singleton a),
    integral_indicator_one (measurableSet_singleton b)]
  exact (ha.add hb).div_const 2

/-- An integral over `T` splits along finitely many pairwise disjoint measurable sets `A i ⊆ T`
into the integral over the rest `T \ ⋃ i, A i` plus the sum of the integrals over the `A i`. -/
theorem setIntegral_eq_setIntegral_sdiff_iUnion_add_sum {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] {ν : Measure α} {T : Set α}
    {A : ι → Set α} (hAm : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Disjoint on A))
    (hAT : ∀ i, A i ⊆ T) {f : α → E} (hf : IntegrableOn f T ν) :
    ∫ x in T, f x ∂ν = (∫ x in T \ ⋃ i, A i, f x ∂ν) + ∑ i, ∫ x in A i, f x ∂ν := by
  conv_lhs => rw [← sdiff_union_of_subset (iUnion_subset hAT)]
  rw [setIntegral_union disjoint_sdiff_left (MeasurableSet.iUnion hAm)
    (hf.mono_set sdiff_subset) (hf.mono_set (iUnion_subset hAT)),
    integral_iUnion_fintype hAm hAd fun i ↦ hf.mono_set (hAT i)]

/-- The integrals over the adjacent intervals `(a, b]` and `(b, c]` add up to the integral over
`(a, c]`. The measure may charge points. -/
theorem setIntegral_Ioc_add_setIntegral_Ioc {α E : Type*} [LinearOrder α] [TopologicalSpace α]
    [ClosedIicTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f : α → E} {a b c : α} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Ioc a c) μ) :
    (∫ x in Ioc a b, f x ∂μ) + ∫ x in Ioc b c, f x ∂μ = ∫ x in Ioc a c, f x ∂μ := by
  rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hf.mono_set (Ioc_subset_Ioc_right hbc)) (hf.mono_set (Ioc_subset_Ioc_left hab)),
    Ioc_union_Ioc_eq_Ioc hab hbc]

/-- For a monotone sequence `u` that is not bounded above, the integrals of `f` over the intervals
`(u n, u (n + 1)]` add up to its integral over `(u 0, ∞)`. The measure may charge points. -/
theorem IntegrableOn.hasSum_setIntegral_Ioc {α E : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f : α → E} {u : ℕ → α} (hf : IntegrableOn f (Ioi (u 0)) μ)
    (hu : Monotone u) (hbdd : ¬BddAbove (range u)) :
    HasSum (fun n ↦ ∫ x in Ioc (u n) (u (n + 1)), f x ∂μ) (∫ x in Ioi (u 0), f x ∂μ) := by
  have hunion : ⋃ n, Ioc (u n) (u (n + 1)) = Ioi (u 0) :=
    iUnion_Ioc_map_succ_eq_Ioi (fun n ↦ hu n.zero_le) hbdd
  rw [← hunion] at hf ⊢
  exact hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hu.pairwise_disjoint_on_Ioc_succ hf

/-- Subtracting a constant `c` from a function integrable on a set `s` of finite measure subtracts
`μ(s) • c` from its integral over `s`. -/
theorem setIntegral_sub_const {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure α} {s : Set α} {f : α → E} (hs : μ s ≠ ∞)
    (hf : IntegrableOn f s μ) (c : E) :
    ∫ x in s, (f x - c) ∂μ = ∫ x in s, f x ∂μ - μ.real s • c := by
  rw [integral_sub hf (integrableOn_const hs), setIntegral_const]

/-- An almost everywhere upper bound on a measurable set `t` bounds the integral over
any finite-measure intersection `s ∩ t` by the mass of `t` under `μ.restrict s` times the bound. -/
theorem IntegrableOn.setIntegral_inter_le_of_ae_le_const {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [PartialOrder E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [ClosedIciTopology E]
    {μ : Measure α} {s t : Set α} {f : α → E} {c : E} (hf : IntegrableOn f (s ∩ t) μ)
    (ht : MeasurableSet t) (hfin : μ (s ∩ t) ≠ ∞) (hle : ∀ᵐ x ∂μ, x ∈ t → f x ≤ c) :
    ∫ x in s ∩ t, f x ∂μ ≤ (μ.restrict s).real t • c := by
  rw [measureReal_restrict_apply ht, inter_comm t s, ← setIntegral_const]
  exact setIntegral_mono_ae_restrict hf (integrableOn_const hfin)
    (ae_restrict_of_ae_restrict_of_subset inter_subset_right ((ae_restrict_iff' ht).2 hle))

/-- The pairing of an integrable function `f` on `Ω` with a function `g` bounded by `S` on
`V ⊆ Ω` is at most `S ∫_Ω |f|`. -/
theorem setIntegral_mul_le_mul_setIntegral_abs {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {V Ω : Set α} {f g : α → ℝ} {S : ℝ} (hVΩ : V ⊆ Ω)
    (hf : IntegrableOn f Ω ν) (hS0 : 0 ≤ S) (hgS : ∀ᵐ x ∂ν.restrict V, |g x| ≤ S) :
    ∫ x in V, f x * g x ∂ν ≤ S * ∫ x in Ω, |f x| ∂ν := by
  have hbound : ∀ᵐ x ∂ν.restrict V, ‖f x * g x‖ ≤ S * |f x| := by
    filter_upwards [hgS] with x hx
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hfV : IntegrableOn f V ν := hf.mono_set hVΩ
  have hΔV : IntegrableOn (fun x => S * |f x|) V ν := hfV.abs.const_mul S
  calc _ ≤ ‖∫ x in V, f x * g x ∂ν‖ := Real.le_norm_self _
    _ ≤ ∫ x in V, S * |f x| ∂ν := norm_integral_le_of_norm_le hΔV hbound
    _ = S * ∫ x in V, |f x| ∂ν := integral_const_mul S _
    _ ≤ S * ∫ x in Ω, |f x| ∂ν :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hf.abs
          (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ hVΩ)) hS0

/-- A bound on the Bochner integral of `‖f‖ ^ 2` over `A` bounds the Lebesgue integral of
`‖f‖ₑ ^ 2`. -/
theorem setLIntegral_enorm_sq_le_ofReal {α E : Type*} [MeasurableSpace α]
    [SeminormedAddGroup E] {ν : Measure α} {A : Set α} {f : α → E} {c : ℝ}
    (hf : IntegrableOn (fun x => ‖f x‖ ^ 2) A ν) (h : ∫ x in A, ‖f x‖ ^ 2 ∂ν ≤ c) :
    ∫⁻ x in A, ‖f x‖ₑ ^ 2 ∂ν ≤ ENNReal.ofReal c :=
  (MeasureTheory.Integrable.lintegral_enorm_pow_eq_ofReal_integral hf).trans_le
    (ENNReal.ofReal_le_ofReal h)

/-- Let `f` be almost everywhere strongly measurable and almost everywhere nonnegative on `Ω ⊆ S`.
If the Lebesgue integral of `ENNReal.ofReal ∘ f` over `S` is at most `ENNReal.ofReal E` with
`E ≥ 0`, then `f` is integrable on `Ω` and its Bochner integral over `Ω` is at most `E`. -/
theorem integrableOn_and_setIntegral_le_of_setLIntegral_ofReal_le {α : Type*}
    [MeasurableSpace α] {ν : Measure α} {S Ω : Set α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f (ν.restrict Ω)) (hf0 : 0 ≤ᵐ[ν.restrict Ω] f) (hΩS : Ω ⊆ S)
    {E : ℝ} (hE0 : 0 ≤ E) (hE : ∫⁻ x in S, ENNReal.ofReal (f x) ∂ν ≤ ENNReal.ofReal E) :
    IntegrableOn f Ω ν ∧ ∫ x in Ω, f x ∂ν ≤ E := by
  have h := TauCeti.MeasureTheory.integrable_and_integral_le_of_lintegral_ofReal_le hf hf0
    (E := E.toNNReal) ((lintegral_mono_set hΩS).trans hE)
  exact ⟨h.1, h.2.trans_eq (Real.coe_toNNReal _ hE0)⟩

/-- Let `f` be almost everywhere strongly measurable and nonnegative on `Ω ⊆ S`, where `Ω`
need not be measurable. If the Lebesgue integral of `ENNReal.ofReal ∘ f` over `S` is at most
`ENNReal.ofReal E` with `E ≥ 0`, then `f` is integrable on `Ω` and its Bochner integral over `Ω`
is at most `E`. -/
theorem integrableOn_and_setIntegral_le_of_nonneg_of_setLIntegral_ofReal_le {α : Type*}
    [MeasurableSpace α] {ν : Measure α} {S Ω : Set α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f (ν.restrict Ω)) (hf0 : ∀ x ∈ Ω, 0 ≤ f x) (hΩS : Ω ⊆ S)
    {E : ℝ} (hE0 : 0 ≤ E) (hE : ∫⁻ x in S, ENNReal.ofReal (f x) ∂ν ≤ ENNReal.ofReal E) :
    IntegrableOn f Ω ν ∧ ∫ x in Ω, f x ∂ν ≤ E :=
  integrableOn_and_setIntegral_le_of_setLIntegral_ofReal_le hf
    ((ae_restrict_iff₀ (aestronglyMeasurable_const.nullMeasurableSet_le hf)).2
      (ae_of_all _ hf0)) hΩS hE0 hE

/-- The integral over `S × B` of a function `f` of the second coordinate is the integral over
`S × β` of `f` times the indicator of `B`. -/
theorem setIntegral_prod_eq_setIntegral_prod_univ_indicator {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure (α × β)) (S : Set α)
    {B : Set β} (hB : MeasurableSet B) (f : β → E) :
    ∫ p in S ×ˢ B, f p.2 ∂μ = ∫ p in S ×ˢ univ, B.indicator f p.2 ∂μ := by
  simp only [← indicator_comp_right (s := B) (g := f) Prod.snd]
  rw [setIntegral_indicator (measurable_snd hB), ← univ_prod, prod_inter_prod, inter_univ,
    univ_inter]
  simp only [Function.comp_apply]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- If `H`, `S` and `T` are disjoint, with `S` and `T` measurable, then the integral of `f` over `S`
is bounded by its integrals over `H ∪ (S ∪ T)`, `H` and `T`. -/
theorem norm_setIntegral_le_add_of_disjoint {f : α → E} {H S T : Set α}
    (hf : IntegrableOn f (H ∪ (S ∪ T)) μ)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hHST : Disjoint H (S ∪ T))
    (hST : Disjoint S T) :
    ‖∫ x in S, f x ∂μ‖ ≤
      ‖∫ x in H ∪ (S ∪ T), f x ∂μ‖ + ‖∫ x in H, f x ∂μ‖ + ‖∫ x in T, f x ∂μ‖ := by
  have hfH : IntegrableOn f H μ := hf.mono_set subset_union_left
  have hfS : IntegrableOn f S μ := hf.mono_set (subset_union_left.trans subset_union_right)
  have hfT : IntegrableOn f T μ := hf.mono_set (subset_union_right.trans subset_union_right)
  rw [setIntegral_union hHST (hS.union hT) hfH (hfS.union hfT), setIntegral_union hST hT hfS hfT]
  set a := ∫ x in H, f x ∂μ
  set b := ∫ x in S, f x ∂μ
  set c := ∫ x in T, f x ∂μ
  calc ‖b‖ = ‖a + (b + c) - a - c‖ := by congr 1; abel
    _ ≤ ‖a + (b + c) - a‖ + ‖c‖ := norm_sub_le _ _
    _ ≤ ‖a + (b + c)‖ + ‖a‖ + ‖c‖ := by gcongr; exact norm_sub_le _ _

/-- On every set `A`, the set integrals of any two functions differ by at most their `L¹`
distance. -/
theorem edist_setIntegral_le_eLpNorm_sub (f g : α → E) (A : Set α) :
    edist (∫ x in A, f x ∂μ) (∫ x in A, g x ∂μ) ≤ eLpNorm (f - g) 1 μ := by
  by_cases hfg : AEStronglyMeasurable (f - g) μ
  · by_cases hf : AEStronglyMeasurable f (μ.restrict A)
    · have hg : AEStronglyMeasurable g (μ.restrict A) :=
        (hf.sub hfg.restrict).congr (.of_forall fun x ↦ by simp)
      rw [eDist_eq_eNorm_sub]
      exact (TauCeti.MeasureTheory.enorm_integral_sub_integral_le_lintegral_enorm_sub hf hg).trans
        ((setLIntegral_le_lintegral A fun x ↦ ‖f x - g x‖ₑ).trans lintegral_eNorm_le_eLpNorm_one)
    · have hg : ¬AEStronglyMeasurable g (μ.restrict A) := fun hg ↦
        hf ((hfg.restrict.add hg).congr (.of_forall fun x ↦ by simp))
      simp [integral_non_aestronglyMeasurable hf, integral_non_aestronglyMeasurable hg]
  · simp [eLpNorm_of_not_aestronglyMeasurable hfg]

end MeasureTheory

/-- Continuity of `f` on the closed box `Set.Icc a b` gives integrability on every slice `x i = c`
for `c ∈ Set.Icc (a i) (b i)`, against any measure finite on compact sets. -/
theorem ContinuousOn.integrableOn_insertNth_Icc {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ j, Preorder (α j)] [∀ j, TopologicalSpace (α j)]
    {E : Type*} [NormedAddCommGroup E]
    {a b : ∀ j, α j} {f : (∀ j, α j) → E}
    (hf : ContinuousOn f (Icc a b)) (i : Fin (n + 1))
    [MeasurableSpace (∀ j, α (i.succAbove j))]
    [OpensMeasurableSpace (∀ j, α (i.succAbove j))]
    [CompactIccSpace (∀ j, α (i.succAbove j))] [T2Space (∀ j, α (i.succAbove j))]
    {μ : Measure (∀ j, α (i.succAbove j))} [IsFiniteMeasureOnCompacts μ]
    {c : α i} (hc : c ∈ Icc (a i) (b i)) :
    IntegrableOn (fun x ↦ f (i.insertNth c x))
      (Icc (fun j ↦ a (i.succAbove j)) (fun j ↦ b (i.succAbove j))) μ :=
  (hf.comp (continuousOn_const.finInsertNth i continuousOn_id) fun _ hx ↦
    Fin.insertNth_mem_Icc.mpr ⟨hc, hx⟩).integrableOn_Icc

/-- **A nonnegative function positive at one point has positive integral.** Let `μ` be a measure
positive on nonempty open sets and `f` a real function integrable and almost everywhere nonnegative
on a set `s`. If `f` is continuous within `s` and positive at a point `x₀` adherent to the interior
of `s`, as is every point of a closed box with nonempty interior or of a closed half-space, then the
integral of `f` over `s` is positive. -/
theorem ContinuousWithinAt.setIntegral_pos_of_mem_closure_interior {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure] {s : Set α} {f : α → ℝ} {x₀ : α}
    (hf : ContinuousWithinAt f s x₀) (hfi : IntegrableOn f s μ) (hnn : 0 ≤ᵐ[μ.restrict s] f)
    (hx₀' : x₀ ∈ closure (interior s)) (hpos : 0 < f x₀) :
    0 < ∫ x in s, f x ∂μ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hfi]
  obtain ⟨U, hUo, hxU, hUf⟩ := mem_nhdsWithin.mp (hf.eventually (lt_mem_nhds hpos))
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff.mp hx₀' U hUo hxU
  exact ((hUo.inter isOpen_interior).measure_pos μ ⟨z, hzU, hz⟩).trans_le
    (measure_mono fun y hy ↦ ⟨(hUf ⟨hy.1, interior_subset hy.2⟩).ne', interior_subset hy.2⟩)

/-- A nonnegative integrable function with zero set integral vanishes on the interior
if it is continuous there and the measure is positive on nonempty open sets.
This generalizes the vanishing step of `Function.Periodic.eqOn_zero_of_intervalIntegral_eq_zero`. -/
theorem ContinuousOn.eqOn_zero_of_setIntegral_eq_zero {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure] {s : Set α} {f : α → ℝ}
    (hf : ContinuousOn f (interior s)) (hfi : IntegrableOn f s μ)
    (h0 : 0 ≤ᵐ[μ.restrict s] f) (h : ∫ x in s, f x ∂μ = 0) : EqOn f 0 (interior s) :=
  Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset
    ((integral_eq_zero_iff_of_nonneg_ae h0 hfi).mp h)) isOpen_interior hf continuousOn_const
