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
continuous kernel with values in the unit circle, by dominated convergence. It also
records that the indicator function of a
bounded interval `[a, b)` is integrable against a locally finite measure, that the integral of
`|f|` over a set splits along the sign of `f`, that an integral over a set splits along finitely
many disjoint measurable subsets, that an almost everywhere positive function has positive
integral, that a continuous linear functional positive at almost every value of a function is
positive at its integral, in particular the functional `w ↦ Re (a * conj w)`, that a nonnegative
function has positive integral if it is continuous on a set and positive at a point adherent to its
interior, bounds for the integral of the reciprocal of a function bounded below by a positive
constant, the bound `∫_s ψ² ≤ K² |B|` for a function bounded by `K` and supported in a closed
ball `B`, the bound `∫ ‖f‖ ≤ K |s|` for a function bounded by `K` on a set `s` of finite measure
and vanishing off it, integrability and the bound `‖∫ h dμ‖ ≤ C μ(X)` against a finite measure `μ`
carried by a set on which `h` is continuous (and the set compact) or bounded by `C`, the integral
of `Φ x (f₀ x)` for an almost everywhere zero extension `f₀` of `f` from `s` and an integrand `Φ`
vanishing at `0`, the identity
`∫ 1_s • f = ∫_s f` for a measurable set `s`, the pairing
`∫ h φ = ∫_B (φ - c) h` of a function `h` of integral zero vanishing off `B`, and that a
continuous square-integrable function `h` with `∫ conj (h x) * h x = 0` vanishes, against a
measure positive on nonempty open sets.
It also bounds the integral over a measurable set `S` by integrals over unions with disjoint sets,
that a pointwise bound `m ≤ K σ` on `[a, a + K]` gives `m ≤ ∫_a^{a+K} σ`, that a pointwise
bound `0 ≤ f ≤ c₁ g₁ + c₂ g₂` integrates to the same bound for the integrals, also when `g₂` is
only controlled through its lower integral, and turns a bound
on the Lebesgue integral of a nonnegative function into integrability and a bound on its Bochner
integral. If the integral of a nonnegative function over a part of `s` is within `δ` of its integral
over `s`, then its integral over any measurable part of `s` disjoint from the first is less than
`δ`. Finally, the set integrals of two integrable functions over any set differ by at most their
`L¹` distance.

## Main statements

* `TauCeti.continuous_integral_of_compact_support`: the parametric integral of a jointly
  continuous integrand which vanishes unless `r ∈ K`, for compact `K`, is continuous.
* `TauCeti.continuousOn_setIntegral_of_isCompact_of_subset`: if an integrand is jointly
  continuous on a parameter set times a measurable compact `K`, integrating over any
  fixed subset of `K` is continuous on the parameter set.
* `TauCeti.continuous_integral_mul_circle`: the integral `x ↦ ∫ f(y) k(x, y) dμ(y)` of a function
  `f` against a jointly continuous `Circle`-valued kernel `k` is continuous.
* `TauCeti.integrable_indicator_Ico_one`: the indicator function of `[a, b)` is integrable.
* `MeasureTheory.Measure.integral_sign_sub_sub_sign_sub_div_two`: the integral of the half
  difference of two shifted signs gives the open interval mass with half weight at each endpoint.
* `TauCeti.setIntegral_abs_eq_sub`: the integral of `|f|` over `s` is the integral of `f` over the
  part of `s` where `f ≥ 0` minus its integral over the rest of `s`.
* `TauCeti.setIntegral_pos_of_ae_pos`: an integrable function that is almost everywhere positive
  on a set of positive measure has positive integral over it.
* `ContinuousLinearMap.map_setIntegral_pos_of_ae_pos`: if `L (f x) > 0` for a continuous linear
  functional `L` and almost every `x` in a set of positive measure, then `L (∫ f) > 0` over it.
* `TauCeti.re_mul_conj_setIntegral_pos_of_ae_pos`: if `Re (a * conj (f x)) > 0` for almost every `x`
  in a set of positive measure, then `Re (a * conj (∫ f)) > 0` over it.
* `TauCeti.div_le_setIntegral_inv`, `TauCeti.setIntegral_inv_le_div` and
  `TauCeti.setIntegral_inv_pos`: if `λ ≤ a ≤ M` almost everywhere on a set `s` of finite measure,
  with `λ > 0`, then `μ(s) / M ≤ ∫_s a⁻¹ ≤ μ(s) / λ`; the lower bound `a ≥ λ` alone gives the
  upper bound, and `∫_s a⁻¹ > 0` when `μ s > 0`.
* `TauCeti.abs_setIntegral_inv_mul_le`: if `λ ≤ a` almost everywhere on `s`, with `λ > 0`, then
  `|∫_s a⁻¹ G| ≤ λ⁻¹ ∫_s |G|` for every `G` integrable on `s`.
* `TauCeti.le_setIntegral_Icc_add_of_le_mul`: if `m ≤ K σ` on `[a, a + K]`, with `K > 0`, then
  `m ≤ ∫_a^{a+K} σ`.
* `TauCeti.setIntegral_le_mul_add_mul_of_le`: a pointwise bound `0 ≤ f ≤ c₁ g₁ + c₂ g₂` on a
  measurable set integrates to `∫_s f ≤ c₁ ∫_s g₁ + c₂ ∫_s g₂`.
* `TauCeti.integral_le_mul_add_mul_of_lintegral_ofReal_le`: a pointwise bound
  `0 ≤ f ≤ c₁ g₁ + c₂ g₂` with `∫⁻ g₂ ≤ E` integrates to `∫ f ≤ c₁ ∫ g₁ + c₂ E`.
* `TauCeti.setIntegral_sq_le_of_support_subset_closedBall`: a function bounded by `K` on a closed
  ball `B` and vanishing off it has `∫_s ψ² ≤ K² |B|` over every set `s`.
* `TauCeti.integral_norm_le_of_forall_compl_eq_zero`: a function bounded by `K` on a set `s` of
  finite measure and vanishing off it has `∫ ‖f‖ ≤ K |s|`.
* `TauCeti.integrable_of_continuousOn_of_measure_compl_eq_zero`,
  `TauCeti.norm_integral_le_of_measure_compl_eq_zero`: a function continuous on a compact set `K`
  is integrable against every finite measure carried by `K`, and a function bounded by `C` on a set
  `s` integrates against a finite measure `μ` carried by `s` to at most `C μ(X)`.
* `TauCeti.integral_eq_setIntegral_of_ae_eq_indicator`: if `f₀` is almost everywhere the zero
  extension `1_s f` and `Φ x 0 = 0`, then `∫ Φ x (f₀ x) = ∫_s Φ x (f x)`.
* `MeasureTheory.Integrable.integral_sub_indicator_div_mul_eq`: pairing a scaled difference
  of a constant and an indicator with a mean-zero function gives a scaled set integral.
* `TauCeti.integral_indicator_one_smul`: for measurable `s`, `∫ 1_s • f = ∫_s f`.
  `TauCeti.integral_indicatorConstLp_one_smul` is the same for the `Lᵖ` class `𝟙_s`.
* `MeasureTheory.integral_measureReal_inv_smul_indicator_one`: for null-measurable `s` with
  `0 < μ s < ∞`, the normalised indicator `(μ.real s)⁻¹ • 1_s` has integral one.
* `TauCeti.integral_mul_eq_setIntegral_sub_mul`: if `h` vanishes off `B` and has integral zero,
  then `∫ h φ = ∫_B (φ - c) h` for every constant `c`.
* `TauCeti.setIntegral_le_setIntegral_add_setIntegral`: if nonnegative `f` and `g` agree off a
  measurable set `T`, then `∫_S f ≤ ∫_S g + ∫_T f` on any set `S`.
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
* `MeasureTheory.integrable_iff_summable_of_forall_mem_eq`,
  `MeasureTheory.hasSum_integral_of_forall_mem_eq`: integration of a function that is constant on
  each set of a countable measurable partition.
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
* `MeasureTheory.IntegrableOn.setLIntegral_ofReal_lt_of_setIntegral_lt_add`: if the integral of a
  nonnegative `f` over `t ⊆ s` is within `δ` of its integral over `s`, then the Lebesgue integral of
  `f` over every measurable part of `s` disjoint from `t` is less than `δ`.
* `MeasureTheory.integral_conj_mul_self`: the integral of `conj (f x) * f x` is the real integral
  of `‖f x‖²`.
* `Continuous.eq_zero_of_integral_conj_mul_self_eq_zero`: a continuous square-integrable function
  `h` with `∫ conj (h x) * h x = 0` vanishes.
* `MeasureTheory.norm_setIntegral_le_add_of_disjoint`: the integral over `S` is bounded by the
  integrals over `H ∪ (S ∪ T)`, `H` and `T`, for disjoint `H`, `S`, `T`.
* `MeasureTheory.edist_setIntegral_le_eLpNorm_sub`: on every set, the set integrals of two
  integrable functions differ by at most their `L¹` distance.
* `ContinuousOn.integrableOn_insertNth_Icc`: continuity on a closed box `Set.Icc a b` gives
  integrability on every coordinate slice `x i = c` (`c ∈ Set.Icc (a i) (b i)`) against any
  measure finite on compact sets.
* `ContinuousOn.setIntegral_pos_of_mem_closure_interior`: a nonnegative function continuous on `s`
  and positive at a point of `s` adherent to the interior of `s` has positive integral over `s`.
-/

public section

open MeasureTheory Function Set
open scoped ComplexConjugate ENNReal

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

/-- A parametric set integral over `S ⊆ K` is continuous when `K` is measurable and compact
and the integrand is jointly continuous on the parameter set times `K`. -/
theorem continuousOn_setIntegral_of_isCompact_of_subset {P N F : Type*}
    [TopologicalSpace P] [TopologicalSpace N] [MeasurableSpace N] [OpensMeasurableSpace N]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure N} [IsFiniteMeasureOnCompacts μ] {A : Set P} {S K : Set N}
    {f : P → N → F} (hK : IsCompact K) (hKm : MeasurableSet K) (hSK : S ⊆ K)
    (hf : ContinuousOn (uncurry f) (A ×ˢ K)) :
    ContinuousOn (fun t ↦ ∫ x in S, f t x ∂μ) A := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν : Measure K := (μ.restrict S).comap Subtype.val
  have hν : ν univ = (μ.restrict S) K := by
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun _ hs ↦ hKm.subtype_image hs) _ MeasurableSet.univ, image_univ, Subtype.range_coe]
  have : IsFiniteMeasure ν := ⟨hν ▸ lt_of_le_of_lt (Measure.restrict_le_self _) hK.measure_lt_top⟩
  have hmap : Continuous (fun p : P × K ↦ (p.1, p.2.val)) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hcont : ContinuousOn (uncurry fun (t : P) (x : K) ↦ f t x) (A ×ˢ univ) :=
    hf.comp hmap.continuousOn (fun p hp ↦ ⟨hp.1, p.2.property⟩)
  refine (continuousOn_integral_of_compact_support (μ := ν) isCompact_univ hcont
    (fun _ _ _ hx ↦ (hx (mem_univ _)).elim)).congr ?_
  intro t _
  simp only [ν, integral_subtype_comap hKm, Measure.restrict_restrict hKm,
    inter_eq_right.mpr hSK]

/-- Integrating a function against a jointly continuous kernel with values in the unit circle gives
a continuous function: by dominated convergence if the function is integrable, and otherwise no
product with the kernel is integrable, so every integral is `0`. -/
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

/-- The indicator function of a bounded interval `[a, b)` is integrable against a locally finite
measure. -/
theorem integrable_indicator_Ico_one {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [LinearOrder α] [OrderClosedTopology α] [OpensMeasurableSpace α] [CompactIccSpace α]
    {μ : Measure α} [IsLocallyFiniteMeasure μ] (a b : α) :
    Integrable ((Ico a b).indicator (1 : α → ℝ)) μ :=
  (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico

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
    [NormedAddCommGroup E] {S : Set α} {g f : α → E} (c : E) (hS : μ S ≠ ⊤)
    (hg : IntegrableOn g S μ) (hf : IntegrableOn f S μ) :
    (∫ t in S, ‖g t + c - f t‖ ∂μ) ≤ (∫ t in S, ‖g t - f t‖ ∂μ) + ∫ _ in S, ‖c‖ ∂μ := by
  have h1 : Integrable (fun t ↦ ‖g t - f t‖) (μ.restrict S) := (hg.sub hf).norm
  rw [← integral_add h1 (integrableOn_const hS)]
  refine integral_mono ((hg.add (integrableOn_const hS)).sub hf).norm
    ((hg.sub hf).norm.add (integrableOn_const hS)) ?_
  intro t
  dsimp only
  have he : g t + c - f t = (g t - f t) + c := by abel
  rw [he]
  exact norm_add_le _ _

/-- If disjoint parametrizations `Q i` of a domain `D` cover the complement of a set of seams
`Z`, and `g` is injective on `s`, the integral over `g '' s` is the sum of the integrals over the
images `(g ∘ Q i) '' (D ∩ Q i ⁻¹' s)` of the pieces cut out by each parametrization, up to the
transport identity `hpiece` for each piece. The integrand need only be integrable on `g '' s`, and
the seams need only have a null image `g '' (s ∩ Z)`. -/
theorem mul_integral_image_eq_sum_pieces {E M ι : Type*} [MeasurableSpace E] [Fintype ι]
    {Q : ι → E → M} {D : Set E} {Z : Set M} (himage : (⋃ i, Q i '' D) = Zᶜ)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Q i '' D) (Q j '' D))) {g : M → E} {s : Set M}
    (hg : InjOn g s) (μ : Measure E) (hZ : μ (g '' (s ∩ Z)) = 0) {C : E → ℝ}
    (hC : IntegrableOn C (g '' s) μ)
    (c : ℝ) (V : ι → E → ℝ)
    (hT : ∀ i, MeasurableSet ((g ∘ Q i) '' (D ∩ Q i ⁻¹' s)))
    (hpiece : ∀ i, c * ∫ y in (g ∘ Q i) '' (D ∩ Q i ⁻¹' s), C y ∂μ =
      ∫ z in D ∩ Q i ⁻¹' s, V i z ∂μ) :
    c * ∫ y in g '' s, C y ∂μ = ∑ i, ∫ z in D ∩ Q i ⁻¹' s, V i z ∂μ := by
  have hpair : Pairwise (fun i k ↦ Disjoint ((g ∘ Q i) '' (D ∩ Q i ⁻¹' s))
      ((g ∘ Q k) '' (D ∩ Q k ⁻¹' s))) := fun i k hik ↦ by
    simp only [image_comp, image_inter_preimage]
    exact ((hdisj hik).mono inter_subset_left inter_subset_left).image hg inter_subset_right
      inter_subset_right
  have hcover : (⋃ i, (g ∘ Q i) '' (D ∩ Q i ⁻¹' s)) = g '' (s \ Z) := by
    simp only [image_comp, image_inter_preimage]
    rw [← image_iUnion, ← iUnion_inter, himage]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
    tauto
  have hsub : ∀ i, (g ∘ Q i) '' (D ∩ Q i ⁻¹' s) ⊆ g '' s := fun i ↦ by
    rw [image_comp, image_inter_preimage]
    exact image_mono inter_subset_right
  -- The seams contribute only the null image `g '' (s ∩ Z)`.
  have hae : g '' (s \ Z) =ᵐ[μ] g '' s := by
    have hsplit : g '' s = g '' (s \ Z) ∪ g '' (s ∩ Z) := by
      rw [← image_union, sdiff_union_inter]
    rw [hsplit]
    exact (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hZ)).symm
  rw [setIntegral_congr_set hae.symm, ← hcover,
    integral_iUnion_fintype hT hpair (fun i ↦ hC.mono_set (hsub i)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hpiece i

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

section Reciprocal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} {a : α → ℝ} {lam M : ℝ}

/-- A function which is almost everywhere positive on a set `s` of positive measure, and
integrable there, has positive integral over `s`. -/
theorem setIntegral_pos_of_ae_pos {f : α → ℝ} (hs₀ : μ s ≠ 0) (hf : IntegrableOn f s μ)
    (hpos : ∀ᵐ t ∂μ.restrict s, 0 < f t) : 0 < ∫ t in s, f t ∂μ := by
  have hnn : 0 ≤ᵐ[μ.restrict s] f := hpos.mono fun _ ht => ht.le
  refine (integral_nonneg_of_ae hnn).lt_of_ne fun h => hs₀ ?_
  have hF : ∀ᵐ _ ∂μ.restrict s, False :=
    (hpos.and ((integral_eq_zero_iff_of_nonneg_ae hnn hf).1 h.symm)).mono fun _ ht =>
      ht.1.ne' ht.2
  rwa [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hF

/-- If a continuous real-linear functional is positive at almost every value on a set `s` of
positive measure of a function integrable there, then it is positive at the integral over `s`. -/
theorem _root_.ContinuousLinearMap.map_setIntegral_pos_of_ae_pos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (L : E →L[ℝ] ℝ) {f : α → E}
    (hs₀ : μ s ≠ 0) (hf : IntegrableOn f s μ) (hpos : ∀ᵐ t ∂μ.restrict s, 0 < L (f t)) :
    0 < L (∫ t in s, f t ∂μ) := by
  rw [← L.integral_comp_comm hf]
  exact setIntegral_pos_of_ae_pos hs₀ (L.integrable_comp hf) hpos

/-- If almost every value on a set `s` of positive measure of a function integrable there makes an
acute angle with `a`, then so does its integral over `s`. -/
theorem re_mul_conj_setIntegral_pos_of_ae_pos {𝕜 : Type*} [RCLike 𝕜] {f : α → 𝕜} {a : 𝕜}
    (hs₀ : μ s ≠ 0) (hf : IntegrableOn f s μ)
    (hpos : ∀ᵐ t ∂μ.restrict s, 0 < RCLike.re (a * conj (f t))) :
    0 < RCLike.re (a * conj (∫ t in s, f t ∂μ)) :=
  (RCLike.reCLM ∘L ContinuousLinearMap.mul ℝ 𝕜 a ∘L
    (RCLike.conjCLE (K := 𝕜) : 𝕜 →L[ℝ] 𝕜)).map_setIntegral_pos_of_ae_pos hs₀ hf hpos

/-- If `λ ≤ a ≤ M` almost everywhere on a set `s` of finite measure, with `λ > 0`, then
`∫_s a⁻¹ ≥ μ(s) / M`. -/
theorem div_le_setIntegral_inv (hs : μ s ≠ ∞) (hlam : 0 < lam)
    (ha : AEStronglyMeasurable a (μ.restrict s))
    (haM : ∀ᵐ t ∂μ.restrict s, lam ≤ a t ∧ a t ≤ M) :
    μ.real s / M ≤ ∫ t in s, (a t)⁻¹ ∂μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have h := integral_mono_ae (integrable_const M⁻¹)
    (Integrable.of_bound ha.aemeasurable.inv.aestronglyMeasurable _
      ((haM.mono fun _ ht => ht.1).norm_inv_le_inv hlam))
    (haM.mono fun t ht => inv_anti₀ (hlam.trans_le ht.1) ht.2)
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

/-- If `m ≤ K σ(r)` for every `r ∈ [a, a + K]`, with `K > 0` and `σ` integrable there, then `m` is
at most the integral of `σ` over `[a, a + K]`: the average of `σ` over the interval is at least
`m / K`. -/
theorem le_setIntegral_Icc_add_of_le_mul {σ : ℝ → ℝ} {a K m : ℝ} (hK : 0 < K)
    (hσ : IntegrableOn σ (Icc a (a + K))) (hm : ∀ r ∈ Icc a (a + K), m ≤ K * σ r) :
    m ≤ ∫ r in Icc a (a + K), σ r := by
  have h := setIntegral_ge_of_const_le_real measurableSet_Icc (by simp)
    (fun r hr ↦ (div_le_iff₀' hK).2 (hm r hr)) hσ
  simpa [hK.le, hK.ne'] using h

/-- **Integrating a bound by a combination of two functions.** If `0 ≤ f ≤ c₁ g₁ + c₂ g₂` on a
measurable set `s`, with `g₁` and `g₂` integrable on `s`, then
`∫_s f ≤ c₁ ∫_s g₁ + c₂ ∫_s g₂`. -/
theorem setIntegral_le_mul_add_mul_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f g₁ g₂ : α → ℝ} {c₁ c₂ : ℝ} (hs : MeasurableSet s) (hf : ∀ x ∈ s, 0 ≤ f x)
    (hg₁ : IntegrableOn g₁ s μ) (hg₂ : IntegrableOn g₂ s μ)
    (h : ∀ x ∈ s, f x ≤ c₁ * g₁ x + c₂ * g₂ x) :
    ∫ x in s, f x ∂μ ≤ c₁ * (∫ x in s, g₁ x ∂μ) + c₂ * ∫ x in s, g₂ x ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hg₁.const_mul c₁) (hg₂.const_mul c₂)]
  exact integral_mono_of_nonneg (ae_restrict_of_forall_mem hs hf)
    ((hg₁.const_mul c₁).add (hg₂.const_mul c₂)) (ae_restrict_of_forall_mem hs h)

/-- **Integrating a bound whose second part is only controlled in lower integral.** If
`0 ≤ f ≤ c₁ g₁ + c₂ g₂` with `f` and `0 ≤ g₁` integrable and `c₁, c₂ ≥ 0`, and the lower integral
of `g₂` is at most `E ≥ 0`, then `∫ f ≤ c₁ ∫ g₁ + c₂ E`. No integrability of `g₂` is needed. -/
theorem integral_le_mul_add_mul_of_lintegral_ofReal_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g₁ g₂ : α → ℝ} {c₁ c₂ E : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hf : Integrable f μ) (hg₁ : Integrable g₁ μ) (hf0 : ∀ x, 0 ≤ f x) (hg₁0 : ∀ x, 0 ≤ g₁ x)
    (h : ∀ x, f x ≤ c₁ * g₁ x + c₂ * g₂ x) (hE0 : 0 ≤ E)
    (hE : ∫⁻ x, ENNReal.ofReal (g₂ x) ∂μ ≤ ENNReal.ofReal E) :
    ∫ x, f x ∂μ ≤ c₁ * (∫ x, g₁ x ∂μ) + c₂ * E := by
  have hI : 0 ≤ c₁ * ∫ x, g₁ x ∂μ := mul_nonneg hc₁ (integral_nonneg hg₁0)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg hI (mul_nonneg hc₂ hE0)) ?_
  calc ∫⁻ x, ENNReal.ofReal (f x) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (c₁ * g₁ x) + ENNReal.ofReal c₂ * ENNReal.ofReal (g₂ x)) ∂μ := by
        refine lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (h x)).trans ?_
        rw [← ENNReal.ofReal_mul hc₂]
        exact ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (c₁ * ∫ x, g₁ x ∂μ) +
          ENNReal.ofReal c₂ * ∫⁻ x, ENNReal.ofReal (g₂ x) ∂μ := by
        rw [lintegral_add_left' (hg₁.aemeasurable.const_mul c₁).ennreal_ofReal,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hg₁.const_mul c₁)
            (ae_of_all _ fun x ↦ mul_nonneg hc₁ (hg₁0 x))]
    _ ≤ ENNReal.ofReal (c₁ * ∫ x, g₁ x ∂μ) + ENNReal.ofReal c₂ * ENNReal.ofReal E := by gcongr
    _ = ENNReal.ofReal (c₁ * (∫ x, g₁ x ∂μ) + c₂ * E) := by
        rw [← ENNReal.ofReal_mul hc₂, ENNReal.ofReal_add hI (mul_nonneg hc₂ hE0)]

open Metric in
/-- A function bounded by `K` on a closed ball and vanishing off it has `∫_s ψ² ≤ K² |B|` over
every set `s`, where `B` is the closed ball. -/
theorem setIntegral_sq_le_of_support_subset_closedBall {E : Type*} [PseudoMetricSpace E]
    [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {mu : Measure E}
    [IsFiniteMeasureOnCompacts mu] {s : Set E} {ψ : E → ℝ} {x₀ : E} {R K : ℝ}
    (hψs : support ψ ⊆ closedBall x₀ R) (hψK : ∀ x ∈ closedBall x₀ R, ‖ψ x‖ ≤ K) :
    ∫ x in s, ψ x ^ 2 ∂mu ≤ K ^ 2 * mu.real (closedBall x₀ R) := by
  have hmeasB : MeasurableSet (closedBall x₀ R) := measurableSet_closedBall
  calc ∫ x in s, ψ x ^ 2 ∂mu
      ≤ ∫ x in s, (closedBall x₀ R).indicator (fun _ => K ^ 2) x ∂mu := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
          ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
            hmeasB).restrict
          (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ closedBall x₀ R
        · rw [indicator_of_mem hx]
          have := pow_le_pow_left₀ (norm_nonneg _) (hψK x hx) 2
          rwa [Real.norm_eq_abs, sq_abs] at this
        · simp [indicator_of_notMem hx, notMem_support.1 fun hx' => hx (hψs hx')]
    _ ≤ K ^ 2 * mu.real (closedBall x₀ R) := by
        rw [integral_indicator_const _ hmeasB, smul_eq_mul, mul_comm]
        gcongr
        rw [measureReal_restrict_apply hmeasB]
        exact measureReal_mono inter_subset_left measure_closedBall_lt_top.ne

/-- A function bounded by `K` on a set `s` of finite measure and vanishing off it has
`∫ ‖f‖ ≤ K |s|`. -/
theorem integral_norm_le_of_forall_compl_eq_zero {X E : Type*} [MeasurableSpace X]
    {mu : Measure X} [SeminormedAddCommGroup E] {f : X → E} {s : Set X} {K : ℝ}
    (hs : mu s < ∞) (hfK : ∀ x ∈ s, ‖f x‖ ≤ K) (hf0 : ∀ x ∉ s, f x = 0) :
    ∫ x, ‖f x‖ ∂mu ≤ K * mu.real s := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hf0 x hx, norm_zero]]
  exact (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hs
    fun x hx => (norm_norm (f x)).trans_le (hfK x hx))

/-- A function continuous on a compact set `K` is integrable against every finite measure carried
by `K`. -/
theorem integrable_of_continuousOn_of_measure_compl_eq_zero {X F : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
    [IsFiniteMeasure μ] {K : Set X} (hK : IsCompact K) (hμK : μ Kᶜ = 0) {h : X → F}
    (hh : ContinuousOn h K) : Integrable h μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμK)]
  exact hh.integrableOn_compact hK

/-- A function bounded by `C` on a set `s` integrates against a finite measure `μ` carried by `s`
to at most `C μ(X)`. -/
theorem norm_integral_le_of_measure_compl_eq_zero {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} [IsFiniteMeasure μ] {s : Set X}
    (hμs : μ sᶜ = 0) {h : X → F} {C : ℝ} (hC : ∀ x ∈ s, ‖h x‖ ≤ C) :
    ‖∫ x, h x ∂μ‖ ≤ C * μ.real univ :=
  norm_integral_le_of_norm_le_const <| (show ∀ᵐ x ∂μ, x ∈ s from mem_ae_iff.2 hμs).mono hC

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
    {μ : Measure α} {B : Set α} {h φ : α → ℝ}
    (hh : Integrable h (μ.restrict B)) (hsupp : ∀ᵐ x ∂μ, x ∉ B → h x = 0)
    (hmean : ∫ x, h x ∂μ = 0) (c : ℝ)
    (hint : Integrable (fun x => (φ x - c) * h x) (μ.restrict B)) :
    ∫ x, h x * φ x ∂μ = ∫ x in B, (φ x - c) * h x ∂μ := by
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := B)
    (by filter_upwards [hsupp] with x hx hxB; rw [hx hxB, zero_mul])]
  calc ∫ x in B, h x * φ x ∂μ = ∫ x in B, ((φ x - c) * h x + c * h x) ∂μ :=
        integral_congr_ae (ae_of_all _ fun x => by ring)
    _ = _ := by
        rw [integral_add hint (hh.const_mul c), integral_const_mul,
          (setIntegral_eq_integral_of_ae_compl_eq_zero hsupp).trans hmean, mul_zero, add_zero]

/-- If two nonnegative integrable functions satisfy `g = f` off a measurable set `T`, then on
every set `S` the integral of `f` is at most that of `g` plus the integral of `f` on `T`. -/
theorem setIntegral_le_setIntegral_add_setIntegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} {S T : Set X} (hT : MeasurableSet T) (hf0 : ∀ z, 0 ≤ f z)
    (hg0 : ∀ z, 0 ≤ g z) (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hgf : ∀ z ∉ T, g z = f z) :
    ∫ z in S, f z ∂μ ≤ (∫ z in S, g z ∂μ) + ∫ z in T, f z ∂μ := by
  have hind : Integrable (T.indicator f) μ := hfi.indicator hT
  calc ∫ z in S, f z ∂μ ≤ ∫ z in S, (g z + T.indicator f z) ∂μ := by
        refine setIntegral_mono hfi.integrableOn (hgi.integrableOn.add hind.integrableOn)
          fun z ↦ ?_
        by_cases hz : z ∈ T
        · rw [indicator_of_mem hz]
          linarith [hg0 z]
        · rw [indicator_of_notMem hz, hgf z hz, add_zero]
    _ = (∫ z in S, g z ∂μ) + ∫ z in S, T.indicator f z ∂μ :=
        integral_add hgi.integrableOn hind.integrableOn
    _ ≤ (∫ z in S, g z ∂μ) + ∫ z in T, f z ∂μ := by
        gcongr
        rw [← integral_indicator hT]
        exact setIntegral_le_integral hind (ae_of_all _ (indicator_nonneg fun z _ ↦ hf0 z))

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

/-- The normalised indicator `(μ.real s)⁻¹ • s.indicator 1` of a null-measurable set `s` with
`0 < μ s < ∞` has integral one. -/
theorem integral_measureReal_inv_smul_indicator_one {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} {s : Set α} (hs : NullMeasurableSet s μ) (hs₀ : μ s ≠ 0) (hs₁ : μ s ≠ ∞) :
    ∫ x, ((μ.real s)⁻¹ • s.indicator (1 : α → 𝕜)) x ∂μ = 1 := by
  simp [integral_smul, integral_indicator₀ hs, (measureReal_ne_zero_iff hs₁).2 hs₀]

/-- Pairing a scaled difference of a constant and an indicator with an integrable function
of integral zero gives the negative of its set integral divided by the same denominator. -/
theorem Integrable.integral_sub_indicator_div_mul_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {s : Set α} {p d : ℝ} (hg : Integrable g μ)
    (hmean : ∫ x, g x ∂μ = 0) (hs : MeasurableSet s) :
    ∫ x, (p - s.indicator 1 x) / d * g x ∂μ = -(∫ x in s, g x ∂μ) / d := by
  have hi : Integrable (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) x • g x) μ := by
    simp_rw [← indicator_smul_apply_left, one_smul]
    exact hg.indicator hs
  simp_rw [div_mul_eq_mul_div₀, sub_mul, Pi.one_def, ← smul_eq_mul]
  rw [integral_div, integral_sub (hg.fun_smul p) hi, MeasureTheory.integral_smul,
    TauCeti.integral_indicator_one_smul hs, hmean, smul_zero, zero_sub]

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
    [OrderClosedTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f : α → E} {a b c : α} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Ioc a c) μ) :
    (∫ x in Ioc a b, f x ∂μ) + ∫ x in Ioc b c, f x ∂μ = ∫ x in Ioc a c, f x ∂μ := by
  rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hf.mono_set (Ioc_subset_Ioc_right hbc)) (hf.mono_set (Ioc_subset_Ioc_left hab)),
    Ioc_union_Ioc_eq_Ioc hab hbc]

/-- A function with the constant value `c i` on the set `S i`, for each set of a countable
measurable partition into sets of finite measure, is integrable exactly when the sum of the `‖c i‖`,
weighted by the measures of the sets, converges. -/
theorem integrable_iff_summable_of_forall_mem_eq {X ι E : Type*} [MeasurableSpace X]
    [Countable ι] [NormedAddCommGroup E] {μ : Measure X} {S : ι → Set X} {f : X → E} {c : ι → E}
    (hm : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Disjoint on S)) (hU : ⋃ i, S i = univ)
    (hfin : ∀ i, μ (S i) ≠ ∞) (hf : ∀ i, ∀ x ∈ S i, f x = c i) :
    Integrable f μ ↔ Summable fun i ↦ μ.real (S i) * ‖c i‖ := by
  have hon (i : ι) : IntegrableOn f (S i) μ :=
    (integrableOn_const (hfin i)).congr_fun (fun x hx ↦ (hf i x hx).symm) (hm i)
  have hint (i : ι) : ∫ x in S i, ‖f x‖ ∂μ = μ.real (S i) * ‖c i‖ := by
    rw [setIntegral_congr_fun (g := fun _ ↦ ‖c i‖) (hm i) fun x hx ↦ congrArg norm (hf i x hx),
      setIntegral_const, smul_eq_mul]
  rw [← integrableOn_univ, ← hU]
  simp only [← hint]
  exact ⟨fun h ↦ (hasSum_integral_iUnion hm hd h.norm).summable,
    integrableOn_iUnion_of_summable_integral_norm hon⟩

/-- The integral of an integrable function with the constant value `c i` on the set `S i`, for each
set of a countable measurable partition, is the sum of the `c i`, weighted by the measures of the
sets. -/
theorem hasSum_integral_of_forall_mem_eq {X ι E : Type*} [MeasurableSpace X] [Countable ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure X} {S : ι → Set X}
    {f : X → E} {c : ι → E} (hm : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Disjoint on S))
    (hU : ⋃ i, S i = univ) (hf : ∀ i, ∀ x ∈ S i, f x = c i) (hi : Integrable f μ) :
    HasSum (fun i ↦ μ.real (S i) • c i) (∫ x, f x ∂μ) := by
  have h := hasSum_integral_iUnion hm hd hi.integrableOn
  rw [hU, setIntegral_univ] at h
  refine h.congr_fun fun i ↦ ?_
  rw [setIntegral_congr_fun (hm i) (hf i), setIntegral_const]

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
    [NormedAddCommGroup E] {ν : Measure α} {A : Set α} {f : α → E} {c : ℝ}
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

/-- Let `f` be integrable and almost everywhere nonnegative on `s`, and let `t` and `t'` be disjoint
parts of `s`, with `t'` measurable. If the integral of `f` over `s` exceeds that over `t` by less
than `δ`, then the Lebesgue integral of `f` over `t'` is less than `δ`. -/
theorem IntegrableOn.setLIntegral_ofReal_lt_of_setIntegral_lt_add {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {s t t' : Set α} {δ : ℝ} (hf : IntegrableOn f s μ)
    (hf₀ : 0 ≤ᵐ[μ.restrict s] f) (ht : t ⊆ s) (ht' : t' ⊆ s) (htm : MeasurableSet t')
    (hd : Disjoint t t') (h : ∫ x in s, f x ∂μ < ∫ x in t, f x ∂μ + δ) :
    ∫⁻ x in t', ENNReal.ofReal (f x) ∂μ < ENNReal.ofReal δ := by
  have hf₀' : 0 ≤ᵐ[μ.restrict t'] f := ae_restrict_of_ae_restrict_of_subset ht' hf₀
  have hle := setIntegral_mono_set hf hf₀ (union_subset ht ht').eventuallySubset
  rw [setIntegral_union hd htm (hf.mono_set ht) (hf.mono_set ht')] at hle
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.mono_set ht') hf₀',
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg_of_ae hf₀')]
  linarith

/-- The integral over `S × B` of a function `f` of the second coordinate is the integral over
`S × β` of `f` times the indicator of `B`. -/
theorem setIntegral_prod_eq_setIntegral_prod_univ_indicator {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure (α × β)) (S : Set α)
    {B : Set β} (hB : MeasurableSet B) (f : β → E) :
    ∫ p in S ×ˢ B, f p.2 ∂μ = ∫ p in S ×ˢ univ, B.indicator f p.2 ∂μ := by
  simp only [← indicator_comp_right (s := B) (g := f) Prod.snd]
  rw [setIntegral_indicator (measurable_snd hB), ← univ_prod, prod_inter_prod, inter_univ,
    univ_inter]
  rfl

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {E : Type*} [NormedAddCommGroup E]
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

/-- On every set `A`, the set integrals of two integrable functions differ by at most the `L¹`
distance of the functions. -/
theorem edist_setIntegral_le_eLpNorm_sub {f g : α → E} (hf : Integrable f μ)
    (hg : Integrable g μ) (A : Set α) :
    edist (∫ x in A, f x ∂μ) (∫ x in A, g x ∂μ) ≤ eLpNorm (f - g) 1 μ := by
  calc edist (∫ x in A, f x ∂μ) (∫ x in A, g x ∂μ) ≤ ∫⁻ x in A, edist (f x) (g x) ∂μ :=
        edist_integral_le_lintegral_edist hf.restrict hg.restrict
    _ = ∫⁻ x in A, ‖f x - g x‖ₑ ∂μ := by simp_rw [eDist_eq_eNorm_sub]
    _ ≤ ∫⁻ x, ‖f x - g x‖ₑ ∂μ := setLIntegral_le_lintegral _ _
    _ = eLpNorm (f - g) 1 μ :=
        (eLpNorm_one_eq_lintegral_eNorm (hf.sub hg).aestronglyMeasurable).symm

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
positive on nonempty open sets and `f` a real function continuous on a set `s`, integrable there
and almost everywhere nonnegative on it. If `f` is positive at a point `x₀ ∈ s` adherent to the
interior of `s`, as is every point of a closed box with nonempty interior or of a closed half-space,
then the integral of `f` over `s` is positive. -/
theorem ContinuousOn.setIntegral_pos_of_mem_closure_interior {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure] {s : Set α} {f : α → ℝ}
    (hf : ContinuousOn f s) (hfi : IntegrableOn f s μ) (hnn : 0 ≤ᵐ[μ.restrict s] f) {x₀ : α}
    (hx₀ : x₀ ∈ s) (hx₀' : x₀ ∈ closure (interior s)) (hpos : 0 < f x₀) :
    0 < ∫ x in s, f x ∂μ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hfi]
  -- Positivity of `f` near `x₀` within `s` reaches a nonempty open subset of the interior of `s`.
  obtain ⟨U, hUo, hxU, hUf⟩ := mem_nhdsWithin.mp
    ((hf.continuousWithinAt hx₀).eventually (lt_mem_nhds hpos))
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff.mp hx₀' U hUo hxU
  refine (((hf.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_Ioi).measure_pos μ
    ⟨z, hz, hUf ⟨hzU, interior_subset hz⟩⟩).trans_le (measure_mono fun y hy ↦ ?_)
  exact ⟨ne_of_gt hy.2, interior_subset hy.1⟩

/-- A nonnegative integrable function with zero set integral vanishes on the interior
if it is continuous there and the measure is positive on nonempty open sets.
This generalizes the vanishing step of `Function.Periodic.eqOn_zero_of_intervalIntegral_eq_zero`. -/
theorem ContinuousOn.eqOn_zero_of_setIntegral_eq_zero {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure] {s : Set α} {f : α → ℝ}
    (hf : ContinuousOn f (interior s)) (hfi : IntegrableOn f s μ)
    (h0 : 0 ≤ᵐ[μ.restrict s] f) (h : ∫ x in s, f x ∂μ = 0) : EqOn f 0 (interior s) :=
  Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset
    ((integral_eq_zero_iff_of_nonneg_ae h0 hfi).mp h)) isOpen_interior hf continuousOn_const
