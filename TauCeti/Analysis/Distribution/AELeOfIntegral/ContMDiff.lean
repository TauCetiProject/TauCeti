/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Function.LocallyIntegrable.WithDensity

/-!
# Integrals against smooth compactly supported functions on a manifold

Let `μ` be a Borel measure on a σ-compact Hausdorff manifold `M` of finite dimension. Integrals
against the smooth compactly supported functions determine inequalities between locally integrable
functions, and a linear functional on the smooth functions that is dominated by an integral over a
compact set is itself an integral. The measure `μ` need not be finite on compact sets.

For test functions on an open subset of a normed space, the first statement is
`TauCeti.ae_nonneg_of_forall_integral_mul_nonneg`.

## Main results

* `TauCeti.exists_contMDiff_seq_tendsto_setIntegral`: the integral of a locally integrable
  function over a compact set is a limit of its integrals against nonnegative smooth compactly
  supported functions.
* `TauCeti.ae_nonneg_of_forall_integral_contMDiff_mul_nonneg`: a locally integrable function `u`
  with `∫ g u dμ ≥ 0` for every smooth compactly supported `g ≥ 0` is nonnegative almost
  everywhere.
* `TauCeti.ae_abs_le_of_forall_abs_integral_contMDiff_mul_le`: if `|∫ g u dμ| ≤ ∫ |g| v dμ` for
  every smooth compactly supported `g`, then `|u| ≤ v` almost everywhere.
* `TauCeti.exists_integrable_forall_eq_integral_mul`: a linear functional `ℓ` on smooth functions
  with `|ℓ g| ≤ ∫ |g| v dμ`, for an integrable `v` vanishing almost everywhere off a compact set,
  is `g ↦ ∫ g u dμ` for an integrable function `u` with `|u| ≤ v` almost everywhere.

## Implementation notes

The approximation of the integral over a compact set by integrals against smooth cutoffs follows the
first part of the proof of Mathlib's `ae_eq_zero_of_integral_contMDiff_smul_eq_zero`, by Sébastien
Gouëzel, in `Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Manifold ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {μ : Measure M}

/-- The integral of a locally integrable function over a compact set is a limit of its integrals
against nonnegative smooth compactly supported functions. -/
theorem exists_contMDiff_seq_tendsto_setIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : M → F} (hu : LocallyIntegrable u μ) {s : Set M} (hs : IsCompact s) :
    ∃ g : ℕ → M → ℝ, (∀ n, CMDiff ∞ (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      (∀ n x, 0 ≤ g n x) ∧ Tendsto (fun n ↦ ∫ x, g n x • u x ∂μ) atTop (𝓝 (∫ x in s, u x ∂μ)) := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨δ, δpos, hδ⟩ : ∃ δ, 0 < δ ∧ IsCompact (cthickening δ s) := hs.exists_isCompact_cthickening
  obtain ⟨ε, -, hε, hε₀⟩ := exists_seq_strictAnti_tendsto' δpos
  have hsub (n : ℕ) : thickening (ε n) s ⊆ cthickening δ s :=
    thickening_subset_cthickening_of_le (hε n).2.le _
  have hg (n : ℕ) : ∃ g : M → ℝ, support g = thickening (ε n) s ∧ CMDiff ∞ g ∧
      (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ s, g x = 1 := by
    obtain ⟨g, hg, hr, hsupp, h₁⟩ := exists_contMDiff_support_eq_eq_one_iff I
      (isOpen_thickening (δ := ε n) (E := s)) hs.isClosed (self_subset_thickening (hε n).1 s)
    exact ⟨g, hsupp, hg, fun x ↦ hr (mem_range_self x), fun x hx ↦ (h₁ x).1 hx⟩
  choose g hsupp hg hr h₁ using hg
  have hzero (n : ℕ) {x : M} (hx : x ∉ thickening (ε n) s) : g n x = 0 := by
    rwa [← hsupp n, notMem_support] at hx
  refine ⟨g, hg, fun n ↦ .of_support_subset_isCompact hδ ((hsupp n).trans_subset (hsub n)),
    fun n x ↦ (hr n x).1, ?_⟩
  rw [← integral_indicator hs.measurableSet]
  refine tendsto_integral_of_dominated_convergence
    ((cthickening δ s).indicator fun x ↦ ‖u x‖) (fun n ↦ ?_) ?_ (fun n ↦ .of_forall fun x ↦ ?_)
    (.of_forall fun x ↦ ?_)
  · exact (hg n).continuous.aestronglyMeasurable.smul hu.aestronglyMeasurable
  · exact (integrable_indicator_iff hδ.measurableSet).2 (hu.integrableOn_isCompact hδ).norm
  · by_cases hx : x ∈ cthickening δ s
    · rw [indicator_of_mem hx, norm_smul, Real.norm_of_nonneg (hr n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hr n x).2
    · rw [indicator_of_notMem hx, hzero n fun h ↦ hx (hsub n h), zero_smul, norm_zero]
  · by_cases hx : x ∈ s
    · simp [h₁ _ x hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      rw [← hs.isClosed.closure_eq, closure_eq_iInter_thickening s] at hx
      obtain ⟨η, hη, hxη⟩ : ∃ η, 0 < η ∧ x ∉ thickening η s := by simpa using hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.1 hε₀).2 _ hη] with n hn
      rw [hzero n fun h ↦ hxη (thickening_mono hn.le s h), zero_smul]

/-- **Smooth tests detect nonnegativity.** A locally integrable function whose integrals against
the nonnegative smooth compactly supported functions are nonnegative is nonnegative almost
everywhere. -/
theorem ae_nonneg_of_forall_integral_contMDiff_mul_nonneg {u : M → ℝ} (hu : LocallyIntegrable u μ)
    (h : ∀ g : M → ℝ, CMDiff ∞ g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      0 ≤ ∫ x, g x * u x ∂μ) :
    ∀ᵐ x ∂μ, 0 ≤ u x := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have hK (s : Set M) (hs : IsCompact s) : 0 ≤ ∫ x in s, u x ∂μ := by
    obtain ⟨g, hg, hgc, hg₀, hlim⟩ := exists_contMDiff_seq_tendsto_setIntegral I hu hs
    exact ge_of_tendsto' hlim fun n ↦ h _ (hg n) (hgc n) (hg₀ n)
  -- The set where a measurable representative is negative contains no compact set of positive
  -- measure.
  let v := hu.aestronglyMeasurable.mk u
  have huv : u =ᵐ[μ] v := hu.aestronglyMeasurable.ae_eq_mk
  have hv : MeasurableSet {x | v x < 0} :=
    hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable measurableSet_Iio
  suffices h₀ : μ {x | v x < 0} = 0 by
    filter_upwards [huv, measure_eq_zero_iff_ae_notMem.1 h₀] with x hx hxv
    rw [hx]
    exact not_lt.1 hxv
  by_contra hne
  -- The measure `|v| μ` is locally finite, hence inner regular, also when `μ` is not.
  let ν := μ.withDensity fun x ↦ ‖v x‖ₑ
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have : IsLocallyFiniteMeasure ν := (hu.congr huv).isLocallyFiniteMeasure_withDensity_eNorm
  have hνne : ν {x | v x < 0} ≠ 0 := fun h₀ ↦ hne <| by
    rw [withDensity_apply_eq_zero'
      hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm.aemeasurable] at h₀
    exact measure_mono_null (fun x (hx : v x < 0) ↦ mem_inter (eNorm_ne_zero.2 hx.ne) hx) h₀
  obtain ⟨K, hKv, hKc, hKν⟩ := hv.exists_lt_isCompact (pos_iff_ne_zero.2 hνne)
  refine hKν.ne' (hνμ ?_)
  have hint : IntegrableOn v K μ :=
    (hu.integrableOn_isCompact hKc).congr (ae_restrict_of_ae huv)
  have hneg : ∀ᵐ x ∂μ.restrict K, 0 ≤ -v x :=
    (ae_restrict_iff' hKc.measurableSet).2 (.of_forall fun x hx ↦ (neg_pos.2 (hKv hx)).le)
  have hzero : ∫ x in K, -v x ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hneg)
    rw [integral_neg, neg_nonpos, ← integral_congr_ae (ae_restrict_of_ae huv)]
    exact hK K hKc
  have hae := (integral_eq_zero_iff_of_nonneg_ae hneg hint.neg).1 hzero
  have : ∀ᵐ _ ∂μ.restrict K, False := by
    filter_upwards [hae, ae_restrict_mem hKc.measurableSet] with x hx hxK
    exact (neg_pos.2 (hKv hxK)).ne' hx
  simpa using this

/-- **Smooth tests detect pointwise bounds.** If `|∫ g u dμ| ≤ ∫ |g| v dμ` for every smooth
compactly supported `g`, then `|u| ≤ v` almost everywhere. -/
theorem ae_abs_le_of_forall_abs_integral_contMDiff_mul_le
    {u v : M → ℝ} (hu : LocallyIntegrable u μ) (hv : LocallyIntegrable v μ)
    (h : ∀ g : M → ℝ, CMDiff ∞ g → HasCompactSupport g →
      |∫ x, g x * u x ∂μ| ≤ ∫ x, |g x| * v x ∂μ) :
    ∀ᵐ x ∂μ, |u x| ≤ v x := by
  have key {w : M → ℝ} (hw : LocallyIntegrable w μ) {g : M → ℝ} (hg : CMDiff ∞ g)
      (hgc : HasCompactSupport g) : Integrable (fun x ↦ g x * w x) μ :=
    hw.integrable_smul_left_of_hasCompactSupport hg.continuous hgc
  have h₁ : ∀ᵐ x ∂μ, 0 ≤ v x - u x := by
    refine ae_nonneg_of_forall_integral_contMDiff_mul_nonneg I (hv.sub hu) fun g hg hgc hg₀ ↦ ?_
    simp only [mul_sub]
    rw [integral_sub (key hv hg hgc) (key hu hg hgc), sub_nonneg]
    simpa only [abs_of_nonneg (hg₀ _)] using (abs_le.1 (h g hg hgc)).2
  have h₂ : ∀ᵐ x ∂μ, 0 ≤ v x + u x := by
    refine ae_nonneg_of_forall_integral_contMDiff_mul_nonneg I (hv.add hu) fun g hg hgc hg₀ ↦ ?_
    simp only [mul_add]
    rw [integral_add (key hv hg hgc) (key hu hg hgc)]
    have := (abs_le.1 (h g hg hgc)).1
    simp only [abs_of_nonneg (hg₀ _)] at this
    linarith
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **A functional dominated by an integral has a density.** Let `v` be an integrable function
vanishing almost everywhere off a compact set, and `ℓ` a linear functional on the smooth functions
of `M` with `|ℓ g| ≤ ∫ |g| v dμ`. Then there is an integrable function `u` with `|u| ≤ v` almost
everywhere and `ℓ g = ∫ g u dμ` for every smooth function `g`. -/
theorem exists_integrable_forall_eq_integral_mul {v : M → ℝ} (hv : Integrable v μ) {K : Set M}
    (hK : IsCompact K) (hvK : ∀ᵐ x ∂μ, x ∉ K → v x = 0) (ℓ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] ℝ)
    (hℓ : ∀ g : C^∞⟮I, M; ℝ⟯, |ℓ g| ≤ ∫ x, |g x| * v x ∂μ) :
    ∃ u : M → ℝ, Integrable u μ ∧ (∀ᵐ x ∂μ, |u x| ≤ v x) ∧
      ∀ g : C^∞⟮I, M; ℝ⟯, ℓ g = ∫ x, g x * u x ∂μ := by
  -- The measure `|v| μ` is finite, so smooth functions are square integrable for it.
  let ν := μ.withDensity fun x ↦ ‖v x‖ₑ
  have hvm : AEMeasurable (fun x ↦ ‖v x‖ₑ) μ := hv.aestronglyMeasurable.eNorm
  have hvt : ∀ᵐ x ∂μ, ‖v x‖ₑ < ∞ := .of_forall fun _ ↦ eNorm_lt_top
  have hνfin : IsFiniteMeasure ν := isFiniteMeasure_withDensity hv.hasFiniteIntegral.ne
  have hνK : ∀ᵐ x ∂ν, x ∈ K := (ae_withDensity_iff' hvm).2 <| hvK.mono fun x hx hvx ↦
    not_not.1 fun h ↦ hvx (by rw [hx h, eNorm_zero])
  have hν (f : M → ℝ) : ∫ x, f x ∂ν = ∫ x, |v x| * f x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hvm hvt]
    simp only [toReal_eNorm, Real.norm_eq_abs, smul_eq_mul]
  have hmem (g : C^∞⟮I, M; ℝ⟯) : MemLp g 2 ν := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn g.contMDiff.continuous.continuousOn
    exact .of_bound g.contMDiff.continuous.aestronglyMeasurable B (hνK.mono hB)
  let j : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] Lp ℝ 2 ν :=
    { toFun g := (hmem g).toLp g
      map_add' g g' := MemLp.toLp_add (hmem g) (hmem g')
      map_smul' a g := MemLp.toLp_const_smul a (hmem g) }
  have hj (g : C^∞⟮I, M; ℝ⟯) : j g =ᵐ[ν] g := (hmem g).coeFn_toLp
  -- By the Cauchy-Schwarz inequality `ℓ` is bounded for the norm of `L²(|v| μ)`.
  let e : Lp ℝ 2 ν := (memLp_const (1 : ℝ)).toLp _
  have hbound (g : C^∞⟮I, M; ℝ⟯) : ‖ℓ g‖ ≤ ‖e‖ * ‖j g‖ := by
    calc ‖ℓ g‖ ≤ ∫ x, |(|g x| * v x)| ∂μ :=
          (hℓ g).trans ((le_abs_self _).trans abs_integral_le_integral_abs)
      _ = ∫ x, |g x| ∂ν := by simp only [hν, abs_mul, abs_abs, mul_comm]
      _ = inner ℝ e |j g| := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, hj g, Lp.coeFn_abs (j g)]
            with x h₁ h₂ h₃
          rw [h₁, h₃, h₂, RCLike.inner_apply, conj_trivial, mul_one]
      _ ≤ ‖e‖ * ‖|j g|‖ := real_inner_le_norm _ _
      _ = ‖e‖ * ‖j g‖ := by rw [norm_abs_eq_norm]
  -- So it is an inner product with a function `w`, and `|v| w` is the density.
  obtain ⟨L, hL, -⟩ := LinearMap.exists_comp_eq_of_norm_le ℓ j (norm_nonneg _) hbound
  let w : Lp ℝ 2 ν := (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν)).symm L
  have hw (g : C^∞⟮I, M; ℝ⟯) : ℓ g = ∫ x, g x * (|v x| * w x) ∂μ := by
    calc ℓ g = inner ℝ w (j g) := by
          rw [InnerProductSpace.toDual_symm_apply, ← hL, LinearMap.comp_apply,
            ContinuousLinearMap.coe_coe]
      _ = ∫ x, g x * w x ∂ν := integral_congr_ae <| (hj g).mono fun x hx ↦ by
          rw [hx, RCLike.inner_apply, conj_trivial]
      _ = ∫ x, g x * (|v x| * w x) ∂μ := by simp only [hν, mul_left_comm]
  have hint : Integrable (fun x ↦ |v x| * w x) μ := by
    simpa only [toReal_eNorm, Real.norm_eq_abs, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul₀' hvm hvt).1
        ((Lp.memLp w).integrable one_le_two)
  refine ⟨_, hint, ?_, hw⟩
  refine ae_abs_le_of_forall_abs_integral_contMDiff_mul_le I hint.locallyIntegrable
    hv.locallyIntegrable fun g hg _ ↦ ?_
  obtain ⟨G, rfl⟩ : ∃ G : C^∞⟮I, M; ℝ⟯, ⇑G = g := ⟨⟨g, hg⟩, ContMDiffMap.coeFn_mk g hg⟩
  exact (congrArg abs (hw G)).symm.trans_le (hℓ G)

end TauCeti
