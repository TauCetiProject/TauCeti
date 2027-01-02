/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.VectorValued
public import TauCeti.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.Measure.DifferentialForm
import TauCeti.Analysis.Sobolev.DifferentialForm.WedgePairing
import TauCeti.Geometry.Manifold.Current.Chart.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Chart.Support
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.SmoothPartition
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Support
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.MeasureTheory.Integral.Bochner.Alternating

/-!
# Testing a weak exterior derivative against forms on an oriented manifold

Let `N` be an oriented manifold without boundary of dimension `k + l + 1`, and let `α` and `β` be
real forms on `N` of degrees `k` and `k + 1`. The predicate
`TauCeti.IsWeakExtDerivAgainst o α β` is the integration-by-parts identity

`∫_N β ∧ φ = (-1) ^ (k + 1) ∫_N α ∧ dφ`

for all smooth compactly supported `l`-forms `φ`. This file translates it to the charts of `N`:

* `TauCeti.IsWeakExtDerivAgainst.hasWeakExtDerivFormOn_inChartAt`: for locally integrable `α`
  and `β`, the identity makes the coordinate expression of `β` in every preferred chart a weak
  exterior derivative of that of `α`, in the sense of `TauCeti.HasWeakExtDerivFormOn`.
* `TauCeti.isWeakExtDerivAgainst_of_forall_exists`: conversely, the identity holds as soon as each
  point `y` of `N` has a neighbourhood in which the coordinate expressions in the chart at `y` have
  this property. Here `N` is Hausdorff and σ-compact, but no integrability of `α` and `β` on all of
  `N` has to be assumed.

Testing the identity for `α` and `β` against `dφ` gives the identity for `β` and `0`
(`TauCeti.IsWeakExtDerivAgainst.isWeakExtDerivAgainst_deriv_zero`).

The orientation enters only through its sign in a chart, which is locally constant: near each point
the integral of a top-degree form is a nonzero constant times the integral of its coefficient
(`TauCeti.exists_integralTopForm_eq_mul_setIntegral`). In particular the converse direction holds
for every orientation of `N` at once.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff Topology Distributions

namespace TauCeti

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {k l : ℕ}

/-- `IsWeakExtDerivAgainst o α β` is the identity defining a weak exterior derivative of real forms,
tested on the manifold `N` with the orientation `o`: for every smooth compactly supported `l`-form
`φ` on `N`, where `N` has dimension `k + l + 1`,

`∫_N β ∧ φ = (-1) ^ (k + 1) ∫_N α ∧ dφ`.

The degree `k + 1 + l` of `β ∧ φ` is `k + (l + 1)` up to the reindexing of `o`. -/
def IsWeakExtDerivAgainst [IsManifold I 1 N] (o : Manifold.Orientation I N (Fin (k + (l + 1))))
    (α : RoughForm I N ℝ k) (β : RoughForm I N ℝ (k + 1)) : Prop :=
  ∀ φ : RoughForm I N ℝ l, IsSmoothForm I ∞ φ →
    IsCompact (_root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ) →
      integralTopForm (o.reindex (finCongr (show k + (l + 1) = k + 1 + l by omega))) (β.wedge φ) =
        (-1) ^ (k + 1) * integralTopForm o (α.wedge (mextDeriv φ))

/-- Unfolding characterization of `IsWeakExtDerivAgainst`. -/
theorem isWeakExtDerivAgainst_iff [IsManifold I 1 N]
    {o : Manifold.Orientation I N (Fin (k + (l + 1)))}
    {α : RoughForm I N ℝ k} {β : RoughForm I N ℝ (k + 1)} :
    IsWeakExtDerivAgainst o α β ↔ ∀ φ : RoughForm I N ℝ l, IsSmoothForm I ∞ φ →
      IsCompact (_root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ) →
        integralTopForm (o.reindex (finCongr (show k + (l + 1) = k + 1 + l by omega)))
          (β.wedge φ) = (-1) ^ (k + 1) * integralTopForm o (α.wedge (mextDeriv φ)) :=
  Iff.rfl

/-- The testing identity holds for two zero forms. -/
@[simp]
theorem isWeakExtDerivAgainst_zero [IsManifold I 1 N]
    (o : Manifold.Orientation I N (Fin (k + (l + 1)))) : IsWeakExtDerivAgainst o 0 0 :=
  fun _ _ _ ↦ by simp only [RoughForm.wedge_zero_left, integralTopForm_zero, mul_zero]

/-- The testing identity is preserved by multiplying both forms by a real constant. -/
theorem IsWeakExtDerivAgainst.const_smul [IsManifold I 1 N]
    {o : Manifold.Orientation I N (Fin (k + (l + 1)))} {α : RoughForm I N ℝ k}
    {β : RoughForm I N ℝ (k + 1)} (h : IsWeakExtDerivAgainst o α β) (r : ℝ) :
    IsWeakExtDerivAgainst o (r • α) (r • β) := fun φ hφ hc ↦ by
  rw [RoughForm.wedge_smul_left, RoughForm.wedge_smul_left, integralTopForm_smul,
    integralTopForm_smul, h φ hφ hc, mul_left_comm]

/-- **The testing identity and `d² = 0`.** If `α` and `β` satisfy the testing identity for the
orientation `o`, read in the degrees `k + (l + 1 + 1)`, then `β` and `0` satisfy it for `o`. -/
theorem IsWeakExtDerivAgainst.isWeakExtDerivAgainst_deriv_zero [IsManifold I ∞ N]
    {o : Manifold.Orientation I N (Fin (k + 1 + (l + 1)))} {α : RoughForm I N ℝ k}
    {β : RoughForm I N ℝ (k + 1)}
    (h : IsWeakExtDerivAgainst
      (o.reindex (finCongr (show k + 1 + (l + 1) = k + (l + 1 + 1) by omega))) α β) :
    IsWeakExtDerivAgainst o β 0 := fun φ hφ hc ↦ by
  have : IsManifold I 2 N := IsManifold.of_le (n := ∞) (by simp)
  have hdd : mextDeriv (mextDeriv φ) = 0 := mextDeriv_mextDeriv φ
    ((isSmoothBundleForm_def _ _).2 (hφ.of_le (m := 2) (by simp)).contMDiff)
  -- Test the identity for `α` against `dφ`.
  have key := h (mextDeriv φ) (isSmoothForm_mextDeriv hφ (by simp))
    (hc.of_isClosed_subset (isClosed_tsupport _) (RoughForm.tsupport_mextDeriv_subset φ))
  have hdeg : k + 1 + (l + 1) = k + (l + 1 + 1) := by omega
  have hrefl : (finCongr hdeg).trans (finCongr hdeg.symm) = Equiv.refl _ := by
    ext
    simp
  rw [hdd, RoughForm.wedge_zero_right, integralTopForm_zero, mul_zero,
    Manifold.Orientation.reindex_reindex, hrefl, Manifold.Orientation.reindex_refl] at key
  rw [key, RoughForm.wedge_zero_left, integralTopForm_zero, mul_zero]

/-! ### The testing identity in a chart -/

section Chart

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [I.Boundaryless] [IsManifold I ∞ N] {α : RoughForm I N ℝ k} {β : RoughForm I N ℝ (k + 1)}

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [I.Boundaryless]
  [FiniteDimensional ℝ E] [IsManifold I ∞ N] in
/-- A wedge product with a form of compact support, and one with its exterior derivative, are
supported in the support of that form. -/
private theorem tsupport_wedge_subset (α : RoughForm I N ℝ k) (β : RoughForm I N ℝ (k + 1))
    (φ : RoughForm I N ℝ l) :
    _root_.tsupport (α := E [⋀^Fin (k + 1 + l)]→L[ℝ] ℝ) (β.wedge φ) ⊆
        _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ ∧
      _root_.tsupport (α := E [⋀^Fin (k + (l + 1))]→L[ℝ] ℝ) (α.wedge (mextDeriv φ)) ⊆
        _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ := by
  rw [RoughForm.wedge_def, RoughForm.wedge_def]
  exact ⟨RoughForm.tsupport_wedgeWith_subset_right _ _ _,
    (RoughForm.tsupport_wedgeWith_subset_right _ _ _).trans (RoughForm.tsupport_mextDeriv_subset φ)⟩

/-- Both sides of the testing identity, for a test form `φ` supported near a point `y` of the chart
at `c`, in terms of the coordinate expression of `φ` extended by zero. -/
private theorem exists_integralTopForm_wedge_eq
    (o : Manifold.Orientation I N (Fin (k + (l + 1)))) (b : Module.Basis (Fin (k + (l + 1))) ℝ E)
    {c y : N} (hy : y ∈ (chartAt H c).source) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∃ U : Set N, IsOpen U ∧ y ∈ U ∧ U ⊆ (chartAt H c).source ∧
      ∀ φ : RoughForm I N ℝ l, IsSmoothForm I ∞ φ →
        IsCompact (_root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ) →
        _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ ⊆ U →
        ∀ (α : RoughForm I N ℝ k) (β : RoughForm I N ℝ (k + 1)),
          integralTopForm (o.reindex (finCongr (show k + (l + 1) = k + 1 + l by omega)))
              (β.wedge φ) =
            κ * ∫ z, (β.inChartAt c z).wedge
              ((extChartAt I c).target.indicator (φ.inChartAt c) z)
                (b ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) ∧
          integralTopForm o (α.wedge (mextDeriv φ)) =
            κ * ∫ z, (α.inChartAt c z).wedge
              (extDeriv ((extChartAt I c).target.indicator (φ.inChartAt c)) z) b := by
  have : IsManifold I 2 N := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨κ, hκ, U, hUo, hyU, hUs, hU⟩ := exists_integralTopForm_eq_mul_setIntegral o b hy
  refine ⟨κ, hκ, U, hUo, hyU, hUs, fun φ hφ hc hφU α β ↦ ?_⟩
  have hdeg : k + 1 + l = k + (l + 1) := by omega
  have ht := measurableSet_extChartAt_target (I := I) c
  obtain ⟨hβs, hαs⟩ := tsupport_wedge_subset α β φ
  constructor
  · have hsupp : _root_.tsupport (α := E [⋀^Fin (k + (l + 1))]→L[ℝ] ℝ)
        (LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I N ℝ q) hdeg (β.wedge φ)) ⊆
          _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ := by
      rwa [RoughForm.tsupport_cast hdeg]
    have hcast (z : E) : RoughForm.inChartAt
        (LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I N ℝ q) hdeg (β.wedge φ)) c z b =
          (β.wedge φ).inChartAt c z (b ∘ Fin.cast hdeg) := by
      rw [RoughForm.inChartAt_apply, RoughForm.cast_apply, RoughForm.inChartAt_apply]
      -- Both sides evaluate `β ∧ φ` on the images of the vectors `b (Fin.cast hdeg i)`.
      rfl
    rw [integralTopForm_reindex_finCongr hdeg.symm, hU _
      (hc.of_isClosed_subset (isClosed_tsupport _) hsupp) (hsupp.trans hφU)]
    simp only [hcast]
    rw [← integral_indicator ht, RoughForm.indicator_inChartAt_wedge_apply]
  · rw [hU _ (hc.of_isClosed_subset (isClosed_tsupport _) hαs) (hαs.trans hφU),
      ← integral_indicator ht, RoughForm.indicator_inChartAt_wedge_apply,
      (hφ.of_le (m := 1) (by simp)).extDeriv_indicator_inChartAt c hc
        (by rw [extChartAt_source]; exact hφU.trans hUs)]

variable [T2Space N]

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A test form `χ θ` on the model space, for a test function `χ` supported in the target of the
chart at `c` and a constant form `θ`, is the coordinate expression of a test form on `N`. -/
private theorem exists_isSmoothForm_indicator_inChartAt_eq {Ω : Opens E} {χ : 𝓓(Ω, ℝ)} {c : N}
    (hχt : tsupport χ ⊆ (extChartAt I c).target) (θ : E [⋀^Fin l]→L[ℝ] ℝ) :
    ∃ φ : RoughForm I N ℝ l, IsSmoothForm I ∞ φ ∧
      IsCompact (_root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ) ∧
      _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ ⊆ (extChartAt I c).symm '' tsupport χ ∧
      (extChartAt I c).target.indicator (φ.inChartAt c) = fun z ↦ χ z • θ := by
  have hs : tsupport (fun z ↦ χ z • θ) ⊆ tsupport χ := tsupport_smul_subset_left _ _
  let Φ : 𝓓(extChartTargetOpens I c, E [⋀^Fin l]→L[ℝ] ℝ) :=
    ⟨fun z ↦ χ z • θ, χ.contDiff.smul contDiff_const, χ.hasCompactSupport.smul_right,
      (hs.trans hχt).trans (coe_extChartTargetOpens c).superset⟩
  let s := TestForm.chartExtendCLM c Φ
  refine ⟨⇑(TestForm.formEquiv s), s.isSmoothForm_formEquiv,
    (TestForm.formEquiv s).isCompact_tsupport, ?_, ?_⟩
  · exact ((TestForm.closure_support_formEquiv s).trans
      (TestForm.tsupport_chartExtendCLM c Φ)).subset.trans (image_mono hs)
  · funext z
    by_cases hz : z ∈ (extChartAt I c).target
    · rw [indicator_of_mem hz]
      refine .trans ?_ (RoughForm.inChartAt_mpullback_extChartAt (I := I) (fun z ↦ Φ z) c hz)
      ext v
      rw [RoughForm.inChartAt_apply, RoughForm.inChartAt_apply,
        TestForm.formEquiv_chartExtendCLM_apply_of_mem c Φ ((extChartAt I c).map_target hz)]
      -- The tangent space at a point of `E` is `E`, so both sides evaluate the same pullback.
      exact (mpullback_apply (I := I) (I' := 𝓘(ℝ, E)) (extChartAt I c) (fun z ↦ Φ z) _ _).symm
    · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hχt h'), zero_smul]

/-- **From the testing identity to charts.** Let `α` and `β` be locally integrable real forms on an
oriented manifold without boundary satisfying the testing identity. Then in every preferred chart
the coordinate expression of `β` is a weak exterior derivative of that of `α`. -/
theorem IsWeakExtDerivAgainst.hasWeakExtDerivFormOn_inChartAt
    {o : Manifold.Orientation I N (Fin (k + (l + 1)))} (h : IsWeakExtDerivAgainst o α β)
    (hα : MemLpLocForm I 1 α) (hβ : MemLpLocForm I 1 β) (c : N) :
    HasWeakExtDerivFormOn volume (extChartTargetOpens I c)
      (α.inChartAt c) (β.inChartAt c) := by
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  have ht := isOpen_extChartAt_target (I := I) c
  refine hasWeakExtDerivFormOn_iff_locally.2 fun x hx ↦ ?_
  have hy : (extChartAt I c).symm x ∈ (chartAt H c).source :=
    extChartAt_symm_mem_chart_source (mem_extChartTargetOpens.1 hx)
  obtain ⟨κ, hκ, U, hUo, hyU, -, hU⟩ := exists_integralTopForm_wedge_eq o b hy
  let Ω : Opens E := ⟨(extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' U,
    (continuousOn_extChartAt_symm c).isOpen_inter_preimage ht hUo⟩
  have hΩ : (Ω : Set E) ⊆ (extChartAt I c).target := inter_subset_left
  refine ⟨Ω, ⟨mem_extChartTargetOpens.1 hx, hyU⟩, (hasWeakExtDerivFormOn_iff_forall_pairedWedge
    ((memLpLocForm_one_iff.1 hα c).mono_set hΩ) ((memLpLocForm_one_iff.1 hβ c).mono_set hΩ)
    (ContinuousLinearMap.mul ℝ ℝ) (fun y hy ↦ by simpa using hy) b).2 fun χ θ ↦ ?_⟩
  obtain ⟨φ, hφ, hφc, hφs, hcoord⟩ :=
    exists_isSmoothForm_indicator_inChartAt_eq (χ.tsupport_subset.trans hΩ) θ
  have himage : (extChartAt I c).symm '' tsupport χ ⊆ U :=
    image_subset_iff.2 fun z hz ↦ (χ.tsupport_subset hz).2
  obtain ⟨h₁, h₂⟩ := hU φ hφ hφc (hφs.trans himage) α β
  have key := h φ hφ hφc
  rw [h₁, h₂, hcoord, mul_left_comm] at key
  simpa only [ContinuousAlternatingMap.wedge_def, smul_eq_mul] using mul_left_cancel₀ hκ key

omit [T2Space N] in
/-- Both sides of the testing identity are integrable, and the identity holds in the chart at `c`,
for a test form supported where the coordinate expression of `β` is a weak exterior derivative of
that of `α`. -/
private theorem integrableTopForm_wedge_and_integral_eq {Ω : Opens E} {c : N}
    (hΩ : HasWeakExtDerivFormOn volume Ω (α.inChartAt c) (β.inChartAt c)) {φ : RoughForm I N ℝ l}
    (hφ : IsSmoothForm I ∞ φ) (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ))
    (hs : _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ ⊆ (chartAt H c).source)
    (himage : extChartAt I c '' _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ ⊆ Ω)
    (b : Module.Basis (Fin (k + (l + 1))) ℝ E) :
    IntegrableTopForm (β.wedge φ) ∧ IntegrableTopForm (α.wedge (mextDeriv φ)) ∧
      ∫ z, (β.inChartAt c z).wedge ((extChartAt I c).target.indicator (φ.inChartAt c) z)
          (b ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) =
        (-1) ^ (k + 1) * ∫ z, (α.inChartAt c z).wedge
          (extDeriv ((extChartAt I c).target.indicator (φ.inChartAt c)) z) b := by
  have : IsManifold I 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (∞ + 1) N := by simpa using ‹IsManifold I ∞ N›
  have hs' : _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ ⊆ (extChartAt I c).source := by
    rwa [extChartAt_source]
  have hψ : ContDiff ℝ ∞ ((extChartAt I c).target.indicator (φ.inChartAt c)) := by
    have ht := isOpen_extChartAt_target (I := I) c
    have hd := hφ.contDiffOn_inChartAt_interior_target c
    rw [ht.interior_eq] at hd
    simpa only [I.range_eq_univ, contDiffOn_univ] using φ.contDiffOn_indicator_inChartAt c
      (fun z hz ↦ ((hd z hz).contDiffAt (ht.mem_nhds hz)).contDiffWithinAt) hc hs'
  have hdψ := (hφ.of_le (m := 1) (by simp)).extDeriv_indicator_inChartAt c hc hs'
  have hψs := (RoughForm.tsupport_indicator_inChartAt_subset φ c hc hs').trans himage
  have hψc := RoughForm.hasCompactSupport_indicator_inChartAt φ c hc hs'
  -- The exterior derivative of `φ` is supported in the support of `φ`.
  have hd := RoughForm.tsupport_mextDeriv_subset φ
  have hdc := hc.of_isClosed_subset (isClosed_tsupport _) hd
  have hdψs := (RoughForm.tsupport_indicator_inChartAt_subset (mextDeriv φ) c hdc
    (hd.trans hs')).trans ((image_mono hd).trans himage)
  have hdψc := RoughForm.hasCompactSupport_indicator_inChartAt (mextDeriv φ) c hdc (hd.trans hs')
  have hdcont : Continuous ((extChartAt I c).target.indicator ((mextDeriv φ).inChartAt c)) := by
    rw [← hdψ]
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).continuous.comp
      (hψ.continuous_fderiv (by simp))
  obtain ⟨hβs, hαs⟩ := tsupport_wedge_subset α β φ
  refine ⟨?_, ?_, by simpa only [ContinuousAlternatingMap.wedge_def, smul_eq_mul] using
    hΩ.integral_pairedWedge (ContinuousLinearMap.mul ℝ ℝ) hψ hψc hψs b⟩
  · rw [integrableTopForm_iff_integrable_indicator_inChartAt
      (hc.of_isClosed_subset (isClosed_tsupport _) hβs)
      (b.reindex (finCongr (show k + (l + 1) = k + 1 + l by omega))) (hβs.trans hs),
      RoughForm.indicator_inChartAt_wedge_apply]
    simpa only [ContinuousAlternatingMap.wedge_def] using
      hΩ.locallyIntegrableOn_deriv.integrable_pairedWedge_apply (ContinuousLinearMap.mul ℝ ℝ)
        hψ.continuous hψc hψs _
  · rw [integrableTopForm_iff_integrable_indicator_inChartAt
      (hc.of_isClosed_subset (isClosed_tsupport _) hαs) b (hαs.trans hs),
      RoughForm.indicator_inChartAt_wedge_apply]
    simpa only [ContinuousAlternatingMap.wedge_def] using
      hΩ.locallyIntegrableOn.integrable_pairedWedge_apply (ContinuousLinearMap.mul ℝ ℝ)
        hdcont hdψc hdψs _

/-- **From charts to the testing identity.** Suppose that each point `y` of a Hausdorff, σ-compact
manifold without boundary has a neighbourhood on which the coordinate expression of `β` in the
chart at `y` is a weak exterior derivative of that of `α`. Then the testing identity holds, for
every orientation. -/
theorem isWeakExtDerivAgainst_of_forall_exists [SigmaCompactSpace N]
    (h : ∀ y : N, ∃ Ω : Opens E, extChartAt I y y ∈ Ω ∧
      HasWeakExtDerivFormOn volume Ω (α.inChartAt y) (β.inChartAt y))
    (o : Manifold.Orientation I N (Fin (k + (l + 1)))) : IsWeakExtDerivAgainst o α β := by
  intro φ hφ hc
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  choose Ω hyΩ hΩ using h
  choose κ _ U hUo hyU hUs hU using fun y : N ↦
    exists_integralTopForm_wedge_eq (l := l) o b (mem_chart_source H y)
  -- Decompose the test form into pieces supported near a point.
  obtain ⟨t, η, hsum, hη⟩ := SmoothForm.exists_finset_sum_eq_of_forall_mem_nhds
    (θ := (⟨φ, hφ.mem_smoothBundleForms⟩ : SmoothForm I N ℝ l)) hc
    (U := fun y ↦ U y ∩ ((extChartAt I y).source ∩ extChartAt I y ⁻¹' Ω y)) fun y _ ↦
      Filter.inter_mem ((hUo y).mem_nhds (hyU y))
        ((isOpen_extChartAt_preimage' y (Ω y).isOpen).mem_nhds ⟨mem_extChartAt_source y, hyΩ y⟩)
  have hφη : φ = ∑ i ∈ t, (η i).val := by
    have := congrArg Subtype.val hsum
    rwa [Submodule.coe_sum] at this
  have hηc i : IsCompact (_root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) (η i).val) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (hη i).2
  -- The integrability of the two sides of the identity, and the identity, for one piece.
  have key (i : _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ) :=
    integrableTopForm_wedge_and_integral_eq (hΩ i) (η i).isSmoothForm (hηc i)
      (((hη i).1.trans inter_subset_left).trans (hUs i))
      (image_subset_iff.2 fun y hy ↦ ((hη i).1 hy).2.2) b
  have hint i : integralTopForm (o.reindex (finCongr (show k + (l + 1) = k + 1 + l by omega)))
      (β.wedge (η i).val) = (-1) ^ (k + 1) * integralTopForm o (α.wedge (mextDeriv (η i).val)) := by
    obtain ⟨h₁, h₂⟩ := hU i (η i).val (η i).isSmoothForm (hηc i)
      ((hη i).1.trans inter_subset_left) α β
    rw [h₁, h₂, (key i).2.2, mul_left_comm]
  have hβsum : β.wedge φ = ∑ i ∈ t, β.wedge (η i).val :=
    (congrArg β.wedge hφη).trans (RoughForm.wedge_sum_right _ _ _)
  have hdsum : α.wedge (mextDeriv φ) = ∑ i ∈ t, α.wedge (mextDeriv (η i).val) :=
    (congrArg (fun ζ ↦ α.wedge (mextDeriv ζ)) hφη).trans <| (congrArg α.wedge
      (mextDeriv_sum (fun i ↦ (η i).val) t fun i _ ↦ (η i).isSmoothForm.of_le (by simp))).trans
        (RoughForm.wedge_sum_right _ _ _)
  rw [hβsum, hdsum, integralTopForm_sum _ _ _ fun i _ ↦ (key i).1,
    integralTopForm_sum _ _ _ fun i _ ↦ (key i).2.1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hint i

end Chart

end TauCeti
