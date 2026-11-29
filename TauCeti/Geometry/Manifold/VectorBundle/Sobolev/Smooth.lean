/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Smooth sections as the intersection of the bundle Sobolev spaces

An element of the chart Sobolev space of a finite-rank complex vector bundle is the reading of a
smooth section if it lifts to every higher Sobolev order. At sufficiently high order, pointwise
evaluation of each basis-coordinate row is continuous. The rows reconstruct a section by a finite
sum in the cut-off frames. Density shows that the reconstructed section has the original chart
readings. All-order lifts make each row smooth by the Euclidean Sobolev embedding theorem.
-/

public section

noncomputable section

open BesselPotentialSpace Bundle Module OpenPartialHomeomorph Set
open scoped BesselPotentialSpace ContDiff Distributions Manifold SchwartzMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}

local notation "Rows" r:max => (PiLp 2 fun _ : ι × κ ↦ H^{r}(CoordinateSpace n))
local notation "Sections" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯
local notation "Hs" r:max => sectionChartSobolevSpace he ψ t ρ hρ b r

omit [T2Space M] in
private theorem mem_of_forall_sectionChartReading_mem {r : ℝ} {S : Set (Rows r)} (hS : IsClosed S)
    (h : ∀ u, sectionChartReading he ψ t ρ hρ b r u ∈ S) (z : Hs r) : (z : Rows r) ∈ S :=
  closure_minimal (range_subset_iff.2 h) hS
    ((sectionChartReading he ψ t ρ hρ b r).mem_rangeClosure_iff.1 z.property)

variable {r : ℝ} (hr : finrank ℝ (CoordinateSpace n) < 2 * r)

omit [Fintype ι] [Fintype κ] in
private theorem continuous_toZeroAtInfty_row_apply (ik : ι × κ) (w : CoordinateSpace n) :
    Continuous fun z : Rows r ↦ toZeroAtInfty hr (z ik) w :=
  ((ZeroAtInftyContinuousMap.evalCLM ℂ w ∘L toZeroAtInfty hr).continuous.comp
    (PiLp.continuous_apply 2 _ ik)).congr fun _ ↦ by simp

omit [T2Space M] in
private theorem toZeroAtInfty_row_eq_zero_of_notMem_tsupport (z : Hs r)
    (ik : ι × κ) {w : CoordinateSpace n} (hw : w ∉ tsupport (ψ ik.1)) :
    toZeroAtInfty hr ((z : Rows r) ik) w = 0 := by
  apply mem_of_forall_sectionChartReading_mem (S := {a | toZeroAtInfty hr (a ik) w = 0})
    (isClosed_eq (continuous_toZeroAtInfty_row_apply hr ik w) continuous_const) _ z
  intro u
  simp [image_eq_zero_of_notMem_tsupport hw]

/-- Evaluate one continuous coordinate row on its chart, with extension by zero. -/
private def rowValue (z : Rows r) (ik : ι × κ) (x : M) : ℂ :=
  (e ik.1).source.indicator (fun y ↦ toZeroAtInfty hr (z ik) (e ik.1 y)) x

local notation "evalRow" => rowValue (e := e)

/-- Reconstruct a fibre value from the pointwise rows and the cut-off frames. -/
private def reconstructRows (z : Rows r) (x : M) : E x :=
  ∑ i, ∑ k, evalRow hr z (i, k) x • (t i).cutoffFrameSection (ρ i) (hρ i) (b k) x

local notation "reconstruct" => reconstructRows (e := e) (t := t) (ρ := ρ) (hρ := hρ) (b := b)

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] [Fintype ι] [Fintype κ] in
private theorem continuous_rowValue (ik : ι × κ) (x : M) :
    Continuous fun z : Rows r ↦ evalRow hr z ik x := by
  by_cases hx : x ∈ (e ik.1).source
  · simpa only [rowValue, indicator_of_mem hx] using
      continuous_toZeroAtInfty_row_apply hr ik (e ik.1 x)
  · simp only [rowValue, indicator_of_notMem hx]
    exact continuous_const

omit [T2Space M] [FiniteDimensional ℂ V] in
private theorem continuous_reconstructRows (x : M) :
    Continuous fun z : Rows r ↦ reconstruct hr z x := by
  let : ∀ x, IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℂ V E
  let : ∀ x, ContinuousSMul ℂ (E x) := VectorBundle.continuousSMul ℂ V E
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
    (continuous_rowValue hr (i, k) x).smul continuous_const

private theorem reconstructRows_sectionChartReading
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (u : Sections) (x : M) :
    reconstruct hr (sectionChartReading he ψ t ρ hρ b r u) x = u x := by
  let c i := (e i).cutoffPullback (he i) (ψ i) 1
  have hρc (i : ι) (y : M) (hy : y ∈ tsupport (c i)) : ρ i y = 1 := by
    obtain ⟨w, hw, rfl⟩ := (e i).tsupport_cutoffPullback_subset (he i) (ψ i) 1 hy
    exact hρψ i w hw
  have hc (i : ι) : tsupport (c i) ⊆ (t i).baseSet := fun y hy ↦
    hρ i (subset_tsupport _ (by simp [hρc i y hy]))
  have hrow (i : ι) (k : κ) : evalRow hr (sectionChartReading he ψ t ρ hρ b r u) (i, k) x =
      (t i).cutoffFrameCoeff (c i) (hc i) (b.coord k).toContinuousLinearMap u x := by
    unfold rowValue
    dsimp only
    by_cases hx : x ∈ (e i).source
    · rw [indicator_of_mem hx, sectionChartReading_apply, toZeroAtInfty_toBesselPotentialSpaceCLM,
        SchwartzMap.toZeroAtInfty_apply, cutoffPushforwardSchwartz_apply_eq_of_mem _ _ _ hx]
      change (c i x : ℂ) * _ = _
      rw [Trivialization.cutoffFrameCoeff_apply, Trivialization.cutoffFrameCoeff_apply]
      by_cases h0 : c i x = 0
      · simp [h0]
      · rw [hρc i x (subset_tsupport _ h0), one_smul, Complex.real_smul]
    · rw [indicator_of_notMem hx, Trivialization.cutoffFrameCoeff_apply,
        show c i x = 0 from cutoffPullback_apply_of_notMem (he i) (ψ i) 1 hx, zero_smul]
  unfold reconstructRows
  calc
    _ = ∑ i, (c i x : ℂ) • u x := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa only [ContMDiffSection.coe_sum, Finset.sum_apply,
        ContMDiffSection.smul_apply_of_normedAlgebra, ← hrow] using
        (t i).sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply (c i) (hc i)
          (ρ i) (hρ i) (hρc i) b u x
    _ = u x := by simp only [← Finset.sum_smul, ← Complex.ofReal_sum, c, hψ, Complex.ofReal_one,
        one_smul]

private theorem toZeroAtInfty_row_eq_reconstructRows
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (z : Hs r) (jk : ι × κ) (w : CoordinateSpace n) :
    toZeroAtInfty hr ((z : Rows r) jk) w = ψ jk.1 w •
      (ρ jk.1 ((e jk.1).symm w) • (b.coord jk.2).toContinuousLinearMap
        ((t jk.1).continuousLinearMapAt ℂ ((e jk.1).symm w) (reconstruct hr (z : Rows r)
          ((e jk.1).symm w)))) := by
  let x := (e jk.1).symm w
  let R := fun a : Rows r ↦ ψ jk.1 w • (ρ jk.1 x • (b.coord jk.2).toContinuousLinearMap
    ((t jk.1).continuousLinearMapAt ℂ x (reconstruct hr a x)))
  have hR : Continuous R := by
    have hrec : Continuous fun a : Rows r ↦ reconstruct hr a x :=
      continuous_reconstructRows (e := e) (t := t) (ρ := ρ) (hρ := hρ) (b := b) hr x
    exact ((((b.coord jk.2).toContinuousLinearMap.comp
      ((t jk.1).continuousLinearMapAt ℂ x)).continuous.comp hrec).const_smul
      (ρ jk.1 x)).const_smul (ψ jk.1 w)
  refine mem_of_forall_sectionChartReading_mem (S := {a | toZeroAtInfty hr (a jk) w = R a})
    (isClosed_eq (continuous_toZeroAtInfty_row_apply hr jk w) hR) (fun u ↦ ?_) z
  simp only [mem_ofPred_eq, R, x, sectionChartReading_apply,
    toZeroAtInfty_toBesselPotentialSpaceCLM, SchwartzMap.toZeroAtInfty_apply,
    cutoffPushforwardSchwartz_apply,
    Trivialization.cutoffFrameCoeff_apply, reconstructRows_sectionChartReading hr hψ hρψ]

private theorem exists_toSectionChartSobolevSpace_eq_of_contDiff
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (z : Hs r)
    (hz : ∀ ik, ContDiff ℝ ∞ (toZeroAtInfty hr ((z : Rows r) ik))) :
    ∃ u, toSectionChartSobolevSpace he ψ t ρ hρ b r u = z := by
  let g (ik : ι × κ) := toZeroAtInfty hr ((z : Rows r) ik)
  have hgs (ik : ι × κ) : tsupport (g ik) ⊆ tsupport (ψ ik.1) :=
    closure_minimal (fun w hw ↦ by_contra fun h ↦ hw
      (toZeroAtInfty_row_eq_zero_of_notMem_tsupport hr z ik h)) (isClosed_tsupport _)
  let U (ik : ι × κ) : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨evalRow hr (z : Rows r) ik, (e ik.1).contMDiff_indicator_comp_extend (he ik.1) (hz ik)
      ((ψ ik.1).hasCompactSupport.mono' ((subset_tsupport _).trans (hgs ik)))
      (by rw [extend_target', modelWithCornersSelf_coe, image_id]
          exact (hgs ik).trans (ψ ik.1).tsupport_subset)⟩
  let u : Sections := ∑ i, ∑ k, U (i, k) • (t i).cutoffFrameSection (ρ i) (hρ i) (b k)
  have hu (x : M) : u x = reconstruct hr (z : Rows r) x := by
    simp only [u, reconstructRows, ContMDiffSection.coe_sum, Finset.sum_apply,
      ContMDiffSection.smul_apply_of_normedAlgebra]
    rfl
  refine ⟨u, ?_⟩
  ext1
  ext1 ik
  rw [LinearMap.coe_toRangeClosure, sectionChartReading_apply]
  refine (toZeroAtInfty_injective (hs := hr) ?_).symm
  ext w
  rw [toZeroAtInfty_toBesselPotentialSpaceCLM, SchwartzMap.toZeroAtInfty_apply,
    cutoffPushforwardSchwartz_apply, Trivialization.cutoffFrameCoeff_apply, hu]
  exact toZeroAtInfty_row_eq_reconstructRows hr hψ hρψ z ik w

/-- In the chart Sobolev space of a finite-rank complex bundle, the image of smooth sections
consists exactly of the elements which lift to every higher real Sobolev order. -/
theorem mem_range_toSectionChartSobolevSpace_iff
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s : ℝ} (x : Hs s) :
    x ∈ range (toSectionChartSobolevSpace he ψ t ρ hρ b s) ↔
      ∀ a (h : s ≤ a), x ∈ range (sectionChartSobolevInclusion he ψ t ρ hρ b h) := by
  refine ⟨fun ⟨u, hu⟩ a h ↦ ⟨toSectionChartSobolevSpace he ψ t ρ hρ b a u, by
    rw [LinearMap.rangeClosureMap_toRangeClosure, hu]⟩, fun hx ↦ ?_⟩
  choose y hy using hx
  have hyx (a : ℝ) (h : s ≤ a) (ik : ι × κ) :
      ((y a h : Rows a) ik).toDistr = ((x : Rows s) ik).toDistr := by
    rw [← hy a h, LinearMap.coe_rangeClosureMap_apply, PiLp.piMap_apply, toDistr_inclusion]
  let T (k : ℕ) : ℝ := max s (n + k + 1)
  have hsT (k : ℕ) : s ≤ T k := le_max_left _ _
  have hTk (k : ℕ) : finrank ℝ (CoordinateSpace n) + 2 * (k : ℝ) < 2 * T k := by
    rw [finrank_euclideanSpace_fin]
    have := le_max_right s ((n : ℝ) + k + 1)
    linarith
  have hT (k : ℕ) : (finrank ℝ (CoordinateSpace n) : ℝ) < 2 * T k := by
    have := hTk k
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  obtain ⟨u, hu⟩ := exists_toSectionChartSobolevSpace_eq_of_contDiff (hT 0) hψ hρψ (y (T 0) (hsT 0))
    fun ik ↦ contDiff_infty.2 fun k ↦ by
      rw [toZeroAtInfty_congr (hr := hT k) (v := (y (T k) (hsT k) : Rows (T k)) ik)
        (by rw [hyx, hyx])]
      exact contDiff_toZeroAtInfty (hTk k) _
  exact ⟨u, by rw [← hy (T 0) (hsT 0), ← hu, LinearMap.rangeClosureMap_toRangeClosure]⟩

end TauCeti
