/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto

/-!
# Simple function approximation with prescribed range

Suppose a field takes values in a prescribed nonempty set almost everywhere and each of
countably many tests of the field is a.e. strongly measurable. Simple functions valued in
that set everywhere can recover all test values in the limit simultaneously almost everywhere.

A simple function of finite measure support can be approximated in every Bochner seminorm by
postcomposing simple functions with a prescribed dense-range map. The preimages can be chosen to
vanish off the original support, so the same approximation works in both `L¹` and `Lᵖ`.
-/

public section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory.SimpleFunc

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A simple function of finite measure support can be approximated in all `Lᵖ` seminorms at once
by mapping simple functions through a zero-preserving map with dense range. The approximants
before applying the map are supported within the support of the original function. -/
theorem exists_seq_map_tendsto_eLpNorm_sub {E F : Type*} [Zero E]
    [SeminormedAddCommGroup F] (g : SimpleFunc α F) (hg : μ (Function.support g) < ∞)
    (L : E → F) (hL : DenseRange L) (hL₀ : L 0 = 0) :
    ∃ u : ℕ → SimpleFunc α E, (∀ n, Function.support (u n) ⊆ Function.support g) ∧
      ∀ p, Tendsto (fun n ↦ eLpNorm (⇑((u n).map L) - ⇑g) p μ) atTop (𝓝 0) := by
  classical
  have hseq (y : F) : ∃ v : ℕ → E, (y = 0 → ∀ n, v n = 0) ∧
      Tendsto (fun n ↦ L (v n)) atTop (𝓝 y) := by
    by_cases hy : y = 0
    · exact ⟨fun _ ↦ 0, fun _ _ ↦ rfl, by simpa only [hy, hL₀] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : F)) atTop (𝓝 0))⟩
    obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 (hL y)
    choose v hv using hw
    exact ⟨v, fun hy' ↦ (hy hy').elim, hlim.congr fun n ↦ (hv n).symm⟩
  choose v hv₀ hv using hseq
  refine ⟨fun n ↦ g.map (fun y ↦ v y n), fun n x hx ↦ ?_, fun p ↦ ?_⟩
  · by_contra h
    exact hx (by simpa only [SimpleFunc.map_apply] using hv₀ _ (Function.notMem_support.1 h) n)
  have hb : MemLp ((Function.support g).indicator (fun _ : α ↦ (1 : ℝ))) p μ :=
    memLp_indicator_const p g.measurableSet_support.nullMeasurableSet _ (Or.inr hg.ne)
  refine TauCeti.tendsto_eLpNorm_zero_of_eventually_le_mul hb.eLpNorm_ne_top
    (.of_forall fun n ↦ ((g.map (fun y ↦ v y n)).map L).aestronglyMeasurable.sub
      g.aestronglyMeasurable) fun δ hδ ↦ ?_
  have hsmall : ∀ᶠ n in atTop, ∀ y ∈ g.range, dist (L (v y n)) y < (δ : ℝ) :=
    (eventually_all_finset g.range).2 fun y _ ↦ Metric.tendsto_nhds.1 (hv y) δ hδ
  filter_upwards [hsmall] with n hn
  refine .of_forall fun x ↦ ?_
  by_cases hx : x ∈ Function.support g
  · rw [Pi.sub_apply, SimpleFunc.map_apply, SimpleFunc.map_apply, indicator_of_mem hx, eNorm_one,
      mul_one, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    have hdist := (hn (g x) (g.mem_range_self x)).le
    rw [dist_eq_norm] at hdist
    exact_mod_cast hdist
  · simp [hx, Function.notMem_support.1 hx, hv₀ 0 rfl, hL₀]

end MeasureTheory.SimpleFunc

namespace MeasureTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Suppose `f` takes values in a nonempty set `s` almost everywhere and each of the countably
many functions `ω ↦ g (f ω) i` is a.e. strongly measurable. There are simple functions `a n`
taking values in `s` everywhere such that, almost everywhere, `g (a n ω) i` tends to `g (f ω) i`
for every `i`. No topology on the space of field values is required. -/
theorem exists_simpleFunc_tendsto_of_forall_aestronglyMeasurable
    {ι Z Y : Type*} [Countable ι] [TopologicalSpace Y] [PseudoMetrizableSpace Y]
    {f : Ω → Z} {s : Set Z} (hs : s.Nonempty) (hf : ∀ᵐ ω ∂μ, f ω ∈ s)
    (g : Z → ι → Y) (hg : ∀ i, AEStronglyMeasurable[m] (fun ω ↦ g (f ω) i) μ) :
    ∃ a : ℕ → @SimpleFunc Ω m Z, (∀ n ω, a n ω ∈ s) ∧
      ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n ↦ g (a n ω) i) atTop (𝓝 (g (f ω) i)) := by
  classical
  obtain ⟨z, hz⟩ := hs
  have : Nonempty Z := ⟨z⟩
  let := pseudoMetrizableSpacePseudoMetric Y
  borelize Y
  -- Include the default test values so the admissible set is nonempty even for the zero measure.
  let R (i : ι) := range ((hg i).mk _) ∪ {g z i}
  have (i : ι) : SeparableSpace (R i) :=
    (hg i).stronglyMeasurable_mk.separableSpace_range_union_singleton
  let u (ω : Ω) (i : ι) : R i := ⟨(hg i).mk _ ω, mem_union_left _ (mem_range_self ω)⟩
  let := m
  have hu : Measurable u :=
    Measurable.of_eval fun i ↦ (hg i).stronglyMeasurable_mk.measurable.subtype_mk
  let := pseudoMetrizableSpacePseudoMetric (∀ i, R i)
  let v (y : ∀ i, R i) (i : ι) := (y i : Y)
  let S := v ⁻¹' (g '' s)
  let y₀ (i : ι) : R i := ⟨g z i, mem_union_right _ rfl⟩
  have hy₀ : y₀ ∈ S := mem_preimage.mpr (mem_image_of_mem g hz)
  choose! r hr heq using fun y (hy : y ∈ S) ↦
    (Set.mem_image g s (v y)).mp (mem_preimage.mp hy)
  let a := SimpleFunc.approxOn u hu S y₀ hy₀
  have ha (n : ℕ) (ω : Ω) : a n ω ∈ S := SimpleFunc.approxOn_mem hu hy₀ n ω
  refine ⟨fun n ↦ (a n).map r, fun n ω ↦ hr _ (ha n ω), ?_⟩
  filter_upwards [hf, ae_all_iff.mpr fun i ↦ (hg i).ae_eq_mk] with ω hω hω'
  have huω : g (f ω) = v (u ω) := funext hω'
  have hmem : u ω ∈ S := mem_preimage.mpr ⟨f ω, hω, huω⟩
  have hv : Continuous v := by fun_prop
  have ht := (hv.tendsto _).comp (SimpleFunc.tendsto_approxOn hu hy₀ (subset_closure hmem))
  simp only [SimpleFunc.map_apply, huω]
  refine (tendsto_pi_nhds (f := fun n ↦ g (r (a n ω))) (g := v (u ω))).mp ?_
  exact ht.congr fun n ↦ (heq _ (ha n ω)).symm

end MeasureTheory
