/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import TauCeti.MeasureTheory.Integral.FiberCardinality
import TauCeti.MeasureTheory.Measure.Subtype
import TauCeti.Topology.Algebra.InfiniteSum.Extend

/-!
# Integration along the fibres of a local homeomorphism

Let `f : X → Y` be a local homeomorphism out of a Lindelöf space, and let `μ` and `ν` be Borel
measures on `X` and `Y` that `f` matches locally: every point of `X` has a neighbourhood `U` such
that `μ s = ν (f '' s)` for all measurable `s ⊆ U`. Then

`∫⁻ x, g x ∂μ = ∫⁻ y, ∑' x : f ⁻¹' {y}, g x ∂ν`

for every measurable `g : X → [0, ∞]`
(`IsLocalHomeomorph.lintegral_eq_lintegral_tsum_fiber`). The map `f` need not be injective, proper
or surjective, and its fibres, which are countable, may be infinite. Near each point `f` is
injective, and the formula is the change of variables along a measurable embedding. The local
formulas glue by `MeasureTheory.tsum_fiber_comparison_of_forall_mem_exists_isOpen`.

## Main results

* `IsLocalHomeomorph.lintegral_eq_lintegral_tsum_fiber`: the integral of `g` is the integral of its
  fibre sums.
* `MeasurableEmbedding.setLIntegral_eq_lintegral_tsum_fiber_of_domRestrict`: the same over a
  measurable set on which `f` restricts to a measurable embedding matching the measures.
* `MeasurableEmbedding.measurable_tsum_fiber_of_domRestrict`: the fibre sums over such a set are
  measurable.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- If `f` restricts to a measurable embedding of the set `D`, then the sums over the fibres of
`f` in `D` of a measurable function `g : X → [0, ∞]` form a measurable function. -/
theorem MeasurableEmbedding.measurable_tsum_fiber_of_domRestrict {f : X → Y} {D : Set X}
    (hf : MeasurableEmbedding (D.domRestrict f)) {g : X → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun y ↦ ∑' x : ↥(D ∩ f ⁻¹' {y}), g x := by
  -- The fibre sum over `D` is `g` read on `f '' D` and extended by `0`.
  rw [funext ((injOn_iff_injective.2 hf.injective).tsum_fiber_eq_extend g)]
  exact hf.measurable_extend (hg.comp measurable_subtypeVal) measurable_zero

/-- **Change of variables on one sheet.** If `f` restricts to a measurable embedding of the
measurable set `D`, on whose measurable subsets `μ s = ν (f '' s)`, then the integral of `g` over
`D` is the integral of the sums of `g` over the fibres of `f` in `D`. -/
theorem MeasurableEmbedding.setLIntegral_eq_lintegral_tsum_fiber_of_domRestrict {f : X → Y}
    {D : Set X} (hf : MeasurableEmbedding (D.domRestrict f)) (hD : MeasurableSet D)
    {μ : Measure X} {ν : Measure Y} (h : ∀ s ⊆ D, MeasurableSet s → μ s = ν (f '' s))
    (g : X → ℝ≥0∞) :
    ∫⁻ x in D, g x ∂μ = ∫⁻ y, ∑' x : ↥(D ∩ f ⁻¹' {y}), g x ∂ν := by
  -- The measures `μ` and `ν` pull back to the same measure on `D`.
  have hcomap : μ.comap (Subtype.val : D → X) = ν.comap (D.domRestrict f) := by
    ext s hs
    rw [(MeasurableEmbedding.subtypeVal hD).comap_apply, hf.comap_apply,
      h _ (Subtype.coe_image_subset D s) ((MeasurableEmbedding.subtypeVal hD).measurableSet_image.2
        hs), image_image, domRestrict_eq, image_comp, image_image]
  -- The fibre sum over `D` is `g` read on `f '' D` and extended by `0`.
  rw [funext ((injOn_iff_injective.2 hf.injective).tsum_fiber_eq_extend g),
    ← lintegral_subtype_comap hD, hcomap,
    ← setLIntegral_eq_of_support_subset (s := range (D.domRestrict f)) (fun y hy ↦ ?_),
    ← hf.map_comap, hf.lintegral_map]
  · exact lintegral_congr fun x ↦ (hf.injective.extend_apply (fun x : D ↦ g x) 0 x).symm
  · by_contra hy'
    exact hy (extend_apply' _ _ _ hy')

/-- **Integration along the fibres of a local homeomorphism.** Let `f : X → Y` be a local
homeomorphism out of a Lindelöf space, and let `μ` and `ν` be measures such that every point of `X`
has a neighbourhood `U` with `μ s = ν (f '' s)` for all measurable `s ⊆ U`. Then the integral of a
measurable function `g : X → [0, ∞]` is the integral over `Y` of its sums over the fibres of `f`. -/
theorem IsLocalHomeomorph.lintegral_eq_lintegral_tsum_fiber [TopologicalSpace X] [BorelSpace X]
    [LindelofSpace X] [TopologicalSpace Y] [BorelSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f)
    {μ : Measure X} {ν : Measure Y}
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ s ⊆ U, MeasurableSet s → μ s = ν (f '' s)) {g : X → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, g x ∂μ = ∫⁻ y, ∑' x : f ⁻¹' {y}, g x ∂ν := by
  have key := tsum_fiber_comparison_of_forall_mem_exists_isOpen (μ := μ) (ν := ν) (s := univ)
    (f := f) (w := g) (J := g) (k := 1) .univ isLindelof_univ fun x _ ↦ ?_
  · have huniv (y : Y) : ∑' x : ↥(univ ∩ f ⁻¹' {y}), g x = ∑' x : f ⁻¹' {y}, g x := by
      rw [univ_inter]
    simp only [one_mul, huniv, setLIntegral_univ] at key
    exact le_antisymm key.2.2 key.2.1
  -- Near `x` the map `f` is injective and matches the measures.
  obtain ⟨U, hU, hUs⟩ := h x
  obtain ⟨e, hxe, rfl⟩ := hf x
  have hP : IsOpen (e.source ∩ interior U) := e.open_source.inter isOpen_interior
  have hPs (s : Set X) (hs : s ⊆ e.source ∩ interior U) (hsm : MeasurableSet s) :
      μ s = ν (e '' s) :=
    hUs s (hs.trans (inter_subset_right.trans interior_subset)) hsm
  refine ⟨_, hP, ⟨hxe, mem_interior_iff_mem_nhds.2 hU⟩, fun t ht htm ↦ ?_⟩
  rw [univ_inter] at ht
  -- So `f` maps null sets near `x` to null sets, and `t` may be replaced by a measurable subset.
  have hN : TauCeti.HasLusinN e (e.source ∩ interior U) μ ν :=
    TauCeti.hasLusinN_def.2 fun s hs hs0 ↦ by
      refine measure_mono_null (image_mono (subset_inter (subset_toMeasurable μ s) hs)) ?_
      rw [← hPs _ inter_subset_right ((measurableSet_toMeasurable μ s).inter hP.measurableSet)]
      exact measure_mono_null inter_subset_left ((measure_toMeasurable s).trans hs0)
  obtain ⟨t', ht', htm', hae⟩ := htm.exists_measurable_subset_ae_eq
  have hemb : MeasurableEmbedding (t'.domRestrict e) :=
    e.isOpenEmbedding_restrict.measurableEmbedding.comp
      (htm'.measurableEmbedding_inclusion (ht'.trans (ht.trans inter_subset_left)))
  have hm := hemb.measurable_tsum_fiber_of_domRestrict hg
  have hint := hemb.setLIntegral_eq_lintegral_tsum_fiber_of_domRestrict htm' (μ := μ) (ν := ν)
    (fun s hs ↦ hPs s (hs.trans (ht'.trans ht))) g
  have hcongr := hN.tsum_fiber_congr_ae_set (ht'.trans ht) ht hae g
  have heq := (setLIntegral_congr hae).symm.trans (hint.trans (lintegral_congr_ae hcongr))
  rw [one_mul, one_mul]
  exact ⟨hm.aemeasurable.congr hcongr, heq.ge, heq.le⟩
