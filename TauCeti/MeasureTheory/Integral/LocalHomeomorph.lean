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
import TauCeti.MeasureTheory.Covering.DisjointCover
import TauCeti.MeasureTheory.Integral.FiberCardinality

/-!
# Integration along the fibres of a local homeomorphism

Let `f : X → Y` be a local homeomorphism out of a Lindelöf space, and let `μ` and `ν` be Borel
measures on `X` and `Y` that `f` matches locally: every point of `X` has a neighbourhood `U` such
that `μ s = ν (f '' s)` for all measurable `s ⊆ U`. Then

`∫⁻ x, g x ∂μ = ∫⁻ y, ∑' x : f ⁻¹' {y}, g x ∂ν`

for every measurable `g : X → [0, ∞]`
(`IsLocalHomeomorph.lintegral_eq_lintegral_tsum_fiber`). The map `f` need not be injective, proper
or surjective, and its fibres, which are countable, may be infinite. The space `X` is
partitioned into countably many measurable pieces on which `f` is injective. On each piece the
formula is the change of variables along a measurable embedding, and the fibre sums over the
pieces add up to the fibre sum over `X`.

## Main results

* `IsLocalHomeomorph.lintegral_eq_lintegral_tsum_fiber`: the integral of `g` is the integral of its
  fibre sums.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **One sheet.** If `f` restricts to a measurable embedding of the measurable set `D`, on whose
measurable subsets `μ s = ν (f '' s)`, then the integral of `g` over `D` is the integral of the
fibre sums of `g` over `D`, which form a measurable function. -/
private theorem measurable_tsum_fiber_and_setLIntegral_eq {f : X → Y} {D : Set X}
    (hD : MeasurableSet D) (hf : MeasurableEmbedding fun x : D ↦ f x) {μ : Measure X}
    {ν : Measure Y} (h : ∀ s ⊆ D, MeasurableSet s → μ s = ν (f '' s)) {g : X → ℝ≥0∞}
    (hg : Measurable g) :
    Measurable (fun y ↦ ∑' x : ↥(D ∩ f ⁻¹' {y}), g x) ∧
      ∫⁻ x in D, g x ∂μ = ∫⁻ y, ∑' x : ↥(D ∩ f ⁻¹' {y}), g x ∂ν := by
  -- The fibre sum over `D` is `g` read on `f '' D` and extended by `0`.
  have hsum : (fun y ↦ ∑' x : ↥(D ∩ f ⁻¹' {y}), g x) =
      extend (fun x : D ↦ f x) (fun x : D ↦ g x) 0 := by
    funext y
    by_cases hy : ∃ x : D, f x = y
    · obtain ⟨x, rfl⟩ := hy
      have hfib : D ∩ f ⁻¹' {f x} = {(x : X)} := by
        refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.2 ⟨x.property, rfl⟩)
        exact congrArg Subtype.val (hf.injective (a₁ := ⟨z, hz.1⟩) (a₂ := x) hz.2)
      rw [hf.injective.extend_apply (fun x : D ↦ g x) 0 x, hfib, tsum_singleton (x : X) g]
    · have hfib : D ∩ f ⁻¹' {y} = ∅ :=
        eq_empty_iff_forall_notMem.2 fun z hz ↦ hy ⟨⟨z, hz.1⟩, hz.2⟩
      rw [extend_apply' _ _ _ hy, hfib]
      simp
  have hmeas := hf.measurable_extend (hg.comp measurable_subtypeVal) measurable_zero
  refine ⟨hsum ▸ hmeas, ?_⟩
  -- The measures `μ` and `ν` pull back to the same measure on `D`.
  have hcomap : μ.comap (Subtype.val : D → X) = ν.comap fun x : D ↦ f x := by
    ext s hs
    rw [(MeasurableEmbedding.subtypeVal hD).comap_apply, hf.comap_apply,
      h _ (Subtype.coe_image_subset D s) ((MeasurableEmbedding.subtypeVal hD).measurableSet_image.2
        hs), image_image]
  rw [hsum, ← lintegral_subtype_comap hD, hcomap,
    ← setLIntegral_eq_of_support_subset (s := range fun x : D ↦ f x) (fun y hy ↦ ?_),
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
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [μ.eq_zero_of_isEmpty]
  choose U hU hUs using h
  choose e hxe hfe using hf
  -- Partition `X` into measurable pieces on which `f` is an embedding matching the measures.
  obtain ⟨D, hDm, hDd, hDcover, hDsub⟩ := TauCeti.exists_disjoint_measurableSet_cover_of_mem_nhds
    (univ_nonempty (α := X)) isLindelof_univ (fun x ↦ (e x).source ∩ interior (U x))
    (fun x _ ↦ inter_mem ((e x).open_source.mem_nhds (hxe x)) (interior_mem_nhds.2 (hU x)))
    fun x _ ↦ ((e x).open_source.inter isOpen_interior).measurableSet
  have hD (n : ℕ) : MeasurableEmbedding fun x : D n ↦ f x := by
    obtain ⟨x, -, hx⟩ := hDsub n
    have hsource : D n ⊆ (e x).source := hx.trans inter_subset_left
    have hincl : MeasurableEmbedding (inclusion hsource) :=
      ⟨inclusion_injective hsource, measurable_inclusion hsource, fun s hs ↦
        MeasurableSet.image_inclusion hsource (hDm n) hs⟩
    rw [hfe x]
    exact (e x).isOpenEmbedding_restrict.measurableEmbedding.comp hincl
  have hpiece (n : ℕ) := measurable_tsum_fiber_and_setLIntegral_eq (hDm n) (hD n) (μ := μ) (ν := ν)
    (fun s hs hsm ↦ by
      obtain ⟨x, -, hx⟩ := hDsub n
      exact hUs x s (hs.trans (hx.trans (inter_subset_right.trans interior_subset))) hsm) hg
  have huniv : ⋃ n, D n = univ := univ_subset_iff.1 hDcover
  rw [← setLIntegral_univ, ← huniv, lintegral_iUnion hDm hDd, tsum_congr fun n ↦ (hpiece n).2,
    ← lintegral_tsum fun n ↦ (hpiece n).1.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  rw [← tsum_fiber_iUnion f g D hDd y, huniv, univ_inter]
