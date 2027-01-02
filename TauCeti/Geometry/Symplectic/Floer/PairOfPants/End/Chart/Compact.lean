/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive

/-!
# Maps of the pair of pants converging along the ends

Let `g` be a map from the pair of pants `S = ℂ ∖ {0, 1}` to a topological space, continuous on `S`
and converging along each end `q`, locally uniformly in the angular coordinate, to a loop `R q`. The
values of `g` together with the limit loops form a compact set
(`TauCeti.Floer.isCompact_image_union_iUnion_image_of_tendsto_positiveEndChart`). It is the image of
the compactification of `S` by a circle at every end.

So a positive continuous function of the values of `g` is bounded above and bounded away from zero
on `S`, although `S` is not compact. The estimates along the cylindrical ends are uniform for this
reason, for instance the bounds of a frame along a map of the pair of pants with asymptotic frames.

If `g` tends to one and the same limit along all ends, then it tends to this limit at infinity in
`S`, in the sense of the filter of complements of compact sets
(`TauCeti.Floer.tendsto_cocompact_of_tendsto_positiveEndChart`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, thesis, ETH Zürich
  (1995), Section 2.1 (the compactification of a surface with cylindrical ends).
-/

public section

open Filter Set TauCeti.ThricePuncturedSphere
open scoped Topology

namespace TauCeti.Floer

/-- An ultrafilter on the pair of pants either contains a truncation or runs out along one end. -/
private theorem exists_truncation_mem_or_exists_image_mem (𝒱 : Ultrafilter (ℝ × ℝ))
    (h𝒱 : thricePuncturedSphereReal ∈ 𝒱) :
    (∃ T, Complex.equivRealProdCLM.symm ⁻¹' truncation T ∈ 𝒱) ∨
      ∃ q : Puncture, ∀ T, positiveEndChart q '' (Ioi T ×ˢ Ico 0 1) ∈ 𝒱 := by
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  choose T hT using h2
  obtain ⟨T₀, hT₀⟩ := (finite_range T).bddAbove
  have hmem := Ultrafilter.union_mem_iff.1 (mem_of_superset h𝒱
    (subset_preimage_truncation_union_iUnion_image_positiveEndChart T₀))
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := (Ultrafilter.finite_sUnion_mem_iff (finite_range _)).1
    (hmem.resolve_left (h1 T₀))
  exact hT q (mem_of_superset hq (image_mono (prod_mono_left
    (Ioi_subset_Ioi (hT₀ (mem_range_self q))))))

/-- **Compactness of the values of a map converging along the ends.** If `g` is continuous on the
pair of pants and converges in the positive end chart of every end `q` to `R q t`, as `s → ∞` and
the angular coordinate tends to `t ∈ [0, 1]`, for continuous `R q`, then the values of `g` on the
pair of pants together with those of the `R q` form a compact set. -/
theorem isCompact_image_union_iUnion_image_of_tendsto_positiveEndChart {X : Type*}
    [TopologicalSpace X] {g : ℝ × ℝ → X} (hg : ContinuousOn g thricePuncturedSphereReal)
    {R : Puncture → ℝ → X} (hR : ∀ q, ContinuousOn (R q) (Icc 0 1))
    (h : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (g ∘ positiveEndChart q) (atTop ×ˢ 𝓝 t) (𝓝 (R q t))) :
    IsCompact (g '' thricePuncturedSphereReal ∪ ⋃ q, R q '' Icc 0 1) := by
  have hC (q : Puncture) : IsCompact (R q '' Icc 0 1) := isCompact_Icc.image_of_continuousOn (hR q)
  refine isCompact_iff_ultrafilter_le_nhds'.2 fun 𝒰 h𝒰 ↦ ?_
  rcases Ultrafilter.union_mem_iff.1 h𝒰 with h𝒰 | h𝒰
  swap
  · obtain ⟨x, hx, hx𝒰⟩ := isCompact_iff_ultrafilter_le_nhds'.1 (isCompact_iUnion hC) 𝒰 h𝒰
    exact ⟨x, Or.inr hx, hx𝒰⟩
  -- Lift the ultrafilter to the pair of pants.
  set 𝒱 := Ultrafilter.ofComapInfPrincipal h𝒰
  have h𝒱 : thricePuncturedSphereReal ∈ 𝒱 := Ultrafilter.ofComapInfPrincipal_mem h𝒰
  suffices hs : ∃ x ∈ g '' thricePuncturedSphereReal ∪ ⋃ q, R q '' Icc 0 1, Tendsto g 𝒱 (𝓝 x) by
    obtain ⟨x, hx, hgx⟩ := hs
    refine ⟨x, hx, ?_⟩
    rw [← Ultrafilter.ofComapInfPrincipal_eq_of_map h𝒰]
    exact hgx
  rcases exists_truncation_mem_or_exists_image_mem 𝒱 h𝒱 with ⟨T, hT⟩ | ⟨q, hq⟩
  · -- On a truncation, which is compact, the points converge in the pair of pants.
    obtain ⟨z, hz, hz𝒱⟩ := isCompact_iff_ultrafilter_le_nhds'.1 (isCompact_preimage_truncation T)
      𝒱 hT
    have hzS := preimage_truncation_subset_thricePuncturedSphereReal T hz
    exact ⟨g z, Or.inl (mem_image_of_mem g hzS),
      ((hg.continuousAt (isOpen_thricePuncturedSphereReal.mem_nhds hzS)).tendsto).mono_left hz𝒱⟩
  · -- Along an end, the band coordinates `(s, t)` have `s → ∞` and `t` converging in `[0, 1]`.
    have hband (T : ℝ) : ∀ᶠ z in (𝒱 : Filter (ℝ × ℝ)), endBandCoord q z ∈ Ioi T ×ˢ Ico (0 : ℝ) 1 ∧
        positiveEndChart q (endBandCoord q z) = z := by
      filter_upwards [hq T]
      rintro _ ⟨ζ, hζ, rfl⟩
      rw [endBandCoord_positiveEndChart q hζ.2]
      exact ⟨hζ, rfl⟩
    obtain ⟨t, ht, ht𝒱⟩ := isCompact_iff_ultrafilter_le_nhds'.1
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (𝒱.map fun z ↦ (endBandCoord q z).2)
      ((hband 0).mono fun z hz ↦ Ico_subset_Icc_self hz.1.2)
    have hlim : Tendsto (endBandCoord q) 𝒱 (atTop ×ˢ 𝓝 t) :=
      (tendsto_atTop.2 fun T ↦ (hband T).mono fun z hz ↦ (mem_Ioi.1 hz.1.1).le).prodMk ht𝒱
    refine ⟨R q t, Or.inr (mem_iUnion.2 ⟨q, mem_image_of_mem _ ht⟩),
      ((h q t ht).comp hlim).congr' ?_⟩
    exact (hband 0).mono fun z hz ↦ congrArg g hz.2

/-- **A map with the same limit along all ends has this limit at infinity.** If `g` tends to `l` in
the positive end chart of every end, as `s → ∞` and the angular coordinate tends to `t ∈ [0, 1]`,
then `g` tends to `l` along the complements of the compact subsets of the pair of pants. -/
theorem tendsto_cocompact_of_tendsto_positiveEndChart {X : Type*} {g : ℝ × ℝ → X} {l : Filter X}
    (h : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (g ∘ positiveEndChart q) (atTop ×ˢ 𝓝 t) l) :
    Tendsto (fun z : thricePuncturedSphereReal ↦ g z) (cocompact thricePuncturedSphereReal) l := by
  intro A hA
  have hq (q : Puncture) :
      ∃ T, ∀ s > T, ∀ t ∈ Icc (0 : ℝ) 1, g (positiveEndChart q (s, t)) ∈ A := by
    have h' : ∀ᶠ y in atTop ×ˢ 𝓝ˢ (Icc (0 : ℝ) 1), g (positiveEndChart q y) ∈ A :=
      isCompact_Icc.mem_prod_nhdsSet_of_forall fun t ht ↦ h q t ht hA
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h'
    obtain ⟨T, hT⟩ := eventually_atTop.1 hP
    exact ⟨T, fun s hs t ht ↦ hPQ (hT s hs.le) (subset_of_mem_nhdsSet hQ ht)⟩
  choose T hT using hq
  obtain ⟨R, hR⟩ := (finite_range T).bddAbove
  refine mem_map.2 (mem_of_superset (IsCompact.compl_mem_cocompact
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      ((preimage_truncation_subset_thricePuncturedSphereReal R).trans_eq Subtype.range_coe.symm)
      |>.2 (isCompact_preimage_truncation R))) fun z hz ↦ ?_)
  obtain h | h := subset_preimage_truncation_union_iUnion_image_positiveEndChart R z.property
  · exact absurd h hz
  · obtain ⟨q, ⟨s, t⟩, ⟨hs, ht⟩, hst⟩ := mem_iUnion.1 h
    have h := hT q s ((hR (mem_range_self q)).trans_lt hs) t (Ico_subset_Icc_self ht)
    rwa [hst] at h

end TauCeti.Floer
