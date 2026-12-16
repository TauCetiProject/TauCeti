/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Disc
public import TauCeti.Geometry.Symplectic.Manifold.LimitZeroCharge

/-!
# The support of a positive cohomology assignment is determined by its charges

Let `(Y, J)` be an almost complex manifold without boundary, modelled on a finite-dimensional
real normed space of dimension at least `4`, such as an almost complex four-manifold, and let `A`
be a positive cohomology assignment (`TauCeti.PositiveCohomologyAssignment`) to a closed set
`Z ⊆ Y` of locally finite two-dimensional Hausdorff measure. In Taubes's reconstruction of a
pseudoholomorphic curve from the large-parameter limits of Seiberg–Witten solutions, `Z` is the
support of the limiting curve and the charges of `A` are its intersection numbers with discs. This
file shows that the charges alone determine `Z`.

* **The support is where the charges live.** A point `y` lies in `Z` exactly when every
  neighbourhood of `y` contains the image of a disc of nonzero charge
  (`TauCeti.PositiveCohomologyAssignment.mem_iff_forall_mem_nhds_exists_charge_ne_zero`). Off the
  closed set `Z` the discs near `y` miss `Z` and have charge zero; at a point of `Z` a
  pseudoholomorphic disc through `y` inside the neighbourhood has positive charge
  (`TauCeti.PositiveCohomologyAssignment.exists_charge_pos_of_mem`).
* **Inclusion of supports.** For a closed set `Z'`, `Z ⊆ Z'` exactly when `A` gives charge zero to
  every disc missing `Z'` (`TauCeti.PositiveCohomologyAssignment.subset_iff_forall_charge_eq_zero`).
* **Uniqueness.** Two positive cohomology assignments to closed sets `Z` and `Z'` of locally finite
  area which give the same charge to every disc with compact preimages of `Z` and of `Z'` have the
  same support (`TauCeti.PositiveCohomologyAssignment.eq_of_forall_charge_eq`); assignments to the
  same set with the same charges are equal (`TauCeti.PositiveCohomologyAssignment.ext`).

**Zero-charge limits.** The limit zero charges of a family of functions `α k : Y → ℂ`, or of
sections of a complex line bundle, which is a zero-charge limit with support `Z`
(`TauCeti.IsZeroChargeLimit`, `TauCeti.IsSectionZeroChargeLimit`) form a positive cohomology
assignment as soon as they are positive on pseudoholomorphic discs. A zero-charge limit with
support `Z` is also one with support any closed `Z' ⊇ Z`, so its support is not determined by the
family; positivity determines it. The positive support `Z` is contained in every closed set `Z'`
off which the family eventually vanishes nowhere on compact sets
(`TauCeti.IsZeroChargeLimit.subset_of_eventually_ne_zero`,
`TauCeti.IsSectionZeroChargeLimit.subset_of_eventually_ne_zero`): it is the smallest such closed
set, and two supports of locally finite area with positive limit zero charges coincide
(`TauCeti.IsZeroChargeLimit.eq_of_isZeroChargeLimit`,
`TauCeti.IsSectionZeroChargeLimit.eq_of_isSectionZeroChargeLimit`). The input is the vacuum off
`Z'`, under which the limit zero charges along `Z` of a disc missing `Z'` vanish
(`TauCeti.IsZeroChargeLimit.limitZeroCharge_eq_zero_of_eventually_ne_zero`,
`TauCeti.IsSectionZeroChargeLimit.limitSectionZeroCharge_eq_zero_of_eventually_ne_zero`).

## Main results

* `TauCeti.PositiveCohomologyAssignment.mem_iff_forall_mem_nhds_exists_charge_ne_zero`: the points
  of `Z` are the points near which some disc has nonzero charge.
* `TauCeti.PositiveCohomologyAssignment.subset_iff_forall_charge_eq_zero`: `Z ⊆ Z'` exactly when
  the discs missing `Z'` have charge zero.
* `TauCeti.PositiveCohomologyAssignment.eq_of_forall_charge_eq`: assignments with the same charges
  have the same support.
* `TauCeti.IsZeroChargeLimit.subset_of_eventually_ne_zero`,
  `TauCeti.IsZeroChargeLimit.eq_of_isZeroChargeLimit`,
  `TauCeti.IsSectionZeroChargeLimit.subset_of_eventually_ne_zero`,
  `TauCeti.IsSectionZeroChargeLimit.eq_of_isSectionZeroChargeLimit`: the support of a zero-charge
  limit with positive limit zero charges is the smallest closed set off which the family has
  vacuum, and is unique.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Bundle Filter Metric Set MeasureTheory Module
open scoped Complex.UnitDisc ContDiff Manifold Topology

namespace TauCeti

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {J : SmoothAlmostComplexStructure I Y} {Z : Set Y}

namespace PositiveCohomologyAssignment

variable (A : PositiveCohomologyAssignment J Z)

/-- A disc of positive charge inside any neighbourhood of a point of `Z`, when `Z` has locally
finite area at its points. -/
private theorem exists_range_subset_and_charge_pos (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) {y : Y} (hy : y ∈ Z)
    {U : Set Y} (hU : U ∈ 𝓝 y) :
    ∃ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)), range σ ⊆ U ∧ 0 < A.charge σ h := by
  obtain ⟨V, hV, hZV⟩ := hZ y hy
  obtain ⟨σ, hσ, -, hσU, hpos⟩ := A.exists_charge_pos_of_mem hE hZc hy (inter_mem hU hV)
    (ne_top_of_le_ne_top hZV
      (measure_mono (image_mono (inter_subset_inter_right Z inter_subset_right))))
  exact ⟨σ, hσ, hσU.trans inter_subset_left, hpos⟩

/-- **The support is where the charges live.** Let `A` be a positive cohomology assignment to a
closed subset `Z` of an almost complex manifold without boundary, modelled on a
finite-dimensional space of dimension at least `4`, such that every point `y ∈ Z` has a
neighbourhood `U` for which the image of `Z ∩ U` in the extended chart at `y` has finite
two-dimensional Hausdorff measure. Then a point `y` lies in `Z` if and only if every neighbourhood
of `y` contains the image of a disc of nonzero charge. -/
theorem mem_iff_forall_mem_nhds_exists_charge_ne_zero (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) {y : Y} :
    y ∈ Z ↔ ∀ U ∈ 𝓝 y, ∃ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)), range σ ⊆ U ∧
      A.charge σ h ≠ 0 := by
  refine ⟨fun hy U hU ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨σ, hσ, hσU, hpos⟩ := A.exists_range_subset_and_charge_pos hE hZc hZ hy hU
    exact ⟨σ, hσ, hσU, hpos.ne'⟩
  · -- Off the closed set `Z`, a disc near `y` misses `Z`, so its charge vanishes.
    by_contra hy
    obtain ⟨σ, hσ, hσU, hne⟩ := h _ (hZc.isOpen_compl.mem_nhds hy)
    exact hne (A.charge_eq_zero σ hσ fun z ↦ hσU (mem_range_self z))

/-- **Inclusion of supports.** Let `A` be a positive cohomology assignment to a closed subset `Z`
of an almost complex manifold without boundary, modelled on a finite-dimensional space of
dimension at least `4`, with `Z` of locally finite area in the charts at its points as in
`TauCeti.PositiveCohomologyAssignment.mem_iff_forall_mem_nhds_exists_charge_ne_zero`. For a
closed set `Z'`, `Z ⊆ Z'` if and only if `A` gives charge zero to every disc missing `Z'`. -/
theorem subset_iff_forall_charge_eq_zero (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) {Z' : Set Y}
    (hZ'c : IsClosed Z') :
    Z ⊆ Z' ↔ ∀ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)), (∀ z, σ z ∉ Z') → A.charge σ h = 0 := by
  refine ⟨fun hZZ' σ h hσ ↦ A.charge_eq_zero σ h fun z hz ↦ hσ z (hZZ' hz), fun h y hy ↦ ?_⟩
  -- A disc of positive charge through a point of `Z` off `Z'` can be taken to miss `Z'`.
  by_contra hy'
  obtain ⟨σ, hσ, hσU, hpos⟩ :=
    A.exists_range_subset_and_charge_pos hE hZc hZ hy (hZ'c.isOpen_compl.mem_nhds hy')
  exact hpos.ne' (h σ hσ fun z ↦ hσU (mem_range_self z))

/-- **Charges determine the support.** Let `A` and `A'` be positive cohomology assignments to
closed subsets `Z` and `Z'` of an almost complex manifold without boundary, modelled on a
finite-dimensional space of dimension at least `4`, both of locally finite area in the charts at
their points as in
`TauCeti.PositiveCohomologyAssignment.mem_iff_forall_mem_nhds_exists_charge_ne_zero`. If `A` and
`A'` give the same charge to every disc with compact preimages of `Z` and of `Z'`, then
`Z = Z'`. -/
theorem eq_of_forall_charge_eq (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) {Z' : Set Y}
    (A' : PositiveCohomologyAssignment J Z') (hZ'c : IsClosed Z')
    (hZ' : ∀ y ∈ Z', ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z' ∩ U)) ≠ ⊤)
    (h : ∀ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) (h' : IsCompact (σ ⁻¹' Z')),
      A.charge σ h = A'.charge σ h') :
    Z = Z' := by
  -- A disc missing a set has empty, hence compact, preimage of it.
  have hcpt {σ : C(𝔻, Y)} {S : Set Y} (hσ : ∀ z, σ z ∉ S) : IsCompact (σ ⁻¹' S) := by
    rw [show σ ⁻¹' S = ∅ from eq_empty_of_forall_notMem fun z hz ↦ hσ z hz]
    exact isCompact_empty
  refine ((A.subset_iff_forall_charge_eq_zero hE hZc hZ hZ'c).2 fun σ hσ hσ' ↦ ?_).antisymm
    ((A'.subset_iff_forall_charge_eq_zero hE hZ'c hZ' hZc).2 fun σ hσ' hσ ↦ ?_)
  · rw [h σ hσ (hcpt hσ')]
    exact A'.charge_eq_zero σ _ hσ'
  · rw [← h σ (hcpt hσ) hσ']
    exact A.charge_eq_zero σ _ hσ

end PositiveCohomologyAssignment

/-! ### The support of a zero-charge limit -/

variable {ι : Type*} {l : Filter ι} [l.NeBot]

namespace IsZeroChargeLimit

variable {α : ι → C(Y, ℂ)}

/-- **The positive support is the smallest vacuum complement.** On an almost complex manifold
without boundary, modelled on a finite-dimensional space of dimension at least `4`, let `α` be a
zero-charge limit with support a closed set `Z` of locally finite area in the charts at its points,
whose limit zero charges are positive on the nonconstant pseudoholomorphic discs meeting `Z`. If
the functions `α k` eventually vanish nowhere on every compact set missing a closed set `Z'`, then
`Z ⊆ Z'`. -/
theorem subset_of_eventually_ne_zero (h : IsZeroChargeLimit l α Z)
    (hpos : ∀ (σ : C(𝔻, Y)), IsCompact (σ ⁻¹' Z) → ∀ u : ℂ → Y, (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z) → 0 < limitZeroCharge l α Z σ)
    (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) {Z' : Set Y}
    (hZ'c : IsClosed Z')
    (hne : ∀ ⦃K : Set Y⦄, IsCompact K → Disjoint K Z' → ∀ᶠ k in l, ∀ y ∈ K, α k y ≠ 0) :
    Z ⊆ Z' :=
  ((PositiveCohomologyAssignment.ofIsZeroChargeLimit h hpos).subset_iff_forall_charge_eq_zero hE
    hZc hZ hZ'c).2 fun σ hσ hσ' ↦ by
    rw [PositiveCohomologyAssignment.charge_ofIsZeroChargeLimit]
    exact h.limitZeroCharge_eq_zero_of_eventually_ne_zero hne hσ hσ'

/-- **The positive support of a zero-charge limit is unique.** On an almost complex manifold
without boundary, modelled on a finite-dimensional space of dimension at least `4`, let `α` be a
zero-charge limit with support `Z` and with support `Z'`, both closed and of locally finite area in
the charts at their points, with limit zero charges along each of them positive on the nonconstant
pseudoholomorphic discs meeting it. Then `Z = Z'`. -/
theorem eq_of_isZeroChargeLimit (h : IsZeroChargeLimit l α Z)
    (hpos : ∀ (σ : C(𝔻, Y)), IsCompact (σ ⁻¹' Z) → ∀ u : ℂ → Y, (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z) → 0 < limitZeroCharge l α Z σ)
    (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) {Z' : Set Y}
    (h' : IsZeroChargeLimit l α Z')
    (hpos' : ∀ (σ : C(𝔻, Y)), IsCompact (σ ⁻¹' Z') → ∀ u : ℂ → Y, (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z') → 0 < limitZeroCharge l α Z' σ)
    (hZ'c : IsClosed Z')
    (hZ' : ∀ y ∈ Z', ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z' ∩ U)) ≠ ⊤) :
    Z = Z' :=
  (h.subset_of_eventually_ne_zero hpos hE hZc hZ hZ'c h'.eventually_ne_zero).antisymm
    (h'.subset_of_eventually_ne_zero hpos' hE hZ'c hZ' hZc h.eventually_ne_zero)

end IsZeroChargeLimit

namespace IsSectionZeroChargeLimit

variable {L : Y → Type*} [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
  [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L] [∀ y, IsTopologicalAddGroup (L y)] [∀ y, ContinuousSMul ℂ (L y)]
  {s : ι → C(Y, TotalSpace ℂ L)}

/-- **The positive support is the smallest vacuum complement**, for maps `s k` to the total space
of a complex line bundle, such as the framing sections of Seiberg–Witten solutions. On an almost
complex manifold without boundary, modelled on a finite-dimensional space of dimension at least
`4`, let `s` be a section zero-charge limit with support a closed set `Z` of locally finite area in
the charts at its points, whose limit zero charges are positive on the nonconstant
pseudoholomorphic discs meeting `Z`. If the maps `s k` eventually vanish nowhere on every compact
set missing a closed set `Z'`, then `Z ⊆ Z'`. -/
theorem subset_of_eventually_ne_zero (h : IsSectionZeroChargeLimit l s Z)
    (hpos : ∀ (σ : C(𝔻, Y)), IsCompact (σ ⁻¹' Z) → ∀ u : ℂ → Y, (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z) → 0 < limitSectionZeroCharge l s Z σ)
    (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) {Z' : Set Y}
    (hZ'c : IsClosed Z')
    (hne : ∀ ⦃K : Set Y⦄, IsCompact K → Disjoint K Z' → ∀ᶠ k in l, ∀ y ∈ K, (s k y).snd ≠ 0) :
    Z ⊆ Z' :=
  ((PositiveCohomologyAssignment.ofIsSectionZeroChargeLimit h hpos).subset_iff_forall_charge_eq_zero
    hE hZc hZ hZ'c).2 fun σ hσ hσ' ↦ by
    rw [PositiveCohomologyAssignment.charge_ofIsSectionZeroChargeLimit]
    exact h.limitSectionZeroCharge_eq_zero_of_eventually_ne_zero hne hσ hσ'

/-- **The positive support of a section zero-charge limit is unique.** On an almost complex
manifold without boundary, modelled on a finite-dimensional space of dimension at least `4`, let
`s` be a section zero-charge limit with support `Z` and with support `Z'`, both closed and of
locally finite area in the charts at their points, with limit zero charges along each of them
positive on the nonconstant pseudoholomorphic discs meeting it. Then `Z = Z'`. -/
theorem eq_of_isSectionZeroChargeLimit (h : IsSectionZeroChargeLimit l s Z)
    (hpos : ∀ (σ : C(𝔻, Y)), IsCompact (σ ⁻¹' Z) → ∀ u : ℂ → Y, (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z) → 0 < limitSectionZeroCharge l s Z σ)
    (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) {Z' : Set Y}
    (h' : IsSectionZeroChargeLimit l s Z')
    (hpos' : ∀ (σ : C(𝔻, Y)), IsCompact (σ ⁻¹' Z') → ∀ u : ℂ → Y, (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z') → 0 < limitSectionZeroCharge l s Z' σ)
    (hZ'c : IsClosed Z')
    (hZ' : ∀ y ∈ Z', ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z' ∩ U)) ≠ ⊤) :
    Z = Z' :=
  (h.subset_of_eventually_ne_zero hpos hE hZc hZ hZ'c h'.eventually_ne_zero).antisymm
    (h'.subset_of_eventually_ne_zero hpos' hE hZ'c hZ' hZc h.eventually_ne_zero)

end IsSectionZeroChargeLimit

end TauCeti
