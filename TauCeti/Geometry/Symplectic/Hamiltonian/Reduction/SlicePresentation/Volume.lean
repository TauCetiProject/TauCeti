/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Slice
public import TauCeti.Geometry.Manifold.Groupoid.WeightedIntegral.Basic
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Etale.Proper.Slice.Cutoff
import TauCeti.Geometry.Manifold.Groupoid.WeightedIntegral.FreePart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Measure.Submersion
import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# The orbifold volume of a slice presentation

Let a compact Lie group `G` act on a compact manifold `Z`, such as a level of a moment map, and let
`s : Y → Z` be a family of slices meeting every orbit: its slice map `(g, y) ↦ g • s y` is a local
diffeomorphism `G × Y → Z`. The pullback of the action groupoid `G ⋉ Z` along `s` is a proper étale
groupoid presenting the orbifold `Z / G`
(`CategoryTheory.InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul`). Let `η` be a
two-form on `Z` whose pullback `α = s^* η` to the slices is nondegenerate. For the level of a moment
map, `η` is the restriction of the symplectic form and `α` is the reduced form on the slices
(`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SlicePresentation`).

The *orbifold volume* of the presentation is the weighted integral of the volume form `α ^ r / r!`
over the groupoid (`TauCeti.Quiver.weightedIntegral`). This file compares it with the volume of an
honest manifold. Let `P` be an invariant open subset of `Z` with null complement on which all the
stabilizers have the same order `m`, and let `π : P → X` present the quotient of `P` by `G`, with a
two-form `τ` on `X` such that `π^* τ` is the restriction of `η`. Then the Liouville volume of
`(X, τ)` is finite and the orbifold volume is `1 / m` times it, by
`TauCeti.SmoothTwoForm.IsNondegenerate.liouvilleMeasure_lt_top_and_weightedIntegral_volumeForm_eq`.
For an action that is free almost everywhere, `P` is the set of points with trivial stabilizer and
`m = 1`. For an action with a finite kernel, such as a circle acting through its `m`-th power map,
the generic stabilizer is not trivial, and the orbifold volume retains its order.

The slice points over `P` map to `X` by `y ↦ π (s y)`. This map pulls `τ` back to the
nondegenerate form `α`, so it is a local diffeomorphism, and its fibres are the isomorphism classes
of the groupoid. The other slice points are null, since an invariant null set of `Z` is null in the
slices (`TauCeti.IsNullSet.preimage_of_isLocalDiffeomorph_smul`). The comparison is then the
general one for the free part of a coarse space
(`TauCeti.Quiver.measure_range_lt_top_and_weightedIntegral_eq`), computed with a smooth cutoff
function of the presentation
(`CategoryTheory.InducedCategory.exists_isCutoff_contMDiff_of_isLocalDiffeomorph_smul`).

## Main results

* `liouvilleMeasure_lt_top_and_weightedIntegral_volumeForm_eq`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: the orbifold volume of a slice presentation is the
  Liouville volume of the quotient of the generic part, which is finite, divided by the order of the
  generic stabilizer.

## References

* A. Weinstein, *The volume of a differentiable stack*, Lett. Math. Phys. 90 (2009), 353–371.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Section 2.1 (integration on orbifolds).
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2.
-/

public section

open CategoryTheory Function MeasureTheory Module MulAction Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
  {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold J ∞ Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {K' : Type*} [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace K' X] [IsManifold J' ∞ X]
  {r : ℕ} [Fact (finrank ℝ F = 2 * r)] [Fact (finrank ℝ F' = 2 * r)]

/-- **The map from slice points to the quotient is a local diffeomorphism matching the volume
forms.** Let `s : Y → Z` be smooth and let `π : P → X` be a smooth map from an open subset `P` of
`Z`. If `α = s^* η` is nondegenerate,
`π^* τ` is the restriction of `η`, and `X` has the dimension of `Y`, then on an open set `U` of
points mapped by `s` into `P` the map `y ↦ π (s y)` is a local diffeomorphism that pulls the
volume form of `τ` back to that of `α`. -/
private theorem isLocalDiffeomorph_comp_slice_and_mpullback_volumeForm_eq
    {η : RoughForm IZ Z ℝ 2} {s : Y → Z} (hs : ContMDiff J IZ ∞ s) {α : SmoothTwoForm J Y}
    (hα : α.IsNondegenerate) (hαη : α.val = mpullback J IZ s η) {P : Opens Z} {π : P → X}
    (hπ : ContMDiff IZ J' ∞ π) {τ : SmoothTwoForm J' X}
    (hτ : mpullback IZ J' π τ.val = mpullback IZ IZ (Subtype.val : P → Z) η) {U : Opens Y}
    (hU : ∀ y ∈ U, s y ∈ P) :
    IsLocalDiffeomorph J J' ∞ (fun y : U ↦ π ⟨s y, hU y y.property⟩) ∧
      mpullback J J' (fun y : U ↦ π ⟨s y, hU y y.property⟩) (τ.volumeForm r).val =
        mpullback J J (Subtype.val : U → Y) (α.volumeForm r).val := by
  let k : U → P := fun y ↦ ⟨s y, hU y y.property⟩
  have hk : ContMDiff J IZ ∞ k :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1 (hs.comp contMDiff_subtypeVal)
  have h0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hq : ContMDiff J J' ∞ (π ∘ k) := hπ.comp hk
  have hqα : mpullback J J' (π ∘ k) τ.val = mpullback J J (Subtype.val : U → Y) α.val := by
    rw [hαη, ← mpullback_comp (contMDiff_subtypeVal.mdifferentiable h0) (hs.mdifferentiable h0),
      mpullback_comp (hk.mdifferentiable h0) (hπ.mdifferentiable h0), hτ,
      ← mpullback_comp (hk.mdifferentiable h0) (contMDiff_subtypeVal.mdifferentiable h0)]
    rfl
  have hqα' : SmoothForm.mpullback (π ∘ k) hq τ =
      SmoothForm.mpullback (Subtype.val : U → Y) contMDiff_subtypeVal α :=
    Subtype.ext (by rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, hqα])
  refine ⟨fun y ↦ ?_, ?_⟩
  · -- The pullback `(π ∘ k)^* τ` is nondegenerate, so `π ∘ k` has injective differentials.
    exact isLocalDiffeomorphAt_of_injective_mfderiv hq.contMDiffOn isOpen_univ (mem_univ y)
      BoundarylessManifold.isInteriorPoint (by simp)
      (injective_mfderiv_of_isNondegenerate_mpullback hq (hqα' ▸ hα.mpullback_subtype_val U) y)
      ((Fact.out : finrank ℝ F = 2 * r).trans (Fact.out : finrank ℝ F' = 2 * r).symm)
  · exact (mpullback_volumeForm (hqα.trans (SmoothForm.coe_mpullback ..).symm)).trans
      (mpullback_volumeForm (SmoothForm.coe_mpullback _ contMDiff_subtypeVal α).symm).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [IsManifold I 1 G] [CompactSpace G] [T2Space G] [MeasurableSpace EZ] [BorelSpace EZ]
  [IsManifold IZ ∞ Z] [T2Space Z] [SecondCountableTopology Z] [MulAction G Z] [ContinuousSMul G Z]
  [T2Space Y] [SecondCountableTopology Y]

variable [CompactSpace Z] [LindelofSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **The orbifold volume of a slice presentation is the volume of the generic part, divided by the
order of the generic stabilizer.** Let a compact Lie group `G` act on a compact manifold `Z`, let
`P` be an invariant open set with null complement whose points all have stabilizers of order
`m ≠ 0`, and let `s : Y → Z` be a family of slices meeting every orbit. Let `η` be a two-form on `Z`
with nondegenerate pullback `α = s^* η`, and let `π : P → X` be smooth and surjective, with the
orbits as fibres, and `π^* τ` the restriction of `η`. Then the Liouville volume of `(X, τ)` is
finite, and the weighted integral of the volume form `α ^ r / r!` over the slice presentation, in
the symplectic orientation of `α`, is `1 / m` times it. The arrows of this presentation from `y` to
`y'` are all the `g ∈ G` with `g • s y = s y'`. -/
theorem IsNondegenerate.liouvilleMeasure_lt_top_and_weightedIntegral_volumeForm_eq
    {η : RoughForm IZ Z ℝ 2} {s : Y → Z}
    (hs : IsLocalDiffeomorph (I.prod J) IZ ∞ fun p : G × Y ↦ p.1 • s p.2)
    (hsurj : ∀ z, ∃ g : G, ∃ y, g • s y = z)
    {α : SmoothTwoForm J Y} (hα : α.IsNondegenerate) (hαη : α.val = mpullback J IZ s η)
    {P : Opens Z} (hnull : IsNullSet IZ (P : Set Z)ᶜ) (hP : ∀ (g : G), ∀ z ∈ P, g • z ∈ P)
    {m : ℕ} (hm0 : m ≠ 0) (hm : ∀ z ∈ P, Nat.card (stabilizer G z) = m)
    {π : P → X} (hπ : ContMDiff IZ J' ∞ π)
    (hπsurj : Surjective π) (hfib : ∀ p p' : P, π p = π p' ↔ ∃ g : G, g • (p : Z) = p')
    {τ : SmoothTwoForm J' X}
    (hτ : mpullback IZ J' π τ.val = mpullback IZ IZ (Subtype.val : P → Z) η) :
    τ.liouvilleMeasure r univ < ⊤ ∧ Quiver.weightedIntegral
        (C := InducedCategory (ActionCategory G Z) fun y : Y ↦ ActionCategory.objEquiv G Z (s y))
        (hα.volumeOrientation Fact.out) (α.volumeForm r).val =
      (m : ℝ)⁻¹ * (τ.liouvilleMeasure r).real univ := by
  let C := InducedCategory (ActionCategory G Z) fun y : Y ↦ ActionCategory.objEquiv G Z (s y)
  have := properSMul_of_compactSpace G Z
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H G
  obtain ⟨c, hc, hcs⟩ := InducedCategory.exists_isCutoff_contMDiff_of_isLocalDiffeomorph_smul hs
  have hs' : ContMDiff J IZ ∞ s := contMDiff_of_contMDiff_smul_slice hs.contMDiff
  -- The slice points over `P`, and the map from them to `X`.
  let U : Opens Y := ⟨s ⁻¹' P, P.isOpen.preimage hs'.continuous⟩
  have hU {y : Y} : y ∈ U ↔ s y ∈ P := by simp [U]
  let q : U → X := fun y ↦ π ⟨s y, hU.1 y.property⟩
  have hP' {g : G} {z : Z} : g • z ∈ P ↔ z ∈ P :=
    ⟨fun h ↦ inv_smul_smul g z ▸ hP g⁻¹ _ h, hP g z⟩
  obtain ⟨hq, hvol⟩ := isLocalDiffeomorph_comp_slice_and_mpullback_volumeForm_eq (r := r) hs' hα
    hαη hπ hτ (U := U) fun _ ↦ hU.1
  have hqsurj : range q = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨p, rfl⟩ := hπsurj x
    obtain ⟨g, y, hy⟩ := hsurj p
    exact ⟨⟨y, hU.2 (hP'.1 (hy ▸ p.property))⟩, (hfib _ p).2 ⟨g, hy⟩⟩
  -- Compactness of `Z` provides a compact set of slice points meeting every orbit.
  have : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional J
  obtain ⟨L, hL, hLs⟩ := hs.isLocalHomeomorph.isOpenMap.exists_isCompact_subset_image isCompact_univ
    fun z _ ↦ let ⟨g, y, h⟩ := hsurj z; ⟨(g, y), h⟩
  borelize C F
  have hUnull : IsNullSet J (s ⁻¹' (P : Set Z)ᶜ) := IsNullSet.preimage_of_isLocalDiffeomorph_smul
    (s := (P : Set Z)ᶜ) hnull (fun _ _ ↦ hP'.not) (by simp) hs
  have key := Quiver.measure_range_lt_top_and_weightedIntegral_eq (C := C) (I := J) (J := J')
    (K := Prod.snd '' L) (o := hα.volumeOrientation Fact.out) (φ := (α.volumeForm r).val)
    (U := U) (q := q) (θ := (τ.volumeForm r).val) ((α.volumeForm r).isSmoothForm.of_le bot_le)
    (fun x v ↦ by
      rw [hα.volumeOrientation_eq_ofTopForm, RoughForm.toDensity_ofTopForm_apply]
      exact abs_nonneg _) ⟨c, hc, hcs.continuous⟩
    (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul hs.isLocalHomeomorph)
    (InducedCategory.continuous_target _)
    (hL.image continuous_snd)
    (fun y ↦ by
      obtain ⟨⟨g, a⟩, ha, hg⟩ := hLs (mem_univ (s y))
      exact ⟨a, ⟨_, ha, rfl⟩, ActionCategory.nonempty_hom_inducedCategory_iff.2 ⟨g, hg⟩⟩)
    (RoughForm.measure_eq_zero_of_isNullSet _ hUnull) hm0
    (fun y hy ↦ by
      rw [ActionCategory.natCard_aut_inducedCategory, hm _ (hU.1 hy)])
    (fun y y' hy a ↦ (ActionCategory.nonempty_hom_inducedCategory_iff.1 ⟨a⟩).elim fun g hg ↦
      hU.2 (hg ▸ hP'.2 (hU.1 hy)))
    hq.isLocalHomeomorph (hq.mdifferentiable (by simp))
    (fun y y' ↦ (hfib _ _).trans
      (ActionCategory.nonempty_hom_inducedCategory_iff (σ := s) (y := y.val) (y' := y'.val)).symm)
    hvol
  rwa [hqsurj, ← liouvilleMeasure_def] at key

end SmoothTwoForm

end TauCeti
