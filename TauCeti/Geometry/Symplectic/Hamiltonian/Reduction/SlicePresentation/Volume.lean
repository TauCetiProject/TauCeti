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
import TauCeti.Geometry.Manifold.GroupAction.Slice.FreeLocus
import TauCeti.Geometry.Manifold.Groupoid.Cutoff
import TauCeti.Geometry.Manifold.Groupoid.WeightedIntegral.FreePart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.Topology.Algebra.ProperAction.Basic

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
honest manifold. Suppose the points of `Z` with nontrivial stabilizer form a null set, and let
`π : P → X` present the quotient by `G` of the open set `P` of points with trivial stabilizer, with
a two-form `τ` on `X` such that `π^* τ` is the restriction of `η`. Then the orbifold volume is
finite and equal to the Liouville volume of `(X, τ)`, by
`TauCeti.SmoothTwoForm.IsNondegenerate.liouvilleMeasure_lt_top_and_weightedIntegral_volumeForm_eq`.

The slice points with trivial stabilizer map to `X` by `y ↦ π (s y)`. This map pulls `τ` back to the
nondegenerate form `α`, so it is a local diffeomorphism, and its fibres are the isomorphism classes
of the groupoid. The other slice points are null, since an invariant null set of `Z` is null in the
slices (`TauCeti.IsNullSet.preimage_of_isLocalDiffeomorph_smul`). The comparison is then the
general one for the free part of a coarse space
(`TauCeti.Quiver.measure_range_lt_top_and_weightedIntegral_eq`).

## Main results

* `liouvilleMeasure_lt_top_and_weightedIntegral_volumeForm_eq`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: the orbifold volume of a slice presentation is the
  Liouville volume of the quotient of the free part, which is finite.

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

/-- The arrows of the pullback of an action groupoid along `s : Y → Z` join the points mapped to one
orbit. -/
private theorem nonempty_hom_inducedActionCategory_iff {G Z Y : Type*} [Group G] [MulAction G Z]
    {s : Y → Z}
    {y y' : InducedCategory (ActionCategory G Z) fun y : Y ↦ ActionCategory.objEquiv G Z (s y)} :
    Nonempty (y ⟶ y') ↔ ∃ g : G, g • s y = s y' :=
  InducedCategory.homEquiv.nonempty_congr.trans ActionCategory.nonempty_hom_iff

/-- A point mapped by `s : Y → Z` to a point with trivial stabilizer has no nontrivial
automorphisms in the pullback of the action groupoid along `s`. -/
private theorem subsingleton_aut_inducedActionCategory {G Z Y : Type*} [Group G] [MulAction G Z]
    {s : Y → Z}
    {y : InducedCategory (ActionCategory G Z) fun y : Y ↦ ActionCategory.objEquiv G Z (s y)}
    (hy : stabilizer G (s y) = ⊥) : Subsingleton (Aut y) := by
  have : Subsingleton (stabilizer G (s y)) := by rw [hy]; infer_instance
  exact (ActionCategory.stabilizerMulEquivAutInducedCategory G s y).symm.toEquiv.subsingleton

/-- Slices meeting every orbit of a compact space meet every orbit in one compact set. -/
private theorem exists_isCompact_forall_exists_smul_eq {G Z Y : Type*} [Group G] [MulAction G Z]
    [TopologicalSpace G] [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace Y]
    [WeaklyLocallyCompactSpace Y] {s : Y → Z}
    (hs : IsLocalHomeomorph fun p : G × Y ↦ p.1 • s p.2) (hsurj : ∀ z, ∃ g : G, ∃ y, g • s y = z) :
    ∃ A : Set Y, IsCompact A ∧ ∀ z, ∃ g : G, ∃ a ∈ A, g • s a = z := by
  choose A hA hAy using fun y : Y ↦ exists_compact_mem_nhds y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y ↦ (fun p : G × Y ↦ p.1 • s p.2) '' (univ ×ˢ interior (A y)))
    (fun y ↦ hs.isOpenMap _ (isOpen_univ.prod isOpen_interior)) fun z _ ↦ by
      obtain ⟨g, y, rfl⟩ := hsurj z
      exact mem_iUnion.2 ⟨y, (g, y), ⟨mem_univ _, mem_interior_iff_mem_nhds.2 (hAy y)⟩, rfl⟩
  refine ⟨⋃ y ∈ t, A y, t.isCompact_biUnion fun y _ ↦ hA y, fun z ↦ ?_⟩
  obtain ⟨y, hy, ⟨g, a⟩, ha, rfl⟩ := mem_iUnion₂.1 (ht (mem_univ z))
  exact ⟨g, a, mem_biUnion hy (interior_subset ha.2), rfl⟩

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

/-- **The slice points with trivial stabilizer cover the free part.** Let `s : Y → Z` be smooth and
let `π : P → X` be a smooth map from an open subset `P` of `Z`. If `α = s^* η` is nondegenerate,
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
  refine ⟨fun y ↦ ?_, funext fun y ↦ ?_⟩
  · -- The pullback `(π ∘ k)^* τ` is nondegenerate, so `π ∘ k` has injective differentials.
    exact isLocalDiffeomorphAt_of_injective_mfderiv hq.contMDiffOn isOpen_univ (mem_univ y)
      BoundarylessManifold.isInteriorPoint (by simp)
      (injective_mfderiv_of_isNondegenerate_mpullback hq (hqα' ▸ hα.mpullback_subtype_val U) y)
      ((Fact.out : finrank ℝ F = 2 * r).trans (Fact.out : finrank ℝ F' = 2 * r).symm)
  · exact (mpullback_volumeForm_apply τ _ r y).trans
      ((congrArg (fun β ↦ ((r.factorial : ℝ)⁻¹) • ContinuousAlternatingMap.wedgePow β r)
        (congrFun hqα y)).trans (mpullback_volumeForm_apply α _ r y).symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [IsManifold I 1 G] [CompactSpace G] [T2Space G] [MeasurableSpace EZ] [BorelSpace EZ]
  [IsManifold IZ ∞ Z] [T2Space Z] [SecondCountableTopology Z] [MulAction G Z] [ContinuousSMul G Z]
  [T2Space Y] [SecondCountableTopology Y]

omit [MeasurableSpace EZ] [BorelSpace EZ] [IsManifold IZ ∞ Z] [IsManifold I 1 G]
  [I.Boundaryless] in
/-- The slice presentation of a compact group action has a continuous cutoff function, since it is a
proper étale Lie groupoid, and its target map is continuous. -/
private theorem exists_isCutoff_continuous_of_isLocalDiffeomorph_smul {s : Y → Z}
    (hs : IsLocalDiffeomorph (I.prod J) IZ ∞ fun p : G × Y ↦ p.1 • s p.2) :
    let C := InducedCategory (ActionCategory G Z) fun y : Y ↦ ActionCategory.objEquiv G Z (s y)
    (∃ c : C → ℝ, Quiver.IsCutoff c ∧ Continuous c) ∧
      Continuous (Quiver.Total.right : Quiver.Total C → C) := by
  intro C
  have := properSMul_of_compactSpace G Z
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H G
  have := J.secondCountableTopology
  let hloc := InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hs.isLocalHomeomorph
  let := hloc.chartedSpaceComap (H := K)
  have : IsManifold J ∞ (Quiver.Total C) := hloc.isManifold_chartedSpaceComap
  have : IsProperEtaleGroupoid J J C :=
    InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul hs
  have : T2Space (Quiver.Total C) := IsProperEtaleGroupoid.t2Space_arrows J J
  have : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional J
  have : SigmaCompactSpace C := inferInstanceAs (SigmaCompactSpace Y)
  have ht := IsProperEtaleGroupoid.isLocalDiffeomorph_target (I := J) (J := J) (C := C)
  obtain ⟨c, hc, hcs⟩ := Quiver.exists_isCutoff_contMDiff (n := ⊤) (I := J) (C := C)
    (IsProperEtaleGroupoid.isProperMap_source_target (I := J) (J := J))
    (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := J) (J := J)) ht
  exact ⟨⟨c, hc, hcs.continuous⟩, ht.contMDiff.continuous⟩

variable [CompactSpace Z] [LindelofSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **The orbifold volume of a slice presentation is the volume of the free part.** Let a compact
Lie group `G` act on a compact manifold `Z`, with null set of points with nontrivial stabilizer,
and let `s : Y → Z` be a family of slices meeting every orbit. Let `η` be a two-form on `Z` with
nondegenerate pullback `α = s^* η`, and let `π : P → X` be smooth and surjective on the open set
`P` of points with trivial stabilizer, with the orbits as fibres, and `π^* τ` the restriction of
`η`. Then the Liouville volume of `(X, τ)` is finite and equal to the weighted integral of the
volume form `α ^ r / r!` over the slice presentation, in the symplectic orientation of `α`. The
arrows of this presentation from `y` to `y'` are all the `g ∈ G` with `g • s y = s y'`. -/
theorem IsNondegenerate.liouvilleMeasure_lt_top_and_weightedIntegral_volumeForm_eq
    {η : RoughForm IZ Z ℝ 2} {s : Y → Z}
    (hs : IsLocalDiffeomorph (I.prod J) IZ ∞ fun p : G × Y ↦ p.1 • s p.2)
    (hsurj : ∀ z, ∃ g : G, ∃ y, g • s y = z)
    (hnull : IsNullSet IZ {z : Z | stabilizer G z ≠ ⊥})
    {α : SmoothTwoForm J Y} (hα : α.IsNondegenerate) (hαη : α.val = mpullback J IZ s η)
    {P : Opens Z} (hP : ∀ z, z ∈ P ↔ stabilizer G z = ⊥) {π : P → X} (hπ : ContMDiff IZ J' ∞ π)
    (hπsurj : Surjective π) (hfib : ∀ p p' : P, π p = π p' ↔ ∃ g : G, g • (p : Z) = p')
    {τ : SmoothTwoForm J' X}
    (hτ : mpullback IZ J' π τ.val = mpullback IZ IZ (Subtype.val : P → Z) η) :
    τ.liouvilleMeasure r univ < ⊤ ∧ Quiver.weightedIntegral
        (C := InducedCategory (ActionCategory G Z) fun y : Y ↦ ActionCategory.objEquiv G Z (s y))
        (hα.volumeOrientation Fact.out) (α.volumeForm r).val =
      (τ.liouvilleMeasure r).real univ := by
  let C := InducedCategory (ActionCategory G Z) fun y : Y ↦ ActionCategory.objEquiv G Z (s y)
  obtain ⟨hcut, ht⟩ := exists_isCutoff_continuous_of_isLocalDiffeomorph_smul hs
  have hs' : ContMDiff J IZ ∞ s := contMDiff_of_contMDiff_smul_slice hs.contMDiff
  -- The slice points with trivial stabilizer, and the map from them to the free part `X`.
  let U : Opens Y := ⟨s ⁻¹' P, P.isOpen.preimage hs'.continuous⟩
  let q : U → X := fun y ↦ π ⟨s y, y.property⟩
  have hP' {g : G} {z : Z} : g • z ∈ P ↔ z ∈ P := by
    rw [hP, hP, stabilizer_smul_eq_stabilizer_map_conj,
      Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj g).injective]
  obtain ⟨hq, hvol⟩ := isLocalDiffeomorph_comp_slice_and_mpullback_volumeForm_eq (r := r) hs' hα
    hαη hπ hτ (U := U) fun _ hy ↦ hy
  have hqsurj : range q = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨p, rfl⟩ := hπsurj x
    obtain ⟨g, y, hy⟩ := hsurj p
    exact ⟨⟨y, hP'.1 (hy ▸ p.property)⟩, (hfib _ p).2 ⟨g, hy⟩⟩
  -- Compactness of `Z` provides a compact set of slice points meeting every orbit.
  have : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional J
  obtain ⟨A, hA, hAs⟩ := exists_isCompact_forall_exists_smul_eq hs.isLocalHomeomorph hsurj
  let : MeasurableSpace C := borel C
  have : BorelSpace C := ⟨rfl⟩
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have hPnull : IsNullSet IZ (P : Set Z)ᶜ := hnull.mono fun z hz hz' ↦ hz ((hP z).2 hz')
  have hUnull : IsNullSet J (s ⁻¹' (P : Set Z)ᶜ) :=
    hPnull.preimage_of_isLocalDiffeomorph_smul (fun _ _ ↦ hP'.not) (by simp) hs
  have key := Quiver.measure_range_lt_top_and_weightedIntegral_eq (C := C) (I := J) (J := J')
    (K := A) (o := hα.volumeOrientation Fact.out) (φ := (α.volumeForm r).val) (U := U) (q := q)
    (θ := (τ.volumeForm r).val) ((α.volumeForm r).isSmoothForm.of_le bot_le)
    (fun x v ↦ by
      rw [hα.volumeOrientation_eq_ofTopForm, RoughForm.toDensity_ofTopForm_apply]
      exact abs_nonneg _) hcut
    (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul hs.isLocalHomeomorph) ht hA
    (fun y ↦ by
      obtain ⟨g, a, ha, hg⟩ := hAs (s y)
      exact ⟨a, ha, nonempty_hom_inducedActionCategory_iff.2 ⟨g, hg⟩⟩)
    (RoughForm.measure_eq_zero_of_isNullSet _ hUnull)
    (fun y hy ↦ subsingleton_aut_inducedActionCategory ((hP _).1 hy))
    (fun y y' hy a ↦ by
      obtain ⟨g, hg⟩ := nonempty_hom_inducedActionCategory_iff.1 ⟨a⟩
      have hy' : s y' ∈ P := hg ▸ hP'.2 hy
      exact hy')
    hq.isLocalHomeomorph (hq.mdifferentiable (by simp))
    (fun y y' ↦ (hfib _ _).trans
      (nonempty_hom_inducedActionCategory_iff (s := s) (y := y.val) (y' := y'.val)).symm) hvol
  rwa [hqsurj, ← liouvilleMeasure_def] at key

end SmoothTwoForm

end TauCeti
