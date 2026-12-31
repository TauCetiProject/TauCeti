/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PerfectoidSpace.Affinoid

/-!
# Perfectoid spaces

A *perfectoid space* is a pre-adic space whose structure presheaf is a sheaf and in which every
point has an open neighbourhood `U` such that the open subspace `X|_U` is affinoid perfectoid,
that is, isomorphic to `Spa(A, A⁺)` for a Huber pair on a complete Hausdorff perfectoid Tate ring
`A`. No perfectoid base field is fixed and mixed characteristic is allowed. Sheafiness is part of
the definition: without it an empty pre-adic space with nonzero sections over `∅` would qualify,
the chart condition being vacuous for it. The category `Perfd` of perfectoid spaces is the full
subcategory of `𝒱^pre` on these objects, so its morphisms are morphisms of pre-adic spaces.

Perfectoid spaces are adic spaces, since affinoid perfectoid spaces are affinoid adic spaces, and
affinoid perfectoid spaces are perfectoid spaces. The affinoid perfectoid opens of a perfectoid
space form a basis of its topology, because rational subsets of `Spa(A, A⁺)` are affinoid
perfectoid for perfectoid `A`. Consequently open subspaces of perfectoid spaces, and more
generally sources of open immersions into perfectoid spaces, are perfectoid.

## Main definitions

* `TauCeti.PerfectoidSpace.isPerfectoidSpace`: the perfectoid spaces among pre-adic spaces.
* `TauCeti.PerfectoidSpace.Perfd`: the category of perfectoid spaces, a full subcategory of
  `𝒱^pre`.

## Main results

* `TauCeti.PerfectoidSpace.isAffinoidPerfectoid_le_isPerfectoidSpace`: affinoid perfectoid spaces
  are perfectoid spaces.
* `TauCeti.PerfectoidSpace.isPerfectoidSpace_le_isAdic`: perfectoid spaces are adic spaces.
* `TauCeti.PerfectoidSpace.isPerfectoidSpace.analyticPoints_eq_univ`: every point of a perfectoid
  space is analytic.
* `TauCeti.PerfectoidSpace.isBasis_affinoidPerfectoidOpens`: the affinoid perfectoid opens of a
  perfectoid space form a basis of its topology.
* `TauCeti.PerfectoidSpace.isPerfectoidSpace_restrict`,
  `TauCeti.PerfectoidSpace.isPerfectoidSpace_of_isOpenImmersion`: open subspaces of perfectoid
  spaces are perfectoid.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §6 and the proof of
  Proposition 6.17.
* P. Scholze, *Étale cohomology of diamonds*, Definition 3.19.
* P. Scholze, J. Weinstein, *Berkeley lectures on p-adic geometry*, Lecture 7, Definition 7.1.2.
-/

public section

open CategoryTheory TopologicalSpace Topology

namespace TauCeti.PerfectoidSpace

open PreAdicSpace

universe u

variable (p : ℕ)

/-- A *perfectoid space* is a sheafy pre-adic space in which every point has an open
neighbourhood `U` whose open subspace `X|_U` is affinoid perfectoid. -/
def isPerfectoidSpace : ObjectProperty PreAdicSpace.{u} := fun X ↦
  isSheafy X ∧ ∀ x : X, ∃ U ∈ X.affinoidPerfectoidOpens p, x ∈ U

/-- Unfolding lemma for `TauCeti.PerfectoidSpace.isPerfectoidSpace`. -/
theorem isPerfectoidSpace_iff (X : PreAdicSpace.{u}) : isPerfectoidSpace p X ↔
    isSheafy X ∧ ∀ x : X, ∃ U ∈ X.affinoidPerfectoidOpens p, x ∈ U :=
  Iff.rfl

variable {p} in
/-- A perfectoid space is sheafy. -/
theorem isPerfectoidSpace.isSheafy {X : PreAdicSpace.{u}} (hX : isPerfectoidSpace p X) :
    isSheafy X :=
  hX.1

variable {p} in
/-- Every point of a perfectoid space has an affinoid perfectoid open neighbourhood. -/
theorem isPerfectoidSpace.exists_mem_affinoidPerfectoidOpens {X : PreAdicSpace.{u}}
    (hX : isPerfectoidSpace p X) (x : X) : ∃ U ∈ X.affinoidPerfectoidOpens p, x ∈ U :=
  hX.2 x

/-- Being a perfectoid space is invariant under isomorphisms of pre-adic spaces. -/
instance isPerfectoidSpace.instIsClosedUnderIsomorphisms :
    (isPerfectoidSpace.{u} p).IsClosedUnderIsomorphisms where
  of_iso e hX := ⟨ObjectProperty.prop_of_iso PreAdicSpace.isSheafy e hX.1,
    exists_mem_propOpens_of_iso _ e.symm hX.2⟩

/-- The category `Perfd` of perfectoid spaces: the full subcategory of `𝒱^pre` on the perfectoid
spaces, whose morphisms are the morphisms of pre-adic spaces. -/
abbrev Perfd : Type (u + 1) :=
  (isPerfectoidSpace.{u} p).FullSubcategory

/-- An empty pre-adic space is a perfectoid space exactly when it is sheafy: the chart condition
is vacuous. -/
@[simp]
theorem isPerfectoidSpace_iff_isSheafy_of_isEmpty (X : PreAdicSpace.{u}) [IsEmpty X] :
    isPerfectoidSpace p X ↔ isSheafy X :=
  ⟨isPerfectoidSpace.isSheafy, fun hX ↦ ⟨hX, isEmptyElim⟩⟩

/-- **Perfectoid spaces are adic spaces**: their affinoid perfectoid charts are affinoid. -/
theorem isPerfectoidSpace_le_isAdic : isPerfectoidSpace.{u} p ≤ isAdic := fun _ hX ↦
  PreAdicSpace.isAdic_iff.mpr ⟨hX.isSheafy, fun x ↦
    let ⟨U, hU, hxU⟩ := hX.exists_mem_affinoidPerfectoidOpens x
    ⟨U, (mem_propOpens_iff _).mpr
      (isAffinoidPerfectoid_le_isAffinoid p _ ((mem_propOpens_iff _).mp hU)), hxU⟩⟩

variable {p} in
/-- **Every point of a perfectoid space is analytic**, as every point of an affinoid perfectoid
space is. In particular every morphism of adic spaces into a perfectoid space is adic
(`TauCeti.AdicSpace.IsAdic.of_analyticPoints_eq_univ`). -/
theorem isPerfectoidSpace.analyticPoints_eq_univ {X : PreAdicSpace.{u}}
    (hX : isPerfectoidSpace p X) : X.analyticPoints = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨U, hU, hxU⟩ := hX.exists_mem_affinoidPerfectoidOpens x
  exact subset_analyticPoints_of_mem_tateAffinoidOpens ((mem_propOpens_iff _).mpr
    (isAffinoidPerfectoid_le_isTateAffinoid p _ ((mem_propOpens_iff _).mp hU))) hxU

variable [Fact p.Prime]

/-- **Affinoid perfectoid spaces are perfectoid spaces**: they are sheafy, and the whole space is
an affinoid perfectoid open neighbourhood of each point. -/
theorem isAffinoidPerfectoid_le_isPerfectoidSpace :
    isAffinoidPerfectoid.{u} p ≤ isPerfectoidSpace p := fun X hX ↦
  ⟨(isAffinoidPerfectoid_le_isAdic p X hX).isSheafy,
    fun x ↦ ⟨⊤, (top_mem_propOpens_iff X _).mpr hX, Opens.mem_top x⟩⟩

/-- **The affinoid perfectoid opens of a perfectoid space form a basis of its topology.** -/
theorem isBasis_affinoidPerfectoidOpens {X : PreAdicSpace.{u}} (hX : isPerfectoidSpace p X) :
    Opens.IsBasis (X.affinoidPerfectoidOpens p) :=
  isBasis_propOpens _ (fun _ ↦ isAffinoidPerfectoid.isBasis_affinoidPerfectoidOpens)
    hX.exists_mem_affinoidPerfectoidOpens

/-- **Open subspaces of perfectoid spaces are perfectoid.** The restriction of a perfectoid space
along an open embedding is sheafy, and it is covered by the affinoid perfectoid opens of `X` inside
the image. -/
theorem isPerfectoidSpace_restrict {U : TopCat.{u}} {X : PreAdicSpace.{u}}
    {f : U ⟶ X.toTopCat} (h : IsOpenEmbedding f) (hX : isPerfectoidSpace p X) :
    isPerfectoidSpace p (X.restrict h) :=
  ⟨isSheafy_restrict h hX.isSheafy,
    exists_mem_propOpens_restrict h _ (isBasis_affinoidPerfectoidOpens p hX)⟩

/-- **The source of an open immersion into a perfectoid space is perfectoid.** -/
theorem isPerfectoidSpace_of_isOpenImmersion {X Y : PreAdicSpace.{u}} (hX : isPerfectoidSpace p X)
    (f : Y ⟶ X) [IsOpenImmersion f] : isPerfectoidSpace p Y :=
  ObjectProperty.prop_of_iso _ (IsOpenImmersion.isoRestrict f).symm
    (isPerfectoidSpace_restrict p f.isOpenEmbedding hX)

end TauCeti.PerfectoidSpace
