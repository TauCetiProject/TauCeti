/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyClosed
public import TauCeti.AlgebraicGeometry.Stack.SmoothLocalProperty
public import TauCeti.AlgebraicGeometry.Stack.Substack.Lattice
public import TauCeti.AlgebraicGeometry.Stack.Substack.Opens
public import TauCeti.AlgebraicGeometry.Stack.Substack.Support
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.Scheme.ReducedSubscheme
import TauCeti.AlgebraicGeometry.Stack.LocallyEssSurj
import TauCeti.AlgebraicGeometry.Stack.PointSet.FiberProduct
import TauCeti.AlgebraicGeometry.Stack.Substack.SmoothLocalProperty
import TauCeti.AlgebraicGeometry.Stack.Substack.Subscheme

/-!
# The reduced induced substack on a locally closed set of points

Let `X` be an algebraic stack. For every locally closed subset `T` of `|X|` there is a unique
reduced locally closed substack of `X` with set of points `T`, the *reduced induced substack* on
`T`. It is closed if `T` is (Stacks, Lemma 100.10.1 and Remark 100.10.5). For `T = |X|` it is the
*reduction* of `X` (Stacks, Definition 100.10.4).

Everything rests on a property of reduced stacks `Y`: a morphism `Y ⟶ X` factors through a locally
closed substack `Z` of `X` as soon as its image on points is contained in the support of `Z`
(Stacks, Lemma 100.10.3, for closed `Z`). Hence a reduced locally closed substack `Z` is contained
in every locally closed substack `W` with `|Z| ⊆ |W|`. So it is determined by its support, and it is
the smallest locally closed substack whose support contains `|Z|`. Accordingly,
`Substack.reducedInduced T` is defined here as the intersection of all locally closed substacks
whose support contains `T`. This needs no choice of an atlas and makes sense for every set of points
`T` of a stack in groupoids `X`, but in general the intersection need not be locally closed.

If `X` has a smooth atlas and `T` is locally closed, the intersection is the smallest of these
substacks, and it is reduced with support `T`. The atlas is needed for existence. Let `a : U ⟶ X` be
a smooth atlas, and let `V` be the reduced subscheme of `U` whose set of points is the inverse image
of `T`. The two inverse images of `V` in `U ×_X U` are reduced, because the projections of `U ×_X U`
are smooth, and have the same points, so they agree, and `V` descends to a substack of `X`.

## Main definitions

* `TauCeti.AlgebraicGeometry.Substack.reducedInduced T`: the reduced induced substack on `T`.
* `TauCeti.AlgebraicGeometry.Substack.reduction X`: the reduction of `X`.

## Main results

* `TauCeti.AlgebraicGeometry.Substack.exists_comp_ι_iso_iff_range_subset_support`: factorization of
  morphisms from a reduced stack through a locally closed substack.
* `TauCeti.AlgebraicGeometry.Substack.exists_comp_reducedInduced_ι_iso`: a morphism from a reduced
  stack with image on points in `T` factors through the reduced induced substack on `T`.
* `TauCeti.AlgebraicGeometry.Substack.eq_top_iff_support_eq_univ`: a locally closed substack of a
  reduced stack `X` with all the points of `X` is `X`.
* `TauCeti.AlgebraicGeometry.Substack.existsUnique_isClosed_isReducedStack_support_eq` and
  `TauCeti.AlgebraicGeometry.Substack.existsUnique_isLocallyClosed_isReducedStack_support_eq`:
  existence and uniqueness of the reduced substack on a closed or locally closed set of points of a
  stack with a smooth atlas.
* `TauCeti.AlgebraicGeometry.Substack.comap_reducedInduced`: compatibility with smooth morphisms,
  for locally closed `T` and `X` with a smooth atlas.
* `TauCeti.AlgebraicGeometry.Substack.reducedInduced_eq_inf`: the reduced induced substack on a
  locally closed subset `T` is open in the one on the closure of `T`, for `X` with a smooth atlas.
* `TauCeti.AlgebraicGeometry.Substack.isHomeomorph_pointSetMap_reduction_ι`: the reduction of `X`
  has the same points as `X`, for every stack in groupoids `X`.
* `TauCeti.AlgebraicGeometry.Substack.ofMono_subschemeι_vanishingIdeal_eq_reducedInduced` and
  `TauCeti.AlgebraicGeometry.Substack.comap_reducedInduced_eq_ofMono`: the reduced induced closed
  substacks of a scheme, and the inverse images in a smooth chart of those of a stack with a smooth
  atlas, are given by Mathlib's `vanishingIdeal`.

## References

* [Stacks Project, Chapter 100, Section 100.10](https://stacks.math.columbia.edu/tag/0508)
* [Stacks Project, Lemma 100.10.1](https://stacks.math.columbia.edu/tag/0509)
* [Stacks Project, Definition 100.10.4](https://stacks.math.columbia.edu/tag/050C)
-/

public section

open CategoryTheory Bicategory TopologicalSpace
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.Substack

open _root_.AlgebraicGeometry StackInGroupoids SchPseudofunctor

universe u

variable {X Y : StackInGroupoids.{u}} {Z W : Substack X}

/-! ### Locally closed substacks and reduced stacks -/

/-- **A locally closed substack of a reduced stack `X` with all the points of `X` is `X`** (Stacks,
Lemma 100.10.2, for closed substacks). -/
theorem eq_top_iff_support_eq_univ (hX : IsReducedStack X.toSchPseudofunctor)
    (hZ : Z.IsLocallyClosed) : Z = ⊤ ↔ Z.support = Set.univ := by
  refine ⟨fun h ↦ h ▸ support_top, fun h ↦ ?_⟩
  obtain ⟨U, a, ha, hU⟩ := hasSmoothLocalProperty_iff.1 hX
  have := ha.isLocallyEssSurj
  -- The inverse image of `Z` in the reduced atlas `U` is an immersed subscheme `P` with all the
  -- points of `U`, so the identity of `U` factors through it.
  obtain ⟨P, hP, hPZ⟩ := isLocallyClosed_iff_exists_subobject.1 (hZ.comap a)
  have hrange : Set.range P.arrow = Set.univ := by
    rw [← preimage_support_ofMono, hPZ, support_comap, h, Set.preimage_univ, Set.preimage_univ]
  obtain ⟨k, hk⟩ := Scheme.Hom.exists_comp_eq_of_isImmersion_of_range_subset (𝟙 U) P.arrow
    (hrange ▸ Set.subset_univ _)
  refine comap_injective a ?_
  rw [comap_top, ← hPZ, eq_top_iff, le_iff]
  intro T M _
  exact (ofMono_prop_iff _ M).2 ⟨ofScheme.objEquiv U T M ≫ k, by
    rw [Category.assoc, hk, Category.comp_id]⟩

/-- **Morphisms from a reduced stack** (Stacks, Lemma 100.10.3, for closed substacks). A morphism
`f` from a reduced stack to `X` factors through a locally closed substack `Z` of `X` exactly when
its image on points is contained in the support of `Z`. -/
theorem exists_comp_ι_iso_iff_range_subset_support (hY : IsReducedStack Y.toSchPseudofunctor)
    (hZ : Z.IsLocallyClosed) (f : Y.Hom X) :
    (∃ g : Y.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor,
      Nonempty (g ≫ Z.ι ≅ (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor))) ↔
      Set.range (pointSetMap f) ⊆ Z.support := by
  refine (exists_comp_ι_iso_iff (Y := Y) (f := f) Z).trans (.trans ?_
    ((eq_top_iff_support_eq_univ hY (hZ.comap f)).trans ?_))
  · refine ⟨fun h ↦ eq_top_iff.2 (le_iff.2 fun _ y _ ↦ (comap_prop_iff f Z y).2 (h y)),
      fun h T y ↦ ?_⟩
    exact (comap_prop_iff f Z y).1 (h ▸ top_prop y)
  · rw [support_comap, Set.preimage_eq_univ_iff]

/-- A reduced substack `W` is contained in a locally closed substack `Z` exactly when the support of
`W` is contained in that of `Z`. -/
theorem le_iff_support_subset (hW : IsReducedStack W.toStack.toSchPseudofunctor)
    (hZ : Z.IsLocallyClosed) : W ≤ Z ↔ W.support ⊆ Z.support := by
  refine ⟨fun h ↦ support_mono h, fun h ↦ le_iff.2 fun T x hx ↦ ?_⟩
  exact (exists_comp_ι_iso_iff (Y := W.toStack) (f := W.ι) Z).1
    ((exists_comp_ι_iso_iff_range_subset_support hW hZ W.ι).2 (W.support_def ▸ h)) ⟨x, hx⟩

/-- **Uniqueness of the reduced structure**: two reduced locally closed substacks with the same
support are equal. -/
theorem eq_of_support_eq (hW : IsReducedStack W.toStack.toSchPseudofunctor)
    (hW' : W.IsLocallyClosed) (hZ : IsReducedStack Z.toStack.toSchPseudofunctor)
    (hZ' : Z.IsLocallyClosed) (h : W.support = Z.support) : W = Z :=
  le_antisymm ((le_iff_support_subset hW hZ').2 h.le) ((le_iff_support_subset hZ hW').2 h.ge)

/-! ### The reduced induced substack -/

/-- The *reduced induced substack* on a set `T` of points of `X`: the intersection of all locally
closed substacks of `X` whose support contains `T`.

If `X` has a smooth atlas, for instance if it is an algebraic stack, and `T` is locally closed, then
this is the smallest of these substacks, and the unique reduced locally closed substack with support
`T` (`isLocallyClosed_reducedInduced`, `isReducedStack_reducedInduced`, `support_reducedInduced` and
`eq_reducedInduced`), and it is closed if `T` is (`isClosed_reducedInduced`). This is the reduced
induced closed substack of Stacks, Definition 100.10.4, for closed `T`, and the one of Stacks,
Remark 100.10.5, for locally closed `T`. For other `X` or `T` the intersection need not be locally
closed. -/
def reducedInduced (T : Set X.toSchPseudofunctor.pointSet) : Substack X :=
  sInf {W | W.IsLocallyClosed ∧ T ⊆ W.support}

/-- The definition of the reduced induced substack. -/
theorem reducedInduced_def (T : Set X.toSchPseudofunctor.pointSet) :
    reducedInduced T = sInf {W | W.IsLocallyClosed ∧ T ⊆ W.support} :=
  (rfl)

/-- The reduced induced substack on `T` is contained in every locally closed substack whose support
contains `T`. -/
theorem reducedInduced_le (hZ : Z.IsLocallyClosed) {T : Set X.toSchPseudofunctor.pointSet}
    (h : T ⊆ Z.support) : reducedInduced T ≤ Z :=
  sInf_le ⟨hZ, h⟩

/-- The reduced induced substack is monotone in the set of points. -/
theorem reducedInduced_mono : Monotone (reducedInduced (X := X)) :=
  fun _ _ h ↦ sInf_le_sInf fun _ hW ↦ ⟨hW.1, h.trans hW.2⟩

/-- The support of the reduced induced substack on `T` contains `T`. If `X` has a smooth atlas and
`T` is locally closed, it is equal to `T` (`support_reducedInduced`). -/
theorem subset_support_reducedInduced (T : Set X.toSchPseudofunctor.pointSet) :
    T ⊆ (reducedInduced T).support := by
  rw [reducedInduced_def,
    support_sInf (s := {W | W.IsLocallyClosed ∧ T ⊆ W.support}) fun _ hZ ↦ hZ.1]
  exact Set.subset_iInter₂ fun _ hZ ↦ hZ.2

/-- A reduced locally closed substack is the reduced induced substack on its support. -/
theorem eq_reducedInduced (hZ : Z.IsLocallyClosed)
    (hZ' : IsReducedStack Z.toStack.toSchPseudofunctor) : Z = reducedInduced Z.support :=
  le_antisymm (le_sInf fun _ hW ↦ (le_iff_support_subset hZ' hW.1).2 hW.2)
    (reducedInduced_le hZ subset_rfl)

/-- An open substack of a reduced stack is the reduced induced substack on its set of points. -/
theorem reducedInduced_eq_ofOpens (hX : IsReducedStack X.toSchPseudofunctor)
    (T : Opens X.toSchPseudofunctor.pointSet) :
    reducedInduced (T : Set X.toSchPseudofunctor.pointSet) = ofOpens T := by
  have h := eq_reducedInduced (isOpen_ofOpens T).isLocallyClosed (hX.of_isOpen (isOpen_ofOpens T))
  rw [support_def, range_pointSetMap_ofOpens_ι] at h
  exact h.symm

/-- A morphism from a reduced stack to `X` whose image on points is contained in `T` factors through
the reduced induced substack on `T`. Here `X` need not have an atlas and `T` need not be locally
closed. The converse holds if `X` has a smooth atlas and `T` is locally closed
(`exists_comp_reducedInduced_ι_iso_iff`). -/
theorem exists_comp_reducedInduced_ι_iso (hY : IsReducedStack Y.toSchPseudofunctor) (f : Y.Hom X)
    {T : Set X.toSchPseudofunctor.pointSet} (h : Set.range (pointSetMap f) ⊆ T) :
    ∃ g : Y.toSchPseudofunctor ⟶ (reducedInduced T).toStack.toSchPseudofunctor,
      Nonempty (g ≫ (reducedInduced T).ι ≅
        (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)) := by
  refine (exists_comp_ι_iso_iff (Y := Y) (f := f) _).2 fun S y ↦ sInf_prop_iff.2 fun Z hZ ↦ ?_
  exact (exists_comp_ι_iso_iff (Y := Y) (f := f) Z).1
    ((exists_comp_ι_iso_iff_range_subset_support hY hZ.1 f).2 (h.trans hZ.2)) y

section Atlas

variable {U : Scheme.{u}} {a : (ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  (ha : SmoothAtlas a) {T : Set X.toSchPseudofunctor.pointSet}

include ha

/-- Every locally closed set of points of a stack with a smooth atlas is the support of a reduced
locally closed substack. -/
theorem exists_isLocallyClosed_isReducedStack_support_eq (hT : _root_.IsLocallyClosed T) :
    ∃ Z : Substack X, Z.IsLocallyClosed ∧ IsReducedStack Z.toStack.toSchPseudofunctor ∧
      Z.support = T := by
  have := ha.isLocallyEssSurj
  -- `W` is the substack of the reduced subscheme `V` of `U` on the inverse image of `T`.
  obtain ⟨V, j, hV, hj, hrange⟩ :=
    Scheme.exists_isReduced_isImmersion_range_eq (hT.preimage (continuous_pointSetOfHom a))
  let W : Substack (ofScheme U) := ofMono j
  have hW : W.IsLocallyClosed := (isLocallyClosed_ofMono_iff j).2 hj
  have hWr : IsReducedStack W.toStack.toSchPseudofunctor :=
    (hasSmoothLocalProperty_toStack_ofMono_iff j).2 hV
  have hWs : W.support = pointSetMap a ⁻¹' T := by
    refine (schemeEquivPointSet U).surjective.preimage_injective ?_
    rw [preimage_support_ofMono, hrange]
    ext u
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, pointSetMap_schemeEquivPointSet]
  -- The two inverse images of `W` in `U ×_X U` are reduced and have the same support.
  have hinv : W.IsInvariant a := by
    refine (isInvariant_iff_comap_eq a W).2 (eq_of_support_eq
      (hWr.toStack_comap (Y := twoFiberProduct a a) (ha.smoothSpace.baseChange a)) (hW.comap _)
      (hWr.toStack_comap (Y := twoFiberProduct a a) (ha.smoothSpace.baseChange_snd a))
      (hW.comap _) ?_)
    refine (support_comap (Y := twoFiberProduct a a) W _).trans (.trans ?_
      (support_comap (Y := twoFiberProduct a a) W _).symm)
    rw [hWs]
    ext r
    exact iff_of_eq (congrArg (· ∈ T) (pointSetMap_fst_eq_pointSetMap_snd a a r))
  have h : (W.kernMap a).comap a = W := (comap_kernMap_eq_iff a W).2 hinv
  refine ⟨W.kernMap a, (isLocallyClosed_comap_iff a _).1 (h.symm ▸ hW),
    (hasSmoothLocalProperty_toStack_comap_iff _ (smoothAtlas_iff_representableProperty.1 ha)).1
      (h.symm ▸ hWr), ?_⟩
  refine (pointSetOfHom_surjective_iff.1 ha.pointSetOfHom_surjective).preimage_injective ?_
  rw [← support_comap, h, hWs]

/-- The reduced induced substack on a locally closed set of points of a stack with a smooth atlas is
locally closed. -/
theorem isLocallyClosed_reducedInduced (hT : _root_.IsLocallyClosed T) :
    (reducedInduced T).IsLocallyClosed := by
  obtain ⟨Z, hZ, hZr, rfl⟩ := exists_isLocallyClosed_isReducedStack_support_eq ha hT
  exact eq_reducedInduced hZ hZr ▸ hZ

/-- The reduced induced substack on a locally closed set of points of a stack with a smooth atlas is
reduced. -/
theorem isReducedStack_reducedInduced (hT : _root_.IsLocallyClosed T) :
    IsReducedStack (reducedInduced T).toStack.toSchPseudofunctor := by
  obtain ⟨Z, hZ, hZr, rfl⟩ := exists_isLocallyClosed_isReducedStack_support_eq ha hT
  exact eq_reducedInduced hZ hZr ▸ hZr

/-- The support of the reduced induced substack on a locally closed set of points `T` of a stack
with a smooth atlas is `T`. -/
theorem support_reducedInduced (hT : _root_.IsLocallyClosed T) :
    (reducedInduced T).support = T := by
  obtain ⟨Z, hZ, hZr, rfl⟩ := exists_isLocallyClosed_isReducedStack_support_eq ha hT
  rw [← eq_reducedInduced hZ hZr]

/-- The reduced induced substack on a closed set of points of a stack with a smooth atlas is
closed. -/
theorem isClosed_reducedInduced (hT : _root_.IsClosed T) : (reducedInduced T).IsClosed :=
  (isLocallyClosed_reducedInduced ha hT.isLocallyClosed).isClosed_iff_isClosed_support.2
    ((support_reducedInduced ha hT.isLocallyClosed).symm ▸ hT)

/-- **The reduced locally closed substack on a locally closed set of points** `T` of a stack with a
smooth atlas exists and is unique (Stacks, Remark 100.10.5). It is `reducedInduced T`. -/
theorem existsUnique_isLocallyClosed_isReducedStack_support_eq (hT : _root_.IsLocallyClosed T) :
    ∃! Z : Substack X, Z.IsLocallyClosed ∧ IsReducedStack Z.toStack.toSchPseudofunctor ∧
      Z.support = T :=
  ⟨reducedInduced T, ⟨isLocallyClosed_reducedInduced ha hT, isReducedStack_reducedInduced ha hT,
    support_reducedInduced ha hT⟩, fun _ ⟨hZ, hZr, h⟩ ↦ h ▸ eq_reducedInduced hZ hZr⟩

/-- **The reduced closed substack on a closed set of points** `T` of a stack with a smooth atlas
exists and is unique (Stacks, Lemma 100.10.1 (0509)). It is `reducedInduced T`. -/
@[stacks 0509]
theorem existsUnique_isClosed_isReducedStack_support_eq (hT : _root_.IsClosed T) :
    ∃! Z : Substack X, Z.IsClosed ∧ IsReducedStack Z.toStack.toSchPseudofunctor ∧
      Z.support = T :=
  ⟨reducedInduced T, ⟨isClosed_reducedInduced ha hT,
    isReducedStack_reducedInduced ha hT.isLocallyClosed,
    support_reducedInduced ha hT.isLocallyClosed⟩,
    fun _ ⟨hZ, hZr, h⟩ ↦ h ▸ eq_reducedInduced hZ.isLocallyClosed hZr⟩

/-- Let `T` be a locally closed set of points of a stack `X` with a smooth atlas. A morphism from a
reduced stack to `X` factors through the reduced induced substack on `T` exactly when its image on
points is contained in `T`. -/
theorem exists_comp_reducedInduced_ι_iso_iff (hT : _root_.IsLocallyClosed T)
    (hY : IsReducedStack Y.toSchPseudofunctor) (f : Y.Hom X) :
    (∃ g : Y.toSchPseudofunctor ⟶ (reducedInduced T).toStack.toSchPseudofunctor,
      Nonempty (g ≫ (reducedInduced T).ι ≅
        (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor))) ↔ Set.range (pointSetMap f) ⊆ T := by
  refine ⟨fun h ↦ ?_, exists_comp_reducedInduced_ι_iso hY f⟩
  rwa [exists_comp_ι_iso_iff_range_subset_support hY (isLocallyClosed_reducedInduced ha hT),
    support_reducedInduced ha hT] at h

/-- **Reduced induced substacks and smooth morphisms.** Let `T` be a locally closed set of points of
a stack `X` with a smooth atlas. The inverse image of the reduced induced substack on `T` under a
smooth morphism `f : Y ⟶ X`, representable by algebraic spaces, is the reduced induced substack on
the inverse image of `T`. -/
theorem comap_reducedInduced (hT : _root_.IsLocallyClosed T) {f : Y.Hom X}
    (hf : RepresentableProperty Spaces.SmoothSpace f) :
    (reducedInduced T).comap f = reducedInduced (pointSetMap f ⁻¹' T) := by
  have h := eq_reducedInduced ((isLocallyClosed_reducedInduced ha hT).comap f)
    ((isReducedStack_reducedInduced ha hT).toStack_comap hf)
  rwa [support_comap, support_reducedInduced ha hT] at h

/-- Let `T` be a locally closed set of points of a stack `X` with a smooth atlas. The reduced
induced substack on `T` is the open substack of the reduced induced closed substack on the closure
of `T` given by the open set `|X| ∖ (closure T ∖ T)` of points of `X` (Stacks, Remark 100.10.5). -/
theorem reducedInduced_eq_inf (hT : _root_.IsLocallyClosed T) :
    reducedInduced T =
      reducedInduced (closure T) ⊓ ofOpens ⟨coborder T, hT.isOpen_coborder⟩ := by
  have hO := isOpen_ofOpens (X := X) ⟨coborder T, hT.isOpen_coborder⟩
  have hOs : (ofOpens (X := X) ⟨coborder T, hT.isOpen_coborder⟩).support = coborder T := by
    rw [support_def, range_pointSetMap_ofOpens_ι, Opens.coe_mk]
  refine le_antisymm (le_inf (reducedInduced_mono subset_closure)
    (reducedInduced_le hO.isLocallyClosed (hOs.symm ▸ subset_coborder))) ?_
  have hcl := isClosed_closure (s := T)
  refine (le_iff_support_subset ((isReducedStack_reducedInduced ha
    hcl.isLocallyClosed).toStack_inf_of_isOpen hO) (isLocallyClosed_reducedInduced ha hT)).2 ?_
  rw [support_reducedInduced ha hT]
  refine (Set.subset_inter (support_mono inf_le_left) (support_mono inf_le_right)).trans ?_
  rw [support_reducedInduced ha hcl.isLocallyClosed, hOs, closure_inter_coborder]

end Atlas

/-! ### The reduction of a stack -/

/-- The *reduction* `X_red` of a stack `X`: the reduced induced substack on all the points of `X`
(Stacks, Definition 100.10.4), that is, the intersection of all locally closed substacks with all
the points of `X`. It is the smallest of these substacks, and it is closed (`support_reduction`,
`isClosed_reduction`). If `X` has a smooth atlas, it is reduced (`isReducedStack_reduction`). -/
def reduction (X : StackInGroupoids.{u}) : Substack X :=
  reducedInduced Set.univ

/-- The definition of the reduction of a stack. -/
theorem reduction_def (X : StackInGroupoids.{u}) : reduction X = reducedInduced Set.univ :=
  (rfl)

/-- The reduction of `X` is contained in every locally closed substack with all the points
of `X`. -/
theorem reduction_le (hZ : Z.IsLocallyClosed) (h : Z.support = Set.univ) : reduction X ≤ Z :=
  reducedInduced_le hZ h.ge

/-- **Universal property of the reduction**: every morphism from a reduced stack to `X` factors
through the reduction of `X`. -/
theorem exists_comp_reduction_ι_iso (hY : IsReducedStack Y.toSchPseudofunctor) (f : Y.Hom X) :
    ∃ g : Y.toSchPseudofunctor ⟶ (reduction X).toStack.toSchPseudofunctor,
      Nonempty (g ≫ (reduction X).ι ≅
        (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)) :=
  exists_comp_reducedInduced_ι_iso hY f (Set.subset_univ _)

variable (X) in
/-- The reduction of a stack in groupoids has all its points. -/
@[simp]
theorem support_reduction : (reduction X).support = Set.univ :=
  Set.univ_subset_iff.1 (reduction_def X ▸ subset_support_reducedInduced Set.univ)

variable (X) in
/-- The reduction of a stack in groupoids is a closed substack. -/
theorem isClosed_reduction : (reduction X).IsClosed := by
  rw [reduction_def, reducedInduced_def]
  exact isClosed_sInf fun Z hZ ↦ hZ.1.isClosed_iff_isClosed_support.2
    (Set.univ_subset_iff.1 hZ.2 ▸ isClosed_univ)

variable (X) in
/-- The inclusion of the reduction of a stack in groupoids is a homeomorphism on points. -/
theorem isHomeomorph_pointSetMap_reduction_ι : IsHomeomorph (pointSetMap (reduction X).ι) :=
  have h := Hom.IsClosedImmersion.isClosedEmbedding_pointSetMap
    ((reduction X).isClosed_iff.1 (isClosed_reduction X))
  isHomeomorph_iff_isEmbedding_surjective.2 ⟨h.isEmbedding, Set.range_eq_univ.1
    ((reduction X).support_def.symm.trans (support_reduction X))⟩

section Atlas

variable {U : Scheme.{u}} {a : (ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  (ha : SmoothAtlas a)

include ha

/-- The reduction of a stack with a smooth atlas is reduced. -/
theorem isReducedStack_reduction : IsReducedStack (reduction X).toStack.toSchPseudofunctor :=
  isReducedStack_reducedInduced ha isClosed_univ.isLocallyClosed

/-- A stack with a smooth atlas is reduced exactly when it is its own reduction. -/
theorem reduction_eq_top_iff : reduction X = ⊤ ↔ IsReducedStack X.toSchPseudofunctor :=
  ⟨fun h ↦ hasSmoothLocalProperty_toStack_top_iff.1 (h ▸ isReducedStack_reduction ha),
    fun hX ↦ (eq_top_iff_support_eq_univ hX (isClosed_reduction X).isLocallyClosed).2
      (support_reduction X)⟩

end Atlas

/-! ### Schemes and atlases -/

section Scheme

variable {S : Scheme.{u}}

/-- **Agreement for schemes**: the closed subscheme of the vanishing ideal sheaf of a closed subset
`T` of a scheme `S` is the reduced induced closed substack on `T`. -/
theorem ofMono_subschemeι_vanishingIdeal_eq_reducedInduced (T : Closeds S) :
    ofMono (Scheme.IdealSheafData.vanishingIdeal T).subschemeι =
      reducedInduced (X := ofScheme S) (schemeEquivPointSet S '' T) := by
  have h := eq_reducedInduced (X := ofScheme S)
    ((isLocallyClosed_ofMono_iff (Scheme.IdealSheafData.vanishingIdeal T).subschemeι).2
      inferInstance)
    ((hasSmoothLocalProperty_toStack_ofMono_iff _).2
      (Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal T))
  have hs : (ofMono (Scheme.IdealSheafData.vanishingIdeal T).subschemeι).support =
      schemeEquivPointSet S '' T := by
    rw [← Equiv.preimage_eq_iff_eq_image, preimage_support_ofMono,
      Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rwa [hs] at h

/-- The reduction of the stack of a scheme `S` is the reduction of `S`, the closed subscheme of the
nilradical. -/
theorem ofMono_subschemeι_nilradical_eq_reduction :
    ofMono S.nilradical.subschemeι = reduction (ofScheme S) := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_top,
    ofMono_subschemeι_vanishingIdeal_eq_reducedInduced, reduction_def, Closeds.coe_top,
    Set.image_univ_of_surjective (schemeEquivPointSet S).surjective]

/-- **The reduced induced closed substack on a smooth chart**: let `X` be a stack with a smooth
atlas, and let `f` be a smooth morphism from a scheme `S` to `X`, representable by algebraic spaces,
for instance the atlas itself. For a closed set `T` of points of `X`, the closed subscheme of `S`
corresponding to the reduced induced closed substack on `T` is the one of the vanishing ideal sheaf
of the inverse image of `T`. -/
theorem comap_reducedInduced_eq_ofMono {U : Scheme.{u}}
    {a : (ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor} (ha : SmoothAtlas a)
    {f : (ofScheme S).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (hf : RepresentableProperty Spaces.SmoothSpace f)
    {T : Set X.toSchPseudofunctor.pointSet} (hT : _root_.IsClosed T) :
    (reducedInduced T).comap f =
      ofMono (Scheme.IdealSheafData.vanishingIdeal
        ⟨pointSetOfHom f ⁻¹' T, hT.preimage (continuous_pointSetOfHom f)⟩).subschemeι := by
  rw [ofMono_subschemeι_vanishingIdeal_eq_reducedInduced,
    comap_reducedInduced ha hT.isLocallyClosed hf]
  congr 1
  rw [Closeds.coe_mk, Equiv.image_eq_preimage_symm]
  ext p
  obtain ⟨u, rfl⟩ := (schemeEquivPointSet S).surjective p
  simp only [Set.mem_preimage, Equiv.symm_apply_apply, pointSetMap_schemeEquivPointSet]

end Scheme

end TauCeti.AlgebraicGeometry.Substack
