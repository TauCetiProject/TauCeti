/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Neron.MappingProperty
public import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# The Néron mapping property of the smooth locus

Let `X` be locally of finite presentation with regular local rings. Suppose a scheme `N` maps to
`X`, and morphisms from test objects into `N` extend along a dominant base change. This holds if
`N` has the mapping property. After the base change, assume just that the smooth-locus inclusion
lifts through this map. If the smooth locus is separated over the base and the tests are smooth,
this open has the mapping property.

This is the last step in the proof of Liu and Tong, Theorem 4.1, where the mapping property passes
from `N` to the smooth locus. The comparison map from `N` to `X` is an input here and has to be
constructed elsewhere. In their proof the base change is to the generic point, where the comparison
to the smooth locus becomes an isomorphism. Here the smooth locus criterion is applied to the
extended test morphism itself, so the scheme `N` need not be smooth.

## Reference

Q. Liu and J. Tong, *Néron models of algebraic curves*, proof of Theorem 4.1, pp. 12–13,
[arXiv:1312.4822v1](https://arxiv.org/abs/1312.4822v1).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Neron

variable {P : ∀ ⦃X Y : Scheme.{u}⦄, (X ⟶ Y) → Prop} {η S : Scheme.{u}} {j : η ⟶ S}
  [IsDominant j] {N X : Over S} [∀ x : X.left, IsRegularLocalRing (X.left.presheaf.stalk x)]
  [LocallyOfFinitePresentation X.hom] [IsSeparated (X.hom.smoothLocus.ι ≫ X.hom)]

/-- Let `X` have regular stalks and be locally of finite presentation with separated smooth
locus over `S`, and let `P` be a class of smooth tests. If morphisms into `N` extend along the
dominant base change `j`, and the inclusion of that open lifts through `p : N ⟶ X` after this base
change, then the open has the mapping property. The extensions into `N` need not be unique. -/
theorem MappingProperty.smoothLocus_of_lift_pullback_map
    (hN : ∀ T : Over S, P T.hom → Function.Surjective ((Over.pullback j).map : (T ⟶ N) → _))
    (hP : ∀ ⦃Y Z : Scheme.{u}⦄ (f : Y ⟶ Z), P f → Smooth f) (p : N ⟶ X)
    (s : (Over.pullback j).obj (Over.mk (X.hom.smoothLocus.ι ≫ X.hom)) ⟶ (Over.pullback j).obj N)
    (hs : s ≫ (Over.pullback j).map p = (Over.pullback j).map
      (Over.homMk X.hom.smoothLocus.ι : Over.mk (X.hom.smoothLocus.ι ≫ X.hom) ⟶ X)) :
    MappingProperty P j (Over.mk (X.hom.smoothLocus.ι ≫ X.hom)) := by
  let i : Over.mk (X.hom.smoothLocus.ι ≫ X.hom) ⟶ X := Over.homMk X.hom.smoothLocus.ι
  constructor
  intro T hT
  have : Smooth T.hom := hP _ hT
  constructor
  · intro a b hab
    have (t : T.left) : _root_.IsReduced (T.left.presheaf.stalk t) := by
      have ht : t ∈ T.hom.smoothLocus := by
        rw [Scheme.Hom.smoothLocus_eq_top]
        exact TopologicalSpace.Opens.mem_top _
      have := X.hom.isRegularLocalRing_stalk_of_mem_smoothLocus_of_isRegularLocalRing
        (Over.w (a ≫ i)) t ht
      have : IsDomain (T.left.presheaf.stalk t) := TauCeti.IsRegularLocalRing.isDomain
      infer_instance
    have := isReduced_of_isReduced_stalk T.left
    have := IsDominant.pullback_fst_of_isOpenMap T.hom j T.hom.isOpenMap
    have : IsSchemeTheoreticallyDominant (pullback.fst T.hom j) := .of_isDominant _
    have : IsSeparated (Over.mk (X.hom.smoothLocus.ι ≫ X.hom)).hom := by
      simpa only [Over.mk_hom] using
        (inferInstance : IsSeparated (X.hom.smoothLocus.ι ≫ X.hom))
    exact Over.pullback_map_injective_of_isSchemeTheoreticallyDominant j hab
  · intro v
    obtain ⟨u, hu⟩ := hN T hT (v ≫ s)
    have hi : i.left = X.hom.smoothLocus.ι := by simp only [i, Over.homMk_left]
    have : IsOpenImmersion i.left := by rw [hi]; infer_instance
    have : Mono i := Over.mono_of_mono_left i
    have hr : Set.range (u ≫ p).left ⊆ Set.range i.left := by
      rw [hi, Scheme.Opens.range_ι]
      exact X.hom.range_subset_smoothLocus_of_smooth_of_isRegularLocalRing (Over.w (u ≫ p))
    refine ⟨(overHomEquivOfIsOpenImmersion i).symm ⟨u ≫ p, hr⟩, ?_⟩
    apply (cancel_mono ((Over.pullback j).map i)).mp
    rw [← Functor.map_comp, overHomEquivOfIsOpenImmersion_symm_comp]
    rw [Functor.map_comp, hu, Category.assoc, hs]

/-- Let `X` have regular stalks and be locally of finite presentation with separated smooth
locus over `S`, and let `P` be a class of smooth tests. If morphisms into `N` extend along the
dominant base change `j`, and `p : N ⟶ X` acquires a section after this base change, then that open
has the mapping property. The extensions into `N` need not be unique. -/
theorem MappingProperty.smoothLocus_of_isSplitEpi_pullback_map
    (hN : ∀ T : Over S, P T.hom → Function.Surjective ((Over.pullback j).map : (T ⟶ N) → _))
    (hP : ∀ ⦃Y Z : Scheme.{u}⦄ (f : Y ⟶ Z), P f → Smooth f) (p : N ⟶ X)
    [IsSplitEpi ((Over.pullback j).map p)] :
    MappingProperty P j (Over.mk (X.hom.smoothLocus.ι ≫ X.hom)) := by
  let i : Over.mk (X.hom.smoothLocus.ι ≫ X.hom) ⟶ X := Over.homMk X.hom.smoothLocus.ι
  apply MappingProperty.smoothLocus_of_lift_pullback_map hN hP p
    ((Over.pullback j).map i ≫ section_ ((Over.pullback j).map p))
  rw [Category.assoc, IsSplitEpi.id, Category.comp_id]

end TauCeti.AlgebraicGeometry.Neron
