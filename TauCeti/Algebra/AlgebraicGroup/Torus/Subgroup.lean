/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic

/-!
# Closed subgroups which are tori

Let `G` be an affine group of finite type over a field. A closed subgroup of `G` is given by a Hopf
ideal `I` of the coordinate ring. If the subgroup is a torus, this file regards it as an object of
the category of tori. A homomorphism of affine groups which maps one such torus into another gives
a morphism between these objects.

## Main definitions

* `TauCeti.TorusCommHopfAlgCat.ofHopfIdeal`: a closed subgroup which is a torus, as an object of the
  category of tori.
* `TauCeti.TorusCommHopfAlgCat.quotientMap`: the coordinate map of the homomorphism between two such
  tori induced by a homomorphism of the ambient groups.
* `TauCeti.TorusCommHopfAlgCat.quotientMapOfLe`: the coordinate map of the inclusion of one such
  torus into another.

## Main results

* `TauCeti.TorusCommHopfAlgCat.quotientMap_id` and `TauCeti.TorusCommHopfAlgCat.quotientMap_comp`:
  the identity induces the inclusions, and composites induce composites.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
-/

public section

open CategoryTheory

namespace TauCeti.TorusCommHopfAlgCat

universe u

variable {k : Type u} [Field k] {H K : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- A closed subgroup which is a torus, as an object of the category of tori. -/
@[expose]
noncomputable def ofHopfIdeal {I : HopfIdeal k H.obj}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    TorusCommHopfAlgCat k :=
  ⟨FiniteTypeCommHopfAlgCat.quotient H I, hI⟩

/-- The coordinate Hopf algebra of a closed subgroup which is a torus is the quotient by its Hopf
ideal. -/
@[simp]
theorem ofHopfIdeal_obj {I : HopfIdeal k H.obj}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    (ofHopfIdeal hI).obj = FiniteTypeCommHopfAlgCat.quotient H I :=
  (rfl)

/-- Let `I` and `J` cut out tori of `Spec K` and `Spec H`, and let `f` be the coordinate map of a
homomorphism `Spec K → Spec H` which maps the first torus to the second. This is the coordinate map
of the homomorphism between the tori. -/
noncomputable def quotientMap {f : H ⟶ K} {J : HopfIdeal k H.obj} {I : HopfIdeal k K.obj}
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient K I))
    (h : J.map f.hom.hom ≤ I) :
    ofHopfIdeal hJ ⟶ ofHopfIdeal hI :=
  ObjectProperty.homMk (FiniteTypeCommHopfAlgCat.quotientMap J I f h)

/-- The Hopf algebra morphism underlying `quotientMap` is the one induced by `f` on the
quotients. -/
@[simp]
theorem hom_hom_quotientMap {f : H ⟶ K} {J : HopfIdeal k H.obj} {I : HopfIdeal k K.obj}
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient K I))
    (h : J.map f.hom.hom ≤ I) :
    (quotientMap hJ hI h).hom.hom = CommHopfAlgCat.quotientMap J I f.hom h :=
  CommHopfAlgCat.mkQuotient_hom_ext <|
    (congrArg (·.hom) (FiniteTypeCommHopfAlgCat.mkQuotient_comp_quotientMap J I f h)).trans
      (CommHopfAlgCat.mkQuotient_comp_quotientMap J I f.hom h).symm

/-- Let `I ≤ J` cut out tori of `Spec H`. This is the coordinate map of the inclusion of the torus
cut out by `J` into the torus cut out by `I`. -/
noncomputable def quotientMapOfLe {I J : HopfIdeal k H.obj}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J)) (h : I ≤ J) :
    ofHopfIdeal hI ⟶ ofHopfIdeal hJ :=
  ObjectProperty.homMk (FiniteTypeCommHopfAlgCat.quotientMapOfLe H h)

/-- The Hopf algebra morphism underlying `quotientMapOfLe` is the map between the quotients. -/
@[simp]
theorem hom_hom_quotientMapOfLe {I J : HopfIdeal k H.obj}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J)) (h : I ≤ J) :
    (quotientMapOfLe hI hJ h).hom.hom = CommHopfAlgCat.quotientMapOfLe H.obj h :=
  (rfl)

/-- The inclusion of a torus into itself is the identity. -/
@[simp]
theorem quotientMapOfLe_refl {I : HopfIdeal k H.obj}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    quotientMapOfLe hI hI le_rfl = 𝟙 (ofHopfIdeal hI) :=
  ObjectProperty.hom_ext _ <| FiniteTypeCommHopfAlgCat.quotientMapOfLe_refl H I

/-- The inclusions between closed subgroups which are tori compose. -/
@[reassoc (attr := simp)]
theorem quotientMapOfLe_comp {I J M : HopfIdeal k H.obj}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (hM : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H M))
    (h : I ≤ J) (h' : J ≤ M) :
    quotientMapOfLe hI hJ h ≫ quotientMapOfLe hJ hM h' = quotientMapOfLe hI hM (h.trans h') :=
  ObjectProperty.hom_ext _ <| FiniteTypeCommHopfAlgCat.quotientMapOfLe_comp H h h'

/-- The identity of `H` induces the inclusions between closed subgroups which are tori. -/
@[simp]
theorem quotientMap_id {I J : HopfIdeal k H.obj}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (h : I.map (𝟙 H : H ⟶ H).hom.hom ≤ J) :
    quotientMap hI hJ h = quotientMapOfLe hI hJ ((HopfIdeal.map_id I).ge.trans h) :=
  ObjectProperty.hom_ext _ <| FiniteTypeCommHopfAlgCat.quotientMap_id I J h

/-- The maps between closed subgroups which are tori compose along composites of morphisms. -/
@[reassoc (attr := simp)]
theorem quotientMap_comp {L : FiniteTypeCommHopfAlgCat.{u, u} k} {f : H ⟶ K} {g : K ⟶ L}
    {J : HopfIdeal k H.obj} {I : HopfIdeal k K.obj} {M : HopfIdeal k L.obj}
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient K I))
    (hM : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient L M))
    (h : J.map f.hom.hom ≤ I) (h' : I.map g.hom.hom ≤ M) :
    quotientMap hJ hI h ≫ quotientMap hI hM h' =
      quotientMap (f := f ≫ g) hJ hM (by
        rw [ObjectProperty.FullSubcategory.comp_hom, _root_.CommHopfAlgCat.hom_comp,
          ← HopfIdeal.map_map]
        exact (HopfIdeal.map_mono g.hom.hom h).trans h') :=
  ObjectProperty.hom_ext _ <| FiniteTypeCommHopfAlgCat.quotientMap_comp J I M f g h h'

end TauCeti.TorusCommHopfAlgCat
