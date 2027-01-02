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

## Main results

* `TauCeti.TorusCommHopfAlgCat.quotientMap_id` and `TauCeti.TorusCommHopfAlgCat.quotientMap_comp`:
  this map is functorial.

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

/-- Let `I` and `J` cut out tori of `Spec K` and `Spec H`, and let `f` be the coordinate map of a
homomorphism `Spec K → Spec H` which maps the first torus to the second. This is the coordinate map
of the homomorphism between the tori. -/
noncomputable def quotientMap {f : H ⟶ K} {J : HopfIdeal k H.obj} {I : HopfIdeal k K.obj}
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient K I))
    (h : J.map f.hom.hom ≤ I) :
    ofHopfIdeal hJ ⟶ ofHopfIdeal hI :=
  ObjectProperty.homMk (ObjectProperty.homMk (CommHopfAlgCat.quotientMap J I f.hom h))

/-- The Hopf algebra morphism underlying `quotientMap` is the one induced by `f` on the
quotients. -/
@[simp]
theorem hom_hom_quotientMap {f : H ⟶ K} {J : HopfIdeal k H.obj} {I : HopfIdeal k K.obj}
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient K I))
    (h : J.map f.hom.hom ≤ I) :
    (quotientMap hJ hI h).hom.hom = CommHopfAlgCat.quotientMap J I f.hom h :=
  (rfl)

/-- The identity of `H` induces the identity on a closed subgroup which is a torus. -/
@[simp]
theorem quotientMap_id {I : HopfIdeal k H.obj}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (h : I.map (𝟙 H : H ⟶ H).hom.hom ≤ I) : quotientMap hI hI h = 𝟙 (ofHopfIdeal hI) :=
  ObjectProperty.hom_ext _ <| ObjectProperty.hom_ext _ <|
    (CommHopfAlgCat.quotientMap_id I I h).trans (CommHopfAlgCat.quotientMapOfLe_refl _ I)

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
  ObjectProperty.hom_ext _ <| ObjectProperty.hom_ext _ <|
    CommHopfAlgCat.quotientMap_comp J I M f.hom g.hom h h'

end TauCeti.TorusCommHopfAlgCat
