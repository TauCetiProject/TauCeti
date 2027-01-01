/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.CategoryTheory.Endofunctor.Identity
public import TauCeti.CategoryTheory.Endofunctor.Limits
import Mathlib.Data.Fintype.Order
import TauCeti.CategoryTheory.Endomorphism.Power.Basic

/-!
# Nilpotent pairs

In a preadditive category `C`, a **nilpotent pair** is a pair `(x, θ)` of an object `x` and a
nilpotent endomorphism `θ` of `x`, seen as an algebra of the identity functor `𝟭 C`; a morphism
`(x, θ) ⟶ (y, θ')` is an arrow `f : x ⟶ y` with `θ ≫ f = f ≫ θ'`. Nilpotency is preserved by
isomorphisms of pairs, since these conjugate the endomorphisms
(`CategoryTheory.Endofunctor.Algebra.carrierIso_conj_endOf_str`), so the nilpotent pairs form an
isomorphism-closed full subcategory `TauCeti.NilpotentPair C` of `Endofunctor.Algebra (𝟭 C)`.

For coherent sheaves on a curve over a finite field these are the sheaves with a nilpotent
endomorphism with which Schiffmann counts absolutely indecomposable vector bundles; their mass is
computed in `TauCeti.groupoidMass_nilpotentPair`. For finitely generated projective modules over a
ring they form the Nil category of algebraic K-theory.

Forgetting the endomorphism is a functor `NilpotentPair C ⥤ C`, with section `x ↦ (x, 0)`. An
additive functor `F : C ⥤ D` induces a functor `(x, θ) ↦ (F x, F θ)` on nilpotent pairs, compatible
with the forgetful functors and with the sections.

## Main definitions

* `TauCeti.isNilpotentEndomorphism C`: the property of a pair `(x, θ)` that `θ` is nilpotent.
* `TauCeti.NilpotentPair C`: the category of nilpotent pairs.
* `TauCeti.NilpotentPair.mk`, `TauCeti.NilpotentPair.isoMk`, `TauCeti.NilpotentPair.forget`: the
  nilpotent pair of an object and a nilpotent endomorphism, the isomorphism of nilpotent pairs given
  by a conjugating isomorphism, and the functor forgetting the endomorphism.
* `TauCeti.NilpotentPair.zeroSection`: the functor `x ↦ (x, 0)`.
* `TauCeti.NilpotentPair.map`: the functor on nilpotent pairs induced by a functor preserving zero
  morphisms, with the isomorphisms `TauCeti.NilpotentPair.mapIso`, `TauCeti.NilpotentPair.mapId` and
  `TauCeti.NilpotentPair.mapComp` expressing that it is functorial.

## Main results

* `TauCeti.isNilpotentEndomorphism_of_mono`, `TauCeti.isNilpotentEndomorphism_of_epi`: nilpotency
  passes to subobjects and to quotients of pairs. It also passes to limits over diagrams with
  finitely many objects, which is an instance.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. (2) 183 (2016), §2.2.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter II, §7.4.4.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v v' v'' u u' u''

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The property of a pair `(x, θ)` of an object of a preadditive category and an endomorphism
that `θ` is nilpotent. -/
def isNilpotentEndomorphism : ObjectProperty (Endofunctor.Algebra (𝟭 C)) :=
  fun A => IsNilpotent (End.of A.str)

variable {C} in
@[simp]
theorem isNilpotentEndomorphism_iff (A : Endofunctor.Algebra (𝟭 C)) :
    isNilpotentEndomorphism C A ↔ IsNilpotent (End.of A.str) :=
  Iff.rfl

instance : (isNilpotentEndomorphism C).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨n, hn⟩ =>
    ⟨n, by rw [← Endofunctor.Algebra.carrierIso_conj_endOf_str e, ← Iso.conj_pow, hn]; ext; simp⟩

variable {C} in
/-- A pair that maps to a nilpotent pair by a monomorphism of `C` is nilpotent. -/
theorem isNilpotentEndomorphism_of_mono {A B : Endofunctor.Algebra (𝟭 C)} (f : A ⟶ B) [Mono f.f]
    (hB : isNilpotentEndomorphism C B) : isNilpotentEndomorphism C A := by
  obtain ⟨n, hn⟩ := hB
  have h : f.f ≫ B.str = A.str ≫ f.f := by simpa only [Functor.id_map] using f.h
  refine ⟨n, End.ext ((cancel_mono f.f).1 ?_)⟩
  rw [← End.pow_asHom_comm_of_comp_eq (End.of B.str) (End.of A.str) h, hn]
  simp

variable {C} in
/-- A pair that receives an epimorphism of `C` from a nilpotent pair is nilpotent. -/
theorem isNilpotentEndomorphism_of_epi {A B : Endofunctor.Algebra (𝟭 C)} (f : A ⟶ B) [Epi f.f]
    (hA : isNilpotentEndomorphism C A) : isNilpotentEndomorphism C B := by
  obtain ⟨n, hn⟩ := hA
  have h : f.f ≫ B.str = A.str ≫ f.f := by simpa only [Functor.id_map] using f.h
  refine ⟨n, End.ext ((cancel_epi f.f).1 ?_)⟩
  rw [End.pow_asHom_comm_of_comp_eq (End.of B.str) (End.of A.str) h, hn]
  simp

variable {C} in
/-- A functor preserving zero morphisms sends nilpotent pairs to nilpotent pairs. -/
theorem isNilpotentEndomorphism_mapEndAlgebra_obj {D : Type u'} [Category.{v'} D] [Preadditive D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] {A : Endofunctor.Algebra (𝟭 C)}
    (hA : isNilpotentEndomorphism C A) : isNilpotentEndomorphism D (F.mapEndAlgebra.obj A) := by
  obtain ⟨n, hn⟩ := hA
  have h : F.mapEnd A.a (End.of A.str) ^ n = 0 := by
    rw [← map_pow, hn]
    ext
    simp
  rw [isNilpotentEndomorphism_iff, Functor.endOf_mapEndAlgebra_obj_str]
  exact ⟨n, h⟩

/-- The zero object with its zero endomorphism is a nilpotent pair. -/
instance [HasZeroObject C] : (isNilpotentEndomorphism C).ContainsZero where
  exists_zero := ⟨_, isZero_zero _, 1, End.ext <|
    ((Endofunctor.Algebra.forget (𝟭 C)).map_isZero (isZero_zero _)).eq_of_src _ _⟩

/-- A limit of nilpotent pairs over a diagram with finitely many objects is nilpotent. -/
instance {J : Type*} [Category* J] [Finite J] :
    (isNilpotentEndomorphism C).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le A := by
    rintro ⟨p⟩
    choose n hn using p.prop_diag_obj
    obtain ⟨N, hN⟩ := Finite.exists_le n
    -- The endomorphism `θ ^ N` of the pair `(x, θ)` vanishes after each projection of the limit.
    let t : A ⟶ A :=
      { f := (End.of A.str ^ N).asHom
        h := by
          rw [Functor.id_map]
          exact (End.pow_asHom_comm_of_comp_eq (End.of A.str) (End.of A.str) rfl N).symm }
    have ht : t = 0 := p.isLimit.hom_ext fun j ↦ by
      have h : (p.π.app j).f ≫ (p.diag.obj j).str = A.str ≫ (p.π.app j).f := by
        simpa only [Functor.id_map, Functor.const_obj_obj] using (p.π.app j).h
      ext
      rw [Endofunctor.Algebra.comp_f,
        ← End.pow_asHom_comm_of_comp_eq (End.of (p.diag.obj j).str) (End.of A.str) h,
        pow_eq_zero_of_le (hN j) (hn j)]
      simp
    exact ⟨N, End.ext (congrArg Endofunctor.Algebra.Hom.f ht)⟩

/-- The category of **nilpotent pairs** `(x, θ)` of an object `x` of a preadditive category `C` and
a nilpotent endomorphism `θ` of `x`; a morphism `(x, θ) ⟶ (y, θ')` is an arrow `f : x ⟶ y` with
`θ ≫ f = f ≫ θ'`. Its isomorphisms are the isomorphisms of `C` intertwining the endomorphisms. -/
abbrev NilpotentPair : Type _ :=
  (isNilpotentEndomorphism C).FullSubcategory

namespace NilpotentPair

variable {C}

/-- The nilpotent pair `(x, θ)` of an object `x` and a nilpotent endomorphism `θ` of `x`. -/
@[expose, simps]
def mk (x : C) (θ : End x) (hθ : IsNilpotent θ) : NilpotentPair C :=
  ⟨Endofunctor.Algebra.ofEnd x θ, (isNilpotentEndomorphism_iff _).mpr hθ⟩

/-- An isomorphism `e : x ≅ y` conjugating the nilpotent endomorphism `θ` into `θ'` is an
isomorphism of nilpotent pairs `(x, θ) ≅ (y, θ')`. -/
def isoMk {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (hθ : IsNilpotent θ)
    (hθ' : IsNilpotent θ') (h : e.conj θ = θ') : mk x θ hθ ≅ mk y θ' hθ' :=
  ObjectProperty.isoMk _ (Endofunctor.Algebra.ofEndIsoMk e h)

/-- The forward map of `TauCeti.NilpotentPair.isoMk` on carriers is `e.hom`. -/
@[simp]
theorem isoMk_hom_hom_f {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (hθ : IsNilpotent θ)
    (hθ' : IsNilpotent θ') (h : e.conj θ = θ') : (isoMk e hθ hθ' h).hom.hom.f = e.hom :=
  Endofunctor.Algebra.ofEndIsoMk_hom_f e h

/-- The inverse map of `TauCeti.NilpotentPair.isoMk` on carriers is `e.inv`. -/
@[simp]
theorem isoMk_inv_hom_f {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (hθ : IsNilpotent θ)
    (hθ' : IsNilpotent θ') (h : e.conj θ = θ') : (isoMk e hθ hθ' h).inv.hom.f = e.inv :=
  Endofunctor.Algebra.ofEndIsoMk_inv_f e h

variable (C) in
/-- The functor from nilpotent pairs to `C` forgetting the endomorphism. -/
@[expose, simps!]
def forget : NilpotentPair C ⥤ C :=
  (isNilpotentEndomorphism C).ι ⋙ Endofunctor.Algebra.forget (𝟭 C)

instance : (forget C).Additive where

instance : (forget C).Faithful := inferInstanceAs (_ ⋙ _).Faithful

variable (C) in
/-- The functor `x ↦ (x, 0)` from `C` to nilpotent pairs, a section of
`TauCeti.NilpotentPair.forget`. -/
@[expose, simps! obj_obj_a obj_obj_str map_hom_f]
def zeroSection : C ⥤ NilpotentPair C where
  obj x := mk x 0 .zero
  map f := ObjectProperty.homMk { f := f, h := comp_zero.trans zero_comp.symm }

instance : (zeroSection C).Additive where

/-- The functor `x ↦ (x, 0)` is a section of the functor forgetting the endomorphism. -/
@[simp]
theorem zeroSection_comp_forget : zeroSection C ⋙ forget C = 𝟭 C :=
  rfl

/-! ### Functoriality -/

section Map

variable {D : Type u'} [Category.{v'} D] [Preadditive D] {K : Type u''} [Category.{v''} K]
  [Preadditive K]

/-- **The functor on nilpotent pairs** `(x, θ) ↦ (F x, F θ)` induced by a functor `F` that preserves
zero morphisms. -/
@[expose, simps!]
def map (F : C ⥤ D) [F.PreservesZeroMorphisms] : NilpotentPair C ⥤ NilpotentPair D :=
  (isNilpotentEndomorphism D).lift ((isNilpotentEndomorphism C).ι ⋙ F.mapEndAlgebra)
    fun A ↦ isNilpotentEndomorphism_mapEndAlgebra_obj F A.property

/-- The functor induced by `F` acts on underlying objects by `F`. -/
@[simp]
theorem map_comp_forget (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    map F ⋙ forget D = forget C ⋙ F :=
  rfl

instance (F : C ⥤ D) [F.Additive] : (map F).Additive :=
  have : (map F ⋙ forget D).Additive := by
    rw [map_comp_forget]
    infer_instance
  Functor.additive_of_comp_faithful _ (forget D)

variable (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- The functors `x ↦ (x, 0)` are compatible with the functor induced by `F`. -/
@[expose, simps!]
def zeroSectionCompMapIso : zeroSection C ⋙ map F ≅ F ⋙ zeroSection D :=
  -- The pairs `(F x, F 0)` and `(F x, 0)` have carrier `F x` by definition, so the two conditions
  -- are equations between morphisms of `D`.
  NatIso.ofComponents (fun x ↦ ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk
    (Iso.refl (F.obj x)) (comp_zero.trans ((Category.comp_id _).trans (F.map_zero x x)).symm)))
    fun _ ↦ (forget D).map_injective ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {F}

/-- Isomorphic functors induce isomorphic functors on nilpotent pairs. -/
@[expose, simps!]
def mapIso {G : C ⥤ D} [G.PreservesZeroMorphisms] (e : F ≅ G) : map F ≅ map G :=
  -- On carriers and on underlying morphisms `map F` is `F` by definition, so the two conditions are
  -- naturality squares of `e`.
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _
    (Endofunctor.Algebra.isoMk (e.app A.obj.a) (e.hom.naturality A.obj.str).symm))
    fun f ↦ (forget D).map_injective (e.hom.naturality f.hom.f)

variable (C) in
/-- The identity functor induces the identity on nilpotent pairs. -/
@[expose, simps!]
def mapId : map (𝟭 C) ≅ 𝟭 (NilpotentPair C) :=
  -- Both functors send `(x, θ)` to `(x, θ)` by definition.
  Iso.refl _

variable (F) in
/-- A composite of functors induces the composite of the functors on nilpotent pairs. -/
@[expose, simps!]
def mapComp (G : D ⥤ K) [G.PreservesZeroMorphisms] : map (F ⋙ G) ≅ map F ⋙ map G :=
  -- Both functors send `(x, θ)` to `(G (F x), G (F θ))` by definition.
  Iso.refl _

end Map

end NilpotentPair

end TauCeti
