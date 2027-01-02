/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import TauCeti.CategoryTheory.Aut.Conjugation
import TauCeti.CategoryTheory.Endomorphism.Power.Basic

/-!
# Algebras of the identity functor: objects with an endomorphism

An algebra of the identity functor `𝟭 C` is a pair `(x, θ)` of an object `x` of `C` and an
endomorphism `θ` of `x`, and a morphism `(x, θ) ⟶ (y, θ')` is an arrow `f : x ⟶ y` intertwining
the endomorphisms, `θ ≫ f = f ≫ θ'`. This file describes the isomorphisms of such pairs through
conjugation: an isomorphism `e : x ≅ y` conjugating `θ` into `θ'` is an isomorphism of pairs
(`CategoryTheory.Endofunctor.Algebra.ofEndIsoMk`), every isomorphism of pairs conjugates one
endomorphism into the other (`CategoryTheory.Endofunctor.Algebra.carrierIso_conj_endOf_str`),
and the automorphisms of `(x, θ)` form the stabilizer of `θ` for the conjugation action
`CategoryTheory.Aut.conjMulAction` of `Aut x` on `End x`
(`CategoryTheory.Endofunctor.Algebra.autOfEndMulEquivStabilizer`). A functor `F : C ⥤ D` induces the
functor `(x, θ) ↦ (F x, F θ)` on pairs (`CategoryTheory.Functor.mapEndAlgebra`).

## Main definitions

* `CategoryTheory.Endofunctor.Algebra.ofEnd x θ`: the pair `(x, θ)`.
* `CategoryTheory.Endofunctor.Algebra.ofEndIsoMk`: the isomorphism of pairs given by an
  isomorphism conjugating the endomorphisms.
* `CategoryTheory.Endofunctor.Algebra.carrierIso`: the isomorphism of carriers underlying an
  isomorphism of algebras.
* `CategoryTheory.Endofunctor.Algebra.autOfEndMulEquivStabilizer`: the automorphisms of `(x, θ)`
  are the stabilizer of `θ` under conjugation.
* `CategoryTheory.Functor.mapEndAlgebra`: the functor on pairs induced by a functor, with the
  isomorphisms `CategoryTheory.Functor.mapEndAlgebraIso`, `CategoryTheory.Functor.mapEndAlgebraId`
  and `CategoryTheory.Functor.mapEndAlgebraComp` expressing that it is functorial.

## Main results

* `CategoryTheory.Endofunctor.Algebra.carrierIso_conj_endOf_str`,
  `CategoryTheory.Endofunctor.Algebra.carrierIso_conj`: an isomorphism of pairs conjugates one
  endomorphism into the other.
* `CategoryTheory.Endofunctor.Algebra.f_comp_endOf_str_pow_asHom`: a morphism of pairs intertwines
  the powers of the endomorphisms.
-/

public section

universe v v' v'' u u' u''

namespace CategoryTheory.Endofunctor.Algebra

variable {C : Type u} [Category.{v} C]

/-- The pair `(x, θ)` of an object and an endomorphism, as an algebra of the identity functor. It
is reducible, so that the carrier of `ofEnd x θ` is `x` up to reducible unfolding. -/
@[simps]
abbrev ofEnd (x : C) (θ : End x) : Algebra (𝟭 C) where
  a := x
  str := θ.asHom

/-- Every algebra of the identity functor is the pair of its carrier and its structure map. -/
@[simp]
theorem ofEnd_eta (A : Algebra (𝟭 C)) : ofEnd A.a (End.of A.str) = A :=
  rfl

/-- A morphism of pairs `(x, θ) ⟶ (y, θ')` intertwines `θ ^ n` and `θ' ^ n`. -/
theorem f_comp_endOf_str_pow_asHom {A B : Algebra (𝟭 C)} (f : A ⟶ B) (n : ℕ) :
    f.f ≫ (End.of B.str ^ n).asHom = (End.of A.str ^ n).asHom ≫ f.f :=
  End.pow_asHom_comm_of_comp_eq _ _ (by simpa only [Functor.id_map] using f.h) n

/-- An isomorphism `e : x ≅ y` conjugating `θ` into `θ'` is an isomorphism of pairs
`(x, θ) ≅ (y, θ')`. -/
def ofEndIsoMk {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (h : e.conj θ = θ') :
    ofEnd x θ ≅ ofEnd y θ' :=
  isoMk e (by subst h; simp [Iso.conj_apply_asHom])

/-- The forward map of `CategoryTheory.Endofunctor.Algebra.ofEndIsoMk e h` is `e.hom`. -/
@[simp]
theorem ofEndIsoMk_hom_f {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (h : e.conj θ = θ') :
    (ofEndIsoMk e h).hom.f = e.hom :=
  (rfl)

/-- The inverse map of `CategoryTheory.Endofunctor.Algebra.ofEndIsoMk e h` is `e.inv`. -/
@[simp]
theorem ofEndIsoMk_inv_f {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (h : e.conj θ = θ') :
    (ofEndIsoMk e h).inv.f = e.inv :=
  (rfl)

/-- The isomorphism of carriers underlying an isomorphism of algebras, the image of the
isomorphism under `CategoryTheory.Endofunctor.Algebra.forget`, stated between the carriers `A.a` and
`B.a` (as Mathlib's `CategoryTheory.Comma.leftIso` is for comma categories). -/
def carrierIso {F : C ⥤ C} {A B : Algebra F} (e : A ≅ B) : A.a ≅ B.a :=
  (forget F).mapIso e

/-- The forward map of `CategoryTheory.Endofunctor.Algebra.carrierIso e` is `e.hom.f`. -/
@[simp]
theorem carrierIso_hom {F : C ⥤ C} {A B : Algebra F} (e : A ≅ B) :
    (carrierIso e).hom = e.hom.f :=
  (rfl)

/-- The inverse map of `CategoryTheory.Endofunctor.Algebra.carrierIso e` is `e.inv.f`. -/
@[simp]
theorem carrierIso_inv {F : C ⥤ C} {A B : Algebra F} (e : A ≅ B) :
    (carrierIso e).inv = e.inv.f :=
  (rfl)

/-- An isomorphism of pairs conjugates one endomorphism into the other. -/
theorem carrierIso_conj_endOf_str {A B : Algebra (𝟭 C)} (e : A ≅ B) :
    (carrierIso e).conj (End.of A.str) = End.of B.str := by
  ext
  rw [Iso.conj_apply_asHom, Iso.inv_comp_eq, carrierIso_hom]
  simpa using e.hom.h.symm

/-- An isomorphism of pairs `(x, θ) ≅ (y, θ')` conjugates `θ` into `θ'`. -/
theorem carrierIso_conj {x y : C} {θ : End x} {θ' : End y} (e : ofEnd x θ ≅ ofEnd y θ') :
    (carrierIso e).conj θ = θ' :=
  carrierIso_conj_endOf_str e

attribute [local instance] Aut.conjMulAction

/-- The automorphisms of a pair `(x, θ)` are the automorphisms of `x` commuting with `θ`: the
stabilizer of `θ` for the conjugation action of `Aut x` on `End x`. -/
def autOfEndMulEquivStabilizer (x : C) (θ : End x) :
    Aut (ofEnd x θ) ≃* MulAction.stabilizer (Aut x) θ where
  toFun a := ⟨.of (carrierIso a.asIso),
    Aut.mem_stabilizer_conj_iff.mpr (by simpa using a.asIso.hom.h.symm)⟩
  invFun e := .of (ofEndIsoMk e.val.asIso
    ((Aut.conj_smul_def _ _).symm.trans (MulAction.mem_stabilizer_iff.mp e.property)))
  left_inv a := by ext; simp
  right_inv e := by ext; simp
  map_mul' a b := by ext; simp

/-- An automorphism of `(x, θ)` is sent to its isomorphism of carriers. -/
@[simp]
theorem autOfEndMulEquivStabilizer_apply_coe_asIso (x : C) (θ : End x) (a : Aut (ofEnd x θ)) :
    (autOfEndMulEquivStabilizer x θ a : Aut x).asIso = carrierIso a.asIso :=
  (rfl)

/-- An automorphism of `x` stabilizing `θ` is sent to the isomorphism of pairs it induces. -/
@[simp]
theorem autOfEndMulEquivStabilizer_symm_apply_asIso (x : C) (θ : End x)
    (e : MulAction.stabilizer (Aut x) θ) :
    ((autOfEndMulEquivStabilizer x θ).symm e).asIso =
      ofEndIsoMk e.val.asIso
        ((Aut.conj_smul_def _ _).symm.trans (MulAction.mem_stabilizer_iff.mp e.property)) :=
  (rfl)

end CategoryTheory.Endofunctor.Algebra

namespace CategoryTheory.Functor

open Endofunctor

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- **The functor on pairs induced by a functor** `F : C ⥤ D`: it sends an object `x` with an
endomorphism `θ` to `F.obj x` with the endomorphism `F.map θ`. -/
@[expose, simps]
def mapEndAlgebra (F : C ⥤ D) : Algebra (𝟭 C) ⥤ Algebra (𝟭 D) where
  obj A := { a := F.obj A.a, str := F.map A.str }
  map f :=
    { f := F.map f.f
      h := by simpa only [id_map, F.map_comp] using congrArg F.map f.h }

/-- The endomorphism of the image of a pair is the image of the endomorphism under the monoid
homomorphism `F.mapEnd`. -/
theorem endOf_mapEndAlgebra_obj_str (F : C ⥤ D) (A : Algebra (𝟭 C)) :
    End.of (F.mapEndAlgebra.obj A).str = F.mapEnd A.a (End.of A.str) :=
  rfl

/-- The functor on pairs induced by `F` acts on carriers by `F`. -/
@[simp]
theorem mapEndAlgebra_comp_forget (F : C ⥤ D) :
    F.mapEndAlgebra ⋙ Algebra.forget (𝟭 D) = Algebra.forget (𝟭 C) ⋙ F :=
  rfl

/-- Isomorphic functors induce isomorphic functors on pairs. -/
@[expose, simps!]
def mapEndAlgebraIso {F G : C ⥤ D} (e : F ≅ G) : F.mapEndAlgebra ≅ G.mapEndAlgebra :=
  -- On carriers and on underlying morphisms `F.mapEndAlgebra` is `F` by definition, so the two
  -- conditions are naturality squares of `e`.
  NatIso.ofComponents (fun A ↦ Algebra.isoMk (e.app A.a) (e.hom.naturality A.str).symm)
    fun f ↦ Algebra.Hom.ext (e.hom.naturality f.f)

variable (C) in
/-- The identity functor induces the identity on pairs. -/
@[expose, simps!]
def mapEndAlgebraId : (𝟭 C).mapEndAlgebra ≅ 𝟭 (Algebra (𝟭 C)) :=
  -- Both functors send `(x, θ)` to `(x, θ)` by definition.
  Iso.refl _

/-- A composite of functors induces the composite of the functors on pairs. -/
@[expose, simps!]
def mapEndAlgebraComp {K : Type u''} [Category.{v''} K] (F : C ⥤ D) (G : D ⥤ K) :
    (F ⋙ G).mapEndAlgebra ≅ F.mapEndAlgebra ⋙ G.mapEndAlgebra :=
  -- Both functors send `(x, θ)` to `(G (F x), G (F θ))` by definition.
  Iso.refl _

end CategoryTheory.Functor
