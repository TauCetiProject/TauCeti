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
computed in `TauCeti.groupoidMass_nilpotentPair`.

## Main definitions

* `TauCeti.isNilpotentEndomorphism C`: the property of a pair `(x, θ)` that `θ` is nilpotent.
* `TauCeti.NilpotentPair C`: the category of nilpotent pairs.
* `TauCeti.NilpotentPair.mk`, `TauCeti.NilpotentPair.isoMk`, `TauCeti.NilpotentPair.forget`: the
  nilpotent pair of an object and a nilpotent endomorphism, the isomorphism of nilpotent pairs given
  by a conjugating isomorphism, and the functor forgetting the endomorphism.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. (2) 183 (2016), §2.2.
-/

public section

open CategoryTheory

universe v u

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

end NilpotentPair

end TauCeti
