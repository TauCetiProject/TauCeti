/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.IsGerbe
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
public import TauCeti.CategoryTheory.Sites.Descent.SigmaOver

/-!
# The projection of the extension of a gerbe on a slice is a relative gerbe

Let `F` be a pseudofunctor on `LocallyDiscrete (Over S)ᵒᵖ` and `sigmaOver F` its extension to `C`,
whose fibre over `T` consists of a morphism `a : T ⟶ S` and an object of `F` over `Over.mk a`. The
projection `(a, x) ↦ a` is a strong transformation from `sigmaOver F` to the discrete pseudofunctor
of the presheaf represented by `S` (`CategoryTheory.Pseudofunctor.sigmaOver.fst`).

For a Grothendieck topology `J` on `C`, if `F` is a gerbe for the induced topology `J.over S`, then
this projection is a relative gerbe for `J`
(`CategoryTheory.Pseudofunctor.sigmaOver.isRelativeGerbe_fst`). For instance the classifying stack
of a group scheme over `S` is a gerbe over `S`. More generally it is enough that `F` has objects
locally and that any two of its objects over the same base are locally isomorphic
(`CategoryTheory.Pseudofunctor.sigmaOver.isRelativeGerbe_fst_of_exists_covering`).
-/

public section

universe v u' u

namespace CategoryTheory.Pseudofunctor.sigmaOver

open Opposite Bicategory
open scoped StrongTrans

variable {C : Type u} [Category.{v} C] {S : C} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, u'})
  {J : GrothendieckTopology C}

/-- If `F` has objects locally and any two of its objects over the same base are locally isomorphic,
for the topology induced by `J` on `Over S`, then the projection from `sigmaOver F` to the discrete
pseudofunctor of the presheaf represented by `S` is a relative gerbe for `J`. Neither descent for
`F` nor groupoid fibres are needed. -/
theorem isRelativeGerbe_fst_of_exists_covering
    (hne : ∀ X : Over S, ∃ R ∈ J.over S X, ∀ ⦃Y : Over S⦄ (f : Y ⟶ X), R f →
      Nonempty (F.obj (.mk (op Y))))
    (hiso : ∀ {X : Over S} (x y : F.obj (.mk (op X))), ∃ R ∈ J.over S X,
      ∀ ⦃Y : Over S⦄ (f : Y ⟶ X), R f →
        Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y)) :
    StrongTrans.IsRelativeGerbe (fst F) J where
  exists_covering_lift {U} y := by
    -- `F` has objects over the members of a covering of `y : U ⟶ S`.
    obtain ⟨R, hR, h⟩ := hne (Over.mk (ofPresheaf.objEquiv (op U) y))
    refine ⟨Sieve.overEquiv _ R, (J.mem_over_iff R).1 hR, fun V f hf ↦ ?_⟩
    obtain ⟨x⟩ := h _ ((Sieve.overEquiv_iff _ _).1 hf)
    exact ⟨⟨_, x⟩, ⟨ofPresheaf.isoMk (X := op V) (objEquiv_fst_app_toFunctor_obj F _)⟩⟩
  exists_covering_liftIso {U x x'} b := by
    obtain ⟨a, x⟩ := x
    obtain ⟨a', x'⟩ := x'
    -- The isomorphism `b` is an equality `a = a'`.
    obtain rfl : a = a' := (objEquiv_fst_app_toFunctor_obj F _).symm.trans
      ((ofPresheaf.eq_of_hom (X := op U) b.hom).trans (objEquiv_fst_app_toFunctor_obj F _))
    obtain ⟨R, hR, h⟩ := hiso x x'
    refine ⟨Sieve.overEquiv _ R, (J.mem_over_iff R).1 hR, fun V f hf ↦ ?_⟩
    obtain ⟨e⟩ := h _ ((Sieve.overEquiv_iff _ _).1 hf)
    -- The pullbacks of the two objects lie over `f ≫ a`. The two sides of the condition are
    -- morphisms of a discrete category.
    exact ⟨(ι F (f ≫ a)).mapIso e, Subsingleton.elim _ _⟩

/-- **The extension of a gerbe on a slice.** If `F` is a gerbe on `Over S` for the topology induced
by `J`, then the projection from `sigmaOver F` to the discrete pseudofunctor of the presheaf
represented by `S` is a relative gerbe for `J`. -/
instance isRelativeGerbe_fst [F.IsGerbe (J.over S)] : StrongTrans.IsRelativeGerbe (fst F) J :=
  isRelativeGerbe_fst_of_exists_covering F (IsGerbe.exists_covering_nonempty (J := J.over S))
    (IsGerbe.exists_covering_iso (J := J.over S))

end CategoryTheory.Pseudofunctor.sigmaOver
