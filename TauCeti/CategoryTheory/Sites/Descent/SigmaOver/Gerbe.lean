/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.SigmaOver
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import TauCeti.CategoryTheory.Sites.Descent.IsGerbe
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

/-!
# The projection of the extension of a gerbe on a slice is a relative gerbe

Let `F` be a pseudofunctor on `LocallyDiscrete (Over S)ᵒᵖ` and `sigmaOver F` its extension to `C`,
whose fibre over `T` consists of a morphism `a : T ⟶ S` and an object of `F` over `Over.mk a`. The
projection `(a, x) ↦ a` is a strong transformation from `sigmaOver F` to the discrete pseudofunctor
of the presheaf represented by `S` (`CategoryTheory.Pseudofunctor.sigmaOver.fst`).

For a Grothendieck topology `J` on `C`, if `F` is a gerbe for the induced topology `J.over S`, then
this projection is a relative gerbe for `J`
(`CategoryTheory.Pseudofunctor.sigmaOver.isRelativeGerbe_fst`). For instance the classifying stack
of a group scheme over `S` is a gerbe over `S`.
-/

public section

universe v u' u

namespace CategoryTheory.Pseudofunctor.sigmaOver

open Opposite Bicategory
open scoped StrongTrans

variable {C : Type u} [Category.{v} C] {S : C} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, max v u'})

/-- The projection from `sigmaOver F` to the discrete pseudofunctor of the presheaf represented by
`S`: over `T`, it sends a pair of a morphism `a : T ⟶ S` and an object of `F` over `Over.mk a` to
`a`. -/
noncomputable def fst : sigmaOver F ⟶ ofPresheaf.{u'} (yoneda.obj S) where
  app T :=
    let p : Obj F T.as.unop ⥤ (ofPresheaf.{u'} (yoneda.obj S)).obj T :=
      { obj x := (ofPresheaf.objEquiv T.as).symm x.base
        map φ := ofPresheaf.homMk (X := T.as) (Hom.base_eq φ)
        map_id _ := Subsingleton.elim _ _
        map_comp _ _ := Subsingleton.elim _ _ }
    p.toCatHom
  -- Both composites send `(a, x)` to `g ≫ a`; the coherence conditions hold because the fibres of
  -- the target are discrete.
  naturality g := Cat.Hom.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ Subsingleton.elim _ _))
  naturality_naturality _ := by ext; exact Subsingleton.elim _ _
  naturality_id _ := by ext; exact Subsingleton.elim _ _
  naturality_comp _ _ := by ext; exact Subsingleton.elim _ _

/-- The projection sends `(a, x)` to `a`. -/
@[simp]
lemma objEquiv_fst_app_toFunctor_obj {T : Cᵒᵖ} (x : (sigmaOver F).obj (.mk T)) :
    ofPresheaf.objEquiv (P := yoneda.obj S) T (((fst F).app (.mk T)).toFunctor.obj x) =
      Obj.base x :=
  (rfl)

variable {J : GrothendieckTopology C}

/-- **The extension of a gerbe on a slice.** If `F` is a gerbe on `Over S` for the topology induced
by `J`, then the projection from `sigmaOver F` to the discrete pseudofunctor of the presheaf
represented by `S` is a relative gerbe for `J`. -/
theorem isRelativeGerbe_fst [F.IsGerbe (J.over S)] : StrongTrans.IsRelativeGerbe (fst F) J where
  exists_covering_lift {U} y := by
    -- `F` has objects over the members of a covering of `y : U ⟶ S`.
    obtain ⟨R, hR, h⟩ := IsGerbe.exists_covering_nonempty (F := F) (J := J.over S)
      (Over.mk (ofPresheaf.objEquiv (op U) y))
    refine ⟨Sieve.overEquiv _ R, (J.mem_over_iff R).1 hR, fun V f hf ↦ ?_⟩
    obtain ⟨x⟩ := h _ ((Sieve.overEquiv_iff _ _).1 hf)
    exact ⟨⟨_, x⟩, ⟨ofPresheaf.isoMk (X := op V) rfl⟩⟩
  exists_covering_liftIso {U x x'} b := by
    obtain ⟨a, x⟩ := x
    obtain ⟨a', x'⟩ := x'
    -- The isomorphism `b` is an equality `a = a'`.
    obtain rfl : a = a' := (objEquiv_fst_app_toFunctor_obj F _).symm.trans
      ((ofPresheaf.eq_of_hom (X := op U) b.hom).trans (objEquiv_fst_app_toFunctor_obj F _))
    obtain ⟨R, hR, h⟩ := IsGerbe.exists_covering_iso (F := F) (J := J.over S) x x'
    refine ⟨Sieve.overEquiv _ R, (J.mem_over_iff R).1 hR, fun V f hf ↦ ?_⟩
    obtain ⟨e⟩ := h _ ((Sieve.overEquiv_iff _ _).1 hf)
    -- The pullbacks of the two objects lie over `f ≫ a`. The two sides of the condition are
    -- morphisms of a discrete category.
    exact ⟨(ι F (f ≫ a)).mapIso e, Subsingleton.elim _ _⟩

end CategoryTheory.Pseudofunctor.sigmaOver
