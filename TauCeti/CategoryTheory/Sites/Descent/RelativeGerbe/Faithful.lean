/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.IsGerbe
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

/-!
# Faithful relative gerbes, and gerbes over the terminal pseudofunctor

Let `η : F ⟶ G` be a strong transformation of prestacks for a topology `J`. If `η` is locally full
and locally faithful, it is fully faithful on fibres: the local lifts of a morphism `η M ⟶ η N` are
unique, so they glue. A relative gerbe is locally full, since the isomorphisms `η M ≅ η N` lift
locally. So a relative gerbe from a stack to a prestack in groupoids which is faithful on fibres is
an equivalence on fibres: a relative gerbe is an equivalence exactly when its relative
automorphisms are trivial.

The second result compares the two notions of gerbe: a stack in groupoids `F` is a gerbe
(`Pseudofunctor.IsGerbe`) exactly when the transformation from `F` to the terminal pseudofunctor is
a relative gerbe.

## Main results

* `CategoryTheory.Pseudofunctor.StrongTrans.full_of_isLocallyFull`,
  `CategoryTheory.Pseudofunctor.StrongTrans.faithful_of_isLocallyFaithful`: locally fully faithful
  transformations of prestacks are fully faithful on fibres.
* `CategoryTheory.Pseudofunctor.StrongTrans.isEquivalence_of_isRelativeGerbe`: a locally faithful
  relative gerbe from a stack to a prestack in groupoids is an equivalence on fibres.
* `CategoryTheory.Pseudofunctor.isRelativeGerbe_terminal_lift_iff`: a stack in groupoids is a
  gerbe exactly when it is a relative gerbe over the terminal pseudofunctor.

## References

* [Stacks Project, Section 8.11](https://stacks.math.columbia.edu/tag/06NY)
-/

public section

open CategoryTheory Opposite Bicategory

universe v' u' v u

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

namespace StrongTrans

variable (η : StrongTrans F G) (J : GrothendieckTopology C)

/-- A locally faithful strong transformation out of a prestack is faithful on fibres. -/
theorem faithful_of_isLocallyFaithful [η.IsLocallyFaithful J] [F.IsPrestack J] (U : C) :
    (η.app (.mk (op U))).toFunctor.Faithful where
  map_injective {_ _ y y'} h := by
    obtain ⟨R, hR, hR'⟩ := IsLocallyFaithful.exists_covering_map_eq (η := η) (J := J) y y' h
    exact IsPrestack.hom_ext hR hR'

/-- A locally fully faithful strong transformation of prestacks is full on fibres: the local lifts
of a morphism `η M ⟶ η N` glue. -/
theorem full_of_isLocallyFull [η.IsLocallyFull J] [η.IsLocallyFaithful J] [F.IsPrestack J]
    [G.IsPrestack J] (U : C) : (η.app (.mk (op U))).toFunctor.Full where
  map_surjective {M N} z := by
    have (a : LocallyDiscrete Cᵒᵖ) : ((StrongTrans.id F).app a).toFunctor.IsEquivalence :=
      Functor.isEquivalence_refl
    -- The lift is the extension of the identity of `F` along `η`, and extending `η` along the
    -- identity of `F` is applying `η`.
    exact ⟨η.liftHom J (StrongTrans.id F) z,
      ((StrongTrans.id F).liftHom_map J η _).symm.trans
        (liftHom_liftHom η J (StrongTrans.id F) z)⟩

/-- A relative gerbe to a pseudofunctor with groupoid fibres is locally full. -/
instance isLocallyFull_of_isRelativeGerbe [η.IsRelativeGerbe J]
    [∀ U : C, IsGroupoid (G.obj (.mk (op U)))] : η.IsLocallyFull J where
  exists_covering_lift {U M N} z := by
    obtain ⟨R, hR, h⟩ := exists_covering_liftIso_mapPullHom η (J := J) (asIso z)
    exact ⟨R, hR, fun V f hf ↦ (h f hf).imp' Iso.hom fun _ ha ↦ ha⟩

/-- **A faithful relative gerbe is an equivalence.** A locally faithful relative gerbe from a stack
to a prestack in groupoids is an equivalence on fibres. -/
theorem isEquivalence_of_isRelativeGerbe [η.IsRelativeGerbe J] [η.IsLocallyFaithful J]
    [F.IsStack J] [G.IsPrestack J] [∀ U : C, IsGroupoid (G.obj (.mk (op U)))] (U : C) :
    (η.app (.mk (op U))).toFunctor.IsEquivalence :=
  isEquivalence_of_isLocallyEssSurj (J := J) η (fun V ↦
    have := faithful_of_isLocallyFaithful η J V
    have := full_of_isLocallyFull η J V
    .ofFullyFaithful _) U

end StrongTrans

/-- **Gerbes are the relative gerbes over the terminal pseudofunctor.** A stack in groupoids `F` is
a gerbe exactly when the strong transformation from `F` to the terminal pseudofunctor is a relative
gerbe. -/
theorem isRelativeGerbe_terminal_lift_iff (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    (J : GrothendieckTopology C) [F.IsStack J] [∀ U : C, IsGroupoid (F.obj (.mk (op U)))] :
    (TauCeti.Stack.terminal.lift F).IsRelativeGerbe J ↔ F.IsGerbe J := by
  refine ⟨fun h ↦
    { isGroupoid := inferInstance
      exists_covering_nonempty U := ?_
      exists_covering_iso x y := ?_ }, fun h ↦
    { exists_covering_lift {U} y := ?_
      exists_covering_liftIso {U x x'} b := ?_ }⟩
  · obtain ⟨R, hR, hR'⟩ := StrongTrans.IsLocallyEssSurj.exists_covering_lift
      (η := TauCeti.Stack.terminal.lift F) (J := J) (U := U) default
    exact ⟨R, hR, fun V f hf ↦ ⟨(hR' f hf).choose⟩⟩
  · obtain ⟨R, hR, hR'⟩ := StrongTrans.IsRelativeGerbe.exists_covering_liftIso
      (η := TauCeti.Stack.terminal.lift F) (J := J) (x := x) (x' := y)
      (eqToIso (Subsingleton.elim _ _))
    exact ⟨R, hR, fun V f hf ↦ ⟨(hR' f hf).choose⟩⟩
  · obtain ⟨R, hR, hR'⟩ := IsGerbe.exists_covering_nonempty (F := F) (J := J) U
    exact ⟨R, hR, fun V f hf ↦ ⟨(hR' f hf).some, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩
  · obtain ⟨R, hR, hR'⟩ := IsGerbe.exists_covering_iso (F := F) (J := J) x x'
    exact ⟨R, hR, fun V f hf ↦ ⟨(hR' f hf).some, Subsingleton.elim _ _⟩⟩

end CategoryTheory.Pseudofunctor
