/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Tilting.Perpendicular
public import TauCeti.CategoryTheory.Preadditive.Projectivization.Presentation

/-!
# Projectivization on the tilting perpendicular

For a classical tilting module `T` with contravariantly finite additive closure,
`Hom(T, -)` is fully faithful on the positive right perpendicular of `T` and
preserves short exact sequences there. Its values are finitely generated left
modules over the opposite endomorphism ring, even without Noetherianity of that ring.
The ambient exactness statement is
`CategoryTheory.ShortComplex.ShortExact.map_preadditiveCoyonedaObj_of_perp`.

## References

* Y. Miyashita, *Tilting modules of finite projective dimension*, Math. Z. 193
  (1986), 113–146, §1.
* S. Brenner and M. C. R. Butler, *Generalizations of the Bernstein–Gelfand–Ponomarev
  reflection functors*, Lecture Notes in Mathematics 832 (1980), 103–169.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Abelian CategoryTheory.ObjectProperty TauCeti

universe u

attribute [local instance] hasExt_of_enoughProjectives

variable {A : Type u} [Ring A] {T : FGModuleCat.{u} A}

variable (hfin : (additiveClosure T).IsContravariantlyFinite)

/-- The functor `Hom(T, -)` from finitely generated left `A`-modules to finitely generated
left modules over `(End T)ᵐᵒᵖ` when `add T` is contravariantly finite. -/
@[expose] noncomputable def homFunctor : FGModuleCat.{u} A ⥤ FGModuleCat.{u} (End T)ᵐᵒᵖ :=
  (ModuleCat.isFG _).lift (preadditiveCoyonedaObj T) fun X ↦ by
    obtain ⟨_, _, hp⟩ := isContravariantlyFinite_iff.mp hfin X
    exact isFG_preadditiveCoyonedaObj_obj_of_isRightApproximation hp

instance : (homFunctor hfin).Additive := by
  unfold homFunctor
  infer_instance

@[simp] theorem homFunctor_obj_obj (X : FGModuleCat.{u} A) :
    ((homFunctor hfin).obj X).obj = (preadditiveCoyonedaObj T).obj X := rfl

@[simp] theorem homFunctor_map_hom {X Y : FGModuleCat.{u} A} (f : X ⟶ Y) :
    ((homFunctor hfin).map f).hom = (preadditiveCoyonedaObj T).map f := rfl

/-- Forgetting finite generation recovers the module-valued coyoneda functor. -/
noncomputable def homFunctorCompιIso :
    homFunctor hfin ⋙ (ModuleCat.isFG _).ι ≅ preadditiveCoyonedaObj T :=
  (ModuleCat.isFG _).liftCompιIso _ _

@[simp] theorem homFunctorCompιIso_hom_app (X : FGModuleCat.{u} A) :
    (homFunctorCompιIso hfin).hom.app X = 𝟙 _ := by rfl

@[simp] theorem homFunctorCompιIso_inv_app (X : FGModuleCat.{u} A) :
    (homFunctorCompιIso hfin).inv.app X = 𝟙 _ := by rfl

variable [IsNoetherianRing A]

/-- For a tilting module the functor to finite modules over its opposite endomorphism
ring is fully faithful on the positive right perpendicular. -/
noncomputable def IsClassicalTilting.fullyFaithfulPerpendicularHomFunctor
    (hT : T.IsClassicalTilting) (hfin : (additiveClosure T).IsContravariantlyFinite) :
    ((additiveClosure T).positiveExtRightOrthogonal.{u}.ι ⋙ homFunctor hfin).FullyFaithful := by
  apply Functor.FullyFaithful.ofCompFaithful (G := (ModuleCat.isFG _).ι)
  apply Nonempty.some
  refine (Functor.FullyFaithful.nonempty_iff_map_bijective _).mpr fun X Y ↦ ?_
  have h := preadditiveCoyonedaObj_map_bijective_of_positiveExtRightOrthogonal
    (hT.exists_epi hfin) X.property Y.obj
  -- After inclusion the composite acts by coyoneda on the underlying maps by definition.
  exact ⟨fun _ _ e ↦ ObjectProperty.hom_ext _ (h.1 e), fun φ ↦ by
    obtain ⟨f, hf⟩ := h.2 φ
    exact ⟨homMk f, hf⟩⟩

end FGModuleCat
