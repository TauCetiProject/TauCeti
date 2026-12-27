/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import TauCeti.Condensed.Solid.Free

/-!
# Free solid modules on finite disjoint unions

The functor `S ↦ R[S]^solid` from profinite sets to condensed `R`-modules preserves finite
coproducts. In terms of the description of `R[S]^solid` as the `R`-valued measures on `S`, a
measure on a finite disjoint union is the same as a family of measures on the pieces: restriction
to a piece is composition with the extension of a locally constant function by zero.

## Main results

* `TauCeti.preservesFiniteCoproducts_profiniteSolid`: `Condensed.profiniteSolid R` preserves
  finite coproducts.
-/

public section

universe u

open CategoryTheory Limits Opposite Condensed

namespace TauCeti

variable (R : Type (u + 1)) [Ring R]

section

variable {α : Type} [Finite α] (X : α → Profinite.{u})

/-- Extension by zero of a locally constant function on one piece of a finite disjoint union. -/
private noncomputable def extendByZero [DecidableEq α] (a : α) :
    LocallyConstant (X a) ℤ →+ LocallyConstant (CompHausLike.finiteCoproduct X) ℤ where
  toFun φ := ⟨fun x ↦ Pi.single (M := fun b ↦ X b → ℤ) a φ x.1 x.2,
    (IsLocallyConstant.iff_continuous _).2 <| continuous_sigma fun b ↦ by
      obtain rfl | h := eq_or_ne b a
      · simpa using φ.continuous
      · simpa [Pi.single_eq_of_ne h] using continuous_const⟩
  map_zero' := by
    ext ⟨b, x⟩
    exact congrFun (congrFun (Pi.single_zero (M := fun b ↦ X b → ℤ) a) b) x
  map_add' φ ψ := by
    ext ⟨b, x⟩
    exact congrFun (congrFun (Pi.single_add (f := fun b ↦ X b → ℤ) a φ ψ) b) x

private theorem comap_extendByZero_self [DecidableEq α] (a : α) (φ : LocallyConstant (X a) ℤ) :
    LocallyConstant.comapAddMonoidHom (CompHausLike.finiteCoproduct.ι X a).hom.hom
      (extendByZero X a φ) = φ := by
  ext x
  exact congrFun (Pi.single_eq_same (M := fun b ↦ X b → ℤ) a φ) x

private theorem comap_extendByZero_of_ne [DecidableEq α] {a b : α} (h : b ≠ a)
    (φ : LocallyConstant (X a) ℤ) :
    LocallyConstant.comapAddMonoidHom (CompHausLike.finiteCoproduct.ι X b).hom.hom
      (extendByZero X a φ) = 0 := by
  ext x
  exact congrFun (Pi.single_eq_of_ne (M := fun b ↦ X b → ℤ) h φ) x

private theorem sum_extendByZero_comap [DecidableEq α] [Fintype α]
    (φ : LocallyConstant (CompHausLike.finiteCoproduct X) ℤ) :
    ∑ a, extendByZero X a
      (LocallyConstant.comapAddMonoidHom (CompHausLike.finiteCoproduct.ι X a).hom.hom φ) = φ := by
  ext ⟨b, x⟩
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single b]
  · exact congrFun (Pi.single_eq_same (M := fun b ↦ X b → ℤ) b _) x
  · exact fun a _ h ↦ congrFun (Pi.single_eq_of_ne (M := fun b ↦ X b → ℤ) h.symm _) x
  · simp

/-- Restriction of measures on a finite disjoint union to one piece. -/
private noncomputable def restrictPiece [DecidableEq α] (a : α) :
    locallyConstantIntDual R (CompHausLike.finiteCoproduct X) ⟶ locallyConstantIntDual R (X a) :=
  ObjectProperty.homMk
    { app T := ModuleCat.ofHom
        { toFun μ := (μ : LocallyConstant (CompHausLike.finiteCoproduct X) ℤ →+
              LocallyConstant T.unop R).comp (extendByZero X a)
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      naturality _ _ _ := rfl }

/-- Pushing a measure forward from one piece and restricting to a piece pairs it with the
pullback of the extension by zero. -/
private theorem map_comp_restrictPiece_apply [DecidableEq α] (a b : α) (T : CompHaus.{u}ᵒᵖ)
    (μ : LocallyConstant (X b) ℤ →+ LocallyConstant T.unop R) (φ : LocallyConstant (X a) ℤ) :
    (show LocallyConstant (X a) ℤ →+ LocallyConstant T.unop R from
      (locallyConstantIntDualMap R (CompHausLike.finiteCoproduct.ι X b) ≫
        restrictPiece R X a).hom.app T μ) φ =
      μ (LocallyConstant.comapAddMonoidHom (CompHausLike.finiteCoproduct.ι X b).hom.hom
        (extendByZero X a φ)) := by
  exact congrArg (fun f ↦ (show LocallyConstant (CompHausLike.finiteCoproduct X) ℤ →+
      LocallyConstant T.unop R from f) (extendByZero X a φ))
    (locallyConstantIntDualMap_hom_app_apply (CompHausLike.finiteCoproduct.ι X b) T μ)

/-- Measures on a finite disjoint union form the coproduct of the measures on the pieces. -/
private noncomputable def isColimitCofanLocallyConstantIntDual :
    IsColimit (Cofan.mk (locallyConstantIntDual R (CompHausLike.finiteCoproduct X)) fun a ↦
      locallyConstantIntDualMap R (CompHausLike.finiteCoproduct.ι X a)) := by
  classical
  have := Fintype.ofFinite α
  have self (a : α) : locallyConstantIntDualMap R (CompHausLike.finiteCoproduct.ι X a) ≫
      restrictPiece R X a = 𝟙 _ := by
    ext T μ : 4
    exact AddMonoidHom.ext fun φ ↦ (map_comp_restrictPiece_apply R X a a T μ φ).trans
      (congrArg _ (comap_extendByZero_self X a φ))
  have ne {a b : α} (h : b ≠ a) :
      locallyConstantIntDualMap R (CompHausLike.finiteCoproduct.ι X b) ≫
        restrictPiece R X a = 0 := by
    ext T μ : 4
    exact AddMonoidHom.ext fun φ ↦ (map_comp_restrictPiece_apply R X a b T μ φ).trans
      ((congrArg _ (comap_extendByZero_of_ne X h φ)).trans (map_zero _))
  have total : ∑ a, restrictPiece R X a ≫
      locallyConstantIntDualMap R (CompHausLike.finiteCoproduct.ι X a) = 𝟙 _ := by
    ext T μ : 4
    refine AddMonoidHom.ext fun φ ↦ ?_
    let ev : (locallyConstantIntDual R (CompHausLike.finiteCoproduct X) ⟶
        locallyConstantIntDual R (CompHausLike.finiteCoproduct X)) →+
        LocallyConstant T.unop R :=
      AddMonoidHom.mk' (fun g ↦ (show LocallyConstant (CompHausLike.finiteCoproduct X) ℤ →+
        LocallyConstant T.unop R from g.hom.app T μ) φ) fun _ _ ↦ rfl
    change ev (∑ a, _) = (show LocallyConstant (CompHausLike.finiteCoproduct X) ℤ →+
      LocallyConstant T.unop R from μ) φ
    rw [map_sum]
    conv_rhs => rw [← sum_extendByZero_comap X φ, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact congrArg (fun f ↦ (show LocallyConstant (CompHausLike.finiteCoproduct X) ℤ →+
        LocallyConstant T.unop R from f) φ)
      (locallyConstantIntDualMap_hom_app_apply (CompHausLike.finiteCoproduct.ι X a) T
        ((restrictPiece R X a).hom.app T μ))
  refine Cofan.IsColimit.mk _ (fun s ↦ ∑ a, restrictPiece R X a ≫ s.inj a) (fun s b ↦ ?_)
    fun s m hm ↦ ?_
  · change locallyConstantIntDualMap R (CompHausLike.finiteCoproduct.ι X b) ≫
      ∑ a, restrictPiece R X a ≫ s.inj a = s.inj b
    rw [Preadditive.comp_sum, Finset.sum_eq_single b]
    · rw [← Category.assoc, self, Category.id_comp]
    · exact fun a _ h ↦ by rw [← Category.assoc, ne h.symm, zero_comp]
    · simp
  · calc m = (∑ a, restrictPiece R X a ≫
          locallyConstantIntDualMap R (CompHausLike.finiteCoproduct.ι X a)) ≫ m := by
          rw [total]
          exact (Category.id_comp m).symm
      _ = ∑ a, restrictPiece R X a ≫ s.inj a := by
          rw [Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun a _ ↦
            (Category.assoc _ _ _).trans (congrArg _ (hm a))

end

/-- The measures on a profinite set, as a functor of the profinite set. -/
private noncomputable def locallyConstantIntDualFunctor : Profinite.{u} ⥤ CondensedMod.{u} R where
  obj S := locallyConstantIntDual R S
  map f := locallyConstantIntDualMap R f
  map_id S := locallyConstantIntDualMap_id R S
  map_comp f g := locallyConstantIntDualMap_comp f g

/-- **Free solid modules on finite disjoint unions**: `S ↦ R[S]^solid` preserves finite
coproducts. -/
instance preservesFiniteCoproducts_profiniteSolid :
    PreservesFiniteCoproducts (profiniteSolid.{u} R) := by
  have : PreservesFiniteCoproducts (locallyConstantIntDualFunctor.{u} R) := by
    refine ⟨fun n ↦ ⟨fun {K} ↦ ?_⟩⟩
    let X : Fin n → Profinite.{u} := K.obj ∘ Discrete.mk
    have : PreservesColimit (Discrete.functor (K.obj ∘ Discrete.mk))
        (locallyConstantIntDualFunctor.{u} R) :=
      preservesColimit_of_preserves_colimit_cocone (CompHausLike.finiteCoproduct.isColimit X)
        ((isColimitMapCoconeCofanMkEquiv _ _ _).symm
          (isColimitCofanLocallyConstantIntDual R X))
    exact preservesColimit_of_iso_diagram _
      Discrete.natIsoFunctor.symm
  have e : locallyConstantIntDualFunctor.{u} R ≅ profiniteSolid.{u} R :=
    (NatIso.ofComponents (fun S ↦ profiniteSolidIsoLocallyConstantIntDual R S) fun f ↦
      profiniteSolidIsoLocallyConstantIntDual_hom_naturality R f).symm
  exact ⟨fun _ ↦ preservesColimitsOfShape_of_natIso e⟩

end TauCeti
