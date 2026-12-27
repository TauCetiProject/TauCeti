/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Solid.Free
import TauCeti.Topology.LocallyConstant.Sigma

/-!
# Free solid modules on finite disjoint unions

The functor `S ↦ R[S]^solid` from profinite sets to condensed `R`-modules preserves finite
coproducts. In terms of the description of `R[S]^solid` as the `R`-valued measures on `S`, a
measure on a finite disjoint union is the same as a family of measures on the pieces: restriction
to a piece is composition with the extension of a locally constant function by zero
(`LocallyConstant.sigmaSingle`).

## Main results

* `TauCeti.preservesFiniteCoproducts_profiniteSolid`: `Condensed.profiniteSolid R` preserves
  finite coproducts.
-/

public section

universe u

open CategoryTheory Limits Condensed

namespace TauCeti

variable (R : Type (u + 1)) [Ring R]

section Precomp

variable {S S' S'' : Profinite.{u}}

/-- Composition of measures on `S` with an additive map `C(S', ℤ) → C(S, ℤ)`, as a morphism of
condensed modules which is additive in this map. -/
private noncomputable def precomp : (LocallyConstant S' ℤ →+ LocallyConstant S ℤ) →+
    (locallyConstantIntDual R S ⟶ locallyConstantIntDual R S') where
  toFun g := ObjectProperty.homMk
    { app T := ModuleCat.ofHom
        { toFun μ := (μ : LocallyConstant S ℤ →+ LocallyConstant T.unop R).comp g
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      naturality _ _ _ := rfl }
  map_zero' := by
    ext T μ : 4
    exact AddMonoidHom.comp_zero (μ : LocallyConstant S ℤ →+ LocallyConstant T.unop R)
  map_add' g g' := by
    ext T μ : 4
    exact AddMonoidHom.comp_add (μ : LocallyConstant S ℤ →+ LocallyConstant T.unop R) g g'

/-- The value of `precomp R g` at a measure `μ`. The type ascription on `μ` names the carrier of
the sections of `locallyConstantIntDual R S` over `T`, which is this type by definition. -/
private theorem precomp_hom_app_apply (g : LocallyConstant S' ℤ →+ LocallyConstant S ℤ)
    (T : CompHaus.{u}ᵒᵖ) (μ : LocallyConstant S ℤ →+ LocallyConstant T.unop R) :
    (precomp R g).hom.app T μ = μ.comp g :=
  rfl

private theorem precomp_id : precomp R (AddMonoidHom.id (LocallyConstant S ℤ)) = 𝟙 _ := by
  ext T μ : 4
  exact precomp_hom_app_apply R _ T μ

private theorem precomp_comp_precomp (g : LocallyConstant S' ℤ →+ LocallyConstant S ℤ)
    (g' : LocallyConstant S'' ℤ →+ LocallyConstant S' ℤ) :
    precomp R g ≫ precomp R g' = precomp R (g.comp g') := by
  ext T μ : 4
  exact precomp_hom_app_apply R g' T (AddMonoidHom.comp μ g)

private theorem locallyConstantIntDualMap_eq_precomp (f : S ⟶ S') :
    locallyConstantIntDualMap R f = precomp R (LocallyConstant.comapAddMonoidHom f.hom.hom) := by
  ext T μ : 4
  exact locallyConstantIntDualMap_hom_app_apply f T μ

end Precomp

section Bicone

variable {α : Type} [Finite α] [DecidableEq α] (X : α → Profinite.{u})

/-- Extension by zero from the piece `X a` of the finite coproduct in profinite sets, whose
underlying space is by definition the disjoint union `Σ a, X a`. -/
private noncomputable def extendByZero (a : α) :
    LocallyConstant (X a) ℤ →+ LocallyConstant (CompHausLike.finiteCoproduct X) ℤ :=
  LocallyConstant.sigmaSingle (X := fun a ↦ X a) a

-- In the next three lemmas, the inclusion `finiteCoproduct.ι X a` is `Sigma.mk a` by definition.
private theorem comap_comp_extendByZero_self (a : α) :
    (LocallyConstant.comapAddMonoidHom (CompHausLike.finiteCoproduct.ι X a).hom.hom).comp
      (extendByZero X a) = AddMonoidHom.id _ :=
  AddMonoidHom.ext (LocallyConstant.comap_sigmaMk_sigmaSingle_self (X := fun a ↦ X a) a)

private theorem comap_comp_extendByZero_of_ne {a b : α} (h : b ≠ a) :
    (LocallyConstant.comapAddMonoidHom (CompHausLike.finiteCoproduct.ι X b).hom.hom).comp
      (extendByZero X a) = 0 :=
  AddMonoidHom.ext (LocallyConstant.comap_sigmaMk_sigmaSingle_of_ne (X := fun a ↦ X a) h)

private theorem sum_extendByZero_comp_comap [Fintype α] :
    ∑ a, (extendByZero X a).comp (LocallyConstant.comapAddMonoidHom
      (CompHausLike.finiteCoproduct.ι X a).hom.hom) = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun φ ↦ by
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact LocallyConstant.sum_sigmaSingle_comap (X := fun a ↦ X a) φ

/-- A measure on a finite disjoint union is the sum of the pushforwards of its restrictions to the
pieces. -/
private theorem sum_precomp_extendByZero_comp_map [Fintype α] :
    ∑ a, precomp R (extendByZero X a) ≫
      locallyConstantIntDualMap R (CompHausLike.finiteCoproduct.ι X a) = 𝟙 _ := by
  have h (a : α) : precomp R (extendByZero X a) ≫
      locallyConstantIntDualMap R (CompHausLike.finiteCoproduct.ι X a) =
        precomp R ((extendByZero X a).comp
          (LocallyConstant.comapAddMonoidHom (CompHausLike.finiteCoproduct.ι X a).hom.hom)) := by
    rw [locallyConstantIntDualMap_eq_precomp]
    exact precomp_comp_precomp R _ _
  rw [Finset.sum_congr rfl fun a _ ↦ h a]
  exact (map_sum (precomp R) _ _).symm.trans
    ((congrArg _ (sum_extendByZero_comp_comap X)).trans (precomp_id R))

/-- The measures on a finite disjoint union, with the restrictions to the pieces and the
pushforwards from the pieces. -/
private noncomputable def measureBicone : Bicone fun a ↦ locallyConstantIntDual R (X a) where
  pt := locallyConstantIntDual R (CompHausLike.finiteCoproduct X)
  π a := precomp R (extendByZero X a)
  ι a := locallyConstantIntDualMap R (CompHausLike.finiteCoproduct.ι X a)
  ι_π a b := by
    rw [locallyConstantIntDualMap_eq_precomp, precomp_comp_precomp]
    split_ifs with h
    · subst h
      rw [comap_comp_extendByZero_self, precomp_id, eqToHom_refl]
    · rw [comap_comp_extendByZero_of_ne X h, map_zero]

end Bicone

private theorem preservesFiniteCoproducts_locallyConstantIntDualFunctor :
    PreservesFiniteCoproducts (locallyConstantIntDualFunctor.{u} R) := by
  refine ⟨fun n ↦ ?_⟩
  have (X : Fin n → Profinite.{u}) :
      PreservesColimit (Discrete.functor X) (locallyConstantIntDualFunctor R) :=
    preservesColimit_of_preserves_colimit_cocone (CompHausLike.finiteCoproduct.isColimit X)
      ((isColimitMapCoconeCofanMkEquiv _ _ _).symm
        ((isBilimitOfTotal (measureBicone R X)
          (sum_precomp_extendByZero_comp_map R X)).isColimit.ofIsoColimit
            (Cofan.ext (Iso.refl _) fun _ ↦ Category.comp_id _)))
  exact preservesColimitsOfShape_of_discrete _

/-- **Free solid modules on finite disjoint unions**: `S ↦ R[S]^solid` preserves finite
coproducts. -/
instance preservesFiniteCoproducts_profiniteSolid :
    PreservesFiniteCoproducts (profiniteSolid.{u} R) :=
  have := preservesFiniteCoproducts_locallyConstantIntDualFunctor R
  ⟨fun _ ↦ preservesColimitsOfShape_of_natIso
    (profiniteSolidIsoLocallyConstantIntDualFunctor R).symm⟩

end TauCeti
