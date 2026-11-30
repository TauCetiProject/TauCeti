/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Injective
public import TauCeti.Algebra.Category.ModuleCat.MatlisDuality.Basic
public import TauCeti.RingTheory.MatlisDuality.Nakayama

import TauCeti.Algebra.Category.FGModuleCat.Projective

/-!
# The Nakayama equivalence for Artin algebras

For an Artin algebra `A` over a commutative Artinian ring `R`, fix an injective hull `E`
of `R ⧸ J(R)`. The Nakayama functor `ν = Hom_R(Hom_A(-, A), E)` is an `R`-linear
equivalence from the finitely generated projective left `A`-modules to the finitely
generated injective left `A`-modules. Its action on maps is precomposition through
both duals.

The functor is the composite of the regular dual `ModuleCat.regularDual` and the right Matlis
dual `ModuleCat.matlisDualOp`, restricted to the two full subcategories. Full faithfulness is
`TauCeti.IsInjectiveEnvelope.bijective_mapOp_lcomp`. Essential surjectivity is
`TauCeti.IsInjectiveEnvelope.moduleInjective_iff_exists_linearEquiv`, which rests on
`TauCeti.IsInjectiveEnvelope.nakayamaEquiv`.

## Main definitions

* `ModuleCat.regularDual`: the regular dual `Hom_A(-, A)` as a functor to the opposite of the
  category of right modules.
* `TauCeti.IsInjectiveEnvelope.nakayamaFunctor`: the Nakayama functor `ν`.
* `TauCeti.IsInjectiveEnvelope.nakayamaFunctorObjIso`: the underlying module of `ν P` is
  `D_R (Hom_A(P, A))`.
* `TauCeti.IsInjectiveEnvelope.nakayamaEquivalence`: `ν` as an equivalence.

The modules live in any universe `max v w z` containing the universes of `A` and `E`.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge University Press (1995), Theorem II.3.3 and Proposition II.4.3.
-/

public section

noncomputable section

open CategoryTheory Opposite
open scoped ModuleCat.Algebra

universe u v w z

namespace ModuleCat

/-- The regular dual `Hom_A(-, A)`, from left `A`-modules to the opposite of right
`A`-modules. A map acts by precomposition. -/
@[expose, simps]
def regularDual (A : Type v) [Ring A] : ModuleCat.{z} A ⥤ (ModuleCat.{max z v} Aᵐᵒᵖ)ᵒᵖ where
  obj M := op (ModuleCat.of Aᵐᵒᵖ (Module.Dual A M))
  map g := (ModuleCat.ofHom (g.hom.lcomp Aᵐᵒᵖ A)).op

instance (A : Type v) [Ring A] : (regularDual.{v, z} A).Additive where

end ModuleCat

namespace TauCeti.IsInjectiveEnvelope

variable {R : Type u} [CommRing R] [IsArtinianRing R]
  {A : Type v} [Ring A] [Algebra R A] [Module.Finite R A]
  {E : Type w} [AddCommGroup E] [Module R E] [Small.{w} R]
  {i : R ⧸ Ring.jacobson R →ₗ[R] E} (hi : IsInjectiveEnvelope i)

/-- The regular dual followed by the right Matlis dual, on finitely generated projective left
modules. -/
private def nakayamaAux (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A]
    (E : Type w) [AddCommGroup E] [Module R E] :
    (isProjective (FGModuleCat.{max v w z} A)).FullSubcategory ⥤ ModuleCat.{max v w z} A :=
  (isProjective (FGModuleCat.{max v w z} A)).ι ⋙ (ModuleCat.isFG A).ι ⋙
    ModuleCat.regularDual A ⋙ ModuleCat.matlisDualOp R E

private instance : (nakayamaAux.{u, v, w, z} R A E).Additive := by
  unfold nakayamaAux
  infer_instance

/-- The value of `nakayamaAux` at `P` is `D_R (Hom_A(P, A))`, where `R` acts on the regular dual
through its action on linear maps. -/
private def nakayamaAuxObjEquiv
    (P : (isProjective (FGModuleCat.{max v w z} A)).FullSubcategory) :
    (nakayamaAux.{u, v, w, z} R A E).obj P ≃ₗ[A] MatlisDual R E (Module.Dual A P.obj) :=
  ModuleCat.matlisDualOpObjEquivOfLinearEquiv R E
    (ModuleCat.of Aᵐᵒᵖ (Module.Dual A P.obj)) (LinearEquiv.refl _ _)

include hi in
private theorem isFG_nakayamaAux_obj
    (P : (isProjective (FGModuleCat.{max v w z} A)).FullSubcategory) :
    ModuleCat.isFG A ((nakayamaAux.{u, v, w, z} R A E).obj P) := by
  have : Projective P.obj := P.property
  have := FGModuleCat.moduleProjective_of_projective P.obj
  have := hi.finite_matlisDual_of_finite_op (A := A) (N := Module.Dual A P.obj)
  exact Module.Finite.equiv (nakayamaAuxObjEquiv P).symm

include hi in
private theorem injective_nakayamaAux_obj
    (P : (isProjective (FGModuleCat.{max v w z} A)).FullSubcategory) :
    isInjective (FGModuleCat.{max v w z} A)
      ⟨(nakayamaAux.{u, v, w, z} R A E).obj P, hi.isFG_nakayamaAux_obj P⟩ := by
  have : Projective P.obj := P.property
  have := FGModuleCat.moduleProjective_of_projective P.obj
  have := hi.moduleInjective
  have := hi.finite_matlisDual_of_finite_op (A := A) (N := Module.Dual A P.obj)
  let M := FGModuleCat.of A (MatlisDual R E (Module.Dual A P.obj))
  have : Injective M := FGModuleCat.injective_of_moduleInjective M
  exact Injective.of_iso ((ModuleCat.isFG A).isoMk (nakayamaAuxObjEquiv P).symm.toModuleIso) this

/-- The Nakayama functor takes a finitely generated projective left module `P` to the
finitely generated injective left module `D_R (Hom_A(P, A))`. It is the regular dual followed
by the right Matlis dual. -/
def nakayamaFunctor :
    (isProjective (FGModuleCat.{max v w z} A)).FullSubcategory ⥤
      (isInjective (FGModuleCat.{max v w z} A)).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.lift _ (nakayamaAux.{u, v, w, z} R A E)
    hi.isFG_nakayamaAux_obj) hi.injective_nakayamaAux_obj

/-- The Nakayama functor, followed by the inclusions, is the regular dual followed by the right
Matlis dual, applied after the inclusions. -/
theorem nakayamaFunctor_comp_ι :
    hi.nakayamaFunctor.{u, v, w, z} (A := A) ⋙ (isInjective _).ι ⋙ (ModuleCat.isFG A).ι =
      (isProjective _).ι ⋙ (ModuleCat.isFG A).ι ⋙ ModuleCat.regularDual A ⋙
        ModuleCat.matlisDualOp R E := by
  unfold nakayamaFunctor nakayamaAux
  rfl

/-- Identify the underlying module of a Nakayama image with the Matlis dual of the regular dual. -/
def nakayamaFunctorObjIso (P : (isProjective (FGModuleCat.{max v w z} A)).FullSubcategory) :
    (hi.nakayamaFunctor.obj P).obj.obj ≅
      ModuleCat.of A (MatlisDual R E (Module.Dual A P.obj)) :=
  (nakayamaAuxObjEquiv P).toModuleIso

/-- Evaluate the image of a Nakayama morphism by precomposing a regular-dual functional. -/
@[simp]
theorem nakayamaFunctorObjIso_map_apply
    {P Q : (isProjective (FGModuleCat.{max v w z} A)).FullSubcategory} (g : P ⟶ Q)
    (φ : (hi.nakayamaFunctor.obj P).obj.obj) (ψ : Module.Dual A Q.obj) :
    MatlisDual.equivLinearMap R E _
        ((hi.nakayamaFunctorObjIso Q).hom ((hi.nakayamaFunctor.map g).hom.hom φ)) ψ =
      MatlisDual.equivLinearMap R E _ ((hi.nakayamaFunctorObjIso P).hom φ)
        (ψ.comp g.hom.hom.hom) := by
  have h₁ := ModuleCat.matlisDualOpObjEquivOfLinearEquiv_apply R E
    (ModuleCat.of Aᵐᵒᵖ (Module.Dual A Q.obj)) (LinearEquiv.refl _ _)
    ((hi.nakayamaFunctor.map g).hom.hom φ) ψ
  have h₂ := ModuleCat.matlisDualOpObjEquiv_map_apply R E
    (ModuleCat.ofHom (g.hom.hom.hom.lcomp Aᵐᵒᵖ A)) φ ψ
  have h₃ := ModuleCat.matlisDualOpObjEquivOfLinearEquiv_apply R E
    (ModuleCat.of Aᵐᵒᵖ (Module.Dual A P.obj)) (LinearEquiv.refl _ _) φ (ψ.comp g.hom.hom.hom)
  -- `(hi.nakayamaFunctor.map g).hom.hom` is, through the two lifts and the composite
  -- `nakayamaAux`, the right Matlis dual of `(ModuleCat.regularDual A).map g.hom.hom`, which is
  -- the map `h₂` evaluates (`nakayamaFunctor_comp_ι`).
  exact h₁.trans (h₂.trans h₃.symm)

/-- The underlying map of a Nakayama morphism is the Matlis dual of precomposition on regular
duals, up to the identifications of the two images. -/
theorem nakayamaFunctor_map_comp_objIso_hom
    {P Q : (isProjective (FGModuleCat.{max v w z} A)).FullSubcategory} (g : P ⟶ Q) :
    (hi.nakayamaFunctor.map g).hom.hom ≫ (hi.nakayamaFunctorObjIso Q).hom =
      (hi.nakayamaFunctorObjIso P).hom ≫
        ModuleCat.ofHom (MatlisDual.mapOp (R := R) (E := E) (g.hom.hom.hom.lcomp Aᵐᵒᵖ A)) := by
  ext φ ψ
  exact (hi.nakayamaFunctorObjIso_map_apply g φ ψ).trans
    (MatlisDual.mapOp_apply (g.hom.hom.hom.lcomp Aᵐᵒᵖ A)
      ((hi.nakayamaFunctorObjIso P).hom φ) ψ).symm

instance : (hi.nakayamaFunctor.{u, v, w, z} (A := A)).Additive := by
  unfold nakayamaFunctor
  infer_instance

instance : (hi.nakayamaFunctor.{u, v, w, z} (A := A)).Linear R where
  map_smul {P Q} g r := by
    apply ObjectProperty.hom_ext _
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun φ ↦ (hi.nakayamaFunctorObjIso Q).toLinearEquiv.injective
      (MatlisDual.ext fun ψ ↦ ?_)
    -- The module category acts through the algebra map. On the Matlis dual this
    -- agrees with its given R-action by the scalar tower. The `change` unwraps the two
    -- full-subcategory lifts and the `ModuleCat` hom wrapper, so that the scalar sits on the
    -- underlying linear map, where `map_smul` and `LinearMap.comp_smul` apply.
    refine (hi.nakayamaFunctorObjIso_map_apply (r • g) φ ψ).trans ?_
    change _ = MatlisDual.equivLinearMap R E _ ((hi.nakayamaFunctorObjIso Q).hom
      (algebraMap R A r • (hi.nakayamaFunctor.map g).hom.hom φ)) ψ
    rw [map_smul, algebraMap_smul A, map_smul, LinearMap.smul_apply,
      nakayamaFunctorObjIso_map_apply, ← map_smul, ← LinearMap.comp_smul]
    rfl

instance : (hi.nakayamaFunctor.{u, v, w, z} (A := A)).Faithful where
  map_injective {P Q} g h e := by
    have : Projective Q.obj := Q.property
    have := FGModuleCat.moduleProjective_of_projective Q.obj
    apply (isProjective (FGModuleCat A)).ι.map_injective
    apply FGModuleCat.hom_ext
    apply (hi.bijective_mapOp_lcomp P.obj Q.obj).injective
    have key := hi.nakayamaFunctor_map_comp_objIso_hom g
    rw [e, hi.nakayamaFunctor_map_comp_objIso_hom h, Iso.cancel_iso_hom_left] at key
    exact (congrArg ModuleCat.Hom.hom key).symm

instance : (hi.nakayamaFunctor.{u, v, w, z} (A := A)).Full where
  map_surjective {P Q} g := by
    have : Projective Q.obj := Q.property
    have := FGModuleCat.moduleProjective_of_projective Q.obj
    obtain ⟨h, hh : MatlisDual.mapOp (R := R) (E := E) (h.lcomp Aᵐᵒᵖ A) = _⟩ :=
      (hi.bijective_mapOp_lcomp P.obj Q.obj).surjective
        ((hi.nakayamaFunctorObjIso P).inv ≫ g.hom.hom ≫ (hi.nakayamaFunctorObjIso Q).hom).hom
    refine ⟨ObjectProperty.homMk (FGModuleCat.ofHom h), ?_⟩
    apply ObjectProperty.hom_ext _
    apply ObjectProperty.hom_ext _
    rw [← cancel_mono (hi.nakayamaFunctorObjIso Q).hom, nakayamaFunctor_map_comp_objIso_hom]
    -- The underlying linear map of the bundled morphism is `h`.
    change _ ≫ ModuleCat.ofHom (MatlisDual.mapOp (h.lcomp Aᵐᵒᵖ A)) = _
    rw [hh, ModuleCat.ofHom_hom, Iso.hom_inv_id_assoc]

instance : (hi.nakayamaFunctor.{u, v, w, z} (A := A)).EssSurj where
  mem_essImage I := by
    have : IsArtinianRing A := IsArtinianRing.of_finite R A
    have : Injective I.obj := I.property
    have := FGModuleCat.moduleInjective_of_injective I.obj
    obtain ⟨P, _, _, _, _, ⟨e⟩⟩ :=
      (hi.moduleInjective_iff_exists_linearEquiv (A := A) (I := I.obj)).mp inferInstance
    let X : (isProjective (FGModuleCat.{max v w z} A)).FullSubcategory :=
      ⟨FGModuleCat.of A P, FGModuleCat.projective_of_moduleProjective A _⟩
    exact ⟨X, ⟨(isInjective (FGModuleCat A)).isoMk
      ((ModuleCat.isFG A).isoMk (hi.nakayamaFunctorObjIso X ≪≫ e.symm.toModuleIso))⟩⟩

instance : (hi.nakayamaFunctor.{u, v, w, z} (A := A)).IsEquivalence where

/-- The Nakayama equivalence from finitely generated projective to finitely generated injective
left modules over an Artin algebra. Its forward functor is `nakayamaFunctor`. -/
def nakayamaEquivalence :
    (isProjective (FGModuleCat.{max v w z} A)).FullSubcategory ≌
      (isInjective (FGModuleCat.{max v w z} A)).FullSubcategory :=
  hi.nakayamaFunctor.asEquivalence

@[simp]
theorem nakayamaEquivalence_functor :
    (hi.nakayamaEquivalence.{u, v, w, z} (A := A)).functor = hi.nakayamaFunctor := (rfl)

instance : (hi.nakayamaEquivalence.{u, v, w, z} (A := A)).functor.Additive := by
  rw [nakayamaEquivalence_functor]
  infer_instance

instance : (hi.nakayamaEquivalence.{u, v, w, z} (A := A)).functor.Linear R := by
  rw [nakayamaEquivalence_functor]
  infer_instance

end TauCeti.IsInjectiveEnvelope
