/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.BaseChangeTwist.Basic
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.BaseChange

/-!
# Twisting actions on relative character fibers and their base change

Let `Λ` be a topological algebra over a commutative ring `k`, with center `Z`, let `R` be a
commutative `k`-algebra and `χ : Z → R` a character. Let a monoid `H` act on `R ⊗[k] Λ` by ring
automorphisms which fix `R` and `Z`. Twisting a module by `h`, that is, restricting its scalars
along the inverse of the automorphism of `h`, then preserves the character equation for `χ`. It
preserves discreteness over `Λ` if the inverse automorphisms are continuous on `Λ` in the
following sense: `l ↦ h⁻¹ (1 ⊗ l)` is a finite sum `∑ i, r i ⊗ τ i l` with `r i` in `R` and `τ i`
continuous (`TauCeti.IsCoefficientwiseContinuous`). When `R` is finite and free over `k`, it is
enough that the coordinates of this map in a basis of `R` are continuous. So `H` acts on the
character fiber `TauCeti.relativeDiscreteCentralCharacterModules χ`, coherently and `R`-linearly.

The automorphisms need not come from automorphisms of `Λ`: they are allowed to mix `Λ` with the
coefficients, as loops with coefficients in `R` do.
Base change between character fibers is equivariant for these actions: if `f : R ⟶ S` intertwines
actions of `H` on `R ⊗[k] Λ` and on `S ⊗[k] Λ`, then
`CommAlgCat.relativeDiscreteCentralCharacterBaseChange f` commutes with the twists, by isomorphisms
which are the identity on tensors and satisfy the unit and product diagrams. The unit and
composition comparisons of base change are equivariant too. If the symmetries themselves depend on
the coefficients, through a homomorphism `H_R → H_S`, one applies this to the action of `H_R` on
`S ⊗[k] Λ` through that homomorphism.

## Main definitions

* `MonoidHom.relativeDiscreteCentralCharacterMonoidalLeftAction`: the twisting action on a
  character fiber.
* `CommAlgCat.relativeDiscreteCentralCharacterBaseChangeLeftLinear`: the equivariance of base
  change.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules over a varying commutative base, their base change and
  the loop group actions on them.
* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §1.3: twisting categories of
  modules by automorphisms.
-/

public section

universe w v u

open CategoryTheory MonoidalCategory MonoidalLeftAction TauCeti
open scoped TensorProduct ModuleCat.Algebra

namespace MonoidHom

variable {H : Type*} [Monoid H] {k : Type*} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ]
  {R : Type*} [CommRing R] [Algebra k R] (a : H →* RingAut (R ⊗[k] Λ))
  (χ : Subalgebra.center k Λ →ₐ[k] R)

/-- Twisting by automorphisms which fix the coefficients `R` and the center of `Λ` preserves every
relative strict character. -/
lemma isStableUnderLeftAction_relativeCentralCharacterModules
    (hR : ∀ h r, a h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
    (hz : ∀ h (z : Subalgebra.center k Λ), a h ((1 : R) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ)) :
    letI := a.restrictScalarsMonoidalLeftAction.{w}
    (relativeCentralCharacterModules.{w} χ).IsStableUnderLeftAction (Discrete H) := by
  let := a.restrictScalarsMonoidalLeftAction.{w}
  refine ⟨fun c M hM => ?_⟩
  rw [relativeCentralCharacterModules_iff] at hM ⊢
  intro z m
  obtain ⟨m, rfl⟩ := a.exists_twistElem_eq c m
  rw [smul_twistElem, (RingEquiv.symm_apply_eq _).2 (hz c.as z).symm, hM, twistElem_smul a hR]

variable [TopologicalSpace Λ]

variable (ha : ∀ h, IsCoefficientwiseContinuous fun l => (a h).symm ((1 : R) ⊗ₜ[k] l))
  (hR : ∀ h r, a h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
  (hz : ∀ h (z : Subalgebra.center k Λ), a h ((1 : R) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))

include ha hR hz in
/-- Twisting by automorphisms which fix `R` and the center of `Λ`, and whose inverses are
coefficientwise continuous on `Λ`, preserves the fiber of every relative strict character. -/
lemma isStableUnderLeftAction_relativeDiscreteCentralCharacterModules :
    letI := a.restrictScalarsMonoidalLeftAction.{w}
    (relativeDiscreteCentralCharacterModules.{w} χ).IsStableUnderLeftAction (Discrete H) := by
  let := a.restrictScalarsMonoidalLeftAction.{w}
  have h₁ := a.isStableUnderLeftAction_relativeDiscreteModules.{w} ha
  have h₂ := a.isStableUnderLeftAction_relativeCentralCharacterModules.{w} χ hR hz
  rw [relativeDiscreteCentralCharacterModules_eq_inf]
  infer_instance

/-- The coherent twisting action on the fiber of a relative strict character: the restriction of
the twisting action on all modules over `R ⊗[k] Λ`, with its unit and associator. -/
@[expose, instance_reducible]
noncomputable def relativeDiscreteCentralCharacterMonoidalLeftAction :
    MonoidalLeftAction (Discrete H)
      (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory :=
  letI := a.restrictScalarsMonoidalLeftAction.{w}
  letI := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hR hz
  inferInstance

/-- The module underlying a twist in the fiber is the twist of the module.

Not a simp lemma: `simp` first rewrites the left-hand side to the twist in all modules over
`R ⊗[k] Λ`, by the simp lemmas for actions on full subcategories. -/
lemma relativeDiscreteCentralCharacterMonoidalLeftAction_actionObj_obj (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction χ ha hR hz
    (c ⊙ₗ M).obj = (ModuleCat.restrictScalars ((a c.as).symm : R ⊗[k] Λ →+* R ⊗[k] Λ)).obj M.obj :=
  (rfl)

/-- The map underlying a twist in the fiber is the twist of the map.

Not a simp lemma: `simp` first rewrites the left-hand side to the twist in all modules over
`R ⊗[k] Λ`, by the simp lemmas for actions on full subcategories. -/
lemma relativeDiscreteCentralCharacterMonoidalLeftAction_actionHomRight_hom (c : Discrete H)
    {M N : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory} (f : M ⟶ N) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction χ ha hR hz
    (c ⊴ₗ f).hom =
      (ModuleCat.restrictScalars ((a c.as).symm : R ⊗[k] Λ →+* R ⊗[k] Λ)).map f.hom :=
  (rfl)

/-- The unit cell of the action on the fiber is that of restriction of scalars along the
identity. -/
lemma relativeDiscreteCentralCharacterMonoidalLeftAction_unit
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction χ ha hR hz
    (relativeDiscreteCentralCharacterModules χ).ι.mapIso (λₗ[Discrete H] M) =
      ModuleCat.restrictScalarsId'App ((a 1).symm : R ⊗[k] Λ →+* R ⊗[k] Λ)
        (RingHom.ext fun x => by simp [RingAut.one_eq_refl]) M.obj :=
  (rfl)

/-- The product cell of the action on the fiber is that of restriction of scalars along a
composite, with the order `T_(g*h) ≅ T_h ⋙ T_g`. -/
lemma relativeDiscreteCentralCharacterMonoidalLeftAction_assoc (g h : H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction χ ha hR hz
    (relativeDiscreteCentralCharacterModules χ).ι.mapIso
        (αₗ (Discrete.mk g) (Discrete.mk h) M) =
      ModuleCat.restrictScalarsComp'App ((a g).symm : R ⊗[k] Λ →+* R ⊗[k] Λ)
        ((a h).symm : R ⊗[k] Λ →+* R ⊗[k] Λ) ((a (g * h)).symm : R ⊗[k] Λ →+* R ⊗[k] Λ)
        (RingHom.ext fun x => by simp [← RingAut.inv_apply, mul_inv_rev, RingAut.mul_apply])
        M.obj :=
  (rfl)

/-- The inclusion of the fiber of a relative strict character into all modules is equivariant,
with identity lineators. -/
noncomputable instance leftLinearInclusionRelativeDiscreteCentralCharacterMonoidalLeftAction :
    letI := a.restrictScalarsMonoidalLeftAction.{w}
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction χ ha hR hz
    (relativeDiscreteCentralCharacterModules.{w} χ).ι.LeftLinear (Discrete H) :=
  letI := a.restrictScalarsMonoidalLeftAction.{w}
  letI := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hR hz
  inferInstance

/-- The twists on the fiber of a relative strict character are `R`-linear. -/
instance linear_actionLeft_relativeDiscreteCentralCharacterMonoidalLeftAction (c : Discrete H) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction χ ha hR hz
    (actionLeft (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory c).Linear R :=
  letI := a.restrictScalarsMonoidalLeftAction.{w}
  letI := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hR hz
  haveI := a.linear_actionLeft_restrictScalarsMonoidalLeftAction.{w} R hR c
  inferInstance

end MonoidHom

namespace CommAlgCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {H : Type*} [Monoid H] {R S T : CommAlgCat.{u} k}
  {aR : H →* RingAut (R ⊗[k] Λ)} {aS : H →* RingAut (S ⊗[k] Λ)} {aT : H →* RingAut (T ⊗[k] Λ)}
  {χ : Subalgebra.center k Λ →ₐ[k] R} {ψ : Subalgebra.center k Λ →ₐ[k] S}
  {φ : Subalgebra.center k Λ →ₐ[k] T}
  (haR : ∀ h, IsCoefficientwiseContinuous fun l => (aR h).symm ((1 : R) ⊗ₜ[k] l))
  (hR : ∀ h r, aR h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
  (hzR : ∀ h (z : Subalgebra.center k Λ), aR h ((1 : R) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))
  (hS : ∀ h s, aS h (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s)
  (hT : ∀ h t, aT h (algebraMap T (T ⊗[k] Λ) t) = algebraMap T (T ⊗[k] Λ) t)
  {f : R ⟶ S} {g : S ⟶ T} {fg : R ⟶ T}
  (hf : ∀ h x, Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) (aR h x) =
    aS h (Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) x))
  (hg : ∀ h x, Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) (aS h x) =
    aT h (Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) x))
  (hχ : f.hom.comp χ = ψ) (hψ : g.hom.comp ψ = φ)

/-- Base change between the fibers of relative strict characters is equivariant for the twisting
actions. Its lineators are those of `CommAlgCat.moduleCatBaseChangeLeftLinear`, which are the
identity on tensors. The automorphisms of `S ⊗[k] Λ` fix `Z` and have coefficientwise continuous
inverses because those of `R ⊗[k] Λ` do. -/
@[instance_reducible]
noncomputable def relativeDiscreteCentralCharacterBaseChangeLeftLinear :
    letI := aR.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} χ haR hR hzR
    haveI haS h := isCoefficientwiseContinuous_symm_of_semiconj (hf h) (haR h)
    haveI hzS h (z : Subalgebra.center k Λ) := apply_one_tmul_of_semiconj hf (hzR h z)
    letI := aS.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} ψ haS hS hzS
    (relativeDiscreteCentralCharacterBaseChange f hχ).LeftLinear (Discrete H) :=
  letI := aR.restrictScalarsMonoidalLeftAction.{u}
  letI := aS.restrictScalarsMonoidalLeftAction.{u}
  letI := aR.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{u} χ haR hR hzR
  haveI haS h := isCoefficientwiseContinuous_symm_of_semiconj (hf h) (haR h)
  haveI hzS h (z : Subalgebra.center k Λ) := apply_one_tmul_of_semiconj hf (hzR h z)
  letI := aS.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{u} ψ haS hS hzS
  letI := moduleCatBaseChangeLeftLinear hR hS hf
  ObjectProperty.leftLinearLift _ _ _

/-- The lax lineators of base change between character fibers are those of base change of all
modules. -/
@[simp]
lemma relativeDiscreteCentralCharacterBaseChangeLeftLinear_μₗ_hom (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    letI := aR.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} χ haR hR hzR
    haveI haS h := isCoefficientwiseContinuous_symm_of_semiconj (hf h) (haR h)
    haveI hzS h (z : Subalgebra.center k Λ) := apply_one_tmul_of_semiconj hf (hzR h z)
    letI := aS.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} ψ haS hS hzS
    letI := relativeDiscreteCentralCharacterBaseChangeLeftLinear haR hR hzR hS hf hχ
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hS hf
    (μₗ (relativeDiscreteCentralCharacterBaseChange f hχ) c M).hom =
      μₗ (moduleCatBaseChange Λ f) c M.obj := by
  let := aR.restrictScalarsMonoidalLeftAction.{u}
  let := aS.restrictScalarsMonoidalLeftAction.{u}
  let := aR.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{u} χ haR hR hzR
  have haS h := isCoefficientwiseContinuous_symm_of_semiconj (hf h) (haR h)
  have hzS h (z : Subalgebra.center k Λ) := apply_one_tmul_of_semiconj hf (hzR h z)
  let := aS.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{u} ψ haS hS hzS
  let := moduleCatBaseChangeLeftLinear hR hS hf
  -- By definition, `relativeDiscreteCentralCharacterBaseChange f hχ` is the lift of
  -- `ι ⋙ moduleCatBaseChange Λ f` to the fiber of `ψ`, with the lineators of
  -- `ObjectProperty.leftLinearLift`. The goal is not stated for this lift, so the lemma on its
  -- lineators applies up to unfolding and not by `rw`. The inclusion `ι` of the fiber of `χ` has
  -- identity lineators.
  refine (ObjectProperty.lift_μₗ_hom _
    ((relativeDiscreteCentralCharacterModules χ).ι ⋙ moduleCatBaseChange Λ f) _ c M).trans ?_
  rw [Functor.LaxLeftLinear.comp_μₗ, ObjectProperty.ι_μₗ]
  simp

/-- The oplax lineators of base change between character fibers are those of base change of all
modules. -/
@[simp]
lemma relativeDiscreteCentralCharacterBaseChangeLeftLinear_δₗ_hom (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    letI := aR.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} χ haR hR hzR
    haveI haS h := isCoefficientwiseContinuous_symm_of_semiconj (hf h) (haR h)
    haveI hzS h (z : Subalgebra.center k Λ) := apply_one_tmul_of_semiconj hf (hzR h z)
    letI := aS.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} ψ haS hS hzS
    letI := relativeDiscreteCentralCharacterBaseChangeLeftLinear haR hR hzR hS hf hχ
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hS hf
    (δₗ (relativeDiscreteCentralCharacterBaseChange f hχ) c M).hom =
      δₗ (moduleCatBaseChange Λ f) c M.obj := by
  let := aR.restrictScalarsMonoidalLeftAction.{u}
  let := aS.restrictScalarsMonoidalLeftAction.{u}
  let := aR.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{u} χ haR hR hzR
  have haS h := isCoefficientwiseContinuous_symm_of_semiconj (hf h) (haR h)
  have hzS h (z : Subalgebra.center k Λ) := apply_one_tmul_of_semiconj hf (hzR h z)
  let := aS.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{u} ψ haS hS hzS
  let := moduleCatBaseChangeLeftLinear hR hS hf
  -- By definition, `relativeDiscreteCentralCharacterBaseChange f hχ` is the lift of
  -- `ι ⋙ moduleCatBaseChange Λ f` to the fiber of `ψ`, with the lineators of
  -- `ObjectProperty.leftLinearLift`. The goal is not stated for this lift, so the lemma on its
  -- lineators applies up to unfolding and not by `rw`. The inclusion `ι` of the fiber of `χ` has
  -- identity lineators.
  refine (ObjectProperty.lift_δₗ_hom _
    ((relativeDiscreteCentralCharacterModules χ).ι ⋙ moduleCatBaseChange Λ f) _ c M).trans ?_
  rw [Functor.OplaxLeftLinear.comp_δₗ, ObjectProperty.ι_δₗ]
  simp

/-- The unit comparison of base change between character fibers is equivariant. -/
lemma isLeftLinear_relativeDiscreteCentralCharacterBaseChangeId_hom :
    letI := aR.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} χ haR hR hzR
    letI := relativeDiscreteCentralCharacterBaseChangeLeftLinear haR hR hzR hR
      (semiconj_tensorProductMap_id · ·) (AlgHom.id_comp χ)
    NatTrans.IsLeftLinear (relativeDiscreteCentralCharacterBaseChangeId χ).hom (Discrete H) :=
  letI := aR.restrictScalarsMonoidalLeftAction.{u}
  letI := moduleCatBaseChangeLeftLinear hR hR (semiconj_tensorProductMap_id · ·)
  haveI := isLeftLinear_moduleCatBaseChangeId_hom hR
  letI := aR.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} χ haR hR hzR
  letI := relativeDiscreteCentralCharacterBaseChangeLeftLinear haR hR hzR hR
    (semiconj_tensorProductMap_id · ·) (AlgHom.id_comp χ)
  ⟨fun c M => by
    ext1
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
      Functor.LaxLeftLinear.id_μₗ, relativeDiscreteCentralCharacterBaseChangeLeftLinear_μₗ_hom,
      relativeDiscreteCentralCharacterBaseChangeId_hom_app_hom,
      ObjectProperty.fullSubcategoryMonoidalLeftActionStruct_actionHomRight,
      ObjectProperty.homMk_hom]
    have h := NatTrans.IsLeftLinear.μₗ_comp_app (moduleCatBaseChangeId Λ R).hom c M.obj
    rw [Functor.LaxLeftLinear.id_μₗ] at h
    -- The twist and the base change of `M` in the fibers are by definition those of `M.obj`.
    exact h⟩

/-- The composition comparison of base change between character fibers is equivariant. -/
lemma isLeftLinear_relativeDiscreteCentralCharacterBaseChangeComp_hom (hfg : f ≫ g = fg) :
    letI := aR.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} χ haR hR hzR
    haveI haS h := isCoefficientwiseContinuous_symm_of_semiconj (hf h) (haR h)
    haveI hzS h (z : Subalgebra.center k Λ) := apply_one_tmul_of_semiconj hf (hzR h z)
    haveI haT h := isCoefficientwiseContinuous_symm_of_semiconj (hg h) (haS h)
    haveI hzT h (z : Subalgebra.center k Λ) := apply_one_tmul_of_semiconj hg (hzS h z)
    letI := aS.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} ψ haS hS hzS
    letI := aT.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} φ haT hT hzT
    letI := relativeDiscreteCentralCharacterBaseChangeLeftLinear haR hR hzR hS hf hχ
    letI := relativeDiscreteCentralCharacterBaseChangeLeftLinear haS hS hzS hT hg hψ
    letI := relativeDiscreteCentralCharacterBaseChangeLeftLinear haR hR hzR hT
      (semiconj_tensorProductMap_comp hf hg hfg · ·)
      (show fg.hom.comp χ = φ by subst hfg hχ hψ; exact AlgHom.comp_assoc _ _ _)
    NatTrans.IsLeftLinear (relativeDiscreteCentralCharacterBaseChangeComp f g fg hfg hχ hψ).hom
      (Discrete H) :=
  have hφ : fg.hom.comp χ = φ := by subst hfg hχ hψ; exact AlgHom.comp_assoc _ _ _
  letI := aR.restrictScalarsMonoidalLeftAction.{u}
  letI := aS.restrictScalarsMonoidalLeftAction.{u}
  letI := aT.restrictScalarsMonoidalLeftAction.{u}
  letI := moduleCatBaseChangeLeftLinear hR hS hf
  letI := moduleCatBaseChangeLeftLinear hS hT hg
  letI := moduleCatBaseChangeLeftLinear hR hT (semiconj_tensorProductMap_comp hf hg hfg · ·)
  haveI := isLeftLinear_moduleCatBaseChangeComp_hom hR hS hT hf hg fg hfg
  letI := aR.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} χ haR hR hzR
  haveI haS h := isCoefficientwiseContinuous_symm_of_semiconj (hf h) (haR h)
  haveI hzS h (z : Subalgebra.center k Λ) := apply_one_tmul_of_semiconj hf (hzR h z)
  haveI haT h := isCoefficientwiseContinuous_symm_of_semiconj (hg h) (haS h)
  haveI hzT h (z : Subalgebra.center k Λ) := apply_one_tmul_of_semiconj hg (hzS h z)
  letI := aS.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} ψ haS hS hzS
  letI := aT.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} φ haT hT hzT
  letI := relativeDiscreteCentralCharacterBaseChangeLeftLinear haR hR hzR hS hf hχ
  letI := relativeDiscreteCentralCharacterBaseChangeLeftLinear haS hS hzS hT hg hψ
  letI := relativeDiscreteCentralCharacterBaseChangeLeftLinear haR hR hzR hT
    (semiconj_tensorProductMap_comp hf hg hfg · ·) hφ
  ⟨fun c M => by
    ext1
    simp only [ObjectProperty.FullSubcategory.comp_hom,
      relativeDiscreteCentralCharacterBaseChangeLeftLinear_μₗ_hom,
      Functor.LaxLeftLinear.comp_μₗ, relativeDiscreteCentralCharacterBaseChange_map_hom,
      relativeDiscreteCentralCharacterBaseChangeComp_hom_app_hom,
      ObjectProperty.fullSubcategoryMonoidalLeftActionStruct_actionHomRight,
      ObjectProperty.homMk_hom]
    have h := NatTrans.IsLeftLinear.μₗ_comp_app (moduleCatBaseChangeComp Λ f g fg hfg).hom c M.obj
    rw [Functor.LaxLeftLinear.comp_μₗ] at h
    -- The twist and the base change of `M` in the fibers are by definition those of `M.obj`.
    exact h⟩

end CommAlgCat
