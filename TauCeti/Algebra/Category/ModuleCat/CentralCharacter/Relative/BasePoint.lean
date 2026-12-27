/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Action
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.Action
public import TauCeti.Algebra.Subalgebra.Center.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Linear
public import TauCeti.CategoryTheory.Monoidal.Action.StrongTrans
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Relative character fibers over the base ring

Let `Λ` be a topological algebra over a commutative ring `k`, with center `Z`. If `R` is a
commutative `k`-algebra with `k → R` bijective, then `Λ → R ⊗[k] Λ` is an isomorphism of rings, and
the modules over `R ⊗[k] Λ` which are discrete over `Λ` and have central character `χ : Z → R` are
the discrete `Λ`-modules with the corresponding character `χ₀ : Z → k`. This applies to the residue
field of an augmented local Artinian `k`-algebra, the final object of the category of coefficient
algebras.

This file constructs the equivalence of categories, by restriction of scalars along `Λ → R ⊗[k] Λ`.
It is `k`-linear, and equivariant for twists by automorphisms of `R ⊗[k] Λ` and of `Λ` which
correspond to each other. It follows that a relative equivariant lift of the family of character
fibers `(R, p) ↦ C_R(p)` has a value at such an `R`: an equivariant lift, over the category of
parameters `Γ R`, of the actions of `H R` by twists on the categories of discrete `Λ`-modules with
fixed central character. The value is `k`-linear exactly when the relative lift is `k`-linear
over `R`.

## Main definitions

* `TauCeti.relativeDiscreteCentralCharacterModulesEquivalence`: the equivalence of the relative
  character fiber over `R` with the character fiber of `Λ`.
* `TauCeti.relativeDiscreteCentralCharacterModulesEquivalenceLeftLinear`: its equivariance.
* `TauCeti.prescribedActionCharacterFamilyBasePoint`: the resulting strong transformation from the
  action prescribed by the family to the twisting action on the character fiber of `Λ`.
* `TauCeti.RelativeEquivariantLift.basePoint`: the value of a relative lift at `R`.

## Main results

* `TauCeti.RelativeEquivariantLift.isLinear_basePoint_iff`: linearity of the value at `R`.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules whose central character varies over a commutative base.
* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §1.3 and §10: categories
  attached to local parameters, with loop group actions.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction Bicategory CommAlgCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped TensorProduct ModuleCat.Algebra

universe w v u v₀ u₀ v₁ u₁ u₂

namespace TauCeti

section Fiber

variable {k : Type*} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {R : Type*} [CommRing R] [Algebra k R] (hk : Function.Bijective (algebraMap k R))
  {χ : Subalgebra.center k Λ →ₐ[k] R} {χ₀ : Subalgebra.center k Λ →ₐ[k] k}
  (hχ : (Algebra.ofId k R).comp χ₀ = χ)

/-- **The relative character fiber over the base ring.** If `k → R` is bijective and the character
`χ` with values in `R` comes from the character `χ₀` with values in `k`, restriction of scalars
along `Λ → R ⊗[k] Λ` is an equivalence from the relative character fiber of `χ` to the character
fiber of `χ₀`. -/
-- The body is exposed so that the functor is definitionally a restriction of scalars, whose linear
-- and equivariant structures are used below.
@[expose] noncomputable def relativeDiscreteCentralCharacterModulesEquivalence :
    (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory ≌
      (discreteCentralCharacterModules.{w} χ₀).FullSubcategory :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (AlgEquiv.ofBijective
    (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ)
      (Algebra.TensorProduct.includeRight_bijective hk)).toRingEquiv).congrFullSubcategory (by
    ext M
    rw [← hχ]
    exact (relativeDiscreteCentralCharacterModules_ofId_comp_iff χ₀ M).symm)

@[simp]
lemma relativeDiscreteCentralCharacterModulesEquivalence_functor_obj_obj
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    ((relativeDiscreteCentralCharacterModulesEquivalence hk hχ).functor.obj M).obj =
      (ModuleCat.restrictScalars
        (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom).obj M.obj :=
  rfl

@[simp]
lemma relativeDiscreteCentralCharacterModulesEquivalence_functor_map_hom
    {M N : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory} (f : M ⟶ N) :
    ((relativeDiscreteCentralCharacterModulesEquivalence hk hχ).functor.map f).hom =
      (ModuleCat.restrictScalars
        (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom).map f.hom :=
  rfl

/-- The inverse of the equivalence over the base ring is restriction of scalars along the inverse of
the isomorphism `Λ ≃ R ⊗[k] Λ`. -/
@[simp]
lemma relativeDiscreteCentralCharacterModulesEquivalence_inverse_obj_obj
    (M : (discreteCentralCharacterModules.{w} χ₀).FullSubcategory) :
    ((relativeDiscreteCentralCharacterModulesEquivalence hk hχ).inverse.obj M).obj =
      (ModuleCat.restrictScalars ((AlgEquiv.ofBijective
        (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ)
          (Algebra.TensorProduct.includeRight_bijective hk)).toRingEquiv.symm :
            R ⊗[k] Λ →+* Λ)).obj M.obj :=
  rfl

@[simp]
lemma relativeDiscreteCentralCharacterModulesEquivalence_inverse_map_hom
    {M N : (discreteCentralCharacterModules.{w} χ₀).FullSubcategory} (f : M ⟶ N) :
    ((relativeDiscreteCentralCharacterModulesEquivalence hk hχ).inverse.map f).hom =
      (ModuleCat.restrictScalars ((AlgEquiv.ofBijective
        (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ)
          (Algebra.TensorProduct.includeRight_bijective hk)).toRingEquiv.symm :
            R ⊗[k] Λ →+* Λ)).map f.hom :=
  rfl

-- Restriction of scalars keeps the underlying abelian group, so the unit and the counit are
-- identity maps by definition. The four lemmas are not simp lemmas: `simp` first rewrites the
-- objects in the types of the left-hand sides, by the lemmas on `functor` and `inverse` above.

/-- The unit of the equivalence over the base ring is the identity on elements. -/
lemma relativeDiscreteCentralCharacterModulesEquivalence_unitIso_hom_app_hom_hom_apply
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    ((relativeDiscreteCentralCharacterModulesEquivalence hk hχ).unitIso.hom.app M).hom.hom m = m :=
  rfl

/-- The inverse unit of the equivalence over the base ring is the identity on elements. -/
lemma relativeDiscreteCentralCharacterModulesEquivalence_unitIso_inv_app_hom_hom_apply
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    ((relativeDiscreteCentralCharacterModulesEquivalence hk hχ).unitIso.inv.app M).hom.hom m = m :=
  rfl

/-- The counit of the equivalence over the base ring is the identity on elements. -/
lemma relativeDiscreteCentralCharacterModulesEquivalence_counitIso_hom_app_hom_hom_apply
    (M : (discreteCentralCharacterModules.{w} χ₀).FullSubcategory) (m : M.obj) :
    ((relativeDiscreteCentralCharacterModulesEquivalence hk hχ).counitIso.hom.app M).hom.hom m =
      m :=
  rfl

/-- The inverse counit of the equivalence over the base ring is the identity on elements. -/
lemma relativeDiscreteCentralCharacterModulesEquivalence_counitIso_inv_app_hom_hom_apply
    (M : (discreteCentralCharacterModules.{w} χ₀).FullSubcategory) (m : M.obj) :
    ((relativeDiscreteCentralCharacterModulesEquivalence hk hχ).counitIso.inv.app M).hom.hom m =
      m :=
  rfl

/-- The equivalence of the relative character fiber over the base ring with the character fiber is
`k`-linear. -/
instance linear_relativeDiscreteCentralCharacterModulesEquivalence_functor :
    (relativeDiscreteCentralCharacterModulesEquivalence.{w} hk hχ).functor.Linear k :=
  -- The functor is a lift to a full subcategory of a restriction of scalars, by definition.
  (discreteCentralCharacterModules.{w} χ₀).lift_linear k
    ((relativeDiscreteCentralCharacterModules.{w} χ).ι ⋙ ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom)
    fun M ↦ ((relativeDiscreteCentralCharacterModulesEquivalence.{w} hk hχ).functor.obj M).property

omit [TopologicalSpace Λ] in
include hk in
/-- Let `k → R` be bijective. If an automorphism `f` of `Λ` extends to a map of `R ⊗[k] Λ` which
fixes the image of the center of `Λ`, then `f` preserves every algebra homomorphism out of the
center, in particular every central character. -/
lemma comp_centerCongr_symm_of_one_tmul {B : Type*} [Semiring B] [Algebra k B]
    {e : R ⊗[k] Λ → R ⊗[k] Λ} {f : Λ ≃ₐ[k] Λ}
    (he : ∀ z : Subalgebra.center k Λ, e ((1 : R) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))
    (hf : ∀ x, e ((1 : R) ⊗ₜ[k] x) = 1 ⊗ₜ[k] f x) (ψ : Subalgebra.center k Λ →ₐ[k] B) :
    ψ.comp (Subalgebra.centerCongr f.symm).toAlgHom = ψ :=
  Subalgebra.comp_centerCongr_symm_of_forall_apply_eq (fun z ↦
    (Algebra.TensorProduct.includeRight_bijective hk).injective ((hf z).symm.trans (he z))) ψ

variable {H : Type*} [Monoid H] {a : H →* RingAut (R ⊗[k] Λ)} {b : H →* (Λ ≃ₐ[k] Λ)}
  (ha : ∀ h, IsCoefficientwiseContinuous fun l ↦ (a h).symm ((1 : R) ⊗ₜ[k] l))
  (hR : ∀ h r, a h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
  (hz : ∀ h (z : Subalgebra.center k Λ), a h ((1 : R) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))
  (hb : ∀ h, Continuous (b h).symm)
  (hab : ∀ h x, a h ((1 : R) ⊗ₜ[k] x) = 1 ⊗ₜ[k] b h x)

/-- **Equivariance over the base ring.** If a monoid `H` acts on `R ⊗[k] Λ` and on `Λ` compatibly
with `Λ → R ⊗[k] Λ`, the equivalence of the relative character fiber with the character fiber is
equivariant for the twisting actions. The lineators are those of
`RingHom.leftLinearRestrictScalars`, which are identity maps. -/
@[instance_reducible]
noncomputable def relativeDiscreteCentralCharacterModulesEquivalenceLeftLinear :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hR hz
    letI := b.discreteCentralCharacterMonoidalLeftAction.{w} χ₀ hb fun h ↦
      comp_centerCongr_symm_of_one_tmul hk (hz h) (hab h) χ₀
    (relativeDiscreteCentralCharacterModulesEquivalence.{w} hk hχ).functor.LeftLinear
      (Discrete H) :=
  letI := a.restrictScalarsMonoidalLeftAction.{w}
  letI := ((MulSemiringAction.toRingEquiv (Λ ≃ₐ[k] Λ) Λ).comp
    b).restrictScalarsMonoidalLeftAction.{w}
  haveI := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hR hz
  haveI := b.isStableUnderLeftAction_discreteCentralCharacterModules.{w} χ₀ hb fun h ↦
    comp_centerCongr_symm_of_one_tmul hk (hz h) (hab h) χ₀
  letI := RingHom.leftLinearRestrictScalars.{w}
    (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom
      (a := (MulSemiringAction.toRingEquiv (Λ ≃ₐ[k] Λ) Λ).comp b) (b := a)
      (fun h x ↦ (hab h x).symm)
  ObjectProperty.leftLinearLift (P := discreteCentralCharacterModules.{w} χ₀)
    ((relativeDiscreteCentralCharacterModules.{w} χ).ι ⋙ ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom)
    (fun M ↦ ((relativeDiscreteCentralCharacterModulesEquivalence.{w} hk hχ).functor.obj
      M).property)

/-- The lax lineators of the equivalence over the base ring are identity maps.

Not a simp lemma: `simp` first rewrites the objects in the types of the left-hand side, by
`TauCeti.relativeDiscreteCentralCharacterModulesEquivalence_functor_obj_obj`. -/
lemma relativeDiscreteCentralCharacterModulesEquivalenceLeftLinear_μₗ_hom_hom_apply (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hR hz
    letI := b.discreteCentralCharacterMonoidalLeftAction.{w} χ₀ hb fun h ↦
      comp_centerCongr_symm_of_one_tmul hk (hz h) (hab h) χ₀
    letI := relativeDiscreteCentralCharacterModulesEquivalenceLeftLinear.{w}
      hk hχ ha hR hz hb hab
    (μₗ (relativeDiscreteCentralCharacterModulesEquivalence.{w} hk hχ).functor c M).hom.hom m =
      m := by
  let := a.restrictScalarsMonoidalLeftAction.{w}
  let := ((MulSemiringAction.toRingEquiv (Λ ≃ₐ[k] Λ) Λ).comp
    b).restrictScalarsMonoidalLeftAction.{w}
  have := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hR hz
  have := b.isStableUnderLeftAction_discreteCentralCharacterModules.{w} χ₀ hb fun h ↦
    comp_centerCongr_symm_of_one_tmul hk (hz h) (hab h) χ₀
  let := RingHom.leftLinearRestrictScalars.{w}
    (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom
      (a := (MulSemiringAction.toRingEquiv (Λ ≃ₐ[k] Λ) Λ).comp b) (b := a)
      (fun h x ↦ (hab h x).symm)
  have h := ObjectProperty.lift_μₗ_hom (discreteCentralCharacterModules.{w} χ₀)
    ((relativeDiscreteCentralCharacterModules.{w} χ).ι ⋙ ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom)
    (fun M ↦ ((relativeDiscreteCentralCharacterModulesEquivalence.{w} hk hχ).functor.obj
      M).property) c M
  rw [Functor.LaxLeftLinear.comp_μₗ, ObjectProperty.ι_μₗ, CategoryTheory.Functor.map_id] at h
  -- The functor is by definition the lift of `ι ⋙ restrictScalars` to the fiber of `χ₀`, with the
  -- lineators of `ObjectProperty.leftLinearLift`. The goal is not stated for this lift, so the
  -- formula `h` applies up to unfolding and not by `rw`.
  exact (congrArg (fun f ↦ f.hom m) h).trans
    (RingHom.leftLinearRestrictScalars_μₗ_apply.{w}
        (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom
        (a := (MulSemiringAction.toRingEquiv (Λ ≃ₐ[k] Λ) Λ).comp b) (b := a)
        (fun h x ↦ (hab h x).symm) c M.obj m)

/-- The oplax lineators of the equivalence over the base ring are identity maps.

Not a simp lemma: `simp` first rewrites the objects in the types of the left-hand side, by
`TauCeti.relativeDiscreteCentralCharacterModulesEquivalence_functor_obj_obj`. -/
lemma relativeDiscreteCentralCharacterModulesEquivalenceLeftLinear_δₗ_hom_hom_apply (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hR hz
    letI := b.discreteCentralCharacterMonoidalLeftAction.{w} χ₀ hb fun h ↦
      comp_centerCongr_symm_of_one_tmul hk (hz h) (hab h) χ₀
    letI := relativeDiscreteCentralCharacterModulesEquivalenceLeftLinear.{w}
      hk hχ ha hR hz hb hab
    (δₗ (relativeDiscreteCentralCharacterModulesEquivalence.{w} hk hχ).functor c M).hom.hom m =
      m := by
  let := a.restrictScalarsMonoidalLeftAction.{w}
  let := ((MulSemiringAction.toRingEquiv (Λ ≃ₐ[k] Λ) Λ).comp
    b).restrictScalarsMonoidalLeftAction.{w}
  have := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hR hz
  have := b.isStableUnderLeftAction_discreteCentralCharacterModules.{w} χ₀ hb fun h ↦
    comp_centerCongr_symm_of_one_tmul hk (hz h) (hab h) χ₀
  let := RingHom.leftLinearRestrictScalars.{w}
    (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom
      (a := (MulSemiringAction.toRingEquiv (Λ ≃ₐ[k] Λ) Λ).comp b) (b := a)
      (fun h x ↦ (hab h x).symm)
  have h := ObjectProperty.lift_δₗ_hom (discreteCentralCharacterModules.{w} χ₀)
    ((relativeDiscreteCentralCharacterModules.{w} χ).ι ⋙ ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom)
    (fun M ↦ ((relativeDiscreteCentralCharacterModulesEquivalence.{w} hk hχ).functor.obj
      M).property) c M
  rw [Functor.OplaxLeftLinear.comp_δₗ, ObjectProperty.ι_δₗ, CategoryTheory.Functor.map_id] at h
  -- The functor is by definition the lift of `ι ⋙ restrictScalars` to the fiber of `χ₀`, with the
  -- lineators of `ObjectProperty.leftLinearLift`. The goal is not stated for this lift, so the
  -- formula `h` applies up to unfolding and not by `rw`.
  exact (congrArg (fun f ↦ f.hom m) h).trans
    (RingHom.leftLinearRestrictScalars_δₗ_apply.{w}
        (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom
        (a := (MulSemiringAction.toRingEquiv (Λ ≃ₐ[k] Λ) Λ).comp b) (b := a)
        (fun h x ↦ (hab h x).symm) c M.obj m)

end Fiber

section Family

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {A : Type u₀} [Category.{v₀} A] {Γ : A ⥤ Cat.{v₁, u₁}} {H : A ⥤ MonCat.{u₂}}
  {F : A ⥤ CommAlgCat.{u} k} {χ : ∀ R, Γ.obj R → (Subalgebra.center k Λ →ₐ[k] F.obj R)}
  {a : ∀ R, H.obj R →* RingAut (F.obj R ⊗[k] Λ)}
  {hR : ∀ R h r, a R h (algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r) =
    algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r}
  {ha : ∀ {R S : A} (f : R ⟶ S) (h : H.obj R) (x : F.obj R ⊗[k] Λ),
    Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) (a R h x) =
      a S ((H.map f).hom h) (Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) x)}
  {hc : ∀ R h, IsCoefficientwiseContinuous fun l ↦ (a R h).symm ((1 : F.obj R) ⊗ₜ[k] l)}
  {hz : ∀ R h (z : Subalgebra.center k Λ), a R h ((1 : F.obj R) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ)}
  {hχ : ∀ {R S : A} (f : R ⟶ S) (p : Γ.obj R),
    (F.map f).hom.comp (χ R p) = χ S ((Γ.map f).toFunctor.obj p)}
  {R : A} (hk : Function.Bijective (algebraMap k (F.obj R)))
  {χ₀ : Γ.obj R → (Subalgebra.center k Λ →ₐ[k] k)}
  (hχ₀ : ∀ p, (Algebra.ofId k (F.obj R)).comp (χ₀ p) = χ R p) {b : H.obj R →* (Λ ≃ₐ[k] Λ)}
  (hb : ∀ h, Continuous (b h).symm)
  (hab : ∀ h x, a R h ((1 : F.obj R) ⊗ₜ[k] x) = 1 ⊗ₜ[k] b h x)

variable (χ a hR ha hc hz hχ) in
/-- **The action prescribed by the family over the base ring.** If `k → F R` is bijective, the
action of `H R` on `C_R(p)` prescribed by the family of relative character fibers is carried by
`TauCeti.relativeDiscreteCentralCharacterModulesEquivalence` to the twisting action on the discrete
`Λ`-modules with central character `χ₀ p`. -/
-- The body is exposed so that the component is definitionally the equivalence of the fibers, which
-- the statements about the naturality isomorphisms and about `basePoint` require.
@[expose] noncomputable def prescribedActionCharacterFamilyBasePoint (p : Γ.obj R) :
    letI := b.discreteCentralCharacterMonoidalLeftAction.{u} (χ₀ p) hb fun h ↦
      comp_centerCongr_symm_of_one_tmul hk (hz R h) (hab h) (χ₀ p)
    Pseudofunctor.StrongTrans (prescribedAction (prescribedCharacterFamily χ a hR ha hc hz hχ) R p)
      (pseudofunctor (H.obj R) (discreteCentralCharacterModules.{u} (χ₀ p)).FullSubcategory) :=
  letI := (a R).relativeDiscreteCentralCharacterMonoidalLeftAction.{u} (χ R p) (hc R) (hR R)
    (hz R)
  letI := b.discreteCentralCharacterMonoidalLeftAction.{u} (χ₀ p) hb fun h ↦
    comp_centerCongr_symm_of_one_tmul hk (hz R h) (hab h) (χ₀ p)
  letI := relativeDiscreteCentralCharacterModulesEquivalenceLeftLinear.{u} hk (hχ₀ p) (hc R) (hR R)
    (hz R) hb hab
  (prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ R p).vcomp
    (strongTrans (H.obj R)
      (relativeDiscreteCentralCharacterModulesEquivalence.{u} hk (hχ₀ p)).functor)

/-- The component of `TauCeti.prescribedActionCharacterFamilyBasePoint` is the equivalence of the
fibers. -/
@[simp]
lemma prescribedActionCharacterFamilyBasePoint_app_toFunctor (p : Γ.obj R)
    (x : LocallyDiscrete (SingleObj (H.obj R))) :
    ((prescribedActionCharacterFamilyBasePoint χ a hR ha hc hz hχ hk hχ₀ hb hab p).app
        x).toFunctor =
      (relativeDiscreteCentralCharacterModulesEquivalence.{u} hk (hχ₀ p)).functor :=
  -- The component is the composite of the identity functor with the equivalence.
  rfl

/-- The naturality isomorphisms of `TauCeti.prescribedActionCharacterFamilyBasePoint` are
`r ⊗ m ↦ r • m`.

Not a simp lemma: `simp` first rewrites the component in the types of the left-hand side, by
`TauCeti.prescribedActionCharacterFamilyBasePoint_app_toFunctor`. -/
lemma prescribedActionCharacterFamilyBasePoint_naturality_hom_toNatTrans_app_hom_hom_tmul
    (p : Γ.obj R) {x y : LocallyDiscrete (SingleObj (H.obj R))} (g : x ⟶ y)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) (r : F.obj R)
    (m : M.obj) :
    (((prescribedActionCharacterFamilyBasePoint χ a hR ha hc hz hχ hk hχ₀ hb hab p).naturality
        g).hom.toNatTrans.app M).hom.hom
      (twistedBaseChangeTmul a ((monoidInclusion (H := H) R p).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g.as).hom r m) =
      ((MulSemiringAction.toRingEquiv (Λ ≃ₐ[k] Λ) Λ).comp b).twistElem ⟨g.as⟩
        (X := ((relativeDiscreteCentralCharacterModulesEquivalence.{u} hk (hχ₀ p)).functor.obj
          M).obj) (r • m) := by
  let := (a R).relativeDiscreteCentralCharacterMonoidalLeftAction.{u} (χ R p) (hc R) (hR R) (hz R)
  let := b.discreteCentralCharacterMonoidalLeftAction.{u} (χ₀ p) hb fun h ↦
    comp_centerCongr_symm_of_one_tmul hk (hz R h) (hab h) (χ₀ p)
  let := relativeDiscreteCentralCharacterModulesEquivalenceLeftLinear.{u} hk (hχ₀ p) (hc R) (hR R)
    (hz R) hb hab
  let E := (relativeDiscreteCentralCharacterModulesEquivalence.{u} hk (hχ₀ p)).functor
  -- The objects are values of functors only up to unfolding, so the formulas are applied as terms.
  have h : ((prescribedActionCharacterFamilyBasePoint χ a hR ha hc hz hχ hk hχ₀ hb hab
      p).naturality g).hom.toNatTrans.app M =
        E.map ((prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p g.as).inv.app M) ≫
          δₗ E (Discrete.mk g.as) M :=
    (Pseudofunctor.StrongTrans.comp_naturality_hom_app
      (prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ R p) (strongTrans (H.obj R) E) g
        M).trans (congrArg (_ ≫ ·) (strongTrans_naturality_hom_toNatTrans_app (H.obj R) E g M))
  rw [h]
  exact (congrArg (δₗ E (Discrete.mk g.as) M).hom.hom
    (prescribedActionCharacterFamilyIso_inv_app_hom_hom_tmul χ a hR ha hc hz hχ R p g.as M r
      m)).trans (relativeDiscreteCentralCharacterModulesEquivalenceLeftLinear_δₗ_hom_hom_apply hk
        (hχ₀ p) (hc R) (hR R) (hz R) hb hab ⟨g.as⟩ M (r • m))

/-- The inverse naturality isomorphisms of `TauCeti.prescribedActionCharacterFamilyBasePoint` are
`m ↦ 1 ⊗ m`.

Not a simp lemma, for the same reason as
`TauCeti.prescribedActionCharacterFamilyBasePoint_naturality_hom_toNatTrans_app_hom_hom_tmul`. -/
lemma prescribedActionCharacterFamilyBasePoint_naturality_inv_toNatTrans_app_hom_hom_twistElem
    (p : Γ.obj R) {x y : LocallyDiscrete (SingleObj (H.obj R))} (g : x ⟶ y)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) (m : M.obj) :
    (((prescribedActionCharacterFamilyBasePoint χ a hR ha hc hz hχ hk hχ₀ hb hab p).naturality
        g).inv.toNatTrans.app M).hom.hom
      (((MulSemiringAction.toRingEquiv (Λ ≃ₐ[k] Λ) Λ).comp b).twistElem ⟨g.as⟩
        (X := ((relativeDiscreteCentralCharacterModulesEquivalence.{u} hk (hχ₀ p)).functor.obj
          M).obj) m) =
      twistedBaseChangeTmul a ((monoidInclusion (H := H) R p).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g.as).hom 1 m := by
  let := (a R).relativeDiscreteCentralCharacterMonoidalLeftAction.{u} (χ R p) (hc R) (hR R) (hz R)
  let := b.discreteCentralCharacterMonoidalLeftAction.{u} (χ₀ p) hb fun h ↦
    comp_centerCongr_symm_of_one_tmul hk (hz R h) (hab h) (χ₀ p)
  let := relativeDiscreteCentralCharacterModulesEquivalenceLeftLinear.{u} hk (hχ₀ p) (hc R) (hR R)
    (hz R) hb hab
  let E := (relativeDiscreteCentralCharacterModulesEquivalence.{u} hk (hχ₀ p)).functor
  -- As above.
  have h : ((prescribedActionCharacterFamilyBasePoint χ a hR ha hc hz hχ hk hχ₀ hb hab
      p).naturality g).inv.toNatTrans.app M = μₗ E (Discrete.mk g.as) M ≫
        E.map ((prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p g.as).hom.app M) :=
    (Pseudofunctor.StrongTrans.comp_naturality_inv_app
      (prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ R p) (strongTrans (H.obj R) E) g
        M).trans (congrArg (· ≫ _) (strongTrans_naturality_inv_toNatTrans_app (H.obj R) E g M))
  rw [h]
  exact (congrArg
    ((prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p g.as).hom.app M).hom.hom
      (relativeDiscreteCentralCharacterModulesEquivalenceLeftLinear_μₗ_hom_hom_apply hk (hχ₀ p)
        (hc R) (hR R) (hz R) hb hab ⟨g.as⟩ M m)).trans
      (prescribedActionCharacterFamilyIso_hom_app_hom_hom_twistElem χ a hR ha hc hz hχ R p g.as M m)

namespace RelativeEquivariantLift

variable (L : RelativeEquivariantLift (prescribedCharacterFamily χ a hR ha hc hz hχ))

/-- **The value of a relative lift over the base ring.** Let `L` be a relative equivariant lift of
the family of character fibers `(R, p) ↦ C_R(p)`, and let `R` be a coefficient object with
`k → F R` bijective. Then `L` gives an equivariant lift, over the category `Γ R` of parameters, of
the actions of `H R` by twists on the categories of discrete `Λ`-modules with central character
`χ₀ p`. -/
noncomputable def basePoint :
    EquivariantGroupoidLift (Γ.obj R) fun p ↦
      letI := b.discreteCentralCharacterMonoidalLeftAction.{u} (χ₀ p) hb fun h ↦
        comp_centerCongr_symm_of_one_tmul hk (hz R h) (hab h) (χ₀ p)
      pseudofunctor (H.obj R) (discreteCentralCharacterModules.{u} (χ₀ p)).FullSubcategory :=
  (L.lift R).mapActions
    (prescribedActionCharacterFamilyBasePoint χ a hR ha hc hz hχ hk hχ₀ hb hab) fun p ↦
    (relativeDiscreteCentralCharacterModulesEquivalence.{u} hk (hχ₀ p)).isEquivalence_functor

/-- The value over the base ring is the lift over `R` with its fiber comparisons followed by
`TauCeti.prescribedActionCharacterFamilyBasePoint`. -/
lemma basePoint_eq_mapActions :
    L.basePoint hk hχ₀ hb hab = (L.lift R).mapActions
      (prescribedActionCharacterFamilyBasePoint χ a hR ha hc hz hχ hk hχ₀ hb hab) fun p ↦
      (relativeDiscreteCentralCharacterModulesEquivalence.{u} hk (hχ₀ p)).isEquivalence_functor :=
  (rfl)

/-- The transport functors of the value over the base ring are those of the relative lift over `R`,
under the equivalences of the fibers. -/
noncomputable def basePointTransportIso {p q : Γ.obj R} (g : p ⟶ q) :
    (relativeDiscreteCentralCharacterModulesEquivalence.{u} hk (hχ₀ p)).functor ⋙
        (L.basePoint hk hχ₀ hb hab).transport g ≅
      (L.lift R).transport g ⋙
        (relativeDiscreteCentralCharacterModulesEquivalence.{u} hk (hχ₀ q)).functor :=
  Functor.isoWhiskerLeft _ (eqToIso (congrArg (EquivariantGroupoidLift.transport · g)
    (L.basePoint_eq_mapActions hk hχ₀ hb hab))) ≪≫ (L.lift R).mapActionsTransportIso _ _ g

/-- The components of `TauCeti.RelativeEquivariantLift.basePointTransportIso` are the images of
those of `TauCeti.EquivariantGroupoidLift.mapActionsInverseFiberIso` at `p` under the functor of the
joint pseudofunctor at `g`, the fiber comparison at `q` and the equivalence of the fibers. The
`eqToHom` is the identification of the value over the base ring by
`TauCeti.RelativeEquivariantLift.basePoint_eq_mapActions`. -/
@[simp]
lemma basePointTransportIso_hom_app {p q : Γ.obj R} (g : p ⟶ q)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) :
    (L.basePointTransportIso hk hχ₀ hb hab g).hom.app M =
      eqToHom (congrArg (fun T ↦ (T.transport g).obj
          ((relativeDiscreteCentralCharacterModulesEquivalence.{u} hk (hχ₀ p)).functor.obj M))
            (L.basePoint_eq_mapActions hk hχ₀ hb hab)) ≫
        (relativeDiscreteCentralCharacterModulesEquivalence.{u} hk (hχ₀ q)).functor.map
          (((L.lift R).fiberEquivalence q).functor.map (((L.lift R).jointMap g).map
            (((L.lift R).mapActionsInverseFiberIso
              (prescribedActionCharacterFamilyBasePoint χ a hR ha hc hz hχ hk hχ₀ hb hab)
              (fun p ↦ (relativeDiscreteCentralCharacterModulesEquivalence.{u} hk
                (hχ₀ p)).isEquivalence_functor) p).hom.app M))) :=
  congrArg₂ (· ≫ ·) (eqToHom_app (congrArg (EquivariantGroupoidLift.transport · g)
    (L.basePoint_eq_mapActions hk hχ₀ hb hab)) _)
      ((L.lift R).mapActionsTransportIso_hom_app _ _ g M)

/-- The inverse components of `TauCeti.RelativeEquivariantLift.basePointTransportIso`, described as
in `TauCeti.RelativeEquivariantLift.basePointTransportIso_hom_app`. -/
@[simp]
lemma basePointTransportIso_inv_app {p q : Γ.obj R} (g : p ⟶ q)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) :
    (L.basePointTransportIso hk hχ₀ hb hab g).inv.app M =
      (relativeDiscreteCentralCharacterModulesEquivalence.{u} hk (hχ₀ q)).functor.map
          (((L.lift R).fiberEquivalence q).functor.map (((L.lift R).jointMap g).map
            (((L.lift R).mapActionsInverseFiberIso
              (prescribedActionCharacterFamilyBasePoint χ a hR ha hc hz hχ hk hχ₀ hb hab)
              (fun p ↦ (relativeDiscreteCentralCharacterModulesEquivalence.{u} hk
                (hχ₀ p)).isEquivalence_functor) p).inv.app M))) ≫
        eqToHom (congrArg (fun T ↦ (T.transport g).obj
          ((relativeDiscreteCentralCharacterModulesEquivalence.{u} hk (hχ₀ p)).functor.obj M))
            (L.basePoint_eq_mapActions hk hχ₀ hb hab).symm) :=
  congrArg₂ (· ≫ ·) ((L.lift R).mapActionsTransportIso_inv_app _ _ g M)
    (eqToHom_app (congrArg (EquivariantGroupoidLift.transport · g)
      (L.basePoint_eq_mapActions hk hχ₀ hb hab).symm) _)

/-- The categories of the value over the base ring are preadditive, as full subcategories of
modules. -/
instance preadditiveFiberBasePoint
    (hχb : ∀ p h, (χ₀ p).comp (Subalgebra.centerCongr (b h).symm).toAlgHom = χ₀ p) (p : Γ.obj R) :
    Preadditive (EquivariantGroupoidLift.fiber (fun p ↦
      letI := b.discreteCentralCharacterMonoidalLeftAction.{u} (χ₀ p) hb (hχb p)
      pseudofunctor (H.obj R) (discreteCentralCharacterModules.{u} (χ₀ p)).FullSubcategory) p) :=
  inferInstanceAs (Preadditive (discreteCentralCharacterModules.{u} (χ₀ p)).FullSubcategory)

/-- The categories of the value over the base ring are `k`-linear, as full subcategories of
modules. -/
instance linearFiberBasePoint
    (hχb : ∀ p h, (χ₀ p).comp (Subalgebra.centerCongr (b h).symm).toAlgHom = χ₀ p) (p : Γ.obj R) :
    CategoryTheory.Linear k (EquivariantGroupoidLift.fiber (fun p ↦
      letI := b.discreteCentralCharacterMonoidalLeftAction.{u} (χ₀ p) hb (hχb p)
      pseudofunctor (H.obj R) (discreteCentralCharacterModules.{u} (χ₀ p)).FullSubcategory) p) :=
  inferInstanceAs
    (CategoryTheory.Linear k (discreteCentralCharacterModules.{u} (χ₀ p)).FullSubcategory)

/-- The value of a relative lift over the base ring is `k`-linear exactly when the transport
functors of the relative lift over `R` are `k`-linear. -/
theorem isLinear_basePoint_iff :
    (L.basePoint hk hχ₀ hb hab).IsLinear k ↔ (L.lift R).IsLinear k := by
  rw [basePoint_eq_mapActions]
  let φ := prescribedActionCharacterFamilyBasePoint χ a hR ha hc hz hχ hk hχ₀ hb hab
  -- The components of `φ` are the equivalences of the fibers, by definition.
  have (p : Γ.obj R) : Functor.Linear k (show EquivariantGroupoidLift.fiber (prescribedAction
      (prescribedCharacterFamily χ a hR ha hc hz hχ) R) p ⥤ EquivariantGroupoidLift.fiber (fun p ↦
        letI := b.discreteCentralCharacterMonoidalLeftAction.{u} (χ₀ p) hb fun h ↦
          comp_centerCongr_symm_of_one_tmul hk (hz R h) (hab h) (χ₀ p)
        pseudofunctor (H.obj R) (discreteCentralCharacterModules.{u} (χ₀ p)).FullSubcategory) p
      from ((φ p).app ⟨SingleObj.star _⟩).toFunctor) :=
    linear_relativeDiscreteCentralCharacterModulesEquivalence_functor.{u} hk (hχ₀ p)
  exact (L.lift R).isLinear_mapActions_iff k φ _

end RelativeEquivariantLift

end Family

end TauCeti
