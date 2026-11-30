/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.ULift
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Functor.RingEquivEnd
public import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Endomorphisms in `ModuleCat`

An automorphism of a ring as a module over itself sends one to a unit. Consequently,
the scalar comparing the images of one under two isomorphisms is a unit as well.

A natural number `e` kills a module `M` exactly when the endomorphism `e • 𝟙 M` vanishes
(`ModuleCat.nsmul_id_eq_zero_iff`).

`TauCeti.rightRegularEnd` is the ring homomorphism from a ring to the endomorphisms of its
lifted right regular module. `TauCeti.rightRegularEnd_asHom` computes it as left multiplication.

An `R`-linear, additive, fully faithful functor `F : ModuleCat A ⥤ ModuleCat B`, for instance a
Morita equivalence, identifies the endomorphism algebras:
`Module.End A M ≃ₐ[R] Module.End B (F M)`
(`CategoryTheory.Functor.FullyFaithful.moduleEndAlgEquiv`, with `moduleEndAlgEquiv_apply` and
`moduleEndAlgEquiv_symm_apply`).

For a full subcategory `S.FullSubcategory` of `ModuleCat R` containing an object `R₀` linearly
equivalent to `R`, right multiplication identifies `R` with `End (op R₀)`
(`CategoryTheory.ObjectProperty.regularMulRightEndRingEquiv`).
-/

public noncomputable section

open CategoryTheory

namespace TauCeti

universe u v

/-- Left multiplication gives a ring homomorphism to the endomorphisms of the right
regular module, lifted to the caller's module universe. -/
def rightRegularEnd {A : Type u} [Ring A] :
    A →+* End (ModuleCat.of Aᵐᵒᵖ (ULift.{v} A)) :=
  (((RingEquiv.moduleEndSelfOp A).trans
    (ULift.moduleEquiv (R := Aᵐᵒᵖ) (M := A)).symm.conjRingEquiv).trans
      (ModuleCat.endRingEquiv (ModuleCat.of Aᵐᵒᵖ (ULift.{v} A))).symm).toRingHom

/-- The endomorphism of the lifted right regular module associated to `a` is lifted
left multiplication by `a`. -/
@[simp]
theorem rightRegularEnd_asHom {A : Type u} [Ring A] (a : A) :
    (rightRegularEnd.{u, v} a).asHom = ModuleCat.ofHom
      (ULift.moduleEquiv.symm.toLinearMap ∘ₗ LinearMap.mulLeft Aᵐᵒᵖ a ∘ₗ
        ULift.moduleEquiv.toLinearMap) :=
  (rfl)

end TauCeti

namespace ModuleCat

universe u

variable {R : Type u} [Ring R]

/-- An automorphism of the rank-one free module sends one to a unit. -/
theorem isUnit_apply_one_of_isIso (f : ModuleCat.of R R ⟶ ModuleCat.of R R) [IsIso f] :
    IsUnit (f 1) :=
  (((Module.End.isUnit_iff _).2 (ConcreteCategory.bijective_of_isIso f)).map
    (RingEquiv.moduleEndSelf R).symm).unop

/-- The scalar comparing the images of one under two module isomorphisms is a unit. -/
theorem isUnit_of_apply_one_eq_smul {M : ModuleCat R}
    (f g : ModuleCat.of R R ⟶ M) [IsIso f] [IsIso g] {a : R}
    (h : g 1 = a • f 1) : IsUnit a := by
  have hu := isUnit_apply_one_of_isIso (g ≫ inv f)
  simpa only [CategoryTheory.comp_apply, h, map_smul, IsIso.hom_inv_id_apply,
    smul_eq_mul, mul_one] using hu

/-- A natural number `e` kills a module `M`, in the sense that `e • 𝟙 M = 0`, exactly when
`e • x = 0` for every element `x` of `M`. -/
theorem nsmul_id_eq_zero_iff {M : ModuleCat R} {e : ℕ} : e • 𝟙 M = 0 ↔ ∀ x : M, e • x = 0 :=
  ⟨fun h x ↦ by simpa using congr($h x), fun h ↦ by ext x; simpa using h x⟩

end ModuleCat

universe w

open scoped ModuleCat.Algebra

namespace CategoryTheory.Functor.FullyFaithful

variable (R : Type*) [CommSemiring R] {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {F : ModuleCat.{v} A ⥤ ModuleCat.{w} B} [F.Additive] [F.Linear R] (hF : F.FullyFaithful)

/-- An `R`-linear fully faithful functor `F` between module categories, for instance a Morita
equivalence, identifies the endomorphism algebra of a module `M` with that of `F M`. -/
noncomputable def moduleEndAlgEquiv (M : ModuleCat.{v} A) :
    Module.End A M ≃ₐ[R] Module.End B (F.obj M) :=
  AlgEquiv.ofRingEquiv (f := (ModuleCat.endRingEquiv M).symm.trans
    ((hF.ringEquivEnd M).trans (ModuleCat.endRingEquiv (F.obj M)))) fun r ↦ by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, ModuleCat.endRingEquiv_apply,
      Functor.FullyFaithful.ringEquivEnd_apply_asHom]
    -- The endomorphism `algebraMap R _ r` of `M` is `r • 𝟙 M`, and `F` is `R`-linear.
    change (F.map (r • 𝟙 M)).hom = _
    rw [F.map_smul, F.map_id, ModuleCat.hom_smul, ModuleCat.hom_id,
      Module.algebraMap_end_eq_smul_id]

@[simp]
theorem moduleEndAlgEquiv_apply (M : ModuleCat.{v} A) (f : Module.End A M) :
    hF.moduleEndAlgEquiv R M f = (F.map (ModuleCat.ofHom f)).hom := by
  simp only [moduleEndAlgEquiv, AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply,
    ModuleCat.endRingEquiv_apply, Functor.FullyFaithful.ringEquivEnd_apply_asHom]
  -- `((ModuleCat.endRingEquiv M).symm f).asHom` is `ModuleCat.ofHom f` by definition of
  -- `ModuleCat.endRingEquiv`, which has no simp lemma in this form.
  rfl

@[simp]
theorem moduleEndAlgEquiv_symm_apply (M : ModuleCat.{v} A) (g : Module.End B (F.obj M)) :
    (hF.moduleEndAlgEquiv R M).symm g = (hF.preimage (ModuleCat.ofHom g)).hom := by
  rw [AlgEquiv.symm_apply_eq, moduleEndAlgEquiv_apply]
  exact congrArg ModuleCat.Hom.hom (hF.map_preimage (ModuleCat.ofHom g)).symm

end CategoryTheory.Functor.FullyFaithful

namespace CategoryTheory.ObjectProperty

open Opposite

universe u

variable {R : Type u} [Ring R] (S : ObjectProperty (ModuleCat.{v} R))

/-- For a full subcategory `S.FullSubcategory` of `ModuleCat R` containing an object `R₀` linearly
equivalent to `R`, right multiplication identifies `R` with the endomorphism ring of `op R₀`. -/
noncomputable def regularMulRightEndRingEquiv {R₀ : S.FullSubcategory} (eR : R₀.obj ≃ₗ[R] R) :
    R ≃+* End (op R₀) :=
  (RingEquiv.opOp R).trans <|
    (((RingEquiv.moduleEndSelf R).trans <|
      (eR.symm.conjRingEquiv.trans <|
        ((ModuleCat.endRingEquiv R₀.obj).symm.trans
          (S.fullyFaithfulι.ringEquivEnd R₀).symm))).op.trans (endOpRingEquiv R₀))

/-- Under `CategoryTheory.ObjectProperty.regularMulRightEndRingEquiv`, `r : R` acts on `R₀` by
right multiplication transported along `eR`. -/
@[simp]
theorem regularMulRightEndRingEquiv_apply_asHom {R₀ : S.FullSubcategory} (eR : R₀.obj ≃ₗ[R] R)
    (r : R) :
    (S.regularMulRightEndRingEquiv eR r).asHom =
      (ObjectProperty.homMk
        (ModuleCat.ofHom (eR.symm.toLinearMap ∘ₗ LinearMap.mulRight R r ∘ₗ eR.toLinearMap)) :
          R₀ ⟶ R₀).op := by
  let f : Module.End R R₀.obj :=
    eR.symm.conjRingEquiv (RingEquiv.moduleEndSelf R (MulOpposite.op r))
  let g : End R₀.obj := (ModuleCat.endRingEquiv R₀.obj).symm f
  have h1 :
      ((S.regularMulRightEndRingEquiv eR r).asHom.unop).hom =
        S.ι.map ((S.fullyFaithfulι.ringEquivEnd R₀).symm g).asHom := by
    simp only [regularMulRightEndRingEquiv, RingEquiv.trans_apply, endOpRingEquiv_apply_asHom,
      Quiver.Hom.unop_op, RingEquiv.opOp_apply, RingEquiv.op_apply_apply,
      MulOpposite.unop_op, ObjectProperty.ι_map, g, f]
  have h2 :
      S.ι.map ((S.fullyFaithfulι.ringEquivEnd R₀).symm g).asHom = g.asHom := by
    rw [S.fullyFaithfulι.ringEquivEnd_symm_apply_asHom]
    exact S.fullyFaithfulι.map_preimage _
  have h3 : g.asHom.hom = f := by
    rw [← ModuleCat.endRingEquiv_apply]
    exact (ModuleCat.endRingEquiv R₀.obj).apply_symm_apply f
  have h4 : f = eR.symm.toLinearMap ∘ₗ LinearMap.mulRight R r ∘ₗ eR.toLinearMap := by
    ext x
    simp [f]
  exact congrArg Quiver.Hom.op (ObjectProperty.hom_ext _
    (h1.trans (h2.trans (ModuleCat.hom_ext (h3.trans h4)))))

/-- The inverse of `CategoryTheory.ObjectProperty.regularMulRightEndRingEquiv` evaluates `f` at
the image of `1 : R` and transports back along `eR`. -/
@[simp]
theorem regularMulRightEndRingEquiv_symm_apply {R₀ : S.FullSubcategory} (eR : R₀.obj ≃ₗ[R] R)
    (f : End (op R₀)) :
    (S.regularMulRightEndRingEquiv eR).symm f = eR (f.asHom.unop.hom (eR.symm 1)) := by
  have h : (S.regularMulRightEndRingEquiv eR ((S.regularMulRightEndRingEquiv eR).symm f)).asHom =
      f.asHom :=
    congrArg End.asHom ((S.regularMulRightEndRingEquiv eR).apply_symm_apply f)
  rw [regularMulRightEndRingEquiv_apply_asHom] at h
  have h' := congrArg (fun k : (op R₀ ⟶ op R₀) ↦ k.unop.hom (eR.symm 1)) h
  simpa only [Quiver.Hom.unop_op, ObjectProperty.homMk_hom, ModuleCat.hom_ofHom,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulRight_apply,
    LinearEquiv.apply_symm_apply, one_mul, LinearEquiv.symm_apply_eq] using h'

end CategoryTheory.ObjectProperty

