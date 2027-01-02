/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Extension of scalars from abelian groups to modules

For a commutative ring `Λ`, tensoring with `Λ` over `ℤ` turns an abelian group `A` into the
`Λ`-module `Λ ⊗[ℤ] A`. This is the functor `AddCommGrpCat.extendScalars Λ`, left adjoint to the
forgetful functor from `Λ`-modules to abelian groups (`AddCommGrpCat.extendScalarsAdj`): a
`Λ`-linear map `Λ ⊗[ℤ] A → M` is the same as an additive map `A → M`. Up to the equivalence between
abelian groups and `ℤ`-modules it is Mathlib's extension of scalars along `ℤ → Λ`; it is written
here with the tensor product itself, so that its values are `Λ ⊗[ℤ] A` and the unit of the
adjunction is `a ↦ 1 ⊗ a`.

The functor is used to change the coefficients of sheaves of abelian groups which are killed by an
integer `n`, such as the sheaf `μ_n` of `n`-th roots of unity, to coefficients in a ring `Λ` with
`n Λ = 0`. Two computations make this concrete:

* if `n = 0` in `Λ`, then `Λ ⊗[ℤ] ℤ/n` is `Λ`
  (`AddCommGrpCat.extendScalarsObjZModIso`), so that a group which is locally `ℤ/n` becomes a
  module which is locally free of rank one;
* if `Λ` is a quotient `ℤ/n` of `ℤ` and `A` is killed by `n`, then the unit `A → Λ ⊗[ℤ] A` is an
  isomorphism (`AddCommGrpCat.isIso_extendScalarsAdj_unit_app`), so that nothing changes.
-/

public section

universe u

open CategoryTheory TensorProduct

namespace AddCommGrpCat

variable (Λ : Type u) [CommRing Λ]

/-- **Extension of scalars from `ℤ` to `Λ`.** The functor sending an abelian group `A` to the
`Λ`-module `Λ ⊗[ℤ] A`. -/
noncomputable abbrev extendScalars : AddCommGrpCat.{u} ⥤ ModuleCat.{u} Λ where
  obj A := ModuleCat.of Λ (Λ ⊗[ℤ] A)
  map f := ModuleCat.ofHom (f.hom.toIntLinearMap.baseChange Λ)
  map_id _ := ModuleCat.hom_ext <| TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl
  map_comp _ _ := ModuleCat.hom_ext <| TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl

/-- Extension of scalars is left adjoint to the forgetful functor from `Λ`-modules to abelian
groups: a `Λ`-linear map `Λ ⊗[ℤ] A → M` is determined by the additive map `a ↦ f (1 ⊗ a)`. -/
noncomputable def extendScalarsAdj :
    extendScalars Λ ⊣ forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv A M :=
        { toFun f := AddCommGrpCat.ofHom (((f.hom : Λ ⊗[ℤ] A →ₗ[Λ] M).restrictScalars ℤ ∘ₗ
            TensorProduct.mk ℤ Λ A 1).toAddMonoidHom)
          invFun g := ModuleCat.ofHom
            ((show A →+ M from g.hom).toIntLinearMap.liftBaseChange Λ)
          left_inv f := ModuleCat.hom_ext <| TensorProduct.AlgebraTensorModule.ext fun a x ↦ by
            have h : a ⊗ₜ[ℤ] x = a • ((1 : Λ) ⊗ₜ[ℤ] x) := by rw [smul_tmul', smul_eq_mul, mul_one]
            simp [h]
          right_inv g := by ext; simp }
      homEquiv_naturality_left_symm f g := ModuleCat.hom_ext <|
        TensorProduct.AlgebraTensorModule.ext fun a x ↦ rfl
      homEquiv_naturality_right f g := rfl }

instance : (extendScalars Λ).IsLeftAdjoint :=
  (extendScalarsAdj Λ).isLeftAdjoint

/-- The forgetful functor from `Λ`-modules to abelian groups is a right adjoint, so that it
preserves limits of every size; in particular postcomposition with it preserves sheaves on large
sites such as the small étale site of a scheme. -/
instance : (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).IsRightAdjoint :=
  (extendScalarsAdj Λ).isRightAdjoint

variable {Λ}

/-- The bijection of `extendScalarsAdj` sends a `Λ`-linear map `f : Λ ⊗[ℤ] A → M` to
`x ↦ f (1 ⊗ x)`. -/
lemma extendScalarsAdj_homEquiv_apply {A : AddCommGrpCat.{u}} {M : ModuleCat.{u} Λ}
    (f : (extendScalars Λ).obj A ⟶ M) (x : A) :
    ((extendScalarsAdj Λ).homEquiv A M f).hom x = f.hom ((1 : Λ) ⊗ₜ x) :=
  (rfl)

/-- The inverse bijection of `extendScalarsAdj` sends an additive map `g : A → M` to the
`Λ`-linear map `a ⊗ x ↦ a • g x`. -/
lemma extendScalarsAdj_homEquiv_symm_apply_tmul {A : AddCommGrpCat.{u}} {M : ModuleCat.{u} Λ}
    (g : A ⟶ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj M) (a : Λ) (x : A) :
    (((extendScalarsAdj Λ).homEquiv A M).symm g).hom (a ⊗ₜ x) =
      -- `g x` is an element of `M`, whose `Λ`-action is not found on the forgetful image of `M`.
      HSMul.hSMul (β := M) a (g.hom x) :=
  (rfl)

/-- The unit of `extendScalarsAdj` sends `x` to `1 ⊗ x`. -/
@[simp]
lemma extendScalarsAdj_unit_app_apply (A : AddCommGrpCat.{u}) (x : A) :
    dsimp% ((extendScalarsAdj Λ).unit.app A).hom x = (1 : Λ) ⊗ₜ x :=
  (rfl)

/-- The counit of `extendScalarsAdj` sends `a ⊗ m` to `a • m`. -/
@[simp]
lemma extendScalarsAdj_counit_app_tmul (M : ModuleCat.{u} Λ) (a : Λ) (m : M) :
    dsimp% ((extendScalarsAdj Λ).counit.app M).hom (a ⊗ₜ m) = a • m :=
  (rfl)

/-- **`Λ ⊗[ℤ] ℤ/n = Λ` when `n = 0` in `Λ`.** The isomorphism sends `a ⊗ c` to `a c`. -/
noncomputable def extendScalarsObjZModIso {n : ℕ} (hn : (n : Λ) = 0) :
    (extendScalars Λ).obj (AddCommGrpCat.of (ULift.{u} (ZMod n))) ≅ ModuleCat.of Λ Λ :=
  letI := ZMod.algebra' Λ (ringChar Λ) (ringChar.dvd hn)
  haveI : CompatibleSMul ℤ (ZMod n) Λ (ZMod n) :=
    .of_algebraMap_surjective _ _ ZMod.intCast_surjective
  (AlgebraTensorModule.congr (.refl Λ Λ) AddEquiv.ulift.toIntLinearEquiv ≪≫ₗ
    (equivOfCompatibleSMul ℤ (ZMod n) Λ Λ (ZMod n)).symm ≪≫ₗ
    AlgebraTensorModule.rid (ZMod n) Λ Λ).toModuleIso

/-- `extendScalarsObjZModIso` sends `a ⊗ c` to `a c`. -/
@[simp]
lemma extendScalarsObjZModIso_hom_tmul {n : ℕ} (hn : (n : Λ) = 0) (a : Λ) (x : ULift.{u} (ZMod n)) :
    (extendScalarsObjZModIso hn).hom (a ⊗ₜ x) = a * (x.down.cast : Λ) := by
  simp [extendScalarsObjZModIso, equivOfCompatibleSMul, Algebra.smul_def, mul_comm]
  -- What remains is `algebraMap (ZMod n) Λ (AddEquiv.ulift x) = x.down.cast`: the algebra map of
  -- `ZMod.algebra'` is the cast `ZMod n →+* Λ`, and `AddEquiv.ulift` is `ULift.down`, both by
  -- definition, with no Mathlib lemma stating either.
  rfl

/-- `extendScalarsObjZModIso` sends `a ⊗ k` to `a k` for an integer `k`. -/
lemma extendScalarsObjZModIso_hom_tmul_intCast {n : ℕ} (hn : (n : Λ) = 0) (a : Λ) (k : ℤ) :
    (extendScalarsObjZModIso hn).hom (a ⊗ₜ (k : ULift.{u} (ZMod n))) = a * k := by
  rw [extendScalarsObjZModIso_hom_tmul, ULift.down_intCast, ZMod.cast_intCast (ringChar.dvd hn)]

/-- The inverse of `extendScalarsObjZModIso` sends `a` to `a ⊗ 1`. -/
@[simp]
lemma extendScalarsObjZModIso_inv_apply {n : ℕ} (hn : (n : Λ) = 0) (a : Λ) :
    (extendScalarsObjZModIso hn).inv a = a ⊗ₜ ULift.up 1 := by
  rfl

/-- **`Λ ⊗[ℤ] A = A` for a quotient `Λ` of `ℤ` whose kernel kills `A`.** If `ℤ → Λ` is surjective,
so that `Λ` is `ℤ/n` for `n = ringChar Λ`, and every integer which vanishes in `Λ` kills `A`, then
the unit `A → Λ ⊗[ℤ] A`, `x ↦ 1 ⊗ x`, is an isomorphism. -/
theorem isIso_extendScalarsAdj_unit_app (hΛ : Function.Surjective (Int.cast : ℤ → Λ))
    (A : AddCommGrpCat.{u}) (hA : ∀ k : ℤ, (k : Λ) = 0 → ∀ x : A, k • x = 0) :
    IsIso ((extendScalarsAdj Λ).unit.app A) := by
  -- The ring map `ℤ → End A` factors through `Λ`, which makes `A` a `Λ`-module.
  let φ : Λ →+* AddMonoid.End A := RingHom.liftOfSurjective (Int.castRingHom Λ) hΛ
    ⟨Int.castRingHom _, fun k hk ↦ by
      ext x
      simpa [AddMonoid.End.intCast_apply] using hA k hk x⟩
  let _ : Module Λ A := Module.compHom A φ
  have : CompatibleSMul ℤ Λ Λ A := .of_algebraMap_surjective _ _ hΛ
  -- The unit `x ↦ 1 ⊗ x` is the inverse of `Λ ⊗[ℤ] A ≃ A`, `a ⊗ x ↦ a • x`.
  let e := lidOfCompatibleSMul ℤ Λ A
  refine ⟨AddCommGrpCat.ofHom e.toAddMonoidHom, ?_, ?_⟩
  · ext x
    exact e.apply_symm_apply x
  · ext t
    exact e.symm_apply_apply t

end AddCommGrpCat
