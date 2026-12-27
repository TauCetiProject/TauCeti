/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.BaseChange

/-!
# Monoidal scalar extension of finite comodules

For a commutative `R`-algebra `A`, scalar extension from finitely generated comodules to
`A`-semimodules is a strong monoidal functor. Its tensorator is inverse base-change
distributivity and its unit comparison is `A ≃ A ⊗[R] R`.

The functor is the composite of the monoidal functor `TauCeti.FGComoduleCat.baseChange` with the
functor that forgets the coaction, by `TauCeti.FGComoduleCat.baseChangeCompForget₂Iso`. The
comparisons are those of Mathlib's monoidal structure on `ModuleCat.extendScalars` in
`Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction`, for semimodules and the finite comodule
source category.

## Main declarations

* `TauCeti.FGComoduleCat.instMonoidalScalarExtensionFunctor`: scalar extension is monoidal.
* `TauCeti.FGComoduleCat.scalarExtensionMonoidalFunctor`: scalar extension bundled as a lax
  monoidal functor.
* `TauCeti.FGComoduleCat.scalarExtensionFunctor_μ`: the tensorator formula.
* `TauCeti.FGComoduleCat.scalarExtensionFunctor_ε`: the unit-comparison formula.
* `TauCeti.FGComoduleCat.scalarExtensionFunctor_δ`: the inverse tensorator formula.
* `TauCeti.FGComoduleCat.scalarExtensionFunctor_η`: the inverse unit-comparison formula.
* `TauCeti.FGComoduleCat.isMonoidal_of_endomorphism_components`: a natural endomorphism of
  scalar extension whose linear components preserve tensor products is monoidal.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v

variable (R : Type u) [CommSemiring R]
variable (H : Type v) [Semiring H] [Bialgebra R H]
variable (A : Type u) [CommSemiring A] [Algebra R A]

/-- Scalar extension from finitely generated comodules to semimodules is strong monoidal. It is the
composite of the monoidal functors `baseChange` and `forget₂`. -/
noncomputable instance instMonoidalScalarExtensionFunctor :
    (scalarExtensionFunctor.{u, v, u, u} R H A).Monoidal :=
  Functor.Monoidal.transport (baseChangeCompForget₂Iso R H A)

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The scalar-extension functor on finite comodules, bundled as a lax monoidal functor. -/
@[expose] noncomputable def scalarExtensionMonoidalFunctor :
    LaxMonoidalFunctor (FGComoduleCat.{u, v, u} R H) (SemimoduleCat.{u} A) :=
  LaxMonoidalFunctor.of (scalarExtensionFunctor R H A)

/-- The underlying functor of bundled monoidal scalar extension is scalar extension. -/
@[simp]
theorem scalarExtensionMonoidalFunctor_toFunctor :
    (scalarExtensionMonoidalFunctor R H A).toFunctor = scalarExtensionFunctor R H A := by
  rfl

-- In the next four proofs, the rewriting leaves the comparison of the composite
-- `baseChange ⋙ forget₂`. The comparisons of `forget₂` are identities by definition, and those of
-- `baseChange` are the displayed linear maps by definition (`baseChange_μ_toLinearMap`).
/-- Formula for the tensorator of finite-comodule scalar extension. -/
theorem scalarExtensionFunctor_μ (M N : FGComoduleCat.{u, v, u} R H) :
    μ (scalarExtensionFunctor R H A) M N =
      (eqToHom (scalarExtensionFunctor_obj R H A M) ⊗ₘ
          eqToHom (scalarExtensionFunctor_obj R H A N)) ≫
        SemimoduleCat.ofHom
          (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm.toLinearMap ≫
          eqToHom (scalarExtensionFunctor_obj R H A (M ⊗ N)).symm := by
  rw [Functor.Monoidal.transport_μ (baseChangeCompForget₂Iso R H A) M N,
    baseChangeCompForget₂Iso_inv_app, baseChangeCompForget₂Iso_inv_app,
    baseChangeCompForget₂Iso_hom_app]
  rfl

/-- Formula for the unit comparison of finite-comodule scalar extension. -/
theorem scalarExtensionFunctor_ε :
    ε (scalarExtensionFunctor.{u, v, u, u} R H A) =
      SemimoduleCat.ofHom
          (TensorProduct.AlgebraTensorModule.rid R A A).symm.toLinearMap ≫
        eqToHom (scalarExtensionFunctor_obj R H A (𝟙_ (FGComoduleCat R H))).symm := by
  rw [Functor.Monoidal.transport_ε (baseChangeCompForget₂Iso R H A),
    baseChangeCompForget₂Iso_hom_app]
  rfl

/-- Formula for the inverse tensorator of finite-comodule scalar extension. -/
theorem scalarExtensionFunctor_δ (M N : FGComoduleCat.{u, v, u} R H) :
    δ (scalarExtensionFunctor R H A) M N =
      eqToHom (scalarExtensionFunctor_obj R H A (M ⊗ N)) ≫
        SemimoduleCat.ofHom
          (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).toLinearMap ≫
          (eqToHom (scalarExtensionFunctor_obj R H A M).symm ⊗ₘ
            eqToHom (scalarExtensionFunctor_obj R H A N).symm) := by
  rw [Functor.Monoidal.transport_δ (baseChangeCompForget₂Iso R H A) M N,
    baseChangeCompForget₂Iso_inv_app, baseChangeCompForget₂Iso_hom_app,
    baseChangeCompForget₂Iso_hom_app]
  rfl

/-- Formula for the inverse unit comparison of finite-comodule scalar extension. -/
theorem scalarExtensionFunctor_η :
    η (scalarExtensionFunctor.{u, v, u, u} R H A) =
      eqToHom (scalarExtensionFunctor_obj R H A (𝟙_ (FGComoduleCat R H))) ≫
        SemimoduleCat.ofHom
          (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap := by
  rw [Functor.Monoidal.transport_η (baseChangeCompForget₂Iso R H A),
    baseChangeCompForget₂Iso_inv_app]
  rfl

/-- A natural endomorphism of scalar extension that is an epimorphism at the tensor unit is
monoidal when its transported linear components preserve tensor products. Preservation of the
tensor unit follows (`CategoryTheory.NatTrans.IsMonoidal.of_tensor`). -/
theorem isMonoidal_of_endomorphism_components
    (F : ∀ M : FGComoduleCat.{u, v, u} R H, Module.End A (A ⊗[R] M))
    (τ : scalarExtensionFunctor R H A ⟶ scalarExtensionFunctor R H A)
    [Epi (τ.app (𝟙_ (FGComoduleCat.{u, v, u} R H)))]
    (happ : ∀ M : FGComoduleCat.{u, v, u} R H,
      τ.app M =
        eqToHom (scalarExtensionFunctor_obj R H A M) ≫
          SemimoduleCat.ofHom (F M) ≫
            eqToHom (scalarExtensionFunctor_obj R H A M).symm)
    (htensor : ∀ M N : FGComoduleCat.{u, v, u} R H,
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm.toLinearMap.comp
          (TensorProduct.map (F M) (F N)) =
        (F (M ⊗ N : FGComoduleCat R H)).comp
            (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm.toLinearMap) :
    NatTrans.IsMonoidal τ := by
  refine NatTrans.IsMonoidal.of_tensor _ fun M N ↦ ?_
  -- The ascribed categorical type is load-bearing: `congrArg` on its own yields the
  -- definitionally equal `LinearMap.comp`/`TensorProduct.map` spelling, which `erw` matches
  -- syntactically and so would not find.
  have htensor_cat :
      SemimoduleCat.ofHom
            (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm.toLinearMap ≫
          SemimoduleCat.ofHom (F (M ⊗ N : FGComoduleCat R H)) =
        (SemimoduleCat.ofHom (F M) ⊗ₘ SemimoduleCat.ofHom (F N)) ≫
          SemimoduleCat.ofHom
            (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm.toLinearMap :=
    congrArg SemimoduleCat.ofHom (htensor M N).symm
  erw [scalarExtensionFunctor_μ,
    happ, happ, happ]
  rw [← MonoidalCategory.tensorHom_comp_tensorHom,
    ← MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [cancel_epi]
  erw [Category.assoc, eqToHom_trans_assoc]
  simp only [MonoidalCategory.tensorHom_comp_tensorHom_assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id]
  erw [← Category.assoc, htensor_cat, Category.assoc]

end TauCeti.FGComoduleCat
