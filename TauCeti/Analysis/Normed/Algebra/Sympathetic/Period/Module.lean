/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.RingTheory.FiniteLength
public import TauCeti.Analysis.Normed.Algebra.Sympathetic.Period.Basic

import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Module.DiscreteValuationRing.Basic
import TauCeti.Analysis.Normed.Algebra.Sympathetic.Perfectoid.Base
import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.Length

/-!
# The period Vector Space of a module over `B_dR⁺(C)`

Let `C` be a normed extension of `ℚ_p` whose closed unit ball is `p`-adically complete. For a
sympathetic algebra `Λ` over `C`, the ring `B_dR⁺(Λ)` is an algebra over `B_dR⁺(C)`. A module `M`
over `B_dR⁺(C)` therefore gives a sympathetic Vector Space

* `Λ ↦ B_dR⁺(Λ) ⊗ M`, the tensor product being taken over `B_dR⁺(C)`,

on which `B_dR⁺` acts: the *period Vector Space* of `M`. For `M = B_dR⁺(C)` it is `B_dR⁺`, and for
`M = B_dR⁺(C) / (ker θ)^m` it is `B_m`.

If there is a sympathetic algebra over `C` at all, then `C` is perfectoid
(`TauCeti.SympatheticAlgebra.isPerfectoidTateRing_base`), so `B_dR⁺(C)` is a discrete valuation ring
with maximal ideal `ker θ`, and a generator of `ker θ` is a nonzerodivisor in every `B_dR⁺(Λ)`.
Hence `B_dR⁺(Λ)` is flat over `B_dR⁺(C)`, the functor `M ↦ (Λ ↦ B_dR⁺(Λ) ⊗ M)` is exact, and a
filtration of `M` gives a filtration of its period Vector Space. For finitely generated `M` one
obtains a dévissage to `B_dR⁺` and `𝕍¹`, and for `M` of finite length a dévissage to `𝕍¹` alone.

## Main definitions

* `TauCeti.SympatheticAlgebra.algebraBDeRhamPlus`: `B_dR⁺(Λ)` as an algebra over `B_dR⁺(C)`.
* `TauCeti.SympatheticVectorSpace.periodModule`: the period Vector Space of a module.
* `TauCeti.SympatheticVectorSpace.periodModuleFunctor`: its functoriality in the module.
* `TauCeti.SympatheticVectorSpace.periodModuleSelfIso`,
  `TauCeti.SympatheticVectorSpace.periodModuleQuotientPowIso`: the period Vector Spaces of modules
  isomorphic to `B_dR⁺(C)` and to `B_dR⁺(C) / (ker θ)^m` are `B_dR⁺` and `B_m`.

## Main results

* `TauCeti.SympatheticAlgebra.flat_bDeRhamPlus`: `B_dR⁺(Λ)` is flat over `B_dR⁺(C)`.
* The functor `M ↦ (Λ ↦ B_dR⁺(Λ) ⊗ M)` is exact: it preserves finite limits and finite colimits.
  These properties are instances.
* `TauCeti.SympatheticVectorSpace.exists_isFiniteLength_periodModule_iso_bDeRhamPlusQuotientPow`:
  `B_m` is the period Vector Space of a module of finite length in the universe of the sympathetic
  algebras.
* `TauCeti.SympatheticVectorSpace.prop_periodModule_of_finite`,
  `TauCeti.SympatheticVectorSpace.prop_periodModule_of_isFiniteLength`,
  `TauCeti.SympatheticVectorSpace.prop_bDeRhamPlusQuotientPow`: a class of Vector Spaces which
  contains zero and `𝕍¹` and is closed under extensions contains the period Vector Spaces of the
  modules of finite length, in particular every `B_m`; if it also contains `B_dR⁺`, it contains the
  period Vector Spaces of all finitely generated modules.

## References

* P. Colmez and W. Nizioł, *On the cohomology of `p`-adic analytic spaces, II: The
  `C_st`-conjecture* (2025), §3.
* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), 59–111.
-/

public section

universe u v

open CategoryTheory Ideal TauCeti.Huber TauCeti.Perfectoid
open scoped TensorProduct

namespace TauCeti

section Definition

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C]
  [IsAdicComplete (span {(p : powerBoundedSubring C)}) (powerBoundedSubring C)]

namespace SympatheticAlgebra

/-- For a sympathetic algebra `Λ`, the ring `B_dR⁺(Λ)` is an algebra over `B_dR⁺(C)` through the
structure map `C → Λ`. -/
noncomputable scoped instance algebraBDeRhamPlus (Λ : SympatheticAlgebra.{u, v} p C) :
    Algebra (BDeRhamPlus (powerBoundedSubring C) p) (BDeRhamPlus (powerBoundedSubring Λ) p) :=
  (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ)).toAlgebra

/-- The structure map `B_dR⁺(C) → B_dR⁺(Λ)` is induced by `C → Λ`. -/
@[simp]
theorem algebraMap_bDeRhamPlus_apply (Λ : SympatheticAlgebra.{u, v} p C)
    (b : BDeRhamPlus (powerBoundedSubring C) p) :
    algebraMap _ (BDeRhamPlus (powerBoundedSubring Λ) p) b =
      bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b := (rfl)

instance isScalarTower_padic_bDeRhamPlus (Λ : SympatheticAlgebra.{u, v} p C) :
    IsScalarTower ℚ_[p] (BDeRhamPlus (powerBoundedSubring C) p)
      (BDeRhamPlus (powerBoundedSubring Λ) p) :=
  .of_algebraMap_eq fun x ↦ by simp

variable {Λ Λ' Λ'' : SympatheticAlgebra.{u, v} p C}

/-- The homomorphism `B_dR⁺(Λ) → B_dR⁺(Λ')` induced by a morphism `Λ ⟶ Λ'` of sympathetic algebras,
as a homomorphism of `B_dR⁺(C)`-algebras. -/
noncomputable def bDeRhamPlusAlgHom (f : Λ ⟶ Λ') :
    BDeRhamPlus (powerBoundedSubring Λ) p →ₐ[BDeRhamPlus (powerBoundedSubring C) p]
      BDeRhamPlus (powerBoundedSubring Λ') p where
  __ := bDeRhamPlusMap p (powerBoundedMap f)
  commutes' b := by simp

@[simp]
theorem bDeRhamPlusAlgHom_apply (f : Λ ⟶ Λ') (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    bDeRhamPlusAlgHom f x = bDeRhamPlusMap p (powerBoundedMap f) x := (rfl)

/-- `bDeRhamPlusAlgHom` sends the identity to the identity. -/
@[simp]
theorem bDeRhamPlusAlgHom_id : bDeRhamPlusAlgHom (𝟙 Λ) = AlgHom.id _ _ :=
  AlgHom.ext fun x ↦ by simp

/-- `bDeRhamPlusAlgHom` respects composition. -/
theorem bDeRhamPlusAlgHom_comp (f : Λ ⟶ Λ') (g : Λ' ⟶ Λ'') :
    bDeRhamPlusAlgHom (f ≫ g) = (bDeRhamPlusAlgHom g).comp (bDeRhamPlusAlgHom f) :=
  AlgHom.ext fun x ↦ by simp [powerBoundedMap_comp, bDeRhamPlusMap_comp]

end SympatheticAlgebra

namespace SympatheticVectorSpace

open SympatheticAlgebra

/-- **The period Vector Space of a module** `M` over `B_dR⁺(C)`: the functor
`Λ ↦ B_dR⁺(Λ) ⊗ M`, the tensor product being taken over `B_dR⁺(C)`. -/
@[simps]
noncomputable abbrev periodModule (M : ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p)) :
    SympatheticVectorSpace.{u, v} p C where
  obj Λ := ModuleCat.of ℚ_[p]
    (BDeRhamPlus (powerBoundedSubring Λ) p ⊗[BDeRhamPlus (powerBoundedSubring C) p] M)
  map f := ModuleCat.ofHom (((bDeRhamPlusAlgHom f).toLinearMap.rTensor M).restrictScalars ℚ_[p])
  map_id Λ := by simp
  map_comp f g := by simp [bDeRhamPlusAlgHom_comp, LinearMap.rTensor_comp]

/-- The morphism of period Vector Spaces induced by a morphism of modules. -/
noncomputable def periodModuleMap {M N : ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p)}
    (g : M ⟶ N) : periodModule.{u, v} M ⟶ periodModule N where
  app Λ := ModuleCat.ofHom ((g.hom.lTensor _).restrictScalars ℚ_[p])
  naturality Λ Λ' f := ModuleCat.hom_ext <| by
    simp [← LinearMap.restrictScalars_comp, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]

/-- On `Λ`, the morphism of period Vector Spaces induced by `g` is `1 ⊗ g`. -/
@[simp]
theorem periodModuleMap_app {M N : ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p)}
    (g : M ⟶ N) (Λ : SympatheticAlgebra.{u, v} p C) :
    (periodModuleMap g).app Λ = ModuleCat.ofHom ((g.hom.lTensor _).restrictScalars ℚ_[p]) := (rfl)

/-- `periodModuleMap` sends the identity to the identity. -/
@[simp]
theorem periodModuleMap_id (M : ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p)) :
    periodModuleMap.{u, v} (𝟙 M) = 𝟙 _ :=
  NatTrans.ext <| funext fun Λ ↦ by simp

/-- `periodModuleMap` respects composition. -/
@[reassoc (attr := simp)]
theorem periodModuleMap_comp {M N K : ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p)}
    (f : M ⟶ N) (g : N ⟶ K) :
    periodModuleMap.{u, v} (f ≫ g) = periodModuleMap f ≫ periodModuleMap g :=
  NatTrans.ext <| funext fun Λ ↦ by simp [LinearMap.lTensor_comp]

variable (p C) in
/-- The period Vector Space of a module over `B_dR⁺(C)`, as a functor of the module. -/
@[simps]
noncomputable abbrev periodModuleFunctor :
    ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p) ⥤ SympatheticVectorSpace.{u, v} p C where
  obj M := periodModule M
  map g := periodModuleMap g

instance : (periodModuleFunctor.{u, v} p C).Additive where
  map_add {M N f g} := NatTrans.ext <| funext fun Λ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    simp [LinearMap.lTensor_add]

section SelfIso

variable {M : ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p)}
  (e : M ≃ₗ[BDeRhamPlus (powerBoundedSubring C) p] BDeRhamPlus (powerBoundedSubring C) p)

/-- The period Vector Space of a module isomorphic to `B_dR⁺(C)` is `B_dR⁺`. -/
noncomputable def periodModuleSelfIso : periodModule.{u, v} M ≅ bDeRhamPlus p C :=
  NatIso.ofComponents (fun Λ ↦ (((e.lTensor (BDeRhamPlus (powerBoundedSubring Λ) p)).restrictScalars
      ℚ_[p]).trans ((TensorProduct.AlgebraTensorModule.rid
        (BDeRhamPlus (powerBoundedSubring C) p) (BDeRhamPlus (powerBoundedSubring C) p)
        (BDeRhamPlus (powerBoundedSubring Λ) p)).restrictScalars ℚ_[p])).toModuleIso)
    fun {Λ Λ'} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      simpa [LinearMap.tensorComponent_def, TensorProduct.AlgebraTensorModule.rid_eq_rid,
        ← LinearEquiv.coe_lTensor] using
        LinearMap.tensorComponent_rTensor e.toLinearMap (bDeRhamPlusAlgHom f).toLinearMap x

/-- The isomorphism `B_dR⁺(Λ) ⊗ M ≅ B_dR⁺(Λ)` given by `e : M ≃ B_dR⁺(C)` sends `x ⊗ m` to
`e(m) x`. -/
@[simp]
theorem periodModuleSelfIso_hom_app_tmul (Λ : SympatheticAlgebra.{u, v} p C)
    (x : BDeRhamPlus (powerBoundedSubring Λ) p) (m : M) :
    ((periodModuleSelfIso e).hom.app Λ).hom (x ⊗ₜ m) =
      bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) (e m) * x := by
  simp [periodModuleSelfIso, Algebra.smul_def]

/-- The isomorphism `B_dR⁺(Λ) ≅ B_dR⁺(Λ) ⊗ M` given by `e : M ≃ B_dR⁺(C)` sends `x` to
`x ⊗ e⁻¹(1)`. -/
@[simp]
theorem periodModuleSelfIso_inv_app_apply (Λ : SympatheticAlgebra.{u, v} p C)
    (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    ((periodModuleSelfIso e).inv.app Λ).hom x =
      x ⊗ₜ[BDeRhamPlus (powerBoundedSubring C) p] e.symm 1 := by
  simp [periodModuleSelfIso]

end SelfIso

end SympatheticVectorSpace

end Definition

section Exact

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C]
  [IsAdicComplete (span {(p : powerBoundedSubring C)}) (powerBoundedSubring C)]

namespace SympatheticAlgebra

/-- The ideal of `B_dR⁺(Λ)` generated by the image of `(ker θ)^m ⊆ B_dR⁺(C)` is `(ker θ)^m`. -/
theorem map_ker_fontaineThetaBDeRhamPlus_pow (Λ : SympatheticAlgebra.{u, v} p C) (m : ℕ) :
    (RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ m).map
        (algebraMap _ (BDeRhamPlus (powerBoundedSubring Λ) p)) =
      RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring Λ) p) ^ m := by
  obtain ⟨_, _, _⟩ := Λ.isPerfectoidTateRing_base
  obtain ⟨ξ, -, hξ⟩ := IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineTheta_eq_span
    (p := p) (A := powerBoundedSubring C)
  have ht := ker_fontaineThetaBDeRhamPlus_eq_span _ p hξ
  rw [Ideal.map_pow, ht, Ideal.map_span, Set.image_singleton, algebraMap_bDeRhamPlus_apply,
    IsIntegralPerfectoid.ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamPlusMap p
      (powerBoundedAlgebraMap Λ) ht]

/-- **`B_dR⁺(Λ)` is flat over `B_dR⁺(C)`**, for every sympathetic algebra `Λ`. -/
instance flat_bDeRhamPlus (Λ : SympatheticAlgebra.{u, v} p C) :
    Module.Flat (BDeRhamPlus (powerBoundedSubring C) p)
      (BDeRhamPlus (powerBoundedSubring Λ) p) := by
  obtain ⟨_, _, _⟩ := Λ.isPerfectoidTateRing_base
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  obtain ⟨t, hirr⟩ :=
    IsDiscreteValuationRing.exists_irreducible (BDeRhamPlus (powerBoundedSubring C) p)
  have ht := (maximalIdeal_bDeRhamPlus_powerBoundedSubring p C).symm.trans hirr.maximalIdeal_eq
  -- The image of the uniformizer `t` is a nonzerodivisor.
  have : Module.IsTorsionFree (BDeRhamPlus (powerBoundedSubring C) p)
      (BDeRhamPlus (powerBoundedSubring Λ) p) :=
    (TauCeti.Module.isTorsionFree_iff_isSMulRegular_of_irreducible hirr).mpr <|
      (isSMulRegular_algebraMap_iff (BDeRhamPlus (powerBoundedSubring Λ) p)).mp <| by
        rw [algebraMap_bDeRhamPlus_apply]
        exact (Λ.isRegular_bDeRhamPlusMap_powerBoundedAlgebraMap ht).left.isSMulRegular
  infer_instance

/-- If there is a sympathetic algebra `Λ` over `C`, then `B_dR⁺(C)` is small relative to the
universe of `Λ`. -/
theorem small_bDeRhamPlus_base (Λ : SympatheticAlgebra.{u, v} p C) :
    Small.{v} (BDeRhamPlus (powerBoundedSubring C) p) := by
  obtain ⟨_, _, _⟩ := Λ.isPerfectoidTateRing_base
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  exact small_of_injective (FaithfulSMul.algebraMap_injective _
    (BDeRhamPlus (powerBoundedSubring Λ) p))

end SympatheticAlgebra

namespace SympatheticVectorSpace

open SympatheticAlgebra

private theorem preservesFiniteLimits_and_colimits_periodModuleFunctor :
    Limits.PreservesFiniteLimits (periodModuleFunctor.{u, v} p C) ∧
      Limits.PreservesFiniteColimits (periodModuleFunctor.{u, v} p C) :=
  ((periodModuleFunctor p C).exact_tfae.out 2 4).mp fun S hS ↦
    ShortComplex.exact_of_forall_evaluation _ fun Λ ↦
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr <| by
        simpa using Module.Flat.lTensor_exact (BDeRhamPlus (powerBoundedSubring Λ) p)
          ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS)

/-- The functor `M ↦ (Λ ↦ B_dR⁺(Λ) ⊗ M)` is left exact. -/
instance : Limits.PreservesFiniteLimits (periodModuleFunctor.{u, v} p C) :=
  preservesFiniteLimits_and_colimits_periodModuleFunctor.1

/-- The functor `M ↦ (Λ ↦ B_dR⁺(Λ) ⊗ M)` is right exact. -/
instance : Limits.PreservesFiniteColimits (periodModuleFunctor.{u, v} p C) :=
  preservesFiniteLimits_and_colimits_periodModuleFunctor.2

section QuotientPowIso

variable {M : ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p)} (m : ℕ)
  (e : M ≃ₗ[BDeRhamPlus (powerBoundedSubring C) p] BDeRhamPlus (powerBoundedSubring C) p ⧸
    RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ m)

/-- The period Vector Space of a module isomorphic to `B_dR⁺(C) / (ker θ)^m` is `B_m`. -/
noncomputable def periodModuleQuotientPowIso :
    periodModule.{u, v} M ≅ bDeRhamPlusQuotientPow p C m :=
  (NatIso.ofComponents (fun Λ ↦
    ((((Ideal.quotientEquivAlgOfEq (BDeRhamPlus (powerBoundedSubring Λ) p)
        (map_ker_fontaineThetaBDeRhamPlus_pow Λ m).symm).trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (BDeRhamPlus (powerBoundedSubring Λ) p)
        (RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ m))).toLinearEquiv
          |>.restrictScalars ℚ_[p]).trans
      ((e.symm.lTensor (BDeRhamPlus (powerBoundedSubring Λ) p)).restrictScalars
        ℚ_[p])).toModuleIso)
    fun {Λ Λ'} f ↦ ModuleCat.hom_ext <| LinearMap.ext <|
      Ideal.Quotient.mk_surjective.forall.mpr fun x ↦ by
        simp).symm

/-- The isomorphism `B_m(Λ) ≅ B_dR⁺(Λ) ⊗ M` given by `e : M ≃ B_dR⁺(C) / (ker θ)^m` sends the class
of `x` to `x ⊗ e⁻¹(1)`. -/
@[simp]
theorem periodModuleQuotientPowIso_inv_app_mk (Λ : SympatheticAlgebra.{u, v} p C)
    (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    ((periodModuleQuotientPowIso m e).inv.app Λ).hom (Ideal.Quotient.mk _ x) =
      x ⊗ₜ[BDeRhamPlus (powerBoundedSubring C) p] e.symm 1 := by
  simp [periodModuleQuotientPowIso, Ideal.quotientEquivAlgOfEq_mk]

/-- The isomorphism `B_dR⁺(Λ) ⊗ M ≅ B_m(Λ)` given by `e : M ≃ B_dR⁺(C) / (ker θ)^m` sends
`x ⊗ e⁻¹(b)` to the class of `b x`. -/
@[simp]
theorem periodModuleQuotientPowIso_hom_app_tmul (Λ : SympatheticAlgebra.{u, v} p C)
    (x : BDeRhamPlus (powerBoundedSubring Λ) p) (b : BDeRhamPlus (powerBoundedSubring C) p) :
    ((periodModuleQuotientPowIso m e).hom.app Λ).hom (x ⊗ₜ e.symm (Ideal.Quotient.mk _ b)) =
      Ideal.Quotient.mk _ (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b * x) := by
  simp [periodModuleQuotientPowIso, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul,
    Algebra.smul_def, Ideal.quotientEquivAlgOfEq_mk]

end QuotientPowIso

variable (p C) in
/-- `B_m` is the period Vector Space of a module of finite length in the universe of the sympathetic
algebras. -/
theorem exists_isFiniteLength_periodModule_iso_bDeRhamPlusQuotientPow (m : ℕ) :
    ∃ M : ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p),
      IsFiniteLength (BDeRhamPlus (powerBoundedSubring C) p) M ∧
        Nonempty (periodModule.{u, v} M ≅ bDeRhamPlusQuotientPow p C m) := by
  rcases isEmpty_or_nonempty (SympatheticAlgebra.{u, v} p C) with _ | ⟨⟨Λ⟩⟩
  · exact ⟨.of _ PUnit, .of_subsingleton,
      ⟨(Functor.isZero _ isEmptyElim).iso (Functor.isZero _ isEmptyElim)⟩⟩
  -- Otherwise `B_dR⁺(C)` is small, and a copy of `B_dR⁺(C) / (ker θ)^m` has the property.
  obtain ⟨_, _, _⟩ := Λ.isPerfectoidTateRing_base
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  have := Λ.small_bDeRhamPlus_base
  let e := Shrink.linearEquiv.{v} (BDeRhamPlus (powerBoundedSubring C) p)
    (BDeRhamPlus (powerBoundedSubring C) p ⧸
      RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ m)
  have hlen := isFiniteLength_quotient_maximalIdeal_pow
    (A := BDeRhamPlus (powerBoundedSubring C) p) m
  rw [maximalIdeal_bDeRhamPlus_powerBoundedSubring] at hlen
  exact ⟨.of _ _, hlen.of_injective e.injective, ⟨periodModuleQuotientPowIso m e⟩⟩

section Devissage

variable {P : ObjectProperty (SympatheticVectorSpace.{u, v} p C)} [P.ContainsZero]
  [P.IsClosedUnderExtensions]
  {M : ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p)}

/-- If `P` holds for `𝕍¹`, then it holds for the period Vector Space of a module isomorphic to the
residue field `B_dR⁺(C) / ker θ`. -/
private theorem prop_periodModule_of_quotient_ker
    {I : Ideal (BDeRhamPlus (powerBoundedSubring C) p)}
    (hI : I = RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p))
    (e : M ≃ₗ[BDeRhamPlus (powerBoundedSubring C) p] BDeRhamPlus (powerBoundedSubring C) p ⧸ I)
    (hV : P (affine p C 1)) : P (periodModule M) :=
  have := P.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  P.prop_of_iso (periodModuleQuotientPowIso 1
    (e.trans (Submodule.quotEquivOfEq _ _ (hI.trans (pow_one _).symm))) ≪≫
      asIso (bDeRhamPlusQuotientPowTheta p C 1 one_ne_zero)).symm hV

/-- **Dévissage for period Vector Spaces.** A property of Vector Spaces which holds for zero, for
`B_dR⁺` and for `𝕍¹`, and which passes to extensions, holds for the period Vector Space of every
finitely generated `B_dR⁺(C)`-module. -/
theorem prop_periodModule_of_finite [Module.Finite (BDeRhamPlus (powerBoundedSubring C) p) M]
    (hB : P (bDeRhamPlus p C)) (hV : P (affine p C 1)) : P (periodModule M) := by
  have := P.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  refine prop_of_perfectoid fun _ _ _ _ _ ↦ ?_
  suffices key : ∀ (N : Type v) [AddCommGroup N] [Module (BDeRhamPlus (powerBoundedSubring C) p) N]
      [Module.Finite (BDeRhamPlus (powerBoundedSubring C) p) N],
      P ((periodModuleFunctor p C).obj (ModuleCat.of _ N)) from key M
  intro N _ _ hN
  induction hN using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime with
  | subsingleton N =>
    exact P.prop_of_isZero (Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _))
  | quotient N q e =>
    -- The prime ideals of the discrete valuation ring `B_dR⁺(C)` are zero and the kernel of `θ`.
    by_cases hq : q.asIdeal = ⊥
    · exact P.prop_of_iso (periodModuleSelfIso (M := ModuleCat.of _ N)
        (e.trans (Submodule.quotEquivOfEqBot _ hq))).symm hB
    · exact prop_periodModule_of_quotient_ker (M := ModuleCat.of _ N)
        ((IsLocalRing.eq_maximalIdeal (q.isPrime.isMaximal hq)).trans
          (maximalIdeal_bDeRhamPlus_powerBoundedSubring p C)) e hV
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    exact (P.inverseImage (periodModuleFunctor p C)).prop_X₂_of_shortExact
      (ModuleCat.shortComplex_shortExact
        (ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero) hfg hf hg) h₁ h₃

/-- **Dévissage for period Vector Spaces of finite length.** A property of Vector Spaces which holds
for zero and for `𝕍¹`, and which passes to extensions, holds for the period Vector Space of every
`B_dR⁺(C)`-module of finite length. -/
theorem prop_periodModule_of_isFiniteLength
    (hM : IsFiniteLength (BDeRhamPlus (powerBoundedSubring C) p) M) (hV : P (affine p C 1)) :
    P (periodModule M) := by
  have := P.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  refine prop_of_perfectoid fun _ _ _ _ _ ↦ ?_
  exact ModuleCat.prop_of_isFiniteLength M hM (P.inverseImage (periodModuleFunctor p C))
    (fun _ hN ↦ P.prop_of_isZero (Functor.map_isZero _ hN))
    (fun _ hN ↦
      have ⟨_, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hN
      prop_periodModule_of_quotient_ker ((IsLocalRing.eq_maximalIdeal hI).trans
        (maximalIdeal_bDeRhamPlus_powerBoundedSubring p C)) e hV)
    fun hS h₁ h₃ ↦ (P.inverseImage (periodModuleFunctor p C)).prop_X₂_of_shortExact hS h₁ h₃

omit [IsUltrametricDist C]
  [IsAdicComplete (span {(p : powerBoundedSubring C)}) (powerBoundedSubring C)] in
/-- `B_m` belongs to every class of Vector Spaces which contains zero and `𝕍¹` and is closed under
extensions. -/
theorem prop_bDeRhamPlusQuotientPow (hV : P (affine p C 1)) (m : ℕ) :
    P (bDeRhamPlusQuotientPow p C m) := by
  have := P.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  exact prop_of_perfectoid fun _ _ _ _ _ ↦
    have ⟨_, hM, ⟨e⟩⟩ := exists_isFiniteLength_periodModule_iso_bDeRhamPlusQuotientPow p C m
    P.prop_of_iso e (prop_periodModule_of_isFiniteLength hM hV)

end Devissage

end SympatheticVectorSpace

end Exact

end TauCeti
