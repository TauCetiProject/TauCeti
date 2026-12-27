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
import TauCeti.CategoryTheory.Exact.ExtensionClosed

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
  `TauCeti.SympatheticVectorSpace.periodModuleQuotientPowIso`: the period Vector Spaces of
  `B_dR⁺(C)` and `B_dR⁺(C) / (ker θ)^m` are `B_dR⁺` and `B_m`.

## Main results

* `TauCeti.SympatheticAlgebra.flat_bDeRhamPlus`: `B_dR⁺(Λ)` is flat over `B_dR⁺(C)`.
* `TauCeti.SympatheticVectorSpace.shortExact_map_periodModuleFunctor`: the functor
  `M ↦ (Λ ↦ B_dR⁺(Λ) ⊗ M)` is exact.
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
theorem algebraMap_bDeRhamPlus_apply (Λ : SympatheticAlgebra.{u, v} p C)
    (b : BDeRhamPlus (powerBoundedSubring C) p) :
    algebraMap _ (BDeRhamPlus (powerBoundedSubring Λ) p) b =
      bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b := (rfl)

instance isScalarTower_padic_bDeRhamPlus (Λ : SympatheticAlgebra.{u, v} p C) :
    IsScalarTower ℚ_[p] (BDeRhamPlus (powerBoundedSubring C) p)
      (BDeRhamPlus (powerBoundedSubring Λ) p) :=
  .of_algebraMap_eq fun x ↦ by simp [algebraMap_bDeRhamPlus_apply]

variable {Λ Λ' Λ'' : SympatheticAlgebra.{u, v} p C}

/-- The homomorphism `B_dR⁺(Λ) → B_dR⁺(Λ')` induced by a morphism `Λ ⟶ Λ'` of sympathetic algebras,
as a homomorphism of `B_dR⁺(C)`-algebras. -/
noncomputable def bDeRhamPlusAlgHom (f : Λ ⟶ Λ') :
    BDeRhamPlus (powerBoundedSubring Λ) p →ₐ[BDeRhamPlus (powerBoundedSubring C) p]
      BDeRhamPlus (powerBoundedSubring Λ') p where
  __ := bDeRhamPlusMap p (powerBoundedMap f)
  commutes' b := by simp [algebraMap_bDeRhamPlus_apply]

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
@[simps]
noncomputable abbrev periodModuleMap {M N : ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p)}
    (g : M ⟶ N) : periodModule.{u, v} M ⟶ periodModule N where
  app Λ := ModuleCat.ofHom ((g.hom.lTensor _).restrictScalars ℚ_[p])
  naturality Λ Λ' f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    x.inductionOn (fun b m ↦ by simp) fun x y hx hy ↦ by rw [map_add, map_add, hx, hy]

variable (p C) in
/-- The period Vector Space of a module over `B_dR⁺(C)`, as a functor of the module. -/
@[simps]
noncomputable abbrev periodModuleFunctor :
    ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p) ⥤ SympatheticVectorSpace.{u, v} p C where
  obj M := periodModule M
  map g := periodModuleMap g
  map_id M := NatTrans.ext <| funext fun Λ ↦ by simp
  map_comp f g := NatTrans.ext <| funext fun Λ ↦ by simp [LinearMap.lTensor_comp]

instance : (periodModuleFunctor.{u, v} p C).Additive where
  map_add {M N f g} := NatTrans.ext <| funext fun Λ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    simp [LinearMap.lTensor_add]

variable (p C) in
/-- The period Vector Space of `B_dR⁺(C)` is `B_dR⁺`. -/
noncomputable def periodModuleSelfIso :
    periodModule.{u, u} (ModuleCat.of _ (BDeRhamPlus (powerBoundedSubring C) p)) ≅
      bDeRhamPlus p C :=
  NatIso.ofComponents (fun Λ ↦ ((TensorProduct.AlgebraTensorModule.rid
      (BDeRhamPlus (powerBoundedSubring C) p) (BDeRhamPlus (powerBoundedSubring C) p)
      (BDeRhamPlus (powerBoundedSubring Λ) p)).restrictScalars ℚ_[p]).toModuleIso)
    fun {Λ Λ'} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      x.inductionOn (fun b m ↦ by simp [Algebra.smul_def, algebraMap_bDeRhamPlus_apply])
        fun x y hx hy ↦ by rw [map_add, map_add, hx, hy]

/-- `B_dR⁺(Λ) ⊗ B_dR⁺(C) ≅ B_dR⁺(Λ)` sends `x ⊗ b` to `b x`. -/
@[simp]
theorem periodModuleSelfIso_hom_app_tmul (Λ : SympatheticAlgebra.{u, u} p C)
    (x : BDeRhamPlus (powerBoundedSubring Λ) p) (b : BDeRhamPlus (powerBoundedSubring C) p) :
    ((periodModuleSelfIso p C).hom.app Λ).hom (x ⊗ₜ b) =
      bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b * x := (rfl)

/-- `B_dR⁺(Λ) ≅ B_dR⁺(Λ) ⊗ B_dR⁺(C)` sends `x` to `x ⊗ 1`. -/
@[simp]
theorem periodModuleSelfIso_inv_app_apply (Λ : SympatheticAlgebra.{u, u} p C)
    (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    ((periodModuleSelfIso p C).inv.app Λ).hom x =
      x ⊗ₜ[BDeRhamPlus (powerBoundedSubring C) p] (1 : BDeRhamPlus (powerBoundedSubring C) p) :=
  (rfl)

end SympatheticVectorSpace

end Definition

section Perfectoid

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [NormedAlgebra ℚ_[p] C] [IsTateRing C] [IsPerfectoidTateRing p C]

namespace SympatheticAlgebra

variable (p C)

/-- `B_dR⁺(C)` is a domain. -/
instance isDomain_bDeRhamPlus : IsDomain (BDeRhamPlus (powerBoundedSubring C) p) :=
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  inferInstance

/-- `B_dR⁺(C)` is a discrete valuation ring. -/
instance isDiscreteValuationRing_bDeRhamPlus :
    IsDiscreteValuationRing (BDeRhamPlus (powerBoundedSubring C) p) :=
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  inferInstance

/-- The kernel of `θ` is the maximal ideal of `B_dR⁺(C)`. -/
theorem ker_fontaineThetaBDeRhamPlus_eq_maximalIdeal :
    RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) =
      IsLocalRing.maximalIdeal (BDeRhamPlus (powerBoundedSubring C) p) := by
  rw [← ker_bDeRhamPlusResidue (powerBoundedSubring C) p C]
  exact IsLocalRing.eq_maximalIdeal <| RingHom.ker_isMaximal_of_surjective _ <|
    surjective_bDeRhamPlusResidue (powerBoundedSubring C) p C
      IsIntegralPerfectoid.surjective_fontaineTheta

/-- The kernel of `θ` on `B_dR⁺(C)` is generated by one element. -/
theorem exists_ker_fontaineThetaBDeRhamPlus_eq_span :
    ∃ t, RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) = span {t} :=
  (IsPrincipalIdealRing.principal _).principal

end SympatheticAlgebra

end Perfectoid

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
  have : IsTateRing C := .of_normedAlgebra ℚ_[p] C
  have := Λ.completeSpace_base
  have := Λ.isPerfectoidTateRing_base
  obtain ⟨t, ht⟩ := exists_ker_fontaineThetaBDeRhamPlus_eq_span p C
  rw [Ideal.map_pow, ht, Ideal.map_span, Set.image_singleton, algebraMap_bDeRhamPlus_apply,
    IsIntegralPerfectoid.ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamPlusMap p
      (powerBoundedAlgebraMap Λ) ht]

/-- **`B_dR⁺(Λ)` is flat over `B_dR⁺(C)`**, for every sympathetic algebra `Λ`. -/
instance flat_bDeRhamPlus (Λ : SympatheticAlgebra.{u, v} p C) :
    Module.Flat (BDeRhamPlus (powerBoundedSubring C) p)
      (BDeRhamPlus (powerBoundedSubring Λ) p) := by
  have : IsTateRing C := .of_normedAlgebra ℚ_[p] C
  have := Λ.completeSpace_base
  have := Λ.isPerfectoidTateRing_base
  obtain ⟨t, ht⟩ := exists_ker_fontaineThetaBDeRhamPlus_eq_span p C
  have hirr : Irreducible t := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr <|
    (ker_fontaineThetaBDeRhamPlus_eq_maximalIdeal p C).symm.trans ht
  have : Module.IsTorsionFree (BDeRhamPlus (powerBoundedSubring C) p)
      (BDeRhamPlus (powerBoundedSubring Λ) p) := by
    refine ⟨fun b hb ↦ ?_⟩
    -- Up to a unit, `b` is a power of `t`, whose image is a nonzerodivisor.
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb.ne_zero hirr
    have hreg := (IsIntegralPerfectoid.isRegular_of_ker_fontaineThetaBDeRhamPlus_eq_span
      (IsIntegralPerfectoid.ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamPlusMap p
        (powerBoundedAlgebraMap Λ) ht)).pow n
    rw [← map_pow, ← hu, map_mul] at hreg
    refine fun x y hxy ↦ hreg.of_mul_left.left ?_
    simpa [Algebra.smul_def, algebraMap_bDeRhamPlus_apply] using hxy
  infer_instance

end SympatheticAlgebra

namespace SympatheticVectorSpace

open SympatheticAlgebra

/-- The functor `M ↦ (Λ ↦ B_dR⁺(Λ) ⊗ M)` is exact: it sends short exact sequences of
`B_dR⁺(C)`-modules to short exact sequences of Vector Spaces. -/
theorem shortExact_map_periodModuleFunctor
    {S : ShortComplex (ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p))}
    (hS : S.ShortExact) : (S.map (periodModuleFunctor.{u, v} p C)).ShortExact :=
  (ShortComplex.shortExact_iff_forall_evaluation _).mpr fun _ ↦
    ModuleCat.shortComplex_shortExact _
      (Module.Flat.lTensor_exact _
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact))
      (Module.Flat.lTensor_preserves_injective_linearMap _ hS.moduleCat_injective_f)
      (LinearMap.lTensor_surjective _ hS.moduleCat_surjective_g)

private theorem preservesFiniteLimits_and_colimits_periodModuleFunctor :
    Limits.PreservesFiniteLimits (periodModuleFunctor.{u, v} p C) ∧
      Limits.PreservesFiniteColimits (periodModuleFunctor.{u, v} p C) :=
  ((periodModuleFunctor p C).exact_tfae.out 1 4).mp fun _ ↦ shortExact_map_periodModuleFunctor

instance : Limits.PreservesFiniteLimits (periodModuleFunctor.{u, v} p C) :=
  preservesFiniteLimits_and_colimits_periodModuleFunctor.1

instance : Limits.PreservesFiniteColimits (periodModuleFunctor.{u, v} p C) :=
  preservesFiniteLimits_and_colimits_periodModuleFunctor.2

variable (p C) in
/-- The period Vector Space of `B_dR⁺(C) / (ker θ)^m` is `B_m`. -/
noncomputable def periodModuleQuotientPowIso (m : ℕ) :
    periodModule.{u, u} (ModuleCat.of (BDeRhamPlus (powerBoundedSubring C) p)
        (BDeRhamPlus (powerBoundedSubring C) p ⧸
          RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ m)) ≅
      bDeRhamPlusQuotientPow p C m :=
  (NatIso.ofComponents (fun Λ ↦
    (((Ideal.quotientEquivAlgOfEq (BDeRhamPlus (powerBoundedSubring Λ) p)
        (map_ker_fontaineThetaBDeRhamPlus_pow Λ m).symm).trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (BDeRhamPlus (powerBoundedSubring Λ) p)
        (RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ m))).toLinearEquiv
          |>.restrictScalars ℚ_[p]).toModuleIso)
    fun {Λ Λ'} f ↦ ModuleCat.hom_ext <| LinearMap.ext <|
      Ideal.Quotient.mk_surjective.forall.mpr fun x ↦ by
        simp).symm

/-- `B_dR⁺(Λ) ⊗ B_dR⁺(C) / (ker θ)^m ≅ B_m(Λ)` sends `x ⊗ b` to the class of `b x`. -/
@[simp]
theorem periodModuleQuotientPowIso_hom_app_tmul (m : ℕ) (Λ : SympatheticAlgebra.{u, u} p C)
    (x : BDeRhamPlus (powerBoundedSubring Λ) p) (b : BDeRhamPlus (powerBoundedSubring C) p) :
    ((periodModuleQuotientPowIso p C m).hom.app Λ).hom (x ⊗ₜ Ideal.Quotient.mk _ b) =
      Ideal.Quotient.mk _ (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b * x) := (rfl)

/-- `B_m(Λ) ≅ B_dR⁺(Λ) ⊗ B_dR⁺(C) / (ker θ)^m` sends the class of `x` to `x ⊗ 1`. -/
@[simp]
theorem periodModuleQuotientPowIso_inv_app_mk (m : ℕ) (Λ : SympatheticAlgebra.{u, u} p C)
    (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    ((periodModuleQuotientPowIso p C m).inv.app Λ).hom (Ideal.Quotient.mk _ x) =
      x ⊗ₜ[BDeRhamPlus (powerBoundedSubring C) p]
        (1 : BDeRhamPlus (powerBoundedSubring C) p ⧸
          RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ m) := (rfl)

omit [IsUltrametricDist C]
  [IsAdicComplete (span {(p : powerBoundedSubring C)}) (powerBoundedSubring C)] in
/-- `B_m` belongs to every class of Vector Spaces which contains zero and `𝕍¹` and is closed under
extensions. -/
theorem prop_bDeRhamPlusQuotientPow {P : ObjectProperty (SympatheticVectorSpace.{u, v} p C)}
    [P.ContainsZero] [P.IsClosedUnderExtensions]
    (hV : P (affine p C 1)) (m : ℕ) :
    P (bDeRhamPlusQuotientPow p C m) := by
  have := ((ExactStructure.isExtensionClosed_abelian_iff P).mpr ‹_›).isClosedUnderIsomorphisms
  rcases isEmpty_or_nonempty (SympatheticAlgebra.{u, v} p C) with _ | ⟨⟨Λ⟩⟩
  · exact P.prop_of_isZero (Functor.isZero _ isEmptyElim)
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  have : IsTateRing C := .of_normedAlgebra ℚ_[p] C
  have := Λ.completeSpace_base
  have := Λ.isPerfectoidTateRing_base
  induction m with
  | zero => exact P.prop_of_isZero (isZero_bDeRhamPlusQuotientPow_zero p C)
  | succ m ih =>
    obtain ⟨t, ht⟩ := exists_ker_fontaineThetaBDeRhamPlus_eq_span p C
    rw [Nat.add_comm m 1]
    exact P.prop_X₂_of_shortExact (shortExact_bDeRhamPlusQuotientPowMul_factor ht 1 m) ih
      (P.prop_of_iso (asIso (bDeRhamPlusQuotientPowTheta p C 1 one_ne_zero)).symm hV)

section Devissage

variable {P : ObjectProperty (SympatheticVectorSpace.{u, u} p C)} [P.ContainsZero]
  [P.IsClosedUnderExtensions]
  {M : ModuleCat.{u} (BDeRhamPlus (powerBoundedSubring C) p)}

/-- If `P` holds for `𝕍¹`, then it holds for the period Vector Space of a module isomorphic to the
residue field `B_dR⁺(C) / ker θ`. -/
private theorem prop_periodModule_of_quotient_ker
    {I : Ideal (BDeRhamPlus (powerBoundedSubring C) p)}
    (hI : I = RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p))
    (e : M ≃ₗ[BDeRhamPlus (powerBoundedSubring C) p] BDeRhamPlus (powerBoundedSubring C) p ⧸ I)
    (hV : P (affine p C 1)) : P (periodModule M) :=
  have := ((ExactStructure.isExtensionClosed_abelian_iff P).mpr ‹_›).isClosedUnderIsomorphisms
  P.prop_of_iso ((periodModuleFunctor p C).mapIso
    (e.trans (Submodule.quotEquivOfEq _ _ (hI.trans (pow_one _).symm))).toModuleIso ≪≫
      periodModuleQuotientPowIso p C 1 ≪≫
        asIso (bDeRhamPlusQuotientPowTheta p C 1 one_ne_zero)).symm hV

/-- **Dévissage for period Vector Spaces.** A property of Vector Spaces which holds for zero, for
`B_dR⁺` and for `𝕍¹`, and which passes to extensions, holds for the period Vector Space of every
finitely generated `B_dR⁺(C)`-module. -/
theorem prop_periodModule_of_finite [Module.Finite (BDeRhamPlus (powerBoundedSubring C) p) M]
    (hB : P (bDeRhamPlus p C)) (hV : P (affine p C 1)) : P (periodModule M) := by
  have := ((ExactStructure.isExtensionClosed_abelian_iff P).mpr ‹_›).isClosedUnderIsomorphisms
  rcases isEmpty_or_nonempty (SympatheticAlgebra.{u, u} p C) with _ | ⟨⟨Λ⟩⟩
  · exact P.prop_of_isZero (Functor.isZero _ isEmptyElim)
  have : IsTateRing C := .of_normedAlgebra ℚ_[p] C
  have := Λ.completeSpace_base
  have := Λ.isPerfectoidTateRing_base
  suffices key : ∀ (N : Type u) [AddCommGroup N] [Module (BDeRhamPlus (powerBoundedSubring C) p) N]
      [Module.Finite (BDeRhamPlus (powerBoundedSubring C) p) N],
      P ((periodModuleFunctor p C).obj (ModuleCat.of _ N)) from key M
  intro N _ _ hN
  induction hN using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime with
  | subsingleton N =>
    exact P.prop_of_isZero (Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _))
  | quotient N q e =>
    -- The prime ideals of the discrete valuation ring `B_dR⁺(C)` are zero and the kernel of `θ`.
    by_cases hq : q.asIdeal = ⊥
    · exact P.prop_of_iso ((periodModuleFunctor p C).mapIso
        (e.trans (Submodule.quotEquivOfEqBot _ hq)).toModuleIso ≪≫ periodModuleSelfIso p C).symm hB
    · exact prop_periodModule_of_quotient_ker (M := ModuleCat.of _ N)
        ((IsLocalRing.eq_maximalIdeal (q.isPrime.isMaximal hq)).trans
          (ker_fontaineThetaBDeRhamPlus_eq_maximalIdeal p C).symm) e hV
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    exact P.prop_X₂_of_shortExact (shortExact_map_periodModuleFunctor
      (ModuleCat.shortComplex_shortExact (.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
        (ModuleCat.hom_ext hfg.linearMap_comp_eq_zero)) hfg hf hg)) h₁ h₃

/-- **Dévissage for period Vector Spaces of finite length.** A property of Vector Spaces which holds
for zero and for `𝕍¹`, and which passes to extensions, holds for the period Vector Space of every
`B_dR⁺(C)`-module of finite length. -/
theorem prop_periodModule_of_isFiniteLength
    (hM : IsFiniteLength (BDeRhamPlus (powerBoundedSubring C) p) M) (hV : P (affine p C 1)) :
    P (periodModule M) := by
  have := ((ExactStructure.isExtensionClosed_abelian_iff P).mpr ‹_›).isClosedUnderIsomorphisms
  rcases isEmpty_or_nonempty (SympatheticAlgebra.{u, u} p C) with _ | ⟨⟨Λ⟩⟩
  · exact P.prop_of_isZero (Functor.isZero _ isEmptyElim)
  have : IsTateRing C := .of_normedAlgebra ℚ_[p] C
  have := Λ.completeSpace_base
  have := Λ.isPerfectoidTateRing_base
  exact ModuleCat.prop_of_isFiniteLength M hM (P.inverseImage (periodModuleFunctor p C))
    (fun _ hN ↦ P.prop_of_isZero (Functor.map_isZero _ hN))
    (fun _ hN ↦
      have ⟨_, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hN
      prop_periodModule_of_quotient_ker ((IsLocalRing.eq_maximalIdeal hI).trans
        (ker_fontaineThetaBDeRhamPlus_eq_maximalIdeal p C).symm) e hV)
    fun hS h₁ h₃ ↦ P.prop_X₂_of_shortExact (shortExact_map_periodModuleFunctor hS) h₁ h₃

end Devissage

end SympatheticVectorSpace

end Exact

end TauCeti
