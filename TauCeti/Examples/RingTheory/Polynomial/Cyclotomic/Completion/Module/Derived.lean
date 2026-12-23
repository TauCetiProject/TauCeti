/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Module.Derived

/-!
# The derived Habiro completion of a polynomial module: checks

The Laurent map sends the Laurent vector `q⁻¹` of `ℤ[q,q⁻¹]` to the inverse of `q` acting on the
constant vector `1`. The comparison of the derived and the ordinary completion applies to the
module `ℤ/2` over `ℤ`, which has torsion, and commutes with the reduction `ℤ → ℤ/2`. It also applies
to `ℤ[q]` as a module over itself, on which every `q ^ m - 1` acts injectively. The completion
`ℤ[q]^{1}` at the single order `1` is Habiro-complete as well.
-/

open CategoryTheory DerivedCategory LaurentPolynomial Polynomial TensorProduct
open TauCeti CycloCompletionModule PolyFamilyLimitModule

universe w

/-- The Laurent map sends `q⁻¹` to the inverse of `q` acting on the constant vector `1`. -/
example (S : Set ℕ) : fromLaurent ℤ S ℤ (T (-1) ⊗ₜ 1) =
    (CycloCompletion.unitX ℤ S)⁻¹ • of _ _ (PolynomialModule.single ℤ 0 1) := by
  rw [fromLaurent_tmul, CycloCompletion.fromLaurent_T, zpow_neg_one, Units.smul_def]

/-- The completion of `ℤ[q]` at the single order `1` is Habiro-complete. -/
example : IsHabiroComplete ℤ (CycloCompletionModule ℤ {1} ℤ) :=
  isHabiroComplete ℤ {1} ℤ

variable [HasDerivedCategory.{w} (ModuleCat.{0} ℤ[X])]

/-- The comparison applies to the ring `ℤ[q]` as a module over itself, on which every monic
polynomial acts injectively. -/
noncomputable example : (derivedCompletionAt (xPowSubOneSubmonoid ℤ)).obj
      ((singleFunctor (ModuleCat.{0} ℤ[X]) 0).obj (.of ℤ[X] ℤ[X])) ≅
    (singleFunctor (ModuleCat.{0} ℤ[X]) 0).obj (.of ℤ[X]
      (PolyFamilyLimitModule (fun f : cycloIndex ℤ {n | 0 < n} ↦ (f : ℤ[X])) ℤ[X])) :=
  habiroIso fun m hm ↦ by
    have h : (X ^ m - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 hm.ne'
    exact h.isRegular.left.isSMulRegular

/-- The derived Habiro completion of the Laurent module of `ℤ/2` has no cohomology in degree
`-1`, although `ℤ/2` has torsion. -/
example : Limits.IsZero ((homologyFunctor (ModuleCat.{0} ℤ[X]) (-1)).obj
    ((derivedCompletionAt (xPowSubOneSubmonoid ℤ)).obj
      ((singleFunctor (ModuleCat.{0} ℤ[X]) 0).obj (.of ℤ[X] (ℤ[T;T⁻¹] ⊗[ℤ] ZMod 2))))) :=
  isZero_homology_derivedCompletionAt_laurent ℤ (ZMod 2) (by decide)

/-- The comparison commutes with the reduction `ℤ → ℤ/2` of the coefficients. -/
example (φ : ℤ →ₗ[ℤ] ZMod 2) :
    (derivedCompletionAt (xPowSubOneSubmonoid ℤ)).map ((singleFunctor (ModuleCat.{0} ℤ[X]) 0).map
      (ModuleCat.ofHom (AlgebraTensorModule.lTensor ℤ[X] ℤ[T;T⁻¹] φ))) ≫
        (laurentIso ℤ (ZMod 2)).hom =
      (laurentIso ℤ ℤ).hom ≫ (singleFunctor (ModuleCat.{0} ℤ[X]) 0).map (mapHom φ) :=
  map_lTensor_comp_laurentIso_hom φ
