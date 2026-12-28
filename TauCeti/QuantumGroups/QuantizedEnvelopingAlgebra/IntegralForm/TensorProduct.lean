/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.Algebra.HopfAlgebra.Module.Dual.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Hopf

/-!
# Tensor products of modules over the specialized integral form

Let `U_R = R ⊗_A U_A` be the specialized integral form over a ring `R` for which it is a Hopf
algebra (`IsIntegralFormTensorSeparated D R`). This file gives the action of the `K_y` and of the
divided powers `Eᵢ^(r)` and `Fᵢ^(r)` on the pure tensors of the `U_R`-module `M ⊗ N`. It also states
for `U_R` that the `R`-structures on `M ⊗ N`, on the trivial module and on the dual of a module are
the restrictions of the `U_R`-structures.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.specializedK_smul_tmul`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_smul_tmul`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_smul_tmul`: the action of the generators.
-/

public section

open Finset LaurentPolynomial
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

open BialgebraModule

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  [IsIntegralFormTensorSeparated D R]
  {M N : Type*} [AddCommMonoid M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M]
  [AddCommMonoid N] [Module R N] [Module (IntegralFormBaseChange D R) N]
  [IsScalarTower R (IntegralFormBaseChange D R) N]

local notation "𝒰" => IntegralFormBaseChange D R

/-- The `R`-structure on `M ⊗ N` is the restriction of the `U_R`-structure. This is the general
instance for `BialgebraModule.Tensor`, stated for `U_R` because instance search does not find it:
it has to unify the action of `R` on `R ⊗ U_A` with that of an unknown bialgebra structure. -/
instance instIsScalarTowerTensorBaseChange : IsScalarTower R 𝒰 (Tensor R 𝒰 M N) :=
  instIsScalarTowerTensor R 𝒰 M N

/-- The `R`-structure on the trivial module is the restriction of the `U_R`-structure. This is the
general instance for `BialgebraModule.Trivial`, stated for `U_R` as for the tensor product. -/
instance instIsScalarTowerTrivialBaseChange : IsScalarTower R 𝒰 (Trivial R 𝒰) :=
  instIsScalarTowerTrivial R 𝒰

/-- The `R`-structure on the dual is the restriction of the `U_R`-structure. This is the general
instance for `BialgebraModule.Dual`, stated for `U_R` as for the tensor product. -/
instance instIsScalarTowerDualBaseChange : IsScalarTower R 𝒰 (Dual R 𝒰 M) :=
  instIsScalarTowerDual R 𝒰 M

/-- `K_y (m ⊗ n) = K_y m ⊗ K_y n`. -/
@[simp] theorem specializedK_smul_tmul (y : Y) (m : M) (n : N) :
    specializedK D R y • tmul R 𝒰 m n =
      tmul R 𝒰 (specializedK D R y • m) (specializedK D R y • n) :=
  (tensorEquiv R 𝒰 M N).injective <| by
    rw [tensorEquiv_smul_of_comul_eq_tmul (comul_specializedK D R y)]
    simp

/-- `Eᵢ^(r) (m ⊗ n) = ∑ₐ vᵢ^(a(r - a)) Eᵢ^(a) Kᵢ^(r - a) m ⊗ Eᵢ^(r - a) n`. -/
theorem specializedDividedE_smul_tmul (i : ι) (r : ℕ) (m : M) (n : N) :
    specializedDividedE D R i r • tmul R 𝒰 m n = ∑ a ∈ range (r + 1),
      algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i * (a * (r - a)) : ℕ)) •
        tmul R 𝒰 (specializedDividedE D R i a • specializedK D R (D.simpleTorus i) ^ (r - a) • m)
          (specializedDividedE D R i (r - a) • n) := by
  simp only [← mul_smul]
  exact smul_tmul_of_comul_eq_sum
    (by simp only [comul_specializedDividedE, algebraMap_smul]) m n

/-- `Fᵢ^(r) (m ⊗ n) = ∑ₐ vᵢ^(a(r - a)) Fᵢ^(a) m ⊗ Fᵢ^(r - a) Kᵢ^(-a) n`. -/
theorem specializedDividedF_smul_tmul (i : ι) (r : ℕ) (m : M) (n : N) :
    specializedDividedF D R i r • tmul R 𝒰 m n = ∑ a ∈ range (r + 1),
      algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i * (a * (r - a)) : ℕ)) •
        tmul R 𝒰 (specializedDividedF D R i a • m) (specializedDividedF D R i (r - a) •
          specializedK D R (-D.simpleTorus i) ^ a • n) := by
  simp only [← mul_smul]
  exact smul_tmul_of_comul_eq_sum
    (by simp only [comul_specializedDividedF, algebraMap_smul]) m n

end TauCeti.QuantizedEnvelopingAlgebra
