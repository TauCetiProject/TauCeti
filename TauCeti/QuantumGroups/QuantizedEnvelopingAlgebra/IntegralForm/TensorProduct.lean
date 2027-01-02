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
* `TauCeti.QuantizedEnvelopingAlgebra.tmul_specializedDividedF_smul_mem_of_forall`: for a submodule
  `P` of `M ⊗ N`, the set of the `x` with `x ⊗ N ⊆ P` is stable under the `Fᵢ^(r)`.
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

section Submodule

variable {M N : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M]
  [AddCommGroup N] [Module R N] [Module (IntegralFormBaseChange D R) N]
  [IsScalarTower R (IntegralFormBaseChange D R) N]

/-- Let `P` be a `U_R`-submodule of `M ⊗ N`. If `x ⊗ N ⊆ P`, then `Fᵢ^(r) x ⊗ N ⊆ P`. -/
theorem tmul_specializedDividedF_smul_mem_of_forall {P : Submodule 𝒰 (Tensor R 𝒰 M N)} {x : M}
    (hx : ∀ y : N, tmul R 𝒰 x y ∈ P) (i : ι) (r : ℕ) (y : N) :
    tmul R 𝒰 (specializedDividedF D R i r • x) y ∈ P := by
  induction r using Nat.strong_induction_on generalizing y with
  | _ r ih =>
  have h1 := P.smul_mem (specializedDividedF D R i r)
    (hx (specializedK D R (D.simpleTorus i) ^ r • y))
  have h2 : specializedK D R (-D.simpleTorus i) ^ r •
      specializedK D R (D.simpleTorus i) ^ r • y = y := by
    rw [← mul_smul, pow_mul_pow_eq_one r
      (by rw [← specializedK_add, neg_add_cancel, specializedK_zero]), one_smul]
  rw [specializedDividedF_smul_tmul, sum_range_succ] at h1
  simp only [mul_zero, Nat.sub_self, Nat.cast_zero, T_zero, map_one, one_smul,
    specializedDividedF_zero, h2] at h1
  exact (Submodule.add_mem_iff_right P (sum_mem fun a ha =>
    (P.restrictScalars R).smul_mem _ (ih a (mem_range.1 ha) _))).1 h1

end Submodule

end TauCeti.QuantizedEnvelopingAlgebra
