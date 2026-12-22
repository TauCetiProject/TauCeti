/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Basis
public import TauCeti.RingTheory.HochschildCohomology.GradedCommutative

/-!
# Graded commutativity of the cup product in low degrees

Two cases of Gerstenhaber's homotopy formula, with the signs made explicit.

* For cocycles `f` and `g` of degree one, that is, derivations of `A`,
  `f ∪ g + g ∪ f = -δ(f ∘ g)`. For the partial derivatives `∂₀` and `∂₁` of `R[x₀, x₁]` the cup
  products `∂₀ ∪ ∂₁` and `-(∂₁ ∪ ∂₀)` are different cochains with the same class: at `(x₀, x₁)`
  the first is `1` and the second is `0`.
* For a cochain `x` of degree zero and a cochain `g` of degree one, `g ∪ x - x ∪ g = δx ∘ g`. For
  `x = E₁₁` in the `2 × 2` integer matrices and `g = id`, both sides are `-E₁₂` at `E₁₂`.
-/

public section

namespace TauCeti.Examples.HochschildCupProduct

section Derivation

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- For Hochschild cocycles `f` and `g` of degree one, `f ∪ g + g ∪ f = -δ(f ∘ g)`. -/
theorem hochschildCupProduct_one_one_add {f g : (Fin 1 → A) →ₘₗ[R] A}
    (hf : f ∈ hochschildBimoduleCocycles R A A 1) (hg : g ∈ hochschildBimoduleCocycles R A A 1) :
    hochschildCupProduct R A 1 1 2 rfl f g + hochschildCupProduct R A 1 1 2 rfl g f =
      -hochschildBimoduleCoboundary R A A 1 (f.gerstenhaberComp g rfl) := by
  rw [mem_hochschildBimoduleCocycles_iff] at hf hg
  have h := hochschildCupProduct_sub_smul_hochschildCupProduct (n := 1) f g rfl
  rw [hf, hg] at h
  simpa [add_comm] using h

end Derivation

section PartialDerivative

variable (R : Type*) [CommRing R]

/-- The partial derivative `∂ᵢ` of `R[x₀, x₁]` as a Hochschild cochain of degree one. -/
noncomputable def partialCochain (i : Fin 2) :
    (Fin 1 → MvPolynomial (Fin 2) R) →ₘₗ[R] MvPolynomial (Fin 2) R :=
  MultilinearMap.ofSubsingleton (RingHom.id R) _ _ 0 (MvPolynomial.pderiv i).toLinearMap

@[simp]
theorem partialCochain_apply (i : Fin 2) (a : Fin 1 → MvPolynomial (Fin 2) R) :
    partialCochain R i a = MvPolynomial.pderiv i (a 0) :=
  (rfl)

/-- The partial derivatives are Hochschild cocycles. -/
theorem partialCochain_mem_hochschildBimoduleCocycles (i : Fin 2) :
    partialCochain R i ∈ hochschildBimoduleCocycles R (MvPolynomial (Fin 2) R)
      (MvPolynomial (Fin 2) R) 1 := by
  rw [mem_hochschildBimoduleCocycles_one_iff]
  intro a b
  simp [mul_comm]

/-- `∂₀ ∪ ∂₁` and `-(∂₁ ∪ ∂₀)` differ by the coboundary of the second derivative `∂₀∂₁`. -/
example : hochschildCupProduct R _ 1 1 2 rfl (partialCochain R 0) (partialCochain R 1) +
      hochschildCupProduct R _ 1 1 2 rfl (partialCochain R 1) (partialCochain R 0) =
    -hochschildBimoduleCoboundary R _ _ 1
      ((partialCochain R 0).gerstenhaberComp (partialCochain R 1) rfl) :=
  hochschildCupProduct_one_one_add (partialCochain_mem_hochschildBimoduleCocycles R 0)
    (partialCochain_mem_hochschildBimoduleCocycles R 1)

/-- `∂₀ ∪ ∂₁` is `1` at `(x₀, x₁)`. -/
example : hochschildCupProduct R _ 1 1 2 rfl (partialCochain R 0) (partialCochain R 1)
    ![MvPolynomial.X 0, MvPolynomial.X 1] = 1 := by
  simp [hochschildCupProduct_apply, Fin.natAdd, Fin.castAdd, Fin.castLE]

/-- `∂₁ ∪ ∂₀` is `0` at `(x₀, x₁)`. -/
example : hochschildCupProduct R _ 1 1 2 rfl (partialCochain R 1) (partialCochain R 0)
    ![MvPolynomial.X 0, MvPolynomial.X 1] = 0 := by
  simp [hochschildCupProduct_apply, Fin.natAdd, Fin.castAdd, Fin.castLE]

end PartialDerivative

section Matrix

open Matrix

/-- The matrix unit `E₁₁` as a Hochschild cochain of degree zero. -/
def unitCochain : (Fin 0 → Matrix (Fin 2) (Fin 2) ℤ) →ₘₗ[ℤ] Matrix (Fin 2) (Fin 2) ℤ :=
  MultilinearMap.constOfIsEmpty (RingHom.id ℤ) _ (single 0 0 1)

/-- The identity as a Hochschild cochain of degree one. -/
def idCochain : (Fin 1 → Matrix (Fin 2) (Fin 2) ℤ) →ₘₗ[ℤ] Matrix (Fin 2) (Fin 2) ℤ :=
  MultilinearMap.ofSubsingleton (RingHom.id ℤ) _ _ 0 LinearMap.id

/-- The left side of the homotopy formula is `-E₁₂` at `E₁₂`. -/
theorem hochschildCupProduct_idCochain_unitCochain_sub_apply :
    (hochschildCupProduct ℤ _ 1 0 1 rfl idCochain unitCochain -
        hochschildCupProduct ℤ _ 0 1 1 rfl unitCochain idCochain) (fun _ ↦ single 0 1 1) =
      -single 0 1 1 := by
  simp [idCochain, unitCochain]

/-- The right side of the homotopy formula, `δx ∘ g`, is therefore `-E₁₂` at `E₁₂`. -/
example : (hochschildBimoduleCoboundary ℤ _ _ 0 unitCochain).gerstenhaberComp idCochain rfl
    (fun _ ↦ single 0 1 1) = -single 0 1 1 := by
  have h := hochschildCupProduct_sub_smul_hochschildCupProduct (n := 0) unitCochain idCochain rfl
  simp only [zero_mul, pow_zero, one_smul, MultilinearMap.gerstenhaberComp_of_arity_zero,
    map_zero, sub_zero, smul_zero, add_zero] at h
  rw [← h, hochschildCupProduct_idCochain_unitCochain_sub_apply]

end Matrix

end TauCeti.Examples.HochschildCupProduct
