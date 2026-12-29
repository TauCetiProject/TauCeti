/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.DividedPower
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Basic

/-!
# Lusztig's braid operators preserve the integral form

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an `A`-algebra structure in which every `vᵢ = v^(dᵢ)`
is nonzero and not a root of unity, and let `U_A` be Lusztig's integral form of
`U = QuantizedEnvelopingAlgebra D v`. This file proves that Lusztig's braid operators
`Tᵢ : U ≃ₐ[K] U` satisfy `Tᵢ(U_A) = U_A`, for every Cartan datum `D`.

For `j ≠ i` the images of `Eⱼ^(m)` and `Fⱼ^(m)` are in `U_A` by the formulas of
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.DividedPower`. The images of
`Eᵢ^(m)` and `Fᵢ^(m)` are the antipodes of `Fᵢ^(m)` and `Eᵢ^(m)`, and `U_A` is stable under the
antipode. `Tᵢ` permutes the `K_y` and the full-lattice binomials `[K_y; c choose m]`. The image of a
simple-coroot binomial `[Kⱼ; 0 choose m]`, taken in `vⱼ`, need not be one of the generators of
`U_A`. It is in the toral part of `U_A` by `toralBinomial_pow_mem_integralFormTorus`. The inverse
`Tᵢ⁻¹` is `Tᵢ` conjugated by the anti-involution `reverse`, which preserves `U_A`.

## Main results

* `braidOperator_mem_integralForm_iff`, `braidOperator_symm_mem_integralForm_iff`: `Tᵢ x`,
  respectively `Tᵢ⁻¹ x`, is in `U_A` if and only if `x` is.
* `list_prod_map_braidOperator_mem_integralForm_iff`: the same for a word in the `Tᵢ`.
* `map_braidOperator_integralForm`: `Tᵢ(U_A) = U_A`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 41.
-/

public section

open LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

variable (hgen : ∀ i, IsGenericQuantumParameter (laurentParameter K ^ D.symmetrizer i))

private theorem braidOperator_quantumDividedPower_e_mem_integralForm (i j : ι) (m : ℕ) :
    braidOperator hgen i (quantumDividedPower (laurentParameter K ^ D.symmetrizer j)
      (e D (laurentParameter K) j) m) ∈ integralForm D K := by
  rcases eq_or_ne i j with rfl | hij
  · rw [map_quantumDividedPower, braidOperator_e_self,
      quantumDividedPower_neg_f_mul_simpleK, ← antipodeLinearEquiv_quantumDividedPower_f]
    exact antipodeLinearEquiv_mem_integralForm (quantumDividedPower_f_mem_integralForm i m)
  · rw [braidOperator_quantumDividedPower_e_of_ne hgen hij]
    refine sum_mem fun r _ => smul_mem_integralForm_of_algebraMap_eq
      ((-1) ^ r * T (D.symmetrizer i * -(r : ℤ))) (by simp [zpow_mul])
      (mul_mem (mul_mem ?_ ?_) ?_) <;> exact quantumDividedPower_e_mem_integralForm _ _

private theorem braidOperator_quantumDividedPower_f_mem_integralForm (i j : ι) (m : ℕ) :
    braidOperator hgen i (quantumDividedPower (laurentParameter K ^ D.symmetrizer j)
      (f D (laurentParameter K) j) m) ∈ integralForm D K := by
  rcases eq_or_ne i j with rfl | hij
  · rw [map_quantumDividedPower, braidOperator_f_self,
      quantumDividedPower_neg_simpleKInv_mul_e, ← antipodeLinearEquiv_quantumDividedPower_e]
    exact antipodeLinearEquiv_mem_integralForm (quantumDividedPower_e_mem_integralForm i m)
  · rw [braidOperator_quantumDividedPower_f_of_ne hgen hij]
    refine sum_mem fun r _ => smul_mem_integralForm_of_algebraMap_eq
      ((-1) ^ r * T (D.symmetrizer i * (r : ℤ))) (by simp [zpow_mul])
      (mul_mem (mul_mem ?_ ?_) ?_) <;> exact quantumDividedPower_f_mem_integralForm _ _

/-- Lusztig's braid operator `Tᵢ` maps `U_A` into itself. -/
theorem braidOperator_mem_integralForm (i : ι)
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} (hx : x ∈ integralForm D K) :
    braidOperator hgen i x ∈ integralForm D K := by
  let φ := ((braidOperator hgen i).restrictScalars ℤ[T;T⁻¹]).toAlgHom
  have hK (y : Y) : k D (laurentParameter K) y ∈ (integralForm D K).comap φ := by
    simpa [φ] using k_mem_integralForm (D := D) (K := K) (D.coreflection i y)
  have hle : integralForm D K ≤ (integralForm D K).comap φ := by
    refine integralForm_le D K ((integralFormGenerators_subset_iff D K).mpr
      ⟨braidOperator_quantumDividedPower_e_mem_integralForm hgen i,
        braidOperator_quantumDividedPower_f_mem_integralForm hgen i, hK, fun j m => ?_,
        fun y c m => ?_⟩)
    · have hv : IsGenericQuantumParameter (laurentParameter K) := (hgen j).of_pow
      have h := integralFormTorus_le_integralForm D
        (toralBinomial_pow_mem_integralFormTorus D hv (D.symmetrizer j)
          (D.coreflection i (D.coroot j)) 0 m)
      simpa [φ, simpleToralBinomial_def, D.simpleTorus_def] using h
    · simpa [φ] using toralBinomial_mem_integralForm (D := D) (K := K) (D.coreflection i y) c m
  exact hle hx

/-- The inverse `Tᵢ⁻¹` of Lusztig's braid operator maps `U_A` into itself. -/
theorem braidOperator_symm_mem_integralForm (i : ι)
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} (hx : x ∈ integralForm D K) :
    (braidOperator hgen i).symm x ∈ integralForm D K := by
  rw [braidOperator_symm_apply]
  exact reverse_mem_integralForm
    (braidOperator_mem_integralForm hgen i (reverse_mem_integralForm hx))

/-- `Tᵢ x` is in `U_A` if and only if `x` is. -/
@[simp] theorem braidOperator_mem_integralForm_iff (i : ι)
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} :
    braidOperator hgen i x ∈ integralForm D K ↔ x ∈ integralForm D K :=
  ⟨fun h => by simpa using braidOperator_symm_mem_integralForm hgen i h,
    braidOperator_mem_integralForm hgen i⟩

/-- A word in the braid operators maps `x` into `U_A` if and only if `x` is in `U_A`. -/
@[simp]
theorem list_prod_map_braidOperator_mem_integralForm_iff (w : List ι)
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} :
    (w.map (braidOperator hgen)).prod x ∈ integralForm D K ↔ x ∈ integralForm D K := by
  induction w with
  | nil => simp
  | cons i w ih => simpa [AlgEquiv.mul_apply] using ih

/-- `Tᵢ⁻¹ x` is in `U_A` if and only if `x` is. -/
@[simp] theorem braidOperator_symm_mem_integralForm_iff (i : ι)
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} :
    (braidOperator hgen i).symm x ∈ integralForm D K ↔ x ∈ integralForm D K := by
  rw [← braidOperator_mem_integralForm_iff hgen i, AlgEquiv.apply_symm_apply]

/-- Applying a word in the braid operators preserves membership in the integral form. -/
@[simp]
theorem list_prod_map_braidOperator_mem_integralForm_iff (w : List ι)
    (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) :
    (w.map (braidOperator hgen)).prod x ∈ integralForm D K ↔ x ∈ integralForm D K := by
  induction w with
  | nil => simp
  | cons i w ih => simpa only [List.map_cons, List.prod_cons, AlgEquiv.mul_apply,
      braidOperator_mem_integralForm_iff] using ih

/-- Lusztig's braid operator `Tᵢ` maps `U_A` onto itself. -/
@[simp] theorem map_braidOperator_integralForm (i : ι) :
    (integralForm D K).map ((braidOperator hgen i).toAlgHom.restrictScalars ℤ[T;T⁻¹]) =
      integralForm D K := by
  refine le_antisymm ?_ fun x hx => ⟨_, braidOperator_symm_mem_integralForm hgen i hx,
    (braidOperator hgen i).apply_symm_apply x⟩
  rintro _ ⟨x, hx, rfl⟩
  exact braidOperator_mem_integralForm hgen i hx

end QuantizedEnvelopingAlgebra

end TauCeti
