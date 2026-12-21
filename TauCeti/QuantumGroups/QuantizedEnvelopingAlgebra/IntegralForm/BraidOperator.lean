/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.DividedPower
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.DividedPowerCommutation

/-!
# Lusztig's braid operators preserve the integral form

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an `A`-algebra structure in which every `vᵢ = v^(dᵢ)`
is nonzero and not a root of unity, and let `U_A` be Lusztig's integral form of
`U = QuantizedEnvelopingAlgebra D v`. This file proves that Lusztig's braid operators
`Tᵢ : U ≃ₐ[K] U` satisfy `Tᵢ(U_A) = U_A`, for every Cartan datum `D`.

The images of the `Eⱼ^(m)` and `Fⱼ^(m)` are in `U_A` by the formulas of
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.DividedPower`, and `Tᵢ` permutes the
`K_y` and the full-lattice binomials `[K_y; c choose m]`. The image of a simple-coroot binomial
`[Kⱼ; 0 choose m]`, taken in `vⱼ`, is not one of the generators of `U_A`. It is in `U_A` because the
commutation formula for `Eⱼ^(m) Fⱼ^(m)` expresses `[Kⱼ; 0 choose m]` through divided powers and
binomials `[Kⱼ; c choose t]` with `t < m`. The inverse `Tᵢ⁻¹` is `Tᵢ` conjugated by the
anti-involution `reverse`, which preserves `U_A`.

## Main results

* `toralBinomial_simpleTorus_mem_of_quantumDividedPower_mem`: an `A`-subalgebra of `U` containing
  `Kᵢ⁻¹` and all `Eᵢ^(m)`, `Fᵢ^(m)` contains every `[Kᵢ; c choose m]` in `vᵢ`.
* `braidOperator_mem_integralForm_iff`, `braidOperator_symm_mem_integralForm_iff`: `Tᵢ x`,
  respectively `Tᵢ⁻¹ x`, is in `U_A` if and only if `x` is.
* `map_braidOperator_integralForm`: `Tᵢ(U_A) = U_A`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 41.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- An `A`-subalgebra of `U` containing `Kᵢ⁻¹` and the divided powers `Eᵢ^(m)`, `Fᵢ^(m)` contains
every binomial `[Kᵢ; c choose m]` in `vᵢ`. -/
theorem toralBinomial_simpleTorus_mem_of_quantumDividedPower_mem
    {S : Subalgebra ℤ[T;T⁻¹] (QuantizedEnvelopingAlgebra D (laurentParameter K))} {i : ι}
    (hv : IsGenericQuantumParameter (laurentParameter K ^ D.symmetrizer i))
    (hE : ∀ m, quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
      (e D (laurentParameter K) i) m ∈ S)
    (hF : ∀ m, quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
      (f D (laurentParameter K) i) m ∈ S)
    (hK : simpleKInv D (laurentParameter K) i ∈ S) (c : ℤ) (m : ℕ) :
    toralBinomial D (laurentParameter K) (laurentParameter K ^ D.symmetrizer i) (D.simpleTorus i)
      c m ∈ S := by
  induction m using Nat.strong_induction_on generalizing c with
  | _ m ih =>
  have h0 : toralBinomial D (laurentParameter K) (laurentParameter K ^ D.symmetrizer i)
      (D.simpleTorus i) 0 m ∈ S := by
    have h := quantumDividedPower_e_mul_quantumDividedPower_f (D := D) (q := laurentParameter K)
      (i := i) m m (quantumFactorial_ne_zero hv _)
    rw [min_self, sum_range_succ, Nat.sub_self, quantumDividedPower_zero, quantumDividedPower_zero,
      one_mul, mul_one, show 2 * (m : ℤ) - m - m = 0 by ring, ← sub_eq_iff_eq_add'] at h
    rw [← h]
    exact sub_mem (mul_mem (hE m) (hF m)) (sum_mem fun t ht =>
      mul_mem (mul_mem (hF _) (ih t (mem_range.mp ht) _)) (hE _))
  cases m with
  | zero => simp
  | succ t =>
    have hs (c : ℤ) := toralBinomial_add_one D (laurentParameter K)
      (sub_ne_zero.mpr fun h => by
        have := hv.zpow_injective h
        omega : (laurentParameter K ^ D.symmetrizer i) ^ ((t : ℤ) + 1) -
          (laurentParameter K ^ D.symmetrizer i) ^ (-((t : ℤ) + 1)) ≠ 0) (D.simpleTorus i) c
    have hlow (c : ℤ) := laurentParameter_pow_zpow_smul_mem (K := K) (D.symmetrizer i) (t - c)
      (mul_mem hK (ih t t.lt_succ_self c))
    rw [simpleKInv_def] at hlow
    induction c using Int.induction_on with
    | zero => exact h0
    | succ c hc =>
      rw [hs]
      exact add_mem (laurentParameter_pow_zpow_smul_mem _ _ hc) (hlow _)
    | pred c hc =>
      have h := hs (-c - 1)
      rw [sub_add_cancel, ← sub_eq_iff_eq_add] at h
      have h' := laurentParameter_pow_zpow_smul_mem (K := K) (D.symmetrizer i) (-((t : ℤ) + 1))
        (h ▸ sub_mem hc (hlow (-c - 1)))
      rwa [smul_smul, ← zpow_add₀ hv.ne_zero, neg_add_cancel, zpow_zero, one_smul] at h'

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
    · rw [simpleToralBinomial_def]
      exact toralBinomial_simpleTorus_mem_of_quantumDividedPower_mem (hgen j)
        (fun m => braidOperator_quantumDividedPower_e_mem_integralForm hgen i j m)
        (fun m => braidOperator_quantumDividedPower_f_mem_integralForm hgen i j m)
        (simpleKInv_def D (laurentParameter K) j ▸ hK _) 0 m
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

/-- `Tᵢ⁻¹ x` is in `U_A` if and only if `x` is. -/
@[simp] theorem braidOperator_symm_mem_integralForm_iff (i : ι)
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} :
    (braidOperator hgen i).symm x ∈ integralForm D K ↔ x ∈ integralForm D K := by
  rw [← braidOperator_mem_integralForm_iff hgen i, AlgEquiv.apply_symm_apply]

/-- Lusztig's braid operator `Tᵢ` maps `U_A` onto itself. -/
theorem map_braidOperator_integralForm (i : ι) :
    (integralForm D K).map ((braidOperator hgen i).restrictScalars ℤ[T;T⁻¹]).toAlgHom =
      integralForm D K := by
  refine le_antisymm ?_ fun x hx => ⟨_, braidOperator_symm_mem_integralForm hgen i hx,
    (braidOperator hgen i).apply_symm_apply x⟩
  rintro _ ⟨x, hx, rfl⟩
  exact braidOperator_mem_integralForm hgen i hx

end QuantizedEnvelopingAlgebra

end TauCeti
