/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Space
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.DividedPowerCommutation

/-!
# Commutation of divided powers on weight vectors

Let `R` be a commutative `ℤ[v, v⁻¹]`-algebra, `U_R` the specialization of Lusztig's integral form,
and `M` a `U_R`-module. For a vector `m ∈ M` of weight `μ`, `n = ⟨μ, hᵢ⟩` and `vᵢ = v^(dᵢ)`, this
file proves
* `Eᵢ^(a) Fᵢ^(b) m = ∑_t [n + a - b choose t] Fᵢ^(b-t) Eᵢ^(a-t) m`;
* `Fᵢ^(a) Eᵢ^(b) m = ∑_t [-n + a - b choose t] Eᵢ^(b-t) Fᵢ^(a-t) m`,

with the images in `R` of the signed Gaussian binomials in `vᵢ` as coefficients. They follow from
Lusztig's commutation formula in `U_R`, because its toral factors act on weight vectors by scalars.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_smul_mem_toralWeightSpace`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_smul_mem_toralWeightSpace`: `Eᵢ^(n)` and
  `Fᵢ^(n)` shift the weight by `nαᵢ` and `-nαᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_smul_specializedDividedF_smul`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_smul_specializedDividedE_smul`: the two
  commutation formulas.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, Chapters 3 and 23.
-/

public section

open LaurentPolynomial Finset

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M]

/-- `Eᵢ^(n)` maps vectors of weight `μ` to vectors of weight `μ + nαᵢ`. -/
theorem specializedDividedE_smul_mem_toralWeightSpace {μ : X} {m : M}
    (hm : m ∈ toralWeightSpace D R M μ) (i : ι) (n : ℕ) :
    specializedDividedE D R i n • m ∈ toralWeightSpace D R M (μ + n • D.root i) := by
  classical
  exact smul_mem_toralWeightSpace (specializedDividedE_mem_specializedGrading i n) hm

/-- `Fᵢ^(n)` maps vectors of weight `μ` to vectors of weight `μ - nαᵢ`. -/
theorem specializedDividedF_smul_mem_toralWeightSpace {μ : X} {m : M}
    (hm : m ∈ toralWeightSpace D R M μ) (i : ι) (n : ℕ) :
    specializedDividedF D R i n • m ∈ toralWeightSpace D R M (μ - n • D.root i) := by
  classical
  rw [sub_eq_add_neg]
  exact smul_mem_toralWeightSpace (specializedDividedF_mem_specializedGrading i n) hm

/-- **Commutation of divided powers on a weight vector.** For `m` of weight `μ` and `n = ⟨μ, hᵢ⟩`,
`Eᵢ^(a) Fᵢ^(b) m = ∑_{t ≤ min a b} [n + a - b choose t] Fᵢ^(b-t) Eᵢ^(a-t) m`, with Gaussian
binomials in `vᵢ`. -/
theorem specializedDividedE_smul_specializedDividedF_smul {μ : X} {m : M}
    (hm : m ∈ toralWeightSpace D R M μ) (i : ι) (a b : ℕ) :
    specializedDividedE D R i a • specializedDividedF D R i b • m =
      ∑ t ∈ range (min a b + 1), algebraMap ℤ[T;T⁻¹] R
        (laurentEval (genericUnit ℤ ^ D.symmetrizer i)
          (signedLaurentQuantumBinomial (D.pairing μ (D.coroot i) + a - b) t)) •
            specializedDividedF D R i (b - t) • specializedDividedE D R i (a - t) • m := by
  rw [← mul_smul, specializedDividedE_mul_specializedDividedF, sum_smul]
  refine sum_congr rfl fun t ht => ?_
  have hta : t ≤ a := by rw [mem_range] at ht; omega
  have harg : D.pairing (μ + (a - t) • D.root i) (D.coroot i) + (2 * t - a - b) =
      D.pairing μ (D.coroot i) + a - b := by
    rw [D.pairing_add_nsmul_root_coroot_self, Nat.cast_sub hta]
    ring
  rw [mul_smul, mul_smul, specializedToralBinomialPow_smul_of_mem_toralWeightSpace
    (specializedDividedE_smul_mem_toralWeightSpace hm i _) (D.symmetrizer_pos i),
    smul_algebra_smul_comm, harg]

/-- **Commutation of divided powers on a weight vector**, in the other order. For `m` of weight `μ`
and `n = ⟨μ, hᵢ⟩`,
`Fᵢ^(a) Eᵢ^(b) m = ∑_{t ≤ min a b} [-n + a - b choose t] Eᵢ^(b-t) Fᵢ^(a-t) m`, with Gaussian
binomials in `vᵢ`. -/
theorem specializedDividedF_smul_specializedDividedE_smul {μ : X} {m : M}
    (hm : m ∈ toralWeightSpace D R M μ) (i : ι) (a b : ℕ) :
    specializedDividedF D R i a • specializedDividedE D R i b • m =
      ∑ t ∈ range (min a b + 1), algebraMap ℤ[T;T⁻¹] R
        (laurentEval (genericUnit ℤ ^ D.symmetrizer i)
          (signedLaurentQuantumBinomial (-D.pairing μ (D.coroot i) + a - b) t)) •
            specializedDividedE D R i (b - t) • specializedDividedF D R i (a - t) • m := by
  rw [← mul_smul, specializedDividedF_mul_specializedDividedE, sum_smul]
  refine sum_congr rfl fun t ht => ?_
  have hta : t ≤ a := by rw [mem_range] at ht; omega
  have harg : D.pairing (μ - (a - t) • D.root i) (-D.coroot i) + (2 * t - a - b) =
      -D.pairing μ (D.coroot i) + a - b := by
    rw [map_neg, D.pairing_sub_nsmul_root_coroot_self, Nat.cast_sub hta]
    ring
  rw [mul_smul, mul_smul, specializedToralBinomialPow_smul_of_mem_toralWeightSpace
    (specializedDividedF_smul_mem_toralWeightSpace hm i _) (D.symmetrizer_pos i),
    smul_algebra_smul_comm, harg]

end TauCeti.QuantizedEnvelopingAlgebra
