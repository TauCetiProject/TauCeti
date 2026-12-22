/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.DividedPowerCommutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Torus

/-!
# Divided powers on the weight spaces of type-1 modules

Let `U_k = k ⊗_A U_A` be the specialized integral form over a field `k`, at an arbitrary
`q = laurentParameter k ∈ kˣ`, and let `M` be a `U_k`-module with a family of subspaces `M_μ`
satisfying the type-1 weight laws. For `x ∈ M_μ`, `n = ⟨μ, hᵢ⟩` and `qᵢ = q^(dᵢ)`, this file proves
* `Eᵢ^(a) Fᵢ^(b) x = ∑_t [n + a - b choose t]_(qᵢ) Fᵢ^(b-t) Eᵢ^(a-t) x`;
* `Fᵢ^(a) Eᵢ^(b) x = ∑_t [-n + a - b choose t]_(qᵢ) Eᵢ^(b-t) Fᵢ^(a-t) x`.
The coefficients are signed Gaussian binomials specialized at `qᵢ`, so the formulas hold at roots of
unity of every order and in every characteristic.

They follow from Lusztig's commutation formula over `ℚ(v)`, whose toral factor `[Kᵢ; c choose t]`
lies in the torus of `U_A` and so acts on `M_μ` by a scalar
(`SatisfiesWeightLaws.toralBinomial_pow_smul`).

## Main results

* `SatisfiesWeightLaws.dividedE_smul_dividedF_smul`,
  `SatisfiesWeightLaws.dividedF_smul_dividedE_smul`: the two commutation formulas on `M_μ`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapters 3 and 31.
-/

public section

open LaurentPolynomial Finset
open scoped TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

local notation "K₀" => FractionRing ℤ[T;T⁻¹]
local notation "v₀" => laurentParameter (FractionRing ℤ[T;T⁻¹])

omit [DecidableEq ι] in
private theorem quantumFactorial_pow_symmetrizer_ne_zero (i : ι) (n : ℕ) :
    quantumFactorial (v₀ ^ D.symmetrizer i) n ≠ 0 :=
  quantumFactorial_ne_zero
    ((isGenericQuantumParameter_laurentParameter K₀).pow (D.symmetrizer_pos i)) n

/-- Lusztig's commutation formula, specialized to `U_k`. -/
private theorem dividedE_mul_dividedF (i : ι) (a b : ℕ) :
    specializedDividedE D k i a * specializedDividedF D k i b =
      ∑ t ∈ range (min a b + 1), specializedDividedF D k i (b - t) *
        (1 ⊗ₜ ⟨_, toralBinomial_pow_mem_integralForm D
          (isGenericQuantumParameter_laurentParameter K₀) (D.symmetrizer i) (D.coroot i)
          (2 * t - a - b) t⟩) * specializedDividedE D k i (a - t) := by
  simp only [specializedDividedE_def, specializedDividedF_def,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_sum]
  refine congrArg _ (Subtype.ext ?_)
  simpa [D.simpleTorus_def] using quantumDividedPower_e_mul_quantumDividedPower_f (D := D)
    (q := v₀) i a b (quantumFactorial_pow_symmetrizer_ne_zero i _)

/-- The image of Lusztig's commutation formula under the Chevalley involution, specialized to
`U_k`. -/
private theorem dividedF_mul_dividedE (i : ι) (a b : ℕ) :
    specializedDividedF D k i a * specializedDividedE D k i b =
      ∑ t ∈ range (min a b + 1), specializedDividedE D k i (b - t) *
        (1 ⊗ₜ ⟨_, toralBinomial_pow_mem_integralForm D
          (isGenericQuantumParameter_laurentParameter K₀) (D.symmetrizer i) (-D.coroot i)
          (2 * t - a - b) t⟩) * specializedDividedF D k i (a - t) := by
  simp only [specializedDividedE_def, specializedDividedF_def,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_sum]
  refine congrArg _ (Subtype.ext ?_)
  have h := congrArg (chevalleyInvolution D v₀)
    (quantumDividedPower_e_mul_quantumDividedPower_f (D := D) (q := v₀) i a b
      (quantumFactorial_pow_symmetrizer_ne_zero i _))
  simpa [D.simpleTorus_def] using h

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {w : X → Submodule k M}

/-- **Commutation of divided powers on a weight space.** For `x` of weight `μ` in a type-1 module
and `n = ⟨μ, hᵢ⟩`,
`Eᵢ^(a) Fᵢ^(b) x = ∑_{t ≤ min a b} [n + a - b choose t]_(qᵢ) Fᵢ^(b-t) Eᵢ^(a-t) x`. -/
theorem SatisfiesWeightLaws.dividedE_smul_dividedF_smul (h : SatisfiesWeightLaws D M w) {μ : X}
    {x : M} (hx : x ∈ w μ) (i : ι) (a b : ℕ) :
    specializedDividedE D k i a • specializedDividedF D k i b • x =
      ∑ t ∈ range (min a b + 1), laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (signedLaurentQuantumBinomial (D.pairing μ (D.coroot i) + a - b) t) •
          specializedDividedF D k i (b - t) • specializedDividedE D k i (a - t) • x := by
  rw [← mul_smul, dividedE_mul_dividedF, sum_smul]
  refine sum_congr rfl fun t ht => ?_
  have hta : t ≤ a := by rw [mem_range] at ht; omega
  have harg : D.pairing (μ + (a - t) • D.root i) (D.coroot i) + (2 * t - a - b) =
      D.pairing μ (D.coroot i) + a - b := by
    rw [D.pairing_add_nsmul_root_coroot_self, Nat.cast_sub hta]
    ring
  rw [mul_smul, mul_smul, h.toralBinomial_pow_smul (h.dividedE_smul_mem hx i _)
    (D.symmetrizer_pos i), smul_algebra_smul_comm, harg]

/-- **Commutation of divided powers on a weight space**, in the other order. For `x` of weight `μ`
in a type-1 module and `n = ⟨μ, hᵢ⟩`,
`Fᵢ^(a) Eᵢ^(b) x = ∑_{t ≤ min a b} [-n + a - b choose t]_(qᵢ) Eᵢ^(b-t) Fᵢ^(a-t) x`. -/
theorem SatisfiesWeightLaws.dividedF_smul_dividedE_smul (h : SatisfiesWeightLaws D M w) {μ : X}
    {x : M} (hx : x ∈ w μ) (i : ι) (a b : ℕ) :
    specializedDividedF D k i a • specializedDividedE D k i b • x =
      ∑ t ∈ range (min a b + 1), laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (signedLaurentQuantumBinomial (-D.pairing μ (D.coroot i) + a - b) t) •
          specializedDividedE D k i (b - t) • specializedDividedF D k i (a - t) • x := by
  rw [← mul_smul, dividedF_mul_dividedE, sum_smul]
  refine sum_congr rfl fun t ht => ?_
  have hta : t ≤ a := by rw [mem_range] at ht; omega
  have harg : D.pairing (μ - (a - t) • D.root i) (-D.coroot i) + (2 * t - a - b) =
      -D.pairing μ (D.coroot i) + a - b := by
    rw [map_neg, D.pairing_sub_nsmul_root_coroot_self, Nat.cast_sub hta]
    ring
  rw [mul_smul, mul_smul, h.toralBinomial_pow_smul (h.dividedF_smul_mem hx i _)
    (D.symmetrizer_pos i), smul_algebra_smul_comm, harg]

end QuantizedEnvelopingAlgebra

end TauCeti
