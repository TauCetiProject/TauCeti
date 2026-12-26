/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.DividedPowerCommutation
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

They follow from Lusztig's commutation formula in `U_k`
(`specializedDividedE_mul_specializedDividedF`), whose toral factor `[Kᵢ; c choose t]` is the image
of an element of the torus of `U_A` and so acts on `M_μ` by a scalar
(`SatisfiesWeightLaws.toralBinomial_pow_smul`).

## Main results

* `SatisfiesWeightLaws.dividedE_smul_dividedF_smul`,
  `SatisfiesWeightLaws.dividedF_smul_dividedE_smul`: the two commutation formulas on `M_μ`.
* `SatisfiesWeightLaws.dividedE_smul_dividedF_smul_comm`: `Eᵢ^(a)` and `Fᵢ^(b)` commute on `M_μ`
  when `⟨μ, hᵢ⟩ = b - a`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapters 3 and 31.
-/

public section

open LaurentPolynomial Finset

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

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
  rw [← mul_smul, specializedDividedE_mul_specializedDividedF, sum_smul]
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
  rw [← mul_smul, specializedDividedF_mul_specializedDividedE, sum_smul]
  refine sum_congr rfl fun t ht => ?_
  have hta : t ≤ a := by rw [mem_range] at ht; omega
  have harg : D.pairing (μ - (a - t) • D.root i) (-D.coroot i) + (2 * t - a - b) =
      -D.pairing μ (D.coroot i) + a - b := by
    rw [map_neg, D.pairing_sub_nsmul_root_coroot_self, Nat.cast_sub hta]
    ring
  rw [mul_smul, mul_smul, h.toralBinomial_pow_smul (h.dividedF_smul_mem hx i _)
    (D.symmetrizer_pos i), smul_algebra_smul_comm, harg]

/-- In a type-1 module, `Eᵢ^(a)` and `Fᵢ^(b)` commute on vectors of weight `μ` with
`⟨μ, hᵢ⟩ = b - a`. -/
theorem SatisfiesWeightLaws.dividedE_smul_dividedF_smul_comm (h : SatisfiesWeightLaws D M w)
    {i : ι} {μ : X} {x : M} (hx : x ∈ w μ) {a b : ℕ}
    (hab : D.pairing μ (D.coroot i) = b - a) :
    specializedDividedE D k i a • specializedDividedF D k i b • x =
      specializedDividedF D k i b • specializedDividedE D k i a • x := by
  rw [h.dividedE_smul_dividedF_smul hx, hab, sum_range_succ',
    show (b : ℤ) - a + a - b = ((0 : ℕ) : ℤ) by push_cast; ring, sum_eq_zero fun t _ => by
      rw [signedLaurentQuantumBinomial_natCast, laurentQuantumBinomial_zero_succ, map_zero,
        zero_smul]]
  rw [signedLaurentQuantumBinomial_natCast, laurentQuantumBinomial_zero_right]
  simp

end QuantizedEnvelopingAlgebra

end TauCeti
