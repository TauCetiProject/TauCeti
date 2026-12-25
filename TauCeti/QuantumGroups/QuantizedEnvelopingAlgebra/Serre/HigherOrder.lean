/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization
public import TauCeti.QuantumGroups.QuantumInteger.HigherSerre
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization.DividedPower
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Sum

/-!
# Higher-order Serre relations in the quantized enveloping algebra

For `i ≠ j` and `m > -aᵢⱼ` this file proves, in `U` when `[m]ᵢ! ≠ 0`,

  `Eⱼ Eᵢ^(m) = ∑_(s ≤ -aᵢⱼ) (-1)^(-aᵢⱼ-s) [m-1-s choose -aᵢⱼ-s]ᵢ Eᵢ^(m-s) Eⱼ Eᵢ^(s)`,

its mirror image for `Eᵢ^(m) Eⱼ`, and the same formulas for the `Fᵢ`. The sum runs over
`s < 1 - aᵢⱼ` (`CartanDatum.serreLength`) for every `m`. The coefficients lie in `ℤ[v, v⁻¹]`, so the
formulas for the specialized divided powers hold in every specialization `U_R` of Lusztig's integral
form, without a condition on `[m]ᵢ!`. At a root of unity where `m = ℓᵢ ≥ 1 - aᵢⱼ`, the powers
`Eᵢ^(s)` on the right of `Eⱼ` in `U_R` therefore all have `s < ℓᵢ`.

For the divided powers of `Eⱼ` it proves, for `i ≠ j` and `m > -aᵢⱼ n`,

  `∑_(s ≤ m) (-1)^s vᵢ^(s (n aᵢⱼ + m - 1)) Eᵢ^(m-s) Eⱼ^(n) Eᵢ^(s) = 0`

in every `U_R`, and the same for the `Fᵢ`. For `n = 1` and `m = 1 - aᵢⱼ` this is the quantum Serre
relation. It follows that, if a vector `g` of a `U_R`-module is killed by `Fᵢ^(s)` for all `s ≥ r`,
then `Fⱼ^(n) g` is killed by `Fᵢ^(m)` for all `m ≥ r - aᵢⱼ n`.

## Main results

* `e_mul_quantumDividedPower_e_eq_sum`, `quantumDividedPower_e_mul_e_eq_sum`, and the versions for
  `f`: the relations in `U`, for `[m]ᵢ! ≠ 0`.
* `specializedDividedE_one_mul_eq_sum`, `specializedDividedE_mul_one_eq_sum`, and the versions for
  `specializedDividedF`: the relations in `U_R`.
* `sum_specializedDividedE_mul_specializedDividedE_mul_eq_zero`,
  `sum_specializedDividedF_mul_specializedDividedF_mul_eq_zero`: the relations in `U_R` for the
  divided powers `Eⱼ^(n)` and `Fⱼ^(n)`.
* `specializedDividedE_smul_specializedDividedE_smul_eq_zero`,
  `specializedDividedF_smul_specializedDividedF_smul_eq_zero`: the bound for the action on a module.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 7.
-/

public section

open Finset LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

section Field

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {i j : ι}

/-- **Higher-order Serre relations** for the raising generators: `Eⱼ Eᵢ^(m)` is a combination of the
products `Eᵢ^(m-s) Eⱼ Eᵢ^(s)` with `s ≤ -aᵢⱼ`, for `m > -aᵢⱼ` with `[m]ᵢ! ≠ 0`. -/
theorem e_mul_quantumDividedPower_e_eq_sum (hij : i ≠ j) {m : ℕ} (hm : D.serreLength i j ≤ m)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) m ≠ 0) :
    e D q j * quantumDividedPower (q ^ D.symmetrizer i) (e D q i) m =
      ∑ s ∈ range (D.serreLength i j), ((-1 : K) ^ (D.serreLength i j - 1 - s) *
        quantumBinomial (q ^ D.symmetrizer i) (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (m - s) * e D q j *
            quantumDividedPower (q ^ D.symmetrizer i) (e D q i) s) :=
  mul_quantumDividedPower_eq_sum_of_serre
    ((serreSum_def D q (e D q) i j).symm.trans
      (serreE_eq_zero D q hij (quantumFactorial_ne_zero_of_le hm hfac))) hm hfac

/-- **Higher-order Serre relations** for the raising generators: `Eᵢ^(m) Eⱼ` is a combination of the
products `Eᵢ^(s) Eⱼ Eᵢ^(m-s)` with `s ≤ -aᵢⱼ`, for `m > -aᵢⱼ` with `[m]ᵢ! ≠ 0`. -/
theorem quantumDividedPower_e_mul_e_eq_sum (hij : i ≠ j) {m : ℕ} (hm : D.serreLength i j ≤ m)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) m ≠ 0) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) m * e D q j =
      ∑ s ∈ range (D.serreLength i j), ((-1 : K) ^ (D.serreLength i j - 1 - s) *
        quantumBinomial (q ^ D.symmetrizer i) (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) s * e D q j *
            quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (m - s)) :=
  quantumDividedPower_mul_eq_sum_of_serre
    ((serreSum_def D q (e D q) i j).symm.trans
      (serreE_eq_zero D q hij (quantumFactorial_ne_zero_of_le hm hfac))) hm hfac

/-- **Higher-order Serre relations** for the lowering generators: `Fⱼ Fᵢ^(m)` is a combination of
the products `Fᵢ^(m-s) Fⱼ Fᵢ^(s)` with `s ≤ -aᵢⱼ`, for `m > -aᵢⱼ` with `[m]ᵢ! ≠ 0`. -/
theorem f_mul_quantumDividedPower_f_eq_sum (hij : i ≠ j) {m : ℕ} (hm : D.serreLength i j ≤ m)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) m ≠ 0) :
    f D q j * quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m =
      ∑ s ∈ range (D.serreLength i j), ((-1 : K) ^ (D.serreLength i j - 1 - s) *
        quantumBinomial (q ^ D.symmetrizer i) (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (m - s) * f D q j *
            quantumDividedPower (q ^ D.symmetrizer i) (f D q i) s) :=
  mul_quantumDividedPower_eq_sum_of_serre
    ((serreSum_def D q (f D q) i j).symm.trans
      (serreF_eq_zero D q hij (quantumFactorial_ne_zero_of_le hm hfac))) hm hfac

/-- **Higher-order Serre relations** for the lowering generators: `Fᵢ^(m) Fⱼ` is a combination of
the products `Fᵢ^(s) Fⱼ Fᵢ^(m-s)` with `s ≤ -aᵢⱼ`, for `m > -aᵢⱼ` with `[m]ᵢ! ≠ 0`. -/
theorem quantumDividedPower_f_mul_f_eq_sum (hij : i ≠ j) {m : ℕ} (hm : D.serreLength i j ≤ m)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) m ≠ 0) :
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m * f D q j =
      ∑ s ∈ range (D.serreLength i j), ((-1 : K) ^ (D.serreLength i j - 1 - s) *
        quantumBinomial (q ^ D.symmetrizer i) (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) s * f D q j *
            quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (m - s)) :=
  quantumDividedPower_mul_eq_sum_of_serre
    ((serreSum_def D q (f D q) i j).symm.trans
      (serreF_eq_zero D q hij (quantumFactorial_ne_zero_of_le hm hfac))) hm hfac

end Field

/-! ### The relations in a specialization -/

section Specialization

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {i j : ι} [DecidableEq ι] (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- **Higher-order Serre relations** in `U_R`: the formula for `Eⱼ Eᵢ^(m)` for `m > -aᵢⱼ`. -/
theorem specializedDividedE_one_mul_eq_sum (hij : i ≠ j) {m : ℕ}
    (hm : D.serreLength i j ≤ m) :
    specializedDividedE D R j 1 * specializedDividedE D R i m =
      ∑ s ∈ range (D.serreLength i j), ((-1 : ℤ[T;T⁻¹]) ^ (D.serreLength i j - 1 - s) *
        laurentQuantumBinomialAt D i (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (specializedDividedE D R i (m - s) * specializedDividedE D R j 1 *
            specializedDividedE D R i s) := by
  simp only [specializedDividedE_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine one_tmul_eq_sum_smul D R ?_
  have hv := isGenericQuantumParameter_laurentParameter_pow_symmetrizer D (FractionRing ℤ[T;T⁻¹])
  simpa [quantumDividedPower_one (hv j).sub_inv_ne_zero] using
    e_mul_quantumDividedPower_e_eq_sum (D := D) hij hm (quantumFactorial_ne_zero (hv i) m)

/-- **Higher-order Serre relations** in `U_R`: the formula for `Eᵢ^(m) Eⱼ` for `m > -aᵢⱼ`. -/
theorem specializedDividedE_mul_one_eq_sum (hij : i ≠ j) {m : ℕ}
    (hm : D.serreLength i j ≤ m) :
    specializedDividedE D R i m * specializedDividedE D R j 1 =
      ∑ s ∈ range (D.serreLength i j), ((-1 : ℤ[T;T⁻¹]) ^ (D.serreLength i j - 1 - s) *
        laurentQuantumBinomialAt D i (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (specializedDividedE D R i s * specializedDividedE D R j 1 *
            specializedDividedE D R i (m - s)) := by
  simp only [specializedDividedE_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine one_tmul_eq_sum_smul D R ?_
  have hv := isGenericQuantumParameter_laurentParameter_pow_symmetrizer D (FractionRing ℤ[T;T⁻¹])
  simpa [quantumDividedPower_one (hv j).sub_inv_ne_zero] using
    quantumDividedPower_e_mul_e_eq_sum (D := D) hij hm (quantumFactorial_ne_zero (hv i) m)

/-- **Higher-order Serre relations** in `U_R`: the formula for `Fⱼ Fᵢ^(m)` for `m > -aᵢⱼ`. -/
theorem specializedDividedF_one_mul_eq_sum (hij : i ≠ j) {m : ℕ}
    (hm : D.serreLength i j ≤ m) :
    specializedDividedF D R j 1 * specializedDividedF D R i m =
      ∑ s ∈ range (D.serreLength i j), ((-1 : ℤ[T;T⁻¹]) ^ (D.serreLength i j - 1 - s) *
        laurentQuantumBinomialAt D i (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (specializedDividedF D R i (m - s) * specializedDividedF D R j 1 *
            specializedDividedF D R i s) := by
  simp only [specializedDividedF_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine one_tmul_eq_sum_smul D R ?_
  have hv := isGenericQuantumParameter_laurentParameter_pow_symmetrizer D (FractionRing ℤ[T;T⁻¹])
  simpa [quantumDividedPower_one (hv j).sub_inv_ne_zero] using
    f_mul_quantumDividedPower_f_eq_sum (D := D) hij hm (quantumFactorial_ne_zero (hv i) m)

/-- **Higher-order Serre relations** in `U_R`: the formula for `Fᵢ^(m) Fⱼ` for `m > -aᵢⱼ`. -/
theorem specializedDividedF_mul_one_eq_sum (hij : i ≠ j) {m : ℕ}
    (hm : D.serreLength i j ≤ m) :
    specializedDividedF D R i m * specializedDividedF D R j 1 =
      ∑ s ∈ range (D.serreLength i j), ((-1 : ℤ[T;T⁻¹]) ^ (D.serreLength i j - 1 - s) *
        laurentQuantumBinomialAt D i (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (specializedDividedF D R i s * specializedDividedF D R j 1 *
            specializedDividedF D R i (m - s)) := by
  simp only [specializedDividedF_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine one_tmul_eq_sum_smul D R ?_
  have hv := isGenericQuantumParameter_laurentParameter_pow_symmetrizer D (FractionRing ℤ[T;T⁻¹])
  simpa [quantumDividedPower_one (hv j).sub_inv_ne_zero] using
    quantumDividedPower_f_mul_f_eq_sum (D := D) hij hm (quantumFactorial_ne_zero (hv i) m)

/-! ### The relations for the divided powers of `Eⱼ` and `Fⱼ` -/

local notation "K₀" => FractionRing ℤ[T;T⁻¹]

/-- If `xᵢ`, `xⱼ` in `U_v` satisfy the quantum Serre relation, then the `q`-commutator strings of
`xⱼ^(n)` with `xᵢ` of length `m > -aᵢⱼ n` vanish. -/
private theorem qCommString_quantumDividedPower_eq_zero_of_serreSum_eq_zero (hij : i ≠ j)
    {x : ι → QuantizedEnvelopingAlgebra D (laurentParameter K₀)}
    (h : serreSum D (laurentParameter K₀) x i j = 0) {n m : ℕ} (hm : -D.cartan i j * n < m) :
    qCommString (laurentParameter K₀ ^ D.symmetrizer i) (n * D.cartan i j) (x i)
      (quantumDividedPower (laurentParameter K₀ ^ D.symmetrizer j) (x j) n) m = 0 := by
  refine qCommString_quantumDividedPower_eq_zero (m := (-D.cartan i j).toNat) _ ?_ n
    (quantumFactorial_ne_zero (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D K₀ i) m)
    ?_
  · rw [← D.serreLength_eq_toNat_add_one hij, qCommString_serreLength, h, smul_zero]
  · rw [← D.natCast_toNat_neg_cartan hij, mul_comm] at hm
    exact_mod_cast hm

/-- **Higher-order Serre relations** for the divided powers of the raising generators in `U_R`: for
`i ≠ j` and `m > -aᵢⱼ n`,
`∑_(s ≤ m) (-1)^s vᵢ^(s (n aᵢⱼ + m - 1)) Eᵢ^(m-s) Eⱼ^(n) Eᵢ^(s) = 0`. -/
theorem sum_specializedDividedE_mul_specializedDividedE_mul_eq_zero (hij : i ≠ j) {n m : ℕ}
    (hm : -D.cartan i j * n < m) :
    ∑ s ∈ range (m + 1), algebraMap ℤ[T;T⁻¹] R
        ((-1) ^ s * T (D.symmetrizer i * ((s : ℤ) * (n * D.cartan i j + m - 1)))) •
      (specializedDividedE D R i (m - s) * specializedDividedE D R j n *
        specializedDividedE D R i s) = 0 := by
  rw [specializedDividedE_def D R j]
  exact sum_specializedDividedE_mul_tmul_mul_eq_zero i _
    (qCommString_quantumDividedPower_eq_zero_of_serreSum_eq_zero hij
      (serreE_eq_zero D _ hij (quantumFactorial_ne_zero
        (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D K₀ i) _)) hm)

/-- **Higher-order Serre relations** for the divided powers of the lowering generators in `U_R`: for
`i ≠ j` and `m > -aᵢⱼ n`,
`∑_(s ≤ m) (-1)^s vᵢ^(s (n aᵢⱼ + m - 1)) Fᵢ^(m-s) Fⱼ^(n) Fᵢ^(s) = 0`. -/
theorem sum_specializedDividedF_mul_specializedDividedF_mul_eq_zero (hij : i ≠ j) {n m : ℕ}
    (hm : -D.cartan i j * n < m) :
    ∑ s ∈ range (m + 1), algebraMap ℤ[T;T⁻¹] R
        ((-1) ^ s * T (D.symmetrizer i * ((s : ℤ) * (n * D.cartan i j + m - 1)))) •
      (specializedDividedF D R i (m - s) * specializedDividedF D R j n *
        specializedDividedF D R i s) = 0 := by
  rw [specializedDividedF_def D R j]
  exact sum_specializedDividedF_mul_tmul_mul_eq_zero i _
    (qCommString_quantumDividedPower_eq_zero_of_serreSum_eq_zero hij
      (serreF_eq_zero D _ hij (quantumFactorial_ne_zero
        (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D K₀ i) _)) hm)

/-! ### Vectors killed by almost all divided powers -/

omit [Algebra ℤ[T;T⁻¹] R] in
/-- Let `x₀ = 1`, `x₁, x₂, …` be elements of an `R`-algebra with `xₖ xₗ ∈ R xₖ₊ₗ`, and suppose that
`y` satisfies relations `∑_(s ≤ m) c_s x_(m-s) y x_s = 0` with `c₀ = 1`, for all `m > b`. If
`x_s g = 0` for all `s ≥ r`, then `x_m y g = 0` for all `m ≥ r + b`. -/
private theorem smul_smul_eq_zero_of_sum_eq_zero {S M : Type*} [Ring S] [Algebra R S]
    [AddCommGroup M] [Module S M] {x : ℕ → S} {y : S} {b : ℕ} (hx : x 0 = 1)
    (hmul : ∀ k l, ∃ c : R, x k * x l = c • x (k + l))
    (hrel : ∀ m, b < m → ∃ c : ℕ → R, c 0 = 1 ∧
      ∑ s ∈ range (m + 1), c s • (x (m - s) * y * x s) = 0)
    {r : ℕ} {g : M} (hg : ∀ s, r ≤ s → x s • g = 0) {m : ℕ} (hm : r + b ≤ m) :
    x m • y • g = 0 := by
  induction r using Nat.strong_induction_on generalizing g m with
  | _ r ih =>
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : g = 0 := by simpa [hx] using hg 0 le_rfl
    rw [h0, smul_zero, smul_zero]
  obtain ⟨c, hc, h⟩ := hrel m (by omega)
  replace h := congrArg (· • g) h
  simp only [sum_smul, zero_smul, Algebra.smul_def, mul_smul] at h
  -- Every term of the relation other than the one for `s = 0` kills `g`.
  rw [sum_range_succ', sum_eq_zero fun s _ => ?_] at h
  · simpa [hc, hx] using h
  rcases lt_or_ge (s + 1) r with hs | hs
  · rw [ih (r - (s + 1)) (by omega) (g := x (s + 1) • g) (fun t ht => ?_) (by omega), smul_zero]
    obtain ⟨d, hd⟩ := hmul t (s + 1)
    rw [← mul_smul, hd, Algebra.smul_def, mul_smul, hg _ (by omega), smul_zero]
  · rw [hg _ hs, smul_zero, smul_zero, smul_zero]

variable {R} {M : Type*} [AddCommGroup M] [Module (IntegralFormBaseChange D R) M]

/-- Let `i ≠ j`. If a vector `g` of a `U_R`-module is killed by `Eᵢ^(s)` for all `s ≥ r`, then
`Eⱼ^(n) g` is killed by `Eᵢ^(m)` for all `m ≥ r - aᵢⱼ n`. -/
theorem specializedDividedE_smul_specializedDividedE_smul_eq_zero (hij : i ≠ j) {n r : ℕ} {g : M}
    (hg : ∀ s, r ≤ s → specializedDividedE D R i s • g = 0) {m : ℕ}
    (hm : r - D.cartan i j * n ≤ m) :
    specializedDividedE D R i m • specializedDividedE D R j n • g = 0 := by
  have hc := D.natCast_toNat_neg_cartan hij
  refine smul_smul_eq_zero_of_sum_eq_zero R (b := (-D.cartan i j).toNat * n)
    (specializedDividedE_zero D R i)
    (fun k l => ⟨_, specializedDividedE_mul_specializedDividedE D R i k l⟩)
    (fun m hm => ⟨_, ?_, sum_specializedDividedE_mul_specializedDividedE_mul_eq_zero R hij
      (n := n) (by rw [← hc]; exact_mod_cast hm)⟩) hg ?_
  · simp
  · zify
    rw [hc]
    linarith

/-- Let `i ≠ j`. If a vector `g` of a `U_R`-module is killed by `Fᵢ^(s)` for all `s ≥ r`, then
`Fⱼ^(n) g` is killed by `Fᵢ^(m)` for all `m ≥ r - aᵢⱼ n`. -/
theorem specializedDividedF_smul_specializedDividedF_smul_eq_zero (hij : i ≠ j) {n r : ℕ} {g : M}
    (hg : ∀ s, r ≤ s → specializedDividedF D R i s • g = 0) {m : ℕ}
    (hm : r - D.cartan i j * n ≤ m) :
    specializedDividedF D R i m • specializedDividedF D R j n • g = 0 := by
  have hc := D.natCast_toNat_neg_cartan hij
  refine smul_smul_eq_zero_of_sum_eq_zero R (b := (-D.cartan i j).toNat * n)
    (specializedDividedF_zero D R i)
    (fun k l => ⟨_, specializedDividedF_mul_specializedDividedF D R i k l⟩)
    (fun m hm => ⟨_, ?_, sum_specializedDividedF_mul_specializedDividedF_mul_eq_zero R hij
      (n := n) (by rw [← hc]; exact_mod_cast hm)⟩) hg ?_
  · simp
  · zify
    rw [hc]
    linarith

end Specialization

end TauCeti.QuantizedEnvelopingAlgebra
