/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization
public import TauCeti.QuantumGroups.QuantumInteger.HigherSerre
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic

/-!
# Higher-order Serre relations in the quantized enveloping algebra

For `i ≠ j` and `m > -aᵢⱼ` this file proves

  `Eⱼ Eᵢ^(m) = ∑_(s ≤ -aᵢⱼ) (-1)^(-aᵢⱼ-s) [m-1-s choose -aᵢⱼ-s]ᵢ Eᵢ^(m-s) Eⱼ Eᵢ^(s)`,

its mirror image for `Eᵢ^(m) Eⱼ`, and the same formulas for the `Fᵢ`. The sum runs over
`s < 1 - aᵢⱼ` (`CartanDatum.serreLength`) for every `m`. The coefficients lie in `ℤ[v, v⁻¹]`, so the
formulas hold in every specialization `U_R` of Lusztig's integral form. At a root of unity where
`m = ℓᵢ ≥ 1 - aᵢⱼ`, the powers `Eᵢ^(s)` on the right of `Eⱼ` therefore all have `s < ℓᵢ`.

## Main results

* `e_mul_quantumDividedPower_e_eq_sum`, `quantumDividedPower_e_mul_e_eq_sum`, and the versions for
  `f`: the relations in `U`.
* `specializedDividedE_one_mul_eq_sum`, `specializedDividedE_mul_one_eq_sum`, and the versions for
  `specializedDividedF`: the relations in `U_R`.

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

omit [DecidableEq ι] in
private theorem one_le_serreLength (hij : i ≠ j) : 1 ≤ D.serreLength i j := by
  have := D.natCast_serreLength hij
  have := D.pairing_root_coroot_nonpos hij
  rw [D.pairing_root_coroot] at this
  omega

/-- **Higher-order Serre relations** for the raising generators: `Eⱼ Eᵢ^(m)` is a combination of the
products `Eᵢ^(m-s) Eⱼ Eᵢ^(s)` with `s ≤ -aᵢⱼ`, for `m > -aᵢⱼ`. -/
theorem e_mul_quantumDividedPower_e_eq_sum (hij : i ≠ j) {m : ℕ} (hm : D.serreLength i j ≤ m)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) m ≠ 0) :
    e D q j * quantumDividedPower (q ^ D.symmetrizer i) (e D q i) m =
      ∑ s ∈ range (D.serreLength i j), ((-1 : K) ^ (D.serreLength i j - 1 - s) *
        quantumBinomial (q ^ D.symmetrizer i) (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (m - s) * e D q j *
            quantumDividedPower (q ^ D.symmetrizer i) (e D q i) s) :=
  mul_quantumDividedPower_eq_sum_of_serre (one_le_serreLength hij)
    ((serreSum_def D q (e D q) i j).symm.trans
      (serreE_eq_zero D q hij (quantumFactorial_ne_zero_of_le hm hfac))) hm hfac

/-- **Higher-order Serre relations** for the raising generators: `Eᵢ^(m) Eⱼ` is a combination of the
products `Eᵢ^(s) Eⱼ Eᵢ^(m-s)` with `s ≤ -aᵢⱼ`, for `m > -aᵢⱼ`. -/
theorem quantumDividedPower_e_mul_e_eq_sum (hij : i ≠ j) {m : ℕ} (hm : D.serreLength i j ≤ m)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) m ≠ 0) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) m * e D q j =
      ∑ s ∈ range (D.serreLength i j), ((-1 : K) ^ (D.serreLength i j - 1 - s) *
        quantumBinomial (q ^ D.symmetrizer i) (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) s * e D q j *
            quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (m - s)) :=
  quantumDividedPower_mul_eq_sum_of_serre (one_le_serreLength hij)
    ((serreSum_def D q (e D q) i j).symm.trans
      (serreE_eq_zero D q hij (quantumFactorial_ne_zero_of_le hm hfac))) hm hfac

/-- **Higher-order Serre relations** for the lowering generators: `Fⱼ Fᵢ^(m)` is a combination of
the products `Fᵢ^(m-s) Fⱼ Fᵢ^(s)` with `s ≤ -aᵢⱼ`, for `m > -aᵢⱼ`. -/
theorem f_mul_quantumDividedPower_f_eq_sum (hij : i ≠ j) {m : ℕ} (hm : D.serreLength i j ≤ m)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) m ≠ 0) :
    f D q j * quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m =
      ∑ s ∈ range (D.serreLength i j), ((-1 : K) ^ (D.serreLength i j - 1 - s) *
        quantumBinomial (q ^ D.symmetrizer i) (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (m - s) * f D q j *
            quantumDividedPower (q ^ D.symmetrizer i) (f D q i) s) :=
  mul_quantumDividedPower_eq_sum_of_serre (one_le_serreLength hij)
    ((serreSum_def D q (f D q) i j).symm.trans
      (serreF_eq_zero D q hij (quantumFactorial_ne_zero_of_le hm hfac))) hm hfac

/-- **Higher-order Serre relations** for the lowering generators: `Fᵢ^(m) Fⱼ` is a combination of
the products `Fᵢ^(s) Fⱼ Fᵢ^(m-s)` with `s ≤ -aᵢⱼ`, for `m > -aᵢⱼ`. -/
theorem quantumDividedPower_f_mul_f_eq_sum (hij : i ≠ j) {m : ℕ} (hm : D.serreLength i j ≤ m)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) m ≠ 0) :
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m * f D q j =
      ∑ s ∈ range (D.serreLength i j), ((-1 : K) ^ (D.serreLength i j - 1 - s) *
        quantumBinomial (q ^ D.symmetrizer i) (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) s * f D q j *
            quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (m - s)) :=
  quantumDividedPower_mul_eq_sum_of_serre (one_le_serreLength hij)
    ((serreSum_def D q (f D q) i j).symm.trans
      (serreF_eq_zero D q hij (quantumFactorial_ne_zero_of_le hm hfac))) hm hfac

end Field

/-! ### The relations in a specialization -/

section Specialization

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {i j : ι}

variable (D) in
/-- The Gaussian binomial `[n choose r]` in `vᵢ = v^(dᵢ)`, as an element of `ℤ[v, v⁻¹]`. -/
noncomputable def laurentBinomialAt (i : ι) (n r : ℕ) : ℤ[T;T⁻¹] :=
  laurentEval ((isUnit_T (R := ℤ) (D.symmetrizer i)).unit) (laurentQuantumBinomial n r)

theorem laurentBinomialAt_def (i : ι) (n r : ℕ) :
    laurentBinomialAt D i n r =
      laurentEval ((isUnit_T (R := ℤ) (D.symmetrizer i)).unit) (laurentQuantumBinomial n r) :=
  (rfl)

/-- In a field, `[n choose r]` in `vᵢ` is the quantum binomial at `v^(dᵢ)`. -/
@[simp]
theorem algebraMap_laurentBinomialAt (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K] (i : ι) (n r : ℕ) :
    algebraMap ℤ[T;T⁻¹] K (laurentBinomialAt D i n r) =
      quantumBinomial (laurentParameter K ^ D.symmetrizer i) n r := by
  let u : Kˣ := laurentParameterUnit K ^ D.symmetrizer i
  have h := laurentEval_unique (R := ℤ) u ((algebraMap ℤ[T;T⁻¹] K).toIntAlgHom.comp
    (laurentEval ((isUnit_T (R := ℤ) (D.symmetrizer i)).unit))) (by simp [u])
  rw [laurentBinomialAt_def]
  refine (DFunLike.congr_fun h (laurentQuantumBinomial n r)).trans ?_
  simp [laurentEval_laurentQuantumBinomial, u]

variable (D) in
private theorem isGenericQuantumParameter_symmetrizer (i : ι) :
    IsGenericQuantumParameter (laurentParameter (FractionRing ℤ[T;T⁻¹]) ^ D.symmetrizer i) :=
  (isGenericQuantumParameter_laurentParameter _).pow (D.symmetrizer_pos i)

variable [DecidableEq ι] (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- A relation with coefficients in `ℤ[v, v⁻¹]` between elements of `U_A`, checked in `U`, holds in
`U_R`. -/
private theorem one_tmul_eq_sum_smul {n : ℕ} {c : ℕ → ℤ[T;T⁻¹]}
    {y : integralForm D (FractionRing ℤ[T;T⁻¹])}
    {x : ℕ → integralForm D (FractionRing ℤ[T;T⁻¹])}
    (h : (y : QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹]))) =
      ∑ s ∈ range n, algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (c s) •
        (x s : QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹])))) :
    (1 ⊗ₜ y : IntegralFormBaseChange D R) = ∑ s ∈ range n, c s • (1 ⊗ₜ x s) := by
  simp only [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum]
  exact congrArg _ (Subtype.ext (by simpa [algebraMap_smul] using h))

/-- **Higher-order Serre relations** in `U_R`: the formula for `Eⱼ Eᵢ^(m)` for `m > -aᵢⱼ`. -/
theorem specializedDividedE_one_mul_eq_sum (hij : i ≠ j) {m : ℕ}
    (hm : D.serreLength i j ≤ m) :
    specializedDividedE D R j 1 * specializedDividedE D R i m =
      ∑ s ∈ range (D.serreLength i j), ((-1 : ℤ[T;T⁻¹]) ^ (D.serreLength i j - 1 - s) *
        laurentBinomialAt D i (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (specializedDividedE D R i (m - s) * specializedDividedE D R j 1 *
            specializedDividedE D R i s) := by
  simp only [specializedDividedE_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine one_tmul_eq_sum_smul R ?_
  simpa [quantumDividedPower_one (isGenericQuantumParameter_symmetrizer D j).sub_inv_ne_zero] using
    e_mul_quantumDividedPower_e_eq_sum (D := D) hij hm
      (quantumFactorial_ne_zero (isGenericQuantumParameter_symmetrizer D i) m)

/-- **Higher-order Serre relations** in `U_R`: the formula for `Eᵢ^(m) Eⱼ` for `m > -aᵢⱼ`. -/
theorem specializedDividedE_mul_one_eq_sum (hij : i ≠ j) {m : ℕ}
    (hm : D.serreLength i j ≤ m) :
    specializedDividedE D R i m * specializedDividedE D R j 1 =
      ∑ s ∈ range (D.serreLength i j), ((-1 : ℤ[T;T⁻¹]) ^ (D.serreLength i j - 1 - s) *
        laurentBinomialAt D i (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (specializedDividedE D R i s * specializedDividedE D R j 1 *
            specializedDividedE D R i (m - s)) := by
  simp only [specializedDividedE_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine one_tmul_eq_sum_smul R ?_
  simpa [quantumDividedPower_one (isGenericQuantumParameter_symmetrizer D j).sub_inv_ne_zero] using
    quantumDividedPower_e_mul_e_eq_sum (D := D) hij hm
      (quantumFactorial_ne_zero (isGenericQuantumParameter_symmetrizer D i) m)

/-- **Higher-order Serre relations** in `U_R`: the formula for `Fⱼ Fᵢ^(m)` for `m > -aᵢⱼ`. -/
theorem specializedDividedF_one_mul_eq_sum (hij : i ≠ j) {m : ℕ}
    (hm : D.serreLength i j ≤ m) :
    specializedDividedF D R j 1 * specializedDividedF D R i m =
      ∑ s ∈ range (D.serreLength i j), ((-1 : ℤ[T;T⁻¹]) ^ (D.serreLength i j - 1 - s) *
        laurentBinomialAt D i (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (specializedDividedF D R i (m - s) * specializedDividedF D R j 1 *
            specializedDividedF D R i s) := by
  simp only [specializedDividedF_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine one_tmul_eq_sum_smul R ?_
  simpa [quantumDividedPower_one (isGenericQuantumParameter_symmetrizer D j).sub_inv_ne_zero] using
    f_mul_quantumDividedPower_f_eq_sum (D := D) hij hm
      (quantumFactorial_ne_zero (isGenericQuantumParameter_symmetrizer D i) m)

/-- **Higher-order Serre relations** in `U_R`: the formula for `Fᵢ^(m) Fⱼ` for `m > -aᵢⱼ`. -/
theorem specializedDividedF_mul_one_eq_sum (hij : i ≠ j) {m : ℕ}
    (hm : D.serreLength i j ≤ m) :
    specializedDividedF D R i m * specializedDividedF D R j 1 =
      ∑ s ∈ range (D.serreLength i j), ((-1 : ℤ[T;T⁻¹]) ^ (D.serreLength i j - 1 - s) *
        laurentBinomialAt D i (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (specializedDividedF D R i s * specializedDividedF D R j 1 *
            specializedDividedF D R i (m - s)) := by
  simp only [specializedDividedF_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine one_tmul_eq_sum_smul R ?_
  simpa [quantumDividedPower_one (isGenericQuantumParameter_symmetrizer D j).sub_inv_ne_zero] using
    quantumDividedPower_f_mul_f_eq_sum (D := D) hij hm
      (quantumFactorial_ne_zero (isGenericQuantumParameter_symmetrizer D i) m)

end Specialization

end TauCeti.QuantizedEnvelopingAlgebra
