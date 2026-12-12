/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DedekindSum
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Dedekind's functional equation and the explicit eta multiplier

`TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation` establishes nonconstructively (by
modularity of `Δ = η²⁴` and connectedness of `ℍ`) that `η(γ • τ) = ε(γ) √(c τ + d) η(τ)` on the
upper half-plane for a 24th root of unity `ε(γ) = TauCeti.ModularForm.etaMultiplier γ`, where
`√(c τ + d)` is the principal square root `Complex.sqrt ((c : ℂ) * τ + d)` (cut along `(-∞, 0]`,
with nonnegative real part). Computing explicit transformation factors, Nebentypus characters via
Kronecker/Jacobi symbols, and cusp expansions of eta quotients on congruence subgroups requires
closed arithmetic formulas for `ε(γ)` in terms of the matrix entries.

This file evaluates `etaMultiplier γ` for every `γ = (a b; c d) ∈ SL(2, ℤ)` with `c ≠ 0` in terms
of Dedekind sums `s(d, c) = TauCeti.dedekindSum d c` (complementing the `c = 0` formulas in
`DedekindEta.Transformation`):

* When `c > 0`,
  $$\varepsilon(\gamma) =
    \exp\!\left(\pi i \left(\frac{a + d}{12 c} - s(d, c) - \frac{1}{4}\right)\right),$$
  so `η(γ • τ) = exp(π i ((a + d) / (12 c) - s(d, c) - 1/4)) √(c τ + d) η(τ)` on `ℍ` with the
  principal square root `Complex.sqrt` (`etaMultiplier_of_c_pos`,
  `etaMultiplier_eq_exp_sum_fract_of_c_pos`, `eta_smul_of_c_pos`). On `ℍ`, `c τ + d` lies in the
  upper half-plane when `c > 0`, so `√(-i (c τ + d)) = e^{-π i / 4} √(c τ + d)`
  (`Complex.sqrt_neg_I_mul`); using the principal root `√(c τ + d)` rather than Apostol's
  `√(-i (c τ + d))` normalization accounts for the `-1/4` shift in the exponent.
* For arbitrary `c ≠ 0`, combining `etaMultiplier_of_c_pos` with `etaMultiplier_neg`
  yields the `c < 0` formula (`etaMultiplier_of_c_neg`) and Rademacher's sign-unified formula
  $$\varepsilon(\gamma) =
    \exp\!\left(\pi i \left(\frac{a + d}{12 c}
      - \operatorname{sgn}(c)\left(s(d, |c|) + \frac{1}{4}\right)\right)\right)$$
  (`etaMultiplier_of_c_ne_zero`), where `-sgn(c) / 4` converts from Rademacher–Grosswald's
  `√((c τ + d) / (i sgn c))` normalization to the principal root `Complex.sqrt ((c : ℂ) * τ + d)`.
  Since `a d - b c = 1` implies `a d ≡ 1 [ZMOD |c|]`, `TauCeti.dedekindSum_eq_of_mul_modEq_one`
  identifies `s(d, |c|)` with `s(a, |c|)`.

## Implementation notes

The value for `c > 0`, `etaMultiplier_of_c_pos`, is proved in
`TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation` by induction on `c` along the
Euclidean algorithm, matched at the inversion step by Dedekind's reciprocity law
`TauCeti.dedekindSum_add_dedekindSum`; this file derives the other forms from it.

## Main results

* `TauCeti.ModularForm.etaMultiplier_eq_exp_sum_fract_of_c_pos`,
  `TauCeti.ModularForm.eta_smul_of_c_pos`: **Dedekind's functional equation** for `c > 0`.
* `TauCeti.ModularForm.etaMultiplier_of_c_neg`,
  `TauCeti.ModularForm.etaMultiplier_of_c_ne_zero`: explicit Dedekind-sum formulas for `c < 0` and
  all `c ≠ 0`.

## References

* T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, 2nd ed., Theorem 3.4.
* H. Rademacher and E. Grosswald, *Dedekind Sums*, Carus Mathematical Monographs 16, 1972, Ch. 4.
-/

public section

open Complex ModularGroup
open scoped UpperHalfPlane
open scoped Real ModularForm MatrixGroups

namespace TauCeti.ModularForm

/-! ### Dedekind's functional equation (`c > 0`) -/

/-- Explicit fractional-part form of `etaMultiplier_of_c_pos`: for `γ = (a b; c d) ∈ SL(2, ℤ)`
with `c > 0`, `s(d, c)` expands to the unguarded fractional-part sum over `Finset.Ioo 0 c`. -/
theorem etaMultiplier_eq_exp_sum_fract_of_c_pos (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) :
    etaMultiplier γ =
      cexp (π * I *
        (((γ 0 0 : ℂ) + γ 1 1) / (12 * γ 1 0) -
          (∑ r ∈ Finset.Ioo 0 (γ 1 0),
            ((r : ℂ) / γ 1 0) * (((Int.fract ((γ 1 1 * r : ℝ) / γ 1 0) : ℝ) : ℂ) - 1 / 2)) -
          1 / 4)) := by
  have hsum : ((dedekindSum (γ 1 1) (γ 1 0) : ℚ) : ℂ) =
      ∑ r ∈ Finset.Ioo 0 (γ 1 0),
        ((r : ℂ) / γ 1 0) * (((Int.fract ((γ 1 1 * r : ℝ) / γ 1 0) : ℝ) : ℂ) - 1 / 2) := by
    rw [(γ.isCoprime_row 1).symm.dedekindSum_eq]
    push_cast
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hfract : ((Int.fract ((γ 1 1 * r : ℚ) / γ 1 0) : ℚ) : ℝ) =
        Int.fract ((γ 1 1 * r : ℝ) / γ 1 0) := by
      simp
    rw [← Complex.ofReal_ratCast (Int.fract _), hfract]
  rw [etaMultiplier_of_c_pos γ hc, hsum]

/-- **Dedekind's functional equation for `η`** (Apostol, Theorem 3.4):
for `γ = (a b; c d) ∈ SL(2, ℤ)` with `c > 0` and `τ ∈ ℍ`,
$$\eta(\gamma \cdot \tau) =
  \exp\!\left(\pi i \left(\frac{a + d}{12 c} - s(d, c) - \frac{1}{4}\right)\right)
  \sqrt{c \tau + d}\,\eta(\tau),$$
where `√(c τ + d)` is the principal square root `Complex.sqrt ((c : ℂ) * τ + d)` (so `-1/4`
converts from Apostol's `√(-i (c τ + d))` normalization via `Complex.sqrt_neg_I_mul`). -/
theorem eta_smul_of_c_pos (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (τ : ℍ) :
    η (γ • τ : ℍ) =
      cexp (π * I *
        (((γ 0 0 : ℂ) + γ 1 1) / (12 * γ 1 0) - dedekindSum (γ 1 1) (γ 1 0) - 1 / 4)) *
      Complex.sqrt ((γ 1 0 : ℂ) * τ + γ 1 1) * η τ := by
  rw [eta_smul, etaMultiplier_of_c_pos γ hc]

/-! ### Formulas for `c < 0` and arbitrary `c ≠ 0` -/

/-- Explicit eta multiplier when `c < 0` (normalized with respect to the principal square root
`Complex.sqrt ((c : ℂ) * τ + d)`):
`ε(γ) = exp(π i ((a + d) / (12 c) + s(d, -c) + 1/4))`. -/
theorem etaMultiplier_of_c_neg (γ : SL(2, ℤ)) (hc : γ 1 0 < 0) :
    etaMultiplier γ =
      cexp (π * I *
        (((γ 0 0 : ℂ) + γ 1 1) / (12 * γ 1 0) + dedekindSum (γ 1 1) (-γ 1 0) + 1 / 4)) := by
  have hc' : 0 < (-γ) 1 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Left.neg_pos_iff]
    exact hc
  have hneg := etaMultiplier_neg (-γ)
  rw [ite_eq_left (Or.inl hc'), neg_neg, ← exp_pi_div_two_mul_I] at hneg
  rw [hneg, etaMultiplier_of_c_pos (-γ) hc', ← Complex.exp_add]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, dedekindSum_neg]
  have hcC : (γ 1 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne
  congr 1
  push_cast
  field_simp
  ring

/-- **Rademacher's sign-unified formula** for the eta multiplier when `c ≠ 0` (Rademacher–Grosswald,
Ch. 4):
$$\varepsilon(\gamma) =
  \exp\!\left(\pi i \left(\frac{a + d}{12 c}
    - \operatorname{sgn}(c)\left(s(d, |c|) + \frac{1}{4}\right)\right)\right),$$
normalized with respect to the principal square root `Complex.sqrt ((c : ℂ) * τ + d)` in
`eta_smul` (so `-sgn(c) / 4` converts from Rademacher–Grosswald's `√((c τ + d) / (i sgn c))`
branch convention). -/
theorem etaMultiplier_of_c_ne_zero (γ : SL(2, ℤ)) (hc : γ 1 0 ≠ 0) :
    etaMultiplier γ =
      cexp (π * I *
        (((γ 0 0 : ℂ) + γ 1 1) / (12 * γ 1 0) -
          (γ 1 0).sign * (dedekindSum (γ 1 1) (γ 1 0).natAbs + 1 / 4))) := by
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · rw [etaMultiplier_of_c_neg γ hlt, Int.sign_eq_neg_one_of_neg hlt,
      Int.natCast_natAbs, abs_of_neg hlt]
    congr 1
    push_cast
    ring
  · rw [etaMultiplier_of_c_pos γ hgt, Int.sign_eq_one_of_pos hgt,
      Int.natCast_natAbs, abs_of_pos hgt]
    congr 1
    push_cast
    ring

/-! ### Checks -/

/-- At `τ = i` the root `√(-i τ)` of the inversion law and the root `(√i)⁻¹ √τ` are both `1`, so
the two normalizations agree there. The `24`th powers of the translation and inversion laws are
`Δ(τ + 1) = Δ(τ)` and `Δ(-1 / τ) = τ¹² Δ(τ)` for `Δ = η²⁴`, since `(e^{π i / 12})²⁴ = 1` and
`(-i)¹² = 1`. -/
example {τ : ℂ} (hτ : 0 < τ.im) :
    Complex.sqrt (-I * I) = 1 ∧ (Complex.sqrt I)⁻¹ * Complex.sqrt I = 1 ∧
      η (τ + 1) ^ 24 = η τ ^ 24 ∧ η (-1 / τ) ^ 24 = τ ^ 12 * η τ ^ 24 := by
  have hT : cexp (π * I / 12) ^ 24 = 1 := by
    rw [← Complex.exp_natCast_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast
    ring
  have hS : Complex.sqrt (-I * τ) ^ 24 = τ ^ 12 := by
    rw [show 24 = 2 * 12 by norm_num, pow_mul, Complex.sq_sqrt, mul_pow]
    norm_num [show (-I) ^ 12 = 1 by rw [show 12 = 4 * 3 by norm_num, pow_mul]; norm_num]
  refine ⟨by simp, inv_mul_cancel₀ ?_, by rw [eta_add_one, mul_pow, hT, one_mul], ?_⟩
  · simp [Complex.sqrt_eq_zero_iff]
  · rw [eta_neg_one_div hτ, mul_pow, hS]

/-- For `γ = (1 0; n 1)`, `ε(γ) = e^{-π i n / 12}`. For `n ≥ 1`, `s(1, n) = (n - 1)(n - 2) / (12 n)`
and this is the Dedekind-sum formula; at `n = 0`, `γ = 1` and `ε(1) = 1`. Without the `-1/4` the
formula gives a different value at `n = 3`. -/
example (n : ℕ) (γ : SL(2, ℤ)) (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (n : ℤ), 1]) :
    etaMultiplier γ = cexp (-(π * I * n / 12)) ∧
      (n = 3 → etaMultiplier γ ≠ cexp (π * I * ((1 + 1) / (12 * 3) - dedekindSum 1 3))) := by
  have h00 : γ 0 0 = 1 := by simp [hγ]
  have h10 : γ 1 0 = n := by simp [hγ]
  have h11 : γ 1 1 = 1 := by simp [hγ]
  have hval : etaMultiplier γ = cexp (-(π * I * n / 12)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : γ = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hγ]
      simp [h1, etaMultiplier_one]
    rw [etaMultiplier_of_c_pos γ (by rw [h10]; exact_mod_cast hn), h00, h10, h11,
      dedekindSum_one_left (by positivity)]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    congr 1
    push_cast
    field_simp
    ring
  refine ⟨hval, fun h3 ↦ ?_⟩
  subst h3
  have h0 : ((1 + 1) / (12 * 3) - dedekindSum 1 3 : ℂ) = 0 := by
    rw [dedekindSum_one_left (by norm_num)]
    norm_num
  rw [hval, h0, mul_zero, Complex.exp_zero]
  intro h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have : ((-(1 / 4) : ℝ) : ℂ) = ((2 * m : ℝ) : ℂ) := by
    have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
    apply mul_right_cancel₀ hpi
    push_cast at hm ⊢
    linear_combination hm
  have h' : (-(1 / 4) : ℝ) = 2 * m := by exact_mod_cast this
  have : (-1 : ℝ) = 8 * m := by linarith
  have : (-1 : ℤ) = 8 * m := by exact_mod_cast this
  omega

/-- The value `e^{-π i n / 12}` at `(1 0; n 1)` is also the value obtained by composing `S`, `T⁻ⁿ`
and `S`: `(1 0; n 1) = -S T⁻ⁿ S`, and for `n ≥ 1` the negation law (a factor `-i`), the `S`-step
with `d = -n < 0` (a factor `-e^{-π i / 4}`) and the `T⁻ⁿ`-step (a factor `e^{-π i n / 12}`),
applied to `ε(S) = e^{-π i / 4}`, give `e^{-π i n / 12}` again. At `n = 0` the word is `-S² = 1`,
and the product is `1` as well. -/
example (n : ℕ) (γ : SL(2, ℤ)) (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (n : ℤ), 1]) :
    γ = -(S * T ^ (-(n : ℤ)) * S) ∧
      etaMultiplier (-(S * T ^ (-(n : ℤ)) * S)) =
        -I * (-cexp (-(π * I / 4)) * (cexp (-(π * I * n / 12)) * etaMultiplier S)) ∧
      -I * (-cexp (-(π * I / 4)) * (cexp (-(π * I * n / 12)) * etaMultiplier S)) =
        cexp (-(π * I * n / 12)) := by
  have hprod : -I * (-cexp (-(π * I / 4)) * (cexp (-(π * I * n / 12)) * etaMultiplier S)) =
      cexp (-(π * I * n / 12)) := by
    have hI : -I = -cexp (π / 2 * I) := by rw [Complex.exp_pi_div_two_mul_I]
    rw [etaMultiplier_S, hI]
    simp only [neg_mul, mul_neg, neg_neg, ← Complex.exp_add]
    congr 1
    ring
  refine ⟨?_, ?_, hprod⟩
  · apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, coe_S, coe_T_zpow, hγ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hprod]
    simp [S_mul_S_eq, etaMultiplier_one]
  have hc : 0 < (S * T ^ (-(n : ℤ))) 1 0 := by
    rw [TauCeti.ModularGroup.mul_T_zpow_apply_apply_zero]
    simp
  have hd : (S * T ^ (-(n : ℤ))) 1 1 = -n := by
    rw [TauCeti.ModularGroup.mul_T_zpow_apply_apply_one]
    simp
  rw [etaMultiplier_neg,
    ite_eq_right (by rw [TauCeti.ModularGroup.mul_S_apply_apply_zero, hd]; omega),
    etaMultiplier_mul_S_of_c_pos_of_d_neg _ hc (by rw [hd]; omega), etaMultiplier_mul_T_zpow]
  congr 4
  push_cast
  ring

/-- `s(2, 3) = 1/18 - 1/9 = -1/18`, from the two terms of the defining sum. -/
private lemma dedekindSum_two_three : dedekindSum 2 3 = -1 / 18 := by
  rw [dedekindSum_def, show Finset.Ioo (0 : ℤ) 3 = {1, 2} by decide, Finset.sum_pair (by decide)]
  norm_num

/-- Reciprocity at `(h, c) = (2, 3)`: `s(2, 3) = 1/18 - 1/9 = -1/18` and `s(3, 2) = s(1, 2) = 0`,
while `(4 + 9 + 1) / 72 - 1/4 = -1/18`; without the `-1/4` the right side would be `7/36`. At
`h = 1` reciprocity gives `s(1, c) = (c² + 2) / (12 c) - 1/4`, which is `(c - 1)(c - 2) / (12 c)`,
the value used for `(1 0; n 1)`. -/
example : dedekindSum 2 3 = -1 / 18 ∧ dedekindSum 3 2 = 0 ∧
    dedekindSum 2 3 + dedekindSum 3 2 = ((2 : ℚ) ^ 2 + 3 ^ 2 + 1) / (12 * 2 * 3) - 1 / 4 ∧
    ((2 : ℚ) ^ 2 + 3 ^ 2 + 1) / (12 * 2 * 3) = 7 / 36 ∧
    ∀ c : ℤ, 0 < c → dedekindSum 1 c = ((c : ℚ) ^ 2 + 2) / (12 * c) - 1 / 4 ∧
      ((c : ℚ) ^ 2 + 2) / (12 * c) - 1 / 4 = (c - 1) * (c - 2) / (12 * c) := by
  have h32 : dedekindSum 3 2 = 0 := dedekindSum_two_right 3
  refine ⟨dedekindSum_two_three, h32, by rw [dedekindSum_two_three, h32]; norm_num, by norm_num,
    fun c hc ↦ ⟨?_, ?_⟩⟩
  · have h := dedekindSum_add_dedekindSum one_pos hc isCoprime_one_left
    rw [dedekindSum_one_right] at h
    push_cast at h
    linear_combination h
  · have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp
    ring

/-- The inversion step at `γ = (1 0; 2 1)`: `γ S = (0 -1; 1 -2)` has `ε(γ S) = e^{-5 π i / 12}` by
the `c = 1` formula, and `ε(γ) = e^{-π i / 6}`, so `ε(γ S) / ε(γ) = e^{-π i / 4}`. The step needs
`d > 0`: at `γ' = (1 -1; 3 -2)`, `ε(γ') = e^{-π i / 3}`, and `γ' S = (-1 -1; -2 -3)` has
`ε(γ' S) = e^{5 π i / 12}` by the `c < 0` formula, so the ratio is `-e^{-π i / 4}`. -/
example (γ γ' : SL(2, ℤ)) (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1])
    (hγ' : (γ' : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 3, -2]) :
    etaMultiplier (γ * S) = cexp (-(5 * π * I / 12)) ∧ etaMultiplier γ = cexp (-(π * I / 6)) ∧
      etaMultiplier (γ * S) = cexp (-(π * I / 4)) * etaMultiplier γ ∧
      etaMultiplier γ' = cexp (-(π * I / 3)) ∧ etaMultiplier (γ' * S) = cexp (5 * π * I / 12) ∧
      etaMultiplier (γ' * S) = -cexp (-(π * I / 4)) * etaMultiplier γ' := by
  have h00 : γ 0 0 = 1 := by simp [hγ]
  have h01 : γ 0 1 = 0 := by simp [hγ]
  have h10 : γ 1 0 = 2 := by simp [hγ]
  have h11 : γ 1 1 = 1 := by simp [hγ]
  have h00' : γ' 0 0 = 1 := by simp [hγ']
  have h01' : γ' 0 1 = -1 := by simp [hγ']
  have h10' : γ' 1 0 = 3 := by simp [hγ']
  have h11' : γ' 1 1 = -2 := by simp [hγ']
  have hγS : etaMultiplier (γ * S) = cexp (-(5 * π * I / 12)) := by
    rw [etaMultiplier_of_c_eq_one _ (by rw [TauCeti.ModularGroup.mul_S_apply_apply_zero, h11]),
      TauCeti.ModularGroup.mul_S_apply_apply_zero, TauCeti.ModularGroup.mul_S_apply_apply_one,
      h01, h10]
    congr 1
    push_cast
    ring
  have hγ₁ : etaMultiplier γ = cexp (-(π * I / 6)) := by
    rw [etaMultiplier_of_c_pos γ (by rw [h10]; norm_num), h00, h10, h11, dedekindSum_two_right]
    congr 1
    push_cast
    ring
  have hγ'S : etaMultiplier (γ' * S) = cexp (5 * π * I / 12) := by
    rw [etaMultiplier_of_c_neg _
        (by rw [TauCeti.ModularGroup.mul_S_apply_apply_zero, h11']; norm_num),
      TauCeti.ModularGroup.mul_S_apply_apply_zero, TauCeti.ModularGroup.mul_S_apply_apply_zero,
      TauCeti.ModularGroup.mul_S_apply_apply_one, h01', h11', h10', neg_neg, dedekindSum_two_right]
    congr 1
    push_cast
    ring
  refine ⟨hγS, hγ₁, by rw [hγS, hγ₁, ← Complex.exp_add]; congr 1; ring, ?_, hγ'S,
    etaMultiplier_mul_S_of_c_pos_of_d_neg γ' (by rw [h10']; norm_num) (by rw [h11']; norm_num)⟩
  rw [etaMultiplier_of_c_pos γ' (by rw [h10']; norm_num), h00', h10', h11', dedekindSum_neg,
    dedekindSum_two_three]
  congr 1
  push_cast
  ring

end TauCeti.ModularForm
