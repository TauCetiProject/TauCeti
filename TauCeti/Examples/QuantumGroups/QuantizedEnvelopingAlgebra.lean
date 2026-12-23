/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Constructions
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Antipode.Involutive
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Sum
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Torus.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

import Mathlib.Tactic

/-!
# The quantized enveloping algebra: checks

These examples distinguish root data with the same Cartan matrix, normalization conventions for the
Serre relations and for the commutator of `Eᵢ` and `Fᵢ`, and formulas for the coproduct and the
antipode. Write `qᵢ = q^(dᵢ)`.

* For empty `ι` and `Y = ℤ`, the toral generators give an isomorphism from the Laurent polynomial
  algebra to the quantized enveloping algebra.
* In rank one over `ℚ` at `q = 2`: for the adjoint datum the coweight `ϖ = 1` gives
  `K_ϖ E K_(-ϖ) = 2E`, while `K₁ = K_h` gives `K₁ E K₁⁻¹ = 4E`. For the simply connected datum no
  `K_y` acts on `E` by the scalar `2`.
* For `aᵢⱼ = -2` and `dᵢ = 1`, as in type `B₂`: if `[3]_q! ≠ 0`, the Serre element multiplied by
  `[3]_q!` has coefficients `1, -[3]_q, [3]_q, -1`. The case `aᵢⱼ = 0` is
  `TauCeti.CartanDatum.serreLength_of_cartan_eq_zero` and
  `TauCeti.QuantizedEnvelopingAlgebra.serreSum_of_cartan_eq_zero`.
* The signed quantum binomials `(-1)^r [3 choose r]_q` specialize at `q = 1` to `1, -3, 3, -1`. The
  coefficients `1, -1, 1, -1` of the sum without divided powers are not proportional to these unless
  `2 = 0`.
* For `dᵢ = 2`, as in type `B₂`: `EᵢFᵢ - FᵢEᵢ = (K_(2hᵢ) - K_(-2hᵢ))/(q² - q⁻²)`. If `q` is nonzero
  and not a root of unity, this is not `(K_(hᵢ) - K_(-hᵢ))/(q - q⁻¹)`.
* If `[2]_(qᵢ)! ≠ 0`, the middle coefficient of `Δ(Eᵢ^(2))` is `qᵢ`.
* Replacing `S(Eᵢ) = -Kᵢ⁻¹Eᵢ` by `-EᵢKᵢ⁻¹` in `m (S ⊗ id) Δ(Eᵢ)` gives a nonzero element if `q ≠ 0`
  and `qᵢ² ≠ 1`.
* The antipode is not an involution if `ι` is nonempty and `q` is nonzero and not a root of unity.
-/

public section

open Module Finset
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebraChecks

open QuantizedEnvelopingAlgebra

/-! ### The empty index set -/

/-- For empty `ι` and `Y = ℤ`, the quantized enveloping algebra is the Laurent polynomial algebra,
with `K_n` corresponding to `T ^ n`. -/
example {K ι X : Type*} [Field K] [DecidableEq ι] [IsEmpty ι] [AddCommGroup X]
    (D : CartanDatum ι X ℤ) (q : K) :
    ∃ φ : LaurentPolynomial K ≃ₐ[K] QuantizedEnvelopingAlgebra D q,
      ∀ n, φ (LaurentPolynomial.T n) = k D q n :=
  ⟨.ofBijective (torusAlgHom D q) (torusAlgHom_bijective_of_isEmpty D q),
    fun n ↦ (torusAlgHom_single D q n 1).trans (one_smul K _)⟩

/-! ### The adjoint and the simply connected datum of rank one -/

/-- The adjoint datum of type `A₁`: `X = ℤα`, `Y = ℤϖ` with `⟨α, ϖ⟩ = 1` and `h = 2ϖ`. -/
noncomputable abbrev adjointA₁ : CartanDatum Unit (Dual ℤ ℤ) ℤ := .rankOne LinearMap.id 2 rfl

/-- The simply connected datum of type `A₁`: `Y = ℤh`, with `⟨α, h⟩ = 2`. -/
noncomputable abbrev simplyConnectedA₁ : CartanDatum Unit (Dual ℤ ℤ) ℤ :=
  .rankOne (2 • LinearMap.id) 1 rfl

/-- For the adjoint datum over `ℚ` at `q = 2`, `K_ϖ E K_(-ϖ) = 2E`, while `K₁ E K₁⁻¹ = 4E`. -/
example :
    k adjointA₁ (2 : ℚ) 1 * e adjointA₁ 2 () * k adjointA₁ 2 (-1) = (2 : ℚ) • e adjointA₁ 2 () ∧
      simpleK adjointA₁ (2 : ℚ) () * e adjointA₁ 2 () * simpleKInv adjointA₁ 2 () =
        (4 : ℚ) • e adjointA₁ 2 () := by
  constructor
  · rw [k_mul_e_mul_k_neg_eq_smul_iff _ two_ne_zero]
    simp
  · rw [simpleK_def, simpleKInv_def, k_mul_e_mul_k_neg_eq_smul_iff _ two_ne_zero,
      CartanDatum.pairing_root_simpleTorus_self]
    norm_num [zpow_ofNat]

/-- For the simply connected datum over `ℚ` at `q = 2`, no `K_y` acts on `E` by the scalar `2`. -/
example : ¬ ∃ y : ℤ, k simplyConnectedA₁ (2 : ℚ) y * e simplyConnectedA₁ 2 () *
    k simplyConnectedA₁ 2 (-y) = (2 : ℚ) • e simplyConnectedA₁ 2 () := by
  rintro ⟨y, hy⟩
  rw [k_mul_e_mul_k_neg_eq_smul_iff _ two_ne_zero] at hy
  have h : (2 : ℚ) ^ (1 : ℤ) = 2 ^ (2 * y) := by simpa using hy
  have := zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) h
  omega

/-! ### Type `B₂` -/

variable {K : Type*} [Field K] {q : K} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : CartanDatum ι X Y)

/-- If `aᵢⱼ = -2` and `dᵢ = 1`, as for the short root `αᵢ` in type `B₂`, and `[3]_q! ≠ 0`, then
`[3]_q!` times the Serre element of `xᵢ, xⱼ` is
`xⱼxᵢ³ - [3]_q xᵢxⱼxᵢ² + [3]_q xᵢ²xⱼxᵢ - xᵢ³xⱼ`. -/
theorem quantumFactorial_smul_serreSum_of_cartan_eq_neg_two {A : Type*} [Ring A] [Algebra K A]
    (h : quantumFactorial q 3 ≠ 0) (x : ι → A) {i j : ι} (hij : D.cartan i j = -2)
    (hi : D.symmetrizer i = 1) :
    quantumFactorial q 3 • serreSum D q x i j =
      x j * x i ^ 3 - quantumInteger q 3 • (x i * x j * x i ^ 2) +
        quantumInteger q 3 • (x i ^ 2 * x j * x i) - x i ^ 3 * x j := by
  have hlen : D.serreLength i j = 3 := by simp [D.serreLength_def, hij]
  have hq := sub_inv_ne_zero_of_quantumFactorial_ne_zero three_ne_zero h
  have h1 : quantumBinomial q 3 1 = quantumInteger q 3 := quantumBinomial_one_right hq 3
  have h2 : quantumBinomial q 3 2 = quantumInteger q 3 := by
    rw [← h1, ← quantumBinomial_symm q (by norm_num : 1 ≤ 3)]
  have key := quantumFactorial_smul_serreSum D q x (i := i) (j := j) (by simpa [hlen, hi] using h)
  simp only [hlen, hi, pow_one] at key
  have h3 : (-1 : K) ^ 3 = -1 := by norm_num
  rw [key]
  simp [sum_range_succ, h1, h2, h3]
  abel

/-- At `q = 1` the coefficients `(-1)^r [3 choose r]_q` are `1, -3, 3, -1`. -/
theorem neg_one_pow_mul_quantumBinomial_one_three :
    (fun r : Fin 4 ↦ (-1) ^ (r : ℕ) * quantumBinomial (1 : K) 3 r) = ![1, -3, 3, -1] := by
  ext r
  fin_cases r <;> simp [Nat.choose, Odd.neg_one_pow (by decide : Odd 3)]

/-- If `2 ≠ 0`, the coefficients `(-1)^r` of the sum `∑_r (-1)^r xᵢ^r xⱼ xᵢ^(3 - r)` without divided
powers are not proportional to the coefficients `(-1)^r [3 choose r]_q` at `q = 1`. -/
example (h2 : (2 : K) ≠ 0) :
    ¬ ∃ c : K, (fun r : Fin 4 ↦ (-1 : K) ^ (r : ℕ)) =
      c • fun r : Fin 4 ↦ (-1) ^ (r : ℕ) * quantumBinomial (1 : K) 3 r := by
  rintro ⟨c, hc⟩
  rw [neg_one_pow_mul_quantumBinomial_one_three] at hc
  have h₀ : 1 = c := by simpa using congrFun hc 0
  have h₁ : -1 = c * -3 := by simpa using congrFun hc 1
  exact h2 (by linear_combination h₁ + 3 * h₀)

variable [DecidableEq ι]

/-- If `dᵢ = 2`, as for the long root `αᵢ` in type `B₂`, then
`EᵢFᵢ - FᵢEᵢ = (K_(2hᵢ) - K_(-2hᵢ))/(q² - q⁻²)`, and this is not `(K_(hᵢ) - K_(-hᵢ))/(q - q⁻¹)`,
for `q` nonzero and not a root of unity. -/
example (hq : IsGenericQuantumParameter q) {i : ι} (hi : D.symmetrizer i = 2) :
    e D q i * f D q i - f D q i * e D q i =
        (q ^ 2 - (q ^ 2)⁻¹)⁻¹ • (k D q (2 • D.coroot i) - k D q (-(2 • D.coroot i))) ∧
      e D q i * f D q i - f D q i * e D q i ≠
        (q - q⁻¹)⁻¹ • (k D q (D.coroot i) - k D q (-D.coroot i)) := by
  constructor
  · rw [e_mul_f_sub_f_mul_e_self, simpleK_def, simpleKInv_def, D.simpleTorus_def, hi]
  · rw [ne_eq, e_mul_f_sub_f_mul_e_self_eq_iff D
      (hq.pow (D.symmetrizer_pos i)).sub_inv_ne_zero, hi]
    norm_num

/-! ### The Hopf structure -/

/-- The coproduct of `Eᵢ^(2)` when `[2]_(qᵢ)! ≠ 0`: the middle coefficient is `qᵢ`. -/
theorem comulAlgHom_quantumDividedPower_e_two (i : ι)
    (h : quantumFactorial (q ^ D.symmetrizer i) 2 ≠ 0) :
    comulAlgHom D q (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) 2) =
      quantumDividedPower (q ^ D.symmetrizer i) (e D q i) 2 ⊗ₜ[K] 1 +
        q ^ D.symmetrizer i • ((e D q i * simpleK D q i) ⊗ₜ[K] e D q i) +
          (simpleK D q i ^ 2) ⊗ₜ[K] quantumDividedPower (q ^ D.symmetrizer i) (e D q i) 2 := by
  have hq := sub_inv_ne_zero_of_quantumFactorial_ne_zero two_ne_zero h
  rw [comulAlgHom_quantumDividedPower_e D q h]
  simp [sum_range_succ, hq]
  abel

/-- If `q ≠ 0` and `qᵢ² ≠ 1`, then the value `-EᵢKᵢ⁻¹` of the inverse antipode at `Eᵢ` does not
satisfy the antipode identity `m (S ⊗ id) Δ(Eᵢ) = 0`. -/
example (hq : q ≠ 0) (i : ι) (hqi : (q ^ D.symmetrizer i) ^ 2 ≠ 1) :
    (antipodeLinearEquiv D q).symm (e D q i) = -(e D q i * simpleKInv D q i) ∧
      LinearMap.mul' K (QuantizedEnvelopingAlgebra D q)
        ((antipodeLinearEquiv D q).symm.toLinearMap.rTensor _ (comulAlgHom D q (e D q i))) ≠ 0 := by
  refine ⟨antipodeLinearEquiv_symm_e D q i, ?_⟩
  rw [mul'_rTensor_antipodeLinearEquiv_symm_comulAlgHom_e]
  refine smul_ne_zero (sub_ne_zero.2 hqi.symm) fun h ↦ e_ne_zero D hq i ?_
  simpa using congrArg (simpleK D q i * ·) h

/-- If `ι` is nonempty and `q` is nonzero and not a root of unity, the antipode is not an
involution. -/
example [Nonempty ι] (hq : IsGenericQuantumParameter q) :
    ¬ Function.Involutive (antipodeLinearEquiv D q) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [antipodeLinearEquiv_involutive_iff D hq.ne_zero]
  exact fun h ↦ (hq.pow (D.symmetrizer_pos i)).pow_ne_one two_pos (h i)

end TauCeti.QuantizedEnvelopingAlgebraChecks
