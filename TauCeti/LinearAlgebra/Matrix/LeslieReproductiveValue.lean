/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.LinearAlgebra.Matrix.Leslie

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fisher's reproductive value for Leslie matrices

For a Leslie matrix `leslie n f s` of size `n` with fertilities `f` and survival probabilities `s`,
**Fisher's reproductive value** of age class `i` at the growth rate `ρ` is the discounted sum of
expected future daughters,
`reproductiveValue n f s ρ i = ∑_{i ≤ j < n} f j * (∏_{i ≤ m < j} s m) * (ρ ^ (j - i + 1))⁻¹`.
Because the definition avoids dividing by the survivorship `survivorship s i`, it applies verbatim
when some survival probabilities vanish or when post-reproductive age classes are present.

At age class `0`, `reproductiveValue n f s ρ 0` equals the discrete Euler–Lotka sum
`∑_{a < n} f a * survivorship s a * (ρ ^ (a + 1))⁻¹` (`TauCeti.reproductiveValue_zero_eq`), and
for every `i < n` and nonzero `ρ` it satisfies the backward recurrence
`ρ * v i = f i + s i * v (i + 1)` (`TauCeti.mul_reproductiveValue`). Consequently, at every root
`ρ` of the discrete Euler–Lotka equation in a semifield `R`:

* `v 0 = 1` (`TauCeti.reproductiveValue_zero`);
* `v` restricted to `Fin n` is a left eigenvector of `leslie n f s` for the eigenvalue `ρ`
  (`TauCeti.reproductiveValue_vecMul_leslie`);
* the total reproductive value `v ⬝ᵥ x` of any population vector `x` grows exactly by `ρ ^ t`
  after `t` steps (`TauCeti.reproductiveValue_dotProduct_mulVec_pow`).

Unconditionally (without assuming the Euler–Lotka equation, positivity of rates, or `ρ ≠ 0`),
the pairing of `reproductiveValue n f s ρ` with the stable age vector `i ↦ survivorship s i *
(ρ ^ (i : ℕ))⁻¹` equals `∑_{a < n} (a + 1) * f a * survivorship s a * (ρ ^ (a + 1))⁻¹`
(`TauCeti.reproductiveValue_dotProduct_stableAge`), which is the mean age of childbearing
discounted at the rate `ρ` when the rates are nonnegative and `ρ > 0` is a root.

## Main definitions

* `TauCeti.reproductiveValue n f s ρ i`: Fisher's reproductive value of age class `i` at rate `ρ`.

## Main statements

* `TauCeti.reproductiveValue_zero_eq`, `TauCeti.reproductiveValue_zero`: value at age class `0`
  and normalization to `1` under the Euler–Lotka equation.
* `TauCeti.mul_reproductiveValue`: the backward recurrence `ρ * v i = f i + s i * v (i + 1)`.
* `TauCeti.reproductiveValue_vecMul_leslie`: left-eigenvector identity `v ᵥ* leslie n f s = ρ • v`.
* `TauCeti.reproductiveValue_vecMul_leslie_pow`: iterated left action
  `v ᵥ* (leslie n f s ^ t) = ρ ^ t • v`.
* `TauCeti.reproductiveValue_dotProduct_mulVec_pow`: exact exponential growth of total reproductive
  value `v ⬝ᵥ ((leslie n f s ^ t) *ᵥ x) = ρ ^ t * (v ⬝ᵥ x)`.
* `TauCeti.reproductiveValue_dotProduct_stableAge`: pairing of `v` with the stable age vector
  `i ↦ survivorship s i * (ρ ^ (i : ℕ))⁻¹`.

## References

* B. Boldin, O. Diekmann, J. A. J. Metz, *Population growth in discrete time: a renewal
  equation oriented survey*, J. Difference Equ. Appl. (2023); arXiv:2306.09193v2: Section 3.1,
  equations (3.25)–(3.28), pp. 14–15.
-/

public section

open Finset Matrix

namespace TauCeti

variable {R : Type*}

section Defs

/-- **Fisher's reproductive value** of age class `i` at the rate `ρ`: the discounted expected
future daughters of an individual now in class `i`,
`v i = ∑_{i ≤ j < n} f j * (s i * ... * s (j - 1)) * (ρ ^ (j - i + 1))⁻¹`. -/
def reproductiveValue [CommSemiring R] [Inv R] (n : ℕ) (f s : ℕ → R) (ρ : R) (i : ℕ) : R :=
  ∑ j ∈ Ico i n, f j * (∏ m ∈ Ico i j, s m) * (ρ ^ (j - i + 1))⁻¹

/-- Definition of Fisher's reproductive value as a finite sum over `Ico i n`. -/
theorem reproductiveValue_def [CommSemiring R] [Inv R] (n : ℕ) (f s : ℕ → R) (ρ : R) (i : ℕ) :
    reproductiveValue n f s ρ i =
      ∑ j ∈ Ico i n, f j * (∏ m ∈ Ico i j, s m) * (ρ ^ (j - i + 1))⁻¹ :=
  (rfl)

/-- Beyond the last age class (`n ≤ i`), Fisher's reproductive value is `0`. -/
theorem reproductiveValue_of_le [CommSemiring R] [Inv R] {n i : ℕ} (f s : ℕ → R) (ρ : R)
    (hi : n ≤ i) : reproductiveValue n f s ρ i = 0 := by
  simp [reproductiveValue_def, Ico_eq_empty_of_le hi]

/-- At age class `0`, Fisher's reproductive value equals the discrete Euler–Lotka sum
`∑_{a < n} f a * survivorship s a * (ρ ^ (a + 1))⁻¹`. -/
theorem reproductiveValue_zero_eq [CommSemiring R] [Inv R] (n : ℕ) (f s : ℕ → R) (ρ : R) :
    reproductiveValue n f s ρ 0 =
      ∑ a ∈ range n, f a * survivorship s a * (ρ ^ (a + 1))⁻¹ := by
  simp [reproductiveValue_def, survivorship_def, Nat.Ico_zero_eq_range]

/-- Under the discrete Euler–Lotka equation, a newborn (`i = 0`) has reproductive value `1`. -/
theorem reproductiveValue_zero [CommSemiring R] [Inv R] {n : ℕ} {f s : ℕ → R} {ρ : R}
    (hEL : ∑ a ∈ range n, f a * survivorship s a * (ρ ^ (a + 1))⁻¹ = 1) :
    reproductiveValue n f s ρ 0 = 1 := by
  rw [reproductiveValue_zero_eq, hEL]

/-- Multiplying survivorship to age `i` by the conditional survival product over `Ico i j` yields
the survivorship to age `j` whenever `i ≤ j`. -/
theorem survivorship_mul_prod_Ico [CommMonoid R] (s : ℕ → R) {i j : ℕ} (hij : i ≤ j) :
    survivorship s i * ∏ m ∈ Ico i j, s m = survivorship s j := by
  simp only [survivorship_def, ← Nat.Ico_zero_eq_range]
  exact prod_Ico_consecutive s (Nat.zero_le i) hij

end Defs

section LeftEigenvector

/-- Entries of a row vector multiplied on the right by a Leslie matrix: the `j`-th entry of
`v ᵥ* leslie n f s` is `v 0 * f j + v (j + 1) * s j` (with the second term `0` if `j + 1 = n`). -/
theorem vecMul_leslie_apply [Semiring R] {n : ℕ} (f s : ℕ → R) (v : Fin n → R) (j : Fin n) :
    (v ᵥ* leslie n f s) j =
      v ⟨0, Nat.zero_lt_of_lt j.isLt⟩ * f j +
        if h : (j : ℕ) + 1 < n then v ⟨(j : ℕ) + 1, h⟩ * s j else 0 := by
  have h0 : 0 < n := Nat.zero_lt_of_lt j.isLt
  simp only [vecMul, dotProduct, leslie_apply, mul_add, sum_add_distrib]
  congr 1
  · rw [Fintype.sum_eq_single ⟨0, h0⟩]
    · simp
    · intro i hi
      have hne : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp [hne]
  · split_ifs with hj
    · rw [Fintype.sum_eq_single ⟨(j : ℕ) + 1, hj⟩]
      · simp
      · intro i hi
        have hne : (i : ℕ) ≠ (j : ℕ) + 1 := fun h => hi (Fin.ext h)
        simp [hne]
    · refine Fintype.sum_eq_zero _ fun i => ?_
      have hne : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp [hne]

/-- Entries of `(fun i : Fin n => reproductiveValue n f s ρ i) ᵥ* leslie n f s` without assuming
the Euler–Lotka equation. -/
theorem reproductiveValue_vecMul_leslie_apply [CommSemiring R] [Inv R]
    (n : ℕ) (f s : ℕ → R) (ρ : R) (j : Fin n) :
    ((fun i : Fin n => reproductiveValue n f s ρ i) ᵥ* leslie n f s) j =
      reproductiveValue n f s ρ 0 * f j +
        reproductiveValue n f s ρ ((j : ℕ) + 1) * s j := by
  rw [vecMul_leslie_apply]
  congr 1
  split_ifs with hj
  · rfl
  · rw [reproductiveValue_of_le f s ρ (Nat.le_of_not_lt hj), zero_mul]

/-- Any root of the discrete Euler–Lotka equation in a semifield is nonzero. -/
private theorem ne_zero_of_eulerLotka [Semifield R] {n : ℕ} {f s : ℕ → R} {ρ : R}
    (hEL : ∑ a ∈ range n, f a * survivorship s a * (ρ ^ (a + 1))⁻¹ = 1) : ρ ≠ 0 := by
  rintro rfl
  simp only [zero_pow (Nat.succ_ne_zero _), _root_.inv_zero, mul_zero, sum_const_zero] at hEL
  exact zero_ne_one hEL

/-- Backward recurrence for Fisher's reproductive value: for every age class `i < n` and nonzero
rate `ρ`, `ρ * v i = f i + s i * v (i + 1)`. -/
theorem mul_reproductiveValue [Semifield R] {n i : ℕ} (f s : ℕ → R) {ρ : R}
    (hi : i < n) (hρ : ρ ≠ 0) :
    ρ * reproductiveValue n f s ρ i = f i + s i * reproductiveValue n f s ρ (i + 1) := by
  simp only [reproductiveValue_def]
  rw [sum_eq_sum_Ico_succ_bot hi, mul_add, Nat.sub_self, zero_add, pow_one, Ico_self, prod_empty,
    mul_one, ← mul_assoc, mul_comm ρ (f i), mul_assoc, mul_inv_cancel₀ hρ, mul_one, mul_sum,
    mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hij : i < j := Nat.lt_of_succ_le (mem_Ico.mp hj).left
  have hexp : j - i + 1 = (j - (i + 1) + 1) + 1 := by omega
  rw [prod_eq_prod_Ico_succ_bot hij, hexp, pow_succ, mul_inv]
  calc
    ρ * (f j * (s i * ∏ m ∈ Ico (i + 1) j, s m) * ((ρ ^ (j - (i + 1) + 1))⁻¹ * ρ⁻¹))
        = ρ * ρ⁻¹ *
            (s i * (f j * (∏ m ∈ Ico (i + 1) j, s m) * (ρ ^ (j - (i + 1) + 1))⁻¹)) := by ring
    _ = s i * (f j * (∏ m ∈ Ico (i + 1) j, s m) * (ρ ^ (j - (i + 1) + 1))⁻¹) := by
        rw [mul_inv_cancel₀ hρ, one_mul]

/-- **Fisher's reproductive value is a left eigenvector of the Leslie matrix.** At any root `ρ`
of the discrete Euler–Lotka equation, `v ᵥ* leslie n f s = ρ • v`. -/
theorem reproductiveValue_vecMul_leslie [Semifield R] {n : ℕ} {f s : ℕ → R} {ρ : R}
    (hEL : ∑ a ∈ range n, f a * survivorship s a * (ρ ^ (a + 1))⁻¹ = 1) :
    (fun i : Fin n => reproductiveValue n f s ρ i) ᵥ* leslie n f s =
      ρ • fun i : Fin n => reproductiveValue n f s ρ i := by
  have hρ : ρ ≠ 0 := ne_zero_of_eulerLotka hEL
  ext j
  rw [reproductiveValue_vecMul_leslie_apply, reproductiveValue_zero hEL, one_mul, Pi.smul_apply,
    smul_eq_mul, mul_reproductiveValue f s j.isLt hρ, mul_comm (s j)]

/-- Iterated left action of powers of a Leslie matrix on Fisher's reproductive value:
`v ᵥ* (leslie n f s ^ t) = ρ ^ t • v`. -/
theorem reproductiveValue_vecMul_leslie_pow [Semifield R] {n : ℕ} {f s : ℕ → R} {ρ : R}
    (hEL : ∑ a ∈ range n, f a * survivorship s a * (ρ ^ (a + 1))⁻¹ = 1) (t : ℕ) :
    (fun i : Fin n => reproductiveValue n f s ρ i) ᵥ* leslie n f s ^ t =
      ρ ^ t • fun i : Fin n => reproductiveValue n f s ρ i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, reproductiveValue_vecMul_leslie hEL,
      smul_smul, pow_succ]

/-- **Exact exponential growth of total reproductive value.** At any root `ρ` of the discrete
Euler–Lotka equation, for every initial state `x` and step `t`, the total reproductive value of
`(leslie n f s ^ t) *ᵥ x` is `ρ ^ t` times that of `x`. -/
theorem reproductiveValue_dotProduct_mulVec_pow [Semifield R] {n : ℕ} {f s : ℕ → R} {ρ : R}
    (hEL : ∑ a ∈ range n, f a * survivorship s a * (ρ ^ (a + 1))⁻¹ = 1)
    (x : Fin n → R) (t : ℕ) :
    (fun i : Fin n => reproductiveValue n f s ρ i) ⬝ᵥ (leslie n f s ^ t *ᵥ x) =
      ρ ^ t * ((fun i : Fin n => reproductiveValue n f s ρ i) ⬝ᵥ x) := by
  rw [dotProduct_mulVec, reproductiveValue_vecMul_leslie_pow hEL t, smul_dotProduct, smul_eq_mul]

end LeftEigenvector

section Pairing

/-- Upper-triangular double sum of a function of the second index alone:
`∑_{i < n} ∑_{i ≤ j < n} g j = ∑_{j < n} (j + 1) * g j`. -/
private theorem sum_range_sum_Ico [CommSemiring R] (n : ℕ) (g : ℕ → R) :
    ∑ i ∈ range n, ∑ j ∈ Ico i n, g j = ∑ j ∈ range n, ((j : R) + 1) * g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∑ i ∈ range n, ∑ j ∈ Ico i (n + 1), g j =
        (∑ i ∈ range n, ∑ j ∈ Ico i n, g j) + (n : R) * g n := by
      have hcongr : ∑ i ∈ range n, ∑ j ∈ Ico i (n + 1), g j =
          ∑ i ∈ range n, ((∑ j ∈ Ico i n, g j) + g n) :=
        sum_congr rfl fun i hi => sum_Ico_succ_top (le_of_lt (mem_range.mp hi)) g
      rw [hcongr, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [sum_range_succ, hstep, ih, Nat.Ico_succ_singleton, sum_singleton, add_assoc,
      ← add_one_mul, ← sum_range_succ]

/-- **Pairing of Fisher's reproductive value with the stable age vector.** For all rates `f`, `s`
and every `ρ` (without requiring the Euler–Lotka equation or nonnegativity),
`v ⬝ᵥ (fun i => survivorship s i * (ρ ^ (i : ℕ))⁻¹) = ∑_{a < n} (a + 1) * f a * ℓ a * ρ^(-(a+1))`.
When `f`, `s` are nonnegative and `ρ > 0` is a root, this is the discounted mean age of
childbearing. -/
theorem reproductiveValue_dotProduct_stableAge [Semifield R] (n : ℕ) (f s : ℕ → R) (ρ : R) :
    (fun i : Fin n => reproductiveValue n f s ρ i) ⬝ᵥ
        (fun i : Fin n => survivorship s i * (ρ ^ (i : ℕ))⁻¹) =
      ∑ a ∈ range n, ((a : R) + 1) * f a * survivorship s a * (ρ ^ (a + 1))⁻¹ := by
  have hinner (i : ℕ) :
      reproductiveValue n f s ρ i * (survivorship s i * (ρ ^ i)⁻¹) =
        ∑ j ∈ Ico i n, f j * survivorship s j * (ρ ^ (j + 1))⁻¹ := by
    rw [reproductiveValue_def, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have hij : i ≤ j := (mem_Ico.mp hj).left
    have hexp : j - i + 1 + i = j + 1 := by omega
    calc
      f j * (∏ m ∈ Ico i j, s m) * (ρ ^ (j - i + 1))⁻¹ * (survivorship s i * (ρ ^ i)⁻¹)
          = f j * (survivorship s i * ∏ m ∈ Ico i j, s m) *
              ((ρ ^ (j - i + 1))⁻¹ * (ρ ^ i)⁻¹) := by ring
      _ = f j * survivorship s j * (ρ ^ (j + 1))⁻¹ := by
          rw [survivorship_mul_prod_Ico s hij, ← mul_inv, ← pow_add, hexp]
  rw [dotProduct, Fin.sum_univ_eq_sum_range
    (fun i => reproductiveValue n f s ρ i * (survivorship s i * (ρ ^ i)⁻¹)) n]
  simp_rw [hinner]
  rw [sum_range_sum_Ico]
  exact sum_congr rfl fun a _ => by ring

/-- The pairing of Fisher's reproductive value with the stable age vector expressed in terms of
`leslieMaternity`. -/
theorem reproductiveValue_dotProduct_stableAge_eq_sum_leslieMaternity [Semifield R]
    (n : ℕ) (f s : ℕ → R) (ρ : R) :
    (fun i : Fin n => reproductiveValue n f s ρ i) ⬝ᵥ
        (fun i : Fin n => survivorship s i * (ρ ^ (i : ℕ))⁻¹) =
      ∑ a ∈ range n, ((a : R) + 1) * leslieMaternity n f s (a + 1) * (ρ ^ (a + 1))⁻¹ := by
  rw [reproductiveValue_dotProduct_stableAge]
  refine sum_congr rfl fun a ha => ?_
  simp [mem_range.mp ha, mul_assoc]

end Pairing

section Examples

/-! ### Examples and sharpness checks

On `L = [[1, 2], [1, 0]]` (`f = (1, 2)`, `s = (1)`):
* at the positive Euler–Lotka root `ρ = 2`, `v = (1, 1)`, `v ᵥ* L = 2 • v`, and `v ⬝ᵥ w = 3 / 2`;
* at the negative Euler–Lotka root `ρ = -1`, `v = (1, -2)`, `v ᵥ* L = (-1) • v`, and `v ⬝ᵥ w = 3`;
* at the non-root `ρ = 1`, `v 0 = 3 ≠ 1`, `v ᵥ* L ≠ 1 • v`, and total reproductive value fails to
  scale by `ρ`, showing that the Euler–Lotka hypothesis is necessary in `reproductiveValue_zero`,
  `reproductiveValue_vecMul_leslie`, `reproductiveValue_vecMul_leslie_pow`, and
  `reproductiveValue_dotProduct_mulVec_pow`.
-/

example :
    let f : ℕ → ℚ := fun a => if a = 0 then 1 else 2
    let s : ℕ → ℚ := fun _ => 1
    let v : Fin 2 → ℚ := fun i => reproductiveValue 2 f s 2 i
    let w : Fin 2 → ℚ := fun i => survivorship s i * ((2 : ℚ) ^ (i : ℕ))⁻¹
    reproductiveValue 2 f s 2 0 = 1 ∧
      v ᵥ* leslie 2 f s = (2 : ℚ) • v ∧
      v ⬝ᵥ w = 3 / 2 ∧
      ∀ (x : Fin 2 → ℚ) (t : ℕ), v ⬝ᵥ (leslie 2 f s ^ t *ᵥ x) = (2 : ℚ) ^ t * (v ⬝ᵥ x) := by
  intro f s v w
  have hEL : ∑ a ∈ range 2, f a * survivorship s a * ((2 : ℚ) ^ (a + 1))⁻¹ = 1 := by
    norm_num [f, s, sum_range_succ, survivorship_def]
  refine ⟨reproductiveValue_zero hEL, reproductiveValue_vecMul_leslie hEL, ?_,
    reproductiveValue_dotProduct_mulVec_pow hEL⟩
  rw [reproductiveValue_dotProduct_stableAge]
  norm_num [f, s, sum_range_succ, survivorship_def]

example :
    let f : ℕ → ℚ := fun a => if a = 0 then 1 else 2
    let s : ℕ → ℚ := fun _ => 1
    let v : Fin 2 → ℚ := fun i => reproductiveValue 2 f s (-1) i
    let w : Fin 2 → ℚ := fun i => survivorship s i * ((-1 : ℚ) ^ (i : ℕ))⁻¹
    reproductiveValue 2 f s (-1) 0 = 1 ∧
      v ᵥ* leslie 2 f s = (-1 : ℚ) • v ∧
      v ⬝ᵥ w = 3 := by
  intro f s v w
  have hEL : ∑ a ∈ range 2, f a * survivorship s a * ((-1 : ℚ) ^ (a + 1))⁻¹ = 1 := by
    norm_num [f, s, sum_range_succ, survivorship_def]
  refine ⟨reproductiveValue_zero hEL, reproductiveValue_vecMul_leslie hEL, ?_⟩
  rw [reproductiveValue_dotProduct_stableAge]
  norm_num [f, s, sum_range_succ, survivorship_def]

example :
    let f : ℕ → ℚ := fun a => if a = 0 then 1 else 2
    let s : ℕ → ℚ := fun _ => 1
    let v : Fin 2 → ℚ := fun i => reproductiveValue 2 f s 1 i
    reproductiveValue 2 f s 1 0 ≠ 1 ∧
      v ᵥ* leslie 2 f s ≠ (1 : ℚ) • v ∧
      v ⬝ᵥ (leslie 2 f s ^ 1 *ᵥ ![1, 0]) ≠ (1 : ℚ) ^ 1 * (v ⬝ᵥ ![1, 0]) := by
  intro f s v
  have hv0 : reproductiveValue 2 f s 1 0 = 3 := by
    norm_num [f, s, reproductiveValue_zero_eq, sum_range_succ, survivorship_def]
  have hv1 : reproductiveValue 2 f s 1 1 = 2 := by
    norm_num [f, s, reproductiveValue_def, Nat.Ico_succ_singleton]
  refine ⟨by norm_num [hv0], fun h => ?_, ?_⟩
  · have h0 := congr_fun h 0
    simp only [v, reproductiveValue_vecMul_leslie_apply, Fin.val_zero, zero_add, Pi.smul_apply,
      smul_eq_mul, hv0, hv1, f, s] at h0
    norm_num at h0
  · simp only [v, pow_one, dotProduct, Fin.sum_univ_two, mulVec, Matrix.cons_val_zero,
      Matrix.cons_val_one, leslie_apply, Fin.val_zero, Fin.val_one, hv0, hv1, f, s]
    norm_num

example :
    let f : ℕ → ℚ := fun _ => 1
    let s : ℕ → ℚ := fun _ => 1
    (0 : ℚ) * reproductiveValue 1 f s 0 0 ≠ f 0 + s 0 * reproductiveValue 1 f s 0 1 ∧
      (1 : ℚ) * reproductiveValue 1 f s 1 1 ≠ f 1 + s 1 * reproductiveValue 1 f s 1 2 ∧
      survivorship (fun _ => (2 : ℚ)) 1 * ∏ _ ∈ Ico 1 0, (2 : ℚ) ≠
        survivorship (fun _ => (2 : ℚ)) 0 := by
  intro f s
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [f, s, reproductiveValue_def, survivorship_def, Ico_eq_empty_of_le]

example :
    let f : ℕ → ℚ := fun a => if a = 1 then 4 else 0
    let s : ℕ → ℚ := fun a => if a = 0 then 1 else 0
    let v : Fin 3 → ℚ := fun i => reproductiveValue 3 f s 2 i
    let w : Fin 3 → ℚ := fun i => survivorship s i * ((2 : ℚ) ^ (i : ℕ))⁻¹
    survivorship s 2 = 0 ∧
      reproductiveValue 3 f s 2 0 = 1 ∧
      v ᵥ* leslie 3 f s = (2 : ℚ) • v ∧
      v ⬝ᵥ w = 2 := by
  intro f s v w
  have hEL : ∑ a ∈ range 3, f a * survivorship s a * ((2 : ℚ) ^ (a + 1))⁻¹ = 1 := by
    norm_num [f, s, sum_range_succ, survivorship_def, prod_range_succ]
  refine ⟨by norm_num [s, survivorship_def, prod_range_succ], reproductiveValue_zero hEL,
    reproductiveValue_vecMul_leslie hEL, ?_⟩
  rw [reproductiveValue_dotProduct_stableAge]
  norm_num [f, s, sum_range_succ, survivorship_def, prod_range_succ]

end Examples

end TauCeti
