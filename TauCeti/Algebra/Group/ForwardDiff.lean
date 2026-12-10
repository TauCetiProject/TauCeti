/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Alternating forward differences and the discrete Leibniz rule

For functions from an additive commutative monoid to an additive commutative group, multiplying
the `n`-th forward difference by the integer `(-1) ^ n` gives the alternating difference. These
identities describe its successor step and its alternating binomial expansion, using Mathlib's
forward-difference operator and integer scalar multiplication. For ring-valued functions, the same
identities are stated using multiplication by the coefficients in the ring.

The discrete Leibniz rule computes differences of a scalar product from finitely many differences
of its factors. Its shifted form evaluates the second factor along the arithmetic progression
starting at the input point. Its unshifted form uses only differences at that point, of orders
at most the output order, so it also computes products in finite-difference coordinates.
Consequently, if `Δᵐ` annihilates `f` and `Δⁿ` annihilates `g`, then `Δᵐ⁺ⁿ` annihilates `f g`,
and the ring-valued functions annihilated by some iterated difference form a subring. On `ℤ` with
step `1`, such a function vanishing at every natural number vanishes everywhere.

The `k`-th forward difference of `t ↦ t ^ m` at `0` is `k! S(m, k)`, where `S` is the Stirling
number of the second kind. Expanding `(x + i h) ^ m` binomially then writes the `k`-th forward
difference of `y ↦ y ^ m` with any step `h` at any point `x` as `k!` times an integral
combination of the monomials `x ^ (m - l) h ^ l`, `k ≤ l ≤ m`. This explicit divisibility by `k!`
is what bounds forward differences of power series over ultrametric rings.

The `d`-th forward difference of a polynomial of degree `d` is the constant `d!` times its leading
coefficient, and at `0` it is an integral combination of the values at `0, 1, …, d`. So over a
commutative ring without additive torsion, for example a `ℚ`-algebra, a polynomial vanishing at
these natural numbers is zero.

## Main declarations

* `TauCeti.neg_one_pow_smul_fwdDiff_iter_succ`: a negative forward difference advances the
  alternating iterate by one step.
* `TauCeti.neg_one_pow_smul_fwdDiff_iter_eq_alternating_sum`: the alternating iterate as a
  binomial sum of translates.
* `TauCeti.neg_one_pow_mul_fwdDiff_iter_succ` and
  `TauCeti.neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum`: the ring-valued forms.
* `TauCeti.fwdDiff_nsmul_eq_sum`: a difference with step `m • h` as a sum of `m` translated
  differences with step `h`.
* `TauCeti.fwdDiff_iter_nsmul_eq_sum`: an iterated difference with step `m • h` as a sum of
  `m ^ r` translated iterated differences with step `h`.
* `TauCeti.sum_neg_one_pow_mul_choose_succ`: the successor step for alternating binomial sums.
* `TauCeti.fwdDiff_iter_smul`: the discrete Leibniz rule, with the second factor shifted by
  the order of the difference on the first factor.
* `TauCeti.fwdDiff_iter_smul_eq_sum_range_sum_range`: the unshifted discrete Leibniz rule, using
  differences at the input point only.
* `TauCeti.sum_range_smul_fwdDiff`: summation by parts for the forward difference on
  `{0, …, n - 1}`.
* `TauCeti.fwdDiff_iter_mul_eq_zero`: `Δᵐ⁺ⁿ (f g) = 0` when `Δᵐ f = 0` and `Δⁿ g = 0`.
* `TauCeti.fwdDiffNilpotentSubring`: the subring of functions annihilated by some iterated
  forward difference.
* `TauCeti.eq_zero_of_fwdDiff_iter_eq_zero`: a function on `ℤ` annihilated by an iterated
  difference and vanishing at the natural numbers is zero.
* `TauCeti.fwdDiff_iter_pow_apply_zero`: `Δᵏ (t ↦ t ^ m) (0) = k! S(m, k)`.
* `TauCeti.fwdDiff_iter_pow_eq_sum`: the `k`-th difference of `y ↦ y ^ m` with step `h` at `x`
  as `∑ₗ C(m, l) x ^ (m - l) h ^ l k! S(l, k)`.
* `Polynomial.eq_zero_of_eval_natCast_eq_zero`: over a commutative ring without additive
  torsion, a polynomial vanishing at `0, 1, …, natDegree p` is zero.
-/

public section

open scoped fwdDiff

namespace TauCeti

variable {M G : Type*} [AddCommMonoid M] [AddCommGroup G]

/-- Differencing once advances the alternating iterated forward difference by one step. -/
theorem neg_one_pow_smul_fwdDiff_iter_succ (n : ℕ) (F : M → G) (s : M) :
    (-1 : ℤ) ^ n • Δ_[s]^[n] (-Δ_[s] F)
      = (-1 : ℤ) ^ (n + 1) • Δ_[s]^[n + 1] F := by
  rw [Function.iterate_succ_apply, ← neg_one_zsmul (Δ_[s] F),
    fwdDiff_iter_const_smul, smul_smul, pow_succ]

/-- The alternating iterated forward difference as an explicit alternating binomial sum. -/
theorem neg_one_pow_smul_fwdDiff_iter_eq_alternating_sum (n : ℕ) (F : M → G) (s x : M) :
    (-1 : ℤ) ^ n • Δ_[s]^[n] F x
      = ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * n.choose k) • F (x + k • s) := by
  rw [fwdDiff_iter_eq_sum_shift, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  -- the signs agree because `n + (n - k)` and `k` have the same parity
  have hsign : (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ k := by
    rw [← pow_add, show n + (n - k) = 2 * (n - k) + k by grind, pow_add, pow_mul]
    simp
  rw [smul_smul, ← mul_assoc, hsign]

/-- A forward difference with step `m • h` telescopes into `m` forward differences with step `h`:
`Δ_{m h} F (x) = ∑_{i < m} Δ_h F (x + i h)`. -/
theorem fwdDiff_nsmul_eq_sum (F : M → G) (m : ℕ) (h x : M) :
    Δ_[m • h] F x = ∑ i ∈ Finset.range m, Δ_[h] F (x + i • h) := by
  have hsum := Finset.sum_range_sub (fun i ↦ F (x + i • h)) m
  simp only [zero_smul, add_zero, succ_nsmul, ← add_assoc] at hsum
  simpa only [fwdDiff] using hsum.symm

/-- An iterated forward difference with step `m • h` is a sum of `m ^ r` translates of the one with
step `h`: `Δ_{m h}^r F (x) = ∑_{i ∈ {0, …, m - 1}^r} Δ_h^r F (x + (i₁ + ⋯ + iᵣ) h)`. The shifts
`(i₁ + ⋯ + iᵣ) h` take only the `r (m - 1) + 1` values `k h` with `k ≤ r (m - 1)`. -/
theorem fwdDiff_iter_nsmul_eq_sum (F : M → G) (m r : ℕ) (h x : M) :
    Δ_[m • h]^[r] F x = ∑ i : Fin r → Fin m, Δ_[h]^[r] F (x + (∑ j, (i j : ℕ)) • h) := by
  induction r generalizing F x with
  | zero => simp
  | succ r ih =>
    have hstep : Δ_[m • h] F = ∑ a ∈ Finset.range m, fun y ↦ Δ_[h] F (y + a • h) := by
      ext y
      rw [fwdDiff_nsmul_eq_sum, Finset.sum_apply]
    -- split a tuple in `Fin (r + 1) → Fin m` into its first entry `a` and the remaining tuple
    rw [Function.iterate_succ_apply, hstep, fwdDiff_iter_finsetSum, Finset.sum_apply,
      ← Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ Δ_[m • h]^[r] (fun y ↦ Δ_[h] F (y + a • h)) x),
      ← (Fin.consEquiv fun _ ↦ Fin m).sum_comp, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun a ↦ ?_
    rw [fwdDiff_iter_comp_add, ih]
    refine Fintype.sum_congr _ _ fun i ↦ ?_
    simp [Fin.sum_univ_succ, add_nsmul, add_assoc, add_comm ((a : ℕ) • h),
      Function.iterate_succ_apply]

section Ring

variable {R : Type*} [Ring R]

/-- Differencing once advances the alternating iterated forward difference of a ring-valued
function by one step. -/
theorem neg_one_pow_mul_fwdDiff_iter_succ (n : ℕ) (F : M → R) (s : M) :
    (fun x : M => (-1 : R) ^ n * Δ_[s]^[n] (-Δ_[s] F) x)
      = fun x : M => (-1 : R) ^ (n + 1) * Δ_[s]^[n + 1] F x := by
  funext x
  simpa only [Pi.smul_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
    congrFun (neg_one_pow_smul_fwdDiff_iter_succ n F s) x

/-- The alternating iterated forward difference of a ring-valued function as an explicit
alternating binomial sum. -/
theorem neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum (n : ℕ) (F : M → R) (s x : M) :
    (-1 : R) ^ n * Δ_[s]^[n] F x
      = ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * n.choose k * F (x + k • s) := by
  simpa only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast] using neg_one_pow_smul_fwdDiff_iter_eq_alternating_sum n F s x

/-- An alternating binomial sum of successor order is the alternating binomial sum of the
negative forward differences of consecutive values. -/
theorem sum_neg_one_pow_mul_choose_succ (n : ℕ) (f : ℕ → R) :
    (∑ k ∈ Finset.range (n + 2), (-1 : R) ^ k * (n + 1).choose k * f k) =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * n.choose k * (f k - f (k + 1)) := by
  have h := congrFun (neg_one_pow_mul_fwdDiff_iter_succ n f 1) 0
  simpa only [neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum,
    smul_eq_mul, mul_one, zero_add, Pi.neg_apply, fwdDiff, neg_sub] using h.symm

/-- **Discrete Leibniz rule.** The `n`-th difference of a scalar product is a binomial sum
of products of differences. In the term with orders `i` and `j`, the second factor is evaluated
at `x + i • h`, where `i + j = n`. No commutativity of the scalar ring is required. -/
theorem fwdDiff_iter_smul [Module R G] (h : M) (f : M → R) (g : M → G) (n : ℕ) :
    Δ_[h]^[n] (f • g) = fun x ↦ ∑ ij ∈ Finset.antidiagonal n,
      n.choose ij.1 • (Δ_[h]^[ij.1] f x • Δ_[h]^[ij.2] g (x + ij.1 • h)) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext x
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (M := G)
      (fun i j ↦ Δ_[h]^[i] f x • Δ_[h]^[j] g (x + i • h)) n]
    simp only [fwdDiff, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [← Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hij).symm]
    simp only [Function.iterate_succ_apply', fwdDiff, add_nsmul, one_nsmul, add_assoc,
      smul_sub, sub_smul]
    abel_nf

/-- Range-indexed discrete Leibniz rule for a scalar product. -/
theorem fwdDiff_iter_smul_eq_sum_range [Module R G] (h : M) (f : M → R) (g : M → G)
    (n : ℕ) (x : M) :
    Δ_[h]^[n] (f • g) x = ∑ i ∈ Finset.range (n + 1),
      n.choose i • (Δ_[h]^[i] f x • Δ_[h]^[n - i] g (x + i • h)) := by
  rw [fwdDiff_iter_smul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ n.choose i • (Δ_[h]^[i] f x • Δ_[h]^[j] g (x + i • h))) n

/-- **Unshifted discrete Leibniz rule.** Expanding the shifted differences in the discrete
Leibniz rule by the Gregory–Newton formula expresses the result using differences at `x` only.
In particular, only orders at most `n` of each input occur. -/
theorem fwdDiff_iter_smul_eq_sum_range_sum_range [Module R G] (h : M) (f : M → R)
    (g : M → G) (n : ℕ) (x : M) :
    Δ_[h]^[n] (f • g) x = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
      (n.choose i * i.choose j) • (Δ_[h]^[i] f x • Δ_[h]^[n - i + j] g x) := by
  rw [fwdDiff_iter_smul_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shift_eq_sum_fwdDiff_iter h (Δ_[h]^[n - i] g) i x, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Function.iterate_add_apply, Nat.add_comm j (n - i), smul_comm, smul_smul,
    smul_comm]

/-- **Summation by parts for the forward difference** on `{0, …, n - 1}`:
`∑_{x=0}^{n-1} f(x) Δg(x) = f(n) g(n) - f(0) g(0) - ∑_{x=0}^{n-1} Δf(x) g(x + 1)`. -/
theorem sum_range_smul_fwdDiff [Module R G] (f : ℕ → R) (g : ℕ → G) (n : ℕ) :
    ∑ x ∈ Finset.range n, f x • Δ_[1] g x =
      f n • g n - f 0 • g 0 - ∑ x ∈ Finset.range n, Δ_[1] f x • g (x + 1) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← Finset.sum_range_sub (fun k ↦ f k • g k)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [fwdDiff, smul_sub, sub_smul]
  abel

end Ring

/-! ### Functions annihilated by an iterated forward difference -/

section Nilpotent

/-- A function annihilated by `Δ_[h]^[m]` is annihilated by every higher iterate. -/
theorem fwdDiff_iter_eq_zero_of_le {h : M} {f : M → G} {m n : ℕ} (hf : Δ_[h]^[m] f = 0)
    (hmn : m ≤ n) : Δ_[h]^[n] f = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, Function.iterate_add_apply, hf]
  exact Function.iterate_fixed (by ext; simp [fwdDiff]) k

/-- A function on `ℤ` that is annihilated by an iterated forward difference with step `1` and
vanishes at every natural number vanishes everywhere. -/
theorem eq_zero_of_fwdDiff_iter_eq_zero {f : ℤ → G} {n : ℕ} (hf : Δ_[1]^[n] f = 0)
    (h₀ : ∀ k : ℕ, f k = 0) : f = 0 := by
  suffices H : ∀ k : ℕ, ∀ c : ℤ, -(k : ℤ) ≤ c → f c = 0 from
    funext fun c ↦ H c.natAbs c (by omega)
  intro k
  induction k with
  | zero =>
    intro c hc
    lift c to ℕ using (by omega)
    exact h₀ c
  | succ k ih =>
    intro c hc
    rcases le_or_gt (-(k : ℤ)) c with hck | hck
    · exact ih c hck
    -- `Δ_[1]^[n] f c = 0` expresses `f c` through `f (c + 1), …, f (c + n)`, which vanish
    have hsum := congrFun hf c
    rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ',
      Finset.sum_eq_zero fun j _ ↦ by rw [ih _ (by simp; omega), smul_zero], zero_add] at hsum
    rcases neg_one_pow_eq_or ℤ n with h1 | h1 <;> simpa [h1] using hsum

section Ring

variable {R : Type*} [Ring R] {h : M}

/-- If `Δ_[h]^[m]` annihilates `f` and `Δ_[h]^[n]` annihilates `g`, then `Δ_[h]^[m + n]`
annihilates `f * g`. -/
theorem fwdDiff_iter_mul_eq_zero {f g : M → R} {m n : ℕ} (hf : Δ_[h]^[m] f = 0)
    (hg : Δ_[h]^[n] g = 0) : Δ_[h]^[m + n] (f * g) = 0 := by
  ext x
  -- by the discrete Leibniz rule, every term has order at least `m` on `f` or `n` on `g`
  have hx := congrFun (fwdDiff_iter_smul h f g (m + n)) x
  simp only [smul_eq_mul] at hx
  rw [Pi.zero_apply, hx]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rcases le_or_gt m ij.1 with h1 | h1
  · simp [fwdDiff_iter_eq_zero_of_le hf h1]
  · simp [fwdDiff_iter_eq_zero_of_le hg (show n ≤ ij.2 by omega)]

variable (R h) in
/-- The subring of functions `M → R` annihilated by some iterate of the forward difference
`Δ_[h]`. For `M = ℤ` and `h = 1` these are the discrete analogues of polynomial functions: such
a function is determined by its values at the natural numbers
(`TauCeti.eq_zero_of_fwdDiff_iter_eq_zero`). -/
def fwdDiffNilpotentSubring : Subring (M → R) where
  carrier := {f | ∃ n, Δ_[h]^[n] f = 0}
  mul_mem' := by
    rintro f g ⟨m, hf⟩ ⟨n, hg⟩
    exact ⟨m + n, fwdDiff_iter_mul_eq_zero hf hg⟩
  one_mem' := ⟨1, by ext; simp [fwdDiff]⟩
  add_mem' := by
    rintro f g ⟨m, hf⟩ ⟨n, hg⟩
    refine ⟨m + n, ?_⟩
    rw [fwdDiff_iter_add, fwdDiff_iter_eq_zero_of_le hf (by omega),
      fwdDiff_iter_eq_zero_of_le hg (by omega), add_zero]
  zero_mem' := ⟨0, rfl⟩
  neg_mem' := by
    rintro f ⟨n, hf⟩
    refine ⟨n, ?_⟩
    rw [← neg_one_zsmul f, fwdDiff_iter_const_smul, hf, smul_zero]

theorem mem_fwdDiffNilpotentSubring {f : M → R} :
    f ∈ fwdDiffNilpotentSubring R h ↔ ∃ n, Δ_[h]^[n] f = 0 :=
  Iff.rfl

/-- Constant functions are annihilated by `Δ_[h]`. -/
theorem const_mem_fwdDiffNilpotentSubring (r : R) :
    (fun _ : M ↦ r) ∈ fwdDiffNilpotentSubring R h :=
  ⟨1, by ext; simp [fwdDiff]⟩

/-- A function lies in `fwdDiffNilpotentSubring R h` exactly when its forward difference does. -/
@[simp]
theorem fwdDiff_mem_fwdDiffNilpotentSubring_iff {f : M → R} :
    Δ_[h] f ∈ fwdDiffNilpotentSubring R h ↔ f ∈ fwdDiffNilpotentSubring R h := by
  simp only [mem_fwdDiffNilpotentSubring, ← Function.iterate_succ_apply]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, hn⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, fwdDiff_iter_eq_zero_of_le hn (Nat.le_succ n)⟩⟩

/-- The affine function `c ↦ x + c • l` on `ℤ` is annihilated by the second difference. -/
theorem add_zsmul_mem_fwdDiffNilpotentSubring (x l : R) :
    (fun c : ℤ ↦ x + c • l) ∈ fwdDiffNilpotentSubring R (1 : ℤ) := by
  have hΔ : Δ_[1] (fun c : ℤ ↦ x + c • l) = fun _ ↦ l := by
    ext c
    simp [fwdDiff, add_mul]
  rw [← fwdDiff_mem_fwdDiffNilpotentSubring_iff, hΔ]
  exact const_mem_fwdDiffNilpotentSubring l

end Ring

end Nilpotent

section Pow

open Finset

variable {R : Type*}

/-- **Forward differences of powers at zero.** The `k`-th forward difference of `t ↦ t ^ m` at
`0` is `k!` times the Stirling number of the second kind `S(m, k)`. In particular it vanishes for
`m < k` and equals `k!` for `m = k` (`fwdDiff_iter_eq_factorial`). -/
theorem fwdDiff_iter_pow_apply_zero [Ring R] (k m : ℕ) :
    Δ_[1]^[k] (fun t : R ↦ t ^ m) 0 = k.factorial * m.stirlingSecond k := by
  have h : (fun t : R ↦ t ^ m) =
      ∑ j ∈ range (m + 1), m.stirlingSecond j • fun t : R ↦ (descPochhammer R j).eval t := by
    funext t
    simp [pow_eq_sum_stirlingSecond_mul_descPochhammer_eval m t, nsmul_eq_mul]
  rw [h, fwdDiff_iter_finsetSum, Finset.sum_apply]
  simp only [fwdDiff_iter_const_smul, Pi.smul_apply, fwdDiff_iter_descPochhammer_eval]
  -- only the falling factorial of degree `k` contributes
  rw [sum_eq_single k (fun j _ hjk ↦ ?_) (fun hk ↦ ?_)]
  · simp only [Nat.descFactorial_self, tsub_self, descPochhammer_zero, Polynomial.eval_one,
      mul_one, nsmul_eq_mul]
    exact Nat.cast_comm _ _
  · rcases lt_or_gt_of_ne hjk with hj | hj
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hj]
    · simp [descPochhammer_ne_zero_eval_zero (R := R) (show j - k ≠ 0 by omega)]
  · simp [Nat.stirlingSecond_eq_zero_of_lt (show m < k by simpa using hk)]

/-- **Forward differences of powers with any step.** The `k`-th forward difference of
`y ↦ y ^ m` with step `h` at `x` is `∑ₗ C(m, l) x ^ (m - l) h ^ l k! S(l, k)`, where `S` is the
Stirling number of the second kind. Only the terms with `k ≤ l` are nonzero, and every term is
divisible by `k!`. -/
theorem fwdDiff_iter_pow_eq_sum [CommRing R] (h x : R) (k m : ℕ) :
    Δ_[h]^[k] (fun y : R ↦ y ^ m) x = ∑ l ∈ range (m + 1),
      x ^ (m - l) * h ^ l * m.choose l * (k.factorial * l.stirlingSecond k) := by
  simp_rw [← fwdDiff_iter_pow_apply_zero, fwdDiff_iter_eq_sum_shift, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [add_comm x, add_pow, smul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [zsmul_eq_mul, nsmul_eq_mul, zero_add, mul_one]
  ring

end Pow

end TauCeti

namespace Polynomial

open scoped Polynomial

/-- **A polynomial vanishing at `0, 1, …, natDegree p` is zero**, over any commutative ring
without additive torsion, for example any `ℚ`-algebra (`HasUniqueDiv.of_module_rat`). The
`natDegree p`-th forward difference of `p` is the constant `p.leadingCoeff * (natDegree p)!`,
and at `0` it is an integral combination of the values `p.eval m` with `m ≤ natDegree p`. -/
theorem eq_zero_of_eval_natCast_eq_zero {R : Type*} [CommRing R] [HasUniqueDiv R] (p : R[X])
    (h : ∀ m ≤ p.natDegree, p.eval (m : R) = 0) : p = 0 := by
  have hd := congrFun p.fwdDiff_iter_degree_eq_factorial 0
  have hsum : Δ_[1]^[p.natDegree] p.eval 0 = 0 := by
    rw [fwdDiff_iter_eq_sum_shift]
    exact Finset.sum_eq_zero fun k hk ↦ by
      simp [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [hsum] at hd
  simp only [Pi.smul_apply, Pi.natCast_apply, smul_eq_mul, ← nsmul_eq_mul'] at hd
  exact leadingCoeff_eq_zero.mp
    ((nsmul_eq_zero_iff_right (Nat.factorial_ne_zero _)).mp hd.symm)

end Polynomial
