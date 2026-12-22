/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.ZMod.BitReversal
public import TauCeti.Analysis.Fourier.ZMod.Matrix

/-!
# The radix-2 factorizations of the Fourier matrix

For `N = 2ᵗ` and a stage `1 ≤ n ≤ t`, the butterfly matrix `Bₙ = Id(N/2ⁿ) ⊗ F₂ ⊗ Id(2ⁿ⁻¹)`
(`TauCeti.butterflyMatrix`) combines, in every block of `2ⁿ` consecutive indices, the entries at
the positions `r` and `r + 2ⁿ⁻¹` into their sum and difference, and the twiddle matrix
`Tₙ = Id(N/2ⁿ) ⊗ diag(Id(2ⁿ⁻¹), Wₙ)` (`TauCeti.twiddleMatrix`) multiplies the entry at position
`r + 2ⁿ⁻¹` of every such block by `exp(-2πi r / 2ⁿ)`. With the bit-reversal permutation matrix
`R`, the Fourier matrix factors as

`F(N) = R T₁ B₁ T₂ B₂ ⋯ Tₜ Bₜ` (Sande–Tukey, `TauCeti.dftMatrix_eq_prod_sandeTukeyFactors`)

and, transposing, `F(N) = Bₜ Tₜ ⋯ B₁ T₁ R` (Cooley–Tukey,
`TauCeti.dftMatrix_eq_prod_cooleyTukeyFactors`).

The proof computes the partial products: `T₁ B₁ ⋯ Tₙ Bₙ` is block diagonal with blocks of size
`2ⁿ`, and its entry at `(i, j)` in a common block is `exp(-2πi rev_n(i) j / 2ⁿ)`, where `rev_n`
reverses the low `n` bits. One more stage multiplies by `Tₙ₊₁ Bₙ₊₁`; in each entry of the product
a single term survives, and `rev_{n+1}(i) = 2 rev_n(i) + bit_n(i)` gives the new exponent. At
`n = t` the product is `R F(N)`, and `R² = 1`.

## Main definitions

* `TauCeti.butterflyMatrix t n`: the butterfly factor of stage `n`.
* `TauCeti.twiddleMatrix t n`: the twiddle factor of stage `n`.
* `TauCeti.sandeTukeyFactors t`: the factors `R, T₁, B₁, …, Tₜ, Bₜ`.
* `TauCeti.cooleyTukeyFactors t`: the factors `Bₜ, Tₜ, …, B₁, T₁, R`.

## Main results

* `TauCeti.dftMatrix_eq_prod_sandeTukeyFactors`: the Sande–Tukey factorization.
* `TauCeti.dftMatrix_eq_prod_cooleyTukeyFactors`: the Cooley–Tukey factorization.

## References

* G. Plonka, D. Potts, G. Steidl, M. Tasche, *Numerical Fourier Analysis*, Applied and Numerical
  Harmonic Analysis, Birkhäuser, 2018, §5.2.3, (5.10), p. 244, and the transposed
  factorizations, pp. 246–247.
* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Texts in Applied
  Mathematics 12, Springer, 2002, (2.3.2.4)–(2.3.2.5), pp. 82–83.
-/

public section

open Complex Matrix
open Nat (bitReverse bitReverse_lt bitReverse_bitReverse bitReverse_succ)
open scoped Real

namespace TauCeti

/-- The butterfly factor `Bₙ = Id(2ᵗ⁻ⁿ) ⊗ F₂ ⊗ Id(2ⁿ⁻¹)` of stage `n`, `1 ≤ n ≤ t`: the entry at
`(i, j)` is nonzero only if `i` and `j` lie in the same block of `2ⁿ` indices and agree modulo
`2ⁿ⁻¹`, and it is `-1` if both have bit `n - 1` set and `1` otherwise. -/
def butterflyMatrix (t n : ℕ) : Matrix (ZMod (2 ^ t)) (ZMod (2 ^ t)) ℂ :=
  Matrix.of fun i j =>
    if i.val / 2 ^ n = j.val / 2 ^ n ∧ i.val % 2 ^ (n - 1) = j.val % 2 ^ (n - 1) then
      (if i.val.testBit (n - 1) && j.val.testBit (n - 1) then -1 else 1)
    else 0

/-- The twiddle factor `Tₙ = Id(2ᵗ⁻ⁿ) ⊗ diag(Id(2ⁿ⁻¹), Wₙ)` of stage `n`, with
`Wₙ = diag(exp(-2πi r / 2ⁿ))_{r < 2ⁿ⁻¹}`. -/
noncomputable def twiddleMatrix (t n : ℕ) : Matrix (ZMod (2 ^ t)) (ZMod (2 ^ t)) ℂ :=
  diagonal fun i =>
    if 2 ^ (n - 1) ≤ i.val % 2 ^ n then
      cexp (-(2 * π * I * ((i.val % 2 ^ n - 2 ^ (n - 1) : ℕ) : ℂ) / (2 ^ n : ℕ)))
    else 1

/-- The factors `R, T₁, B₁, T₂, B₂, …, Tₜ, Bₜ` of the Sande–Tukey FFT with natural input order,
where `R` is the bit-reversal permutation matrix. -/
noncomputable def sandeTukeyFactors (t : ℕ) : List (Matrix (ZMod (2 ^ t)) (ZMod (2 ^ t)) ℂ) :=
  (bitReversalPerm t).permMatrix ℂ ::
    (List.range t).flatMap fun i => [twiddleMatrix t (i + 1), butterflyMatrix t (i + 1)]

/-- The factors `Bₜ, Tₜ, …, B₁, T₁, R` of the Cooley–Tukey FFT with bit-reversed input order. -/
noncomputable def cooleyTukeyFactors (t : ℕ) : List (Matrix (ZMod (2 ^ t)) (ZMod (2 ^ t)) ℂ) :=
  ((List.range t).reverse.flatMap fun i => [butterflyMatrix t (i + 1), twiddleMatrix t (i + 1)])
    ++ [(bitReversalPerm t).permMatrix ℂ]

/-- The Sande–Tukey factor list starts with bit reversal, followed by the stages in order. -/
theorem sandeTukeyFactors_def (t : ℕ) :
    sandeTukeyFactors t = (bitReversalPerm t).permMatrix ℂ ::
      (List.range t).flatMap fun i => [twiddleMatrix t (i + 1), butterflyMatrix t (i + 1)] :=
  sandeTukeyFactors.eq_def t

/-- The Cooley–Tukey factor list has the stages in reverse order, followed by bit reversal. -/
theorem cooleyTukeyFactors_def (t : ℕ) :
    cooleyTukeyFactors t =
      ((List.range t).reverse.flatMap fun i => [butterflyMatrix t (i + 1), twiddleMatrix t (i + 1)])
        ++ [(bitReversalPerm t).permMatrix ℂ] :=
  cooleyTukeyFactors.eq_def t

/-- The entries of the butterfly factor. -/
theorem butterflyMatrix_apply (t n : ℕ) (i j : ZMod (2 ^ t)) :
    butterflyMatrix t n i j =
      if i.val / 2 ^ n = j.val / 2 ^ n ∧ i.val % 2 ^ (n - 1) = j.val % 2 ^ (n - 1) then
        (if i.val.testBit (n - 1) && j.val.testBit (n - 1) then -1 else 1)
      else 0 := by
  rw [butterflyMatrix, of_apply]

open Finset in
/-- Each row of a valid butterfly stage has exactly two nonzero entries. -/
@[simp] theorem card_filter_butterflyMatrix_ne_zero {t n : ℕ} (hn : n < t) (i : ZMod (2 ^ t)) :
    #{j | butterflyMatrix t (n + 1) i j ≠ 0} = 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  let e := (Equiv.prodCongr (bitReversalPack n 1) (Equiv.refl (ZMod (2 ^ r)))).trans
    (bitReversalPack (n + 1) r)
  obtain ⟨⟨⟨a, b⟩, c⟩, rfl⟩ := e.surjective i
  have hd (x : ZMod (2 ^ n)) (y : ZMod (2 ^ 1)) (z : ZMod (2 ^ r)) :
      (e ((x, y), z)).val / 2 ^ (n + 1) = z.val ∧
        (e ((x, y), z)).val % 2 ^ n = x.val := by
    simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      val_bitReversalPack (n + 1) r]
    constructor
    · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (ZMod.val_lt _), zero_add]
    · rw [val_bitReversalPack, pow_succ 2 n, mul_assoc, Nat.add_mul_mod_self_left,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.val_lt]
  rw [Finset.card_filter, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [butterflyMatrix_apply, (hd _ _ _).1, (hd _ _ _).2, (ZMod.val_injective _).eq_iff,
    ZMod.card, ite_and, apply_ite (· ≠ (0 : ℂ))]

/-- The twiddle factor as a diagonal matrix. -/
theorem twiddleMatrix_eq_diagonal (t n : ℕ) :
    twiddleMatrix t n = diagonal fun i : ZMod (2 ^ t) =>
      if 2 ^ (n - 1) ≤ i.val % 2 ^ n then
        cexp (-(2 * π * I * ((i.val % 2 ^ n - 2 ^ (n - 1) : ℕ) : ℂ) / (2 ^ n : ℕ)))
      else 1 :=
  twiddleMatrix.eq_def t n

/-- The butterfly factor is symmetric. -/
@[simp] theorem transpose_butterflyMatrix (t n : ℕ) :
    (butterflyMatrix t n)ᵀ = butterflyMatrix t n := by
  ext i j
  simp only [transpose_apply, butterflyMatrix_apply, eq_comm (a := i.val / 2 ^ n),
    eq_comm (a := i.val % 2 ^ (n - 1)), Bool.and_comm]

/-- The twiddle factor is symmetric. -/
@[simp] theorem transpose_twiddleMatrix (t n : ℕ) :
    (twiddleMatrix t n)ᵀ = twiddleMatrix t n := by
  rw [twiddleMatrix_eq_diagonal, diagonal_transpose]

/-- The Cooley–Tukey factors are the Sande–Tukey factors in reverse order. -/
theorem cooleyTukeyFactors_eq_reverse (t : ℕ) :
    cooleyTukeyFactors t = (sandeTukeyFactors t).reverse := by
  simp [cooleyTukeyFactors, sandeTukeyFactors, List.reverse_flatMap, Function.comp_def]

/-! ### The partial products -/

/-- The root of unity `exp(-2πi m / N)`. -/
private noncomputable def expNeg (N m : ℕ) : ℂ :=
  cexp (-(2 * π * I * (m : ℂ) / (N : ℂ)))

private theorem expNeg_add (N a b : ℕ) : expNeg N (a + b) = expNeg N a * expNeg N b := by
  rw [expNeg, expNeg, expNeg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem expNeg_add_mul {N : ℕ} (hN : N ≠ 0) (a c : ℕ) :
    expNeg N (a + N * c) = expNeg N a := by
  have h : -(2 * π * I * ((N * c : ℕ) : ℂ) / (N : ℂ)) = ((-c : ℤ) : ℂ) * (2 * π * I) := by
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
    push_cast
    field_simp
  have h1 : expNeg N (N * c) = 1 := by rw [expNeg, h, Complex.exp_int_mul_two_pi_mul_I]
  rw [expNeg_add, h1, mul_one]

private theorem expNeg_mul_mul {c : ℕ} (hc : c ≠ 0) (N m : ℕ) :
    expNeg (c * N) (c * m) = expNeg N m := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [expNeg]
  rw [expNeg, expNeg]
  congr 1
  have : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  push_cast
  field_simp

private theorem expNeg_two_mul_self (n : ℕ) : expNeg (2 ^ (n + 1)) (2 ^ n) = -1 := by
  rw [expNeg, ← Complex.exp_neg_pi_mul_I]
  congr 1
  push_cast
  field_simp
  ring

private theorem expNeg_zero (N : ℕ) : expNeg N 0 = 1 := by
  simp [expNeg]

/-- The entries of the Fourier matrix of length `2ᵗ`. -/
private theorem dftMatrix_apply_eq_expNeg (t : ℕ) (k j : ZMod (2 ^ t)) :
    dftMatrix (2 ^ t) k j = expNeg (2 ^ t) (k.val * j.val) := by
  rw [dftMatrix_apply, expNeg]
  have h : -(j * k) = ((-((k.val * j.val : ℕ) : ℤ) : ℤ) : ZMod (2 ^ t)) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm]
  rw [h, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

/-- The product of the stages `1, …, n`. -/
private theorem prod_flatMap_range_succ (t n : ℕ) :
    ((List.range (n + 1)).flatMap fun m ↦ [twiddleMatrix t (m + 1), butterflyMatrix t (m + 1)]).prod
      = ((List.range n).flatMap fun m ↦
          [twiddleMatrix t (m + 1), butterflyMatrix t (m + 1)]).prod *
        twiddleMatrix t (n + 1) * butterflyMatrix t (n + 1) := by
  simp [List.range_succ, List.flatMap_append, List.prod_append, mul_assoc]

/-- The twiddle factor of stage `n + 1` in terms of `expNeg`. -/
private theorem twiddleMatrix_succ_eq_diagonal (t n : ℕ) :
    twiddleMatrix t (n + 1) = diagonal fun k : ZMod (2 ^ t) =>
      if 2 ^ n ≤ k.val % 2 ^ (n + 1) then expNeg (2 ^ (n + 1)) (k.val % 2 ^ (n + 1) - 2 ^ n)
      else 1 := by
  simp only [twiddleMatrix_eq_diagonal, Nat.add_sub_cancel, expNeg]

/-- The pivot index `2ⁿ ⌊i / 2ⁿ⌋ + (j mod 2ⁿ)` is a valid index. -/
private theorem pivot_lt {t n : ℕ} (hn : n ≤ t) {i : ℕ} (j : ℕ) (hi : i < 2 ^ t) :
    2 ^ n * (i / 2 ^ n) + j % 2 ^ n < 2 ^ t := by
  have hpos : 0 < 2 ^ n := by positivity
  have ht : 2 ^ n * 2 ^ (t - n) = 2 ^ t := by rw [← pow_add, Nat.add_sub_cancel' hn]
  have ha : i / 2 ^ n < 2 ^ (t - n) := Nat.div_lt_of_lt_mul (by rwa [ht])
  calc 2 ^ n * (i / 2 ^ n) + j % 2 ^ n < 2 ^ n * (i / 2 ^ n) + 2 ^ n :=
        Nat.add_lt_add_left (Nat.mod_lt _ hpos) _
    _ = 2 ^ n * (i / 2 ^ n + 1) := by ring
    _ ≤ 2 ^ n * 2 ^ (t - n) := Nat.mul_le_mul_left _ ha
    _ = 2 ^ t := ht

private theorem div_two_pow_succ (x n : ℕ) : x / 2 ^ (n + 1) = x / 2 ^ n / 2 := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

/-- The twiddle entry at an index with low digits `r < 2ⁿ` and bit `n` equal to `b`. -/
private theorem twiddle_entry {n r b : ℕ} (hr : r < 2 ^ n) (hb : b < 2) :
    (if 2 ^ n ≤ r + 2 ^ n * b then expNeg (2 ^ (n + 1)) (r + 2 ^ n * b - 2 ^ n) else 1) =
      expNeg (2 ^ (n + 1)) (b * r) := by
  interval_cases b
  · simp [hr, expNeg_zero]
  · simp

/-- The butterfly sign for bits `b`, `b'` at position `n`. -/
private theorem butterfly_entry {n b b' : ℕ} (hb : b < 2) (hb' : b' < 2) :
    (if decide (b = 1) && decide (b' = 1) then (-1 : ℂ) else 1) =
      expNeg (2 ^ (n + 1)) (2 ^ n * (b * b')) := by
  interval_cases b <;> interval_cases b' <;> simp [expNeg_zero, expNeg_two_mul_self]

/-- The single surviving term of an entry of `(T₁ B₁ ⋯ Tₙ Bₙ) Tₙ₊₁ Bₙ₊₁`, at the pivot
`k₀ = 2ⁿ a + (j mod 2ⁿ)`, where `r = rev_n(i)` and `a = ⌊i / 2ⁿ⌋`. -/
private theorem pivot_term {n r a j : ℕ} :
    expNeg (2 ^ n) (r * (2 ^ n * a + j % 2 ^ n)) *
        (if 2 ^ n ≤ j % 2 ^ n + 2 ^ n * (a % 2) then
          expNeg (2 ^ (n + 1)) (j % 2 ^ n + 2 ^ n * (a % 2) - 2 ^ n) else 1) *
        (if decide (a % 2 = 1) && decide (j / 2 ^ n % 2 = 1) then (-1 : ℂ) else 1) =
      expNeg (2 ^ (n + 1)) ((r * 2 + a % 2) * j) := by
  have hr : j % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
  have hb : a % 2 < 2 := Nat.mod_lt _ two_pos
  have hb' : j / 2 ^ n % 2 < 2 := Nat.mod_lt _ two_pos
  rw [twiddle_entry hr hb, butterfly_entry hb hb',
    show r * (2 ^ n * a + j % 2 ^ n) = r * (j % 2 ^ n) + 2 ^ n * (r * a) by ring,
    expNeg_add_mul (by positivity), ← expNeg_mul_mul two_ne_zero, ← pow_succ', ← expNeg_add,
    ← expNeg_add]
  -- write `j = (j mod 2ⁿ) + 2ⁿ bitₙ(j) + 2ⁿ⁺¹ ⌊j / 2ⁿ⁺¹⌋`
  have hj : j = j % 2 ^ n + 2 ^ n * (j / 2 ^ n % 2) + 2 ^ (n + 1) * (j / 2 ^ (n + 1)) := by
    rw [← Nat.mod_pow_succ, Nat.mod_add_div]
  conv_rhs => rw [hj]
  rw [show (r * 2 + a % 2) * (j % 2 ^ n + 2 ^ n * (j / 2 ^ n % 2) + 2 ^ (n + 1) * (j / 2 ^ (n + 1)))
      = 2 * (r * (j % 2 ^ n)) + a % 2 * (j % 2 ^ n) + 2 ^ n * (a % 2 * (j / 2 ^ n % 2)) +
        2 ^ (n + 1) * (r * (j / 2 ^ n % 2) + (r * 2 + a % 2) * (j / 2 ^ (n + 1))) by ring,
    expNeg_add_mul (by positivity)]

/-- **The partial products.** For `n ≤ t`, the product `T₁ B₁ ⋯ Tₙ Bₙ` is block diagonal with
blocks of size `2ⁿ`, with entry `exp(-2πi rev_n(i) j / 2ⁿ)` at `(i, j)` in a common block. -/
private theorem prod_stages_apply {t n : ℕ} (hn : n ≤ t) (i j : ZMod (2 ^ t)) :
    ((List.range n).flatMap fun m ↦ [twiddleMatrix t (m + 1), butterflyMatrix t (m + 1)]).prod i j
      = if i.val / 2 ^ n = j.val / 2 ^ n then expNeg (2 ^ n) (bitReverse n i.val * j.val)
        else 0 := by
  induction n generalizing i j with
  | zero =>
    simp [Matrix.one_apply, (ZMod.val_injective _).eq_iff, expNeg_zero]
  | succ n ih =>
    rw [prod_flatMap_range_succ, Matrix.mul_apply, twiddleMatrix_succ_eq_diagonal]
    simp only [mul_diagonal, ih (by omega : n ≤ t), butterflyMatrix_apply, Nat.add_sub_cancel,
      Nat.testBit_eq_decide_div_mod_eq]
    -- Only the pivot can contribute, whether or not `i` and `j` share a block.
    have hp := pivot_lt (by omega : n ≤ t) j.val i.val_lt
    have hr : j.val % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
    have hk₀ := ZMod.val_natCast_of_lt hp
    have hdiv : (2 ^ n * (i.val / 2 ^ n) + j.val % 2 ^ n) / 2 ^ n = i.val / 2 ^ n := by
      rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr, add_zero]
    have hmod : (2 ^ n * (i.val / 2 ^ n) + j.val % 2 ^ n) % 2 ^ n = j.val % 2 ^ n := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hblock : (2 ^ n * (i.val / 2 ^ n) + j.val % 2 ^ n) / 2 ^ (n + 1) =
        i.val / 2 ^ (n + 1) := by
      rw [div_two_pow_succ, hdiv, ← div_two_pow_succ]
    rw [Finset.sum_eq_single (((2 ^ n * (i.val / 2 ^ n) + j.val % 2 ^ n : ℕ)) : ZMod (2 ^ t))]
    · rw [hk₀, Nat.mod_pow_succ, hdiv, hmod, hblock]
      simp only [and_true, ite_true]
      by_cases hblk : i.val / 2 ^ (n + 1) = j.val / 2 ^ (n + 1)
      · have hbit : (decide (i.val / 2 ^ n % 2 = 1)).toNat = i.val / 2 ^ n % 2 := by
          have hlt := Nat.mod_lt (i.val / 2 ^ n) two_pos
          by_cases h : i.val / 2 ^ n % 2 = 1
          · simp [h]
          · have hz : i.val / 2 ^ n % 2 = 0 := by omega
            simp [hz]
        rw [ite_eq_left hblk, ite_eq_left hblk, bitReverse_succ, Nat.testBit_eq_decide_div_mod_eq,
          hbit]
        exact pivot_term
      · simp [hblk]
    · intro k _ hne
      by_cases h1 : i.val / 2 ^ n = k.val / 2 ^ n
      · by_cases h2 : k.val / 2 ^ (n + 1) = j.val / 2 ^ (n + 1) ∧ k.val % 2 ^ n = j.val % 2 ^ n
        · refine absurd (ZMod.val_injective _ ?_) hne
          rw [hk₀, ← Nat.div_add_mod k.val (2 ^ n), ← h1, h2.2]
        · simp [h2]
      · simp [h1]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-! ### The factorizations -/

/-- **The Sande–Tukey factorization** (Plonka–Potts–Steidl–Tasche, (5.10)):
`F(2ᵗ) = R T₁ B₁ T₂ B₂ ⋯ Tₜ Bₜ`, with `R` the bit-reversal permutation matrix. -/
theorem dftMatrix_eq_prod_sandeTukeyFactors (t : ℕ) :
    dftMatrix (2 ^ t) = (sandeTukeyFactors t).prod := by
  ext k j
  have hc : bitReverse t k.val / 2 ^ t = j.val / 2 ^ t := by
    rw [Nat.div_eq_of_lt (bitReverse_lt _ _), Nat.div_eq_of_lt (ZMod.val_lt j)]
  rw [sandeTukeyFactors_def, List.prod_cons, Matrix.mul_apply]
  simp only [permMatrix_bitReversalPerm_apply, ← val_bitReversalPerm,
    (ZMod.val_injective _).eq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  simp only [prod_stages_apply le_rfl, val_bitReversalPerm, hc, ↓reduceIte,
    bitReverse_bitReverse, Nat.mod_eq_of_lt (ZMod.val_lt k), dftMatrix_apply_eq_expNeg]

/-- The factors of the Sande–Tukey factorization are symmetric matrices. -/
private theorem transpose_of_mem_sandeTukeyFactors {t : ℕ}
    {M : Matrix (ZMod (2 ^ t)) (ZMod (2 ^ t)) ℂ} (hM : M ∈ sandeTukeyFactors t) : Mᵀ = M := by
  simp only [sandeTukeyFactors, List.mem_cons, List.mem_flatMap, List.mem_range] at hM
  rcases hM with rfl | ⟨m, -, hm⟩
  · rw [transpose_permMatrix, Equiv.Perm.inv_def, bitReversalPerm_symm]
  · simp only [List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp

/-- **The Cooley–Tukey factorization**, the transpose of the Sande–Tukey factorization
(Plonka–Potts–Steidl–Tasche, p. 246): `F(2ᵗ) = Bₜ Tₜ ⋯ B₁ T₁ R`. -/
theorem dftMatrix_eq_prod_cooleyTukeyFactors (t : ℕ) :
    dftMatrix (2 ^ t) = (cooleyTukeyFactors t).prod := by
  rw [← transpose_dftMatrix, dftMatrix_eq_prod_sandeTukeyFactors, transpose_list_prod,
    List.map_congr_left fun _ ↦ transpose_of_mem_sandeTukeyFactors, List.map_id',
    cooleyTukeyFactors_eq_reverse]

/-- **The radix-2 factorizations** of the Fourier matrix of length `2ᵗ`: Sande–Tukey
`F = R T₁ B₁ ⋯ Tₜ Bₜ` and Cooley–Tukey `F = Bₜ Tₜ ⋯ B₁ T₁ R`. -/
theorem dftMatrix_eq_prod_sandeTukeyFactors_and_cooleyTukeyFactors (t : ℕ) :
    dftMatrix (2 ^ t) = (sandeTukeyFactors t).prod ∧
      dftMatrix (2 ^ t) = (cooleyTukeyFactors t).prod :=
  ⟨dftMatrix_eq_prod_sandeTukeyFactors t, dftMatrix_eq_prod_cooleyTukeyFactors t⟩

end TauCeti
