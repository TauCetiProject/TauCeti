/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial

import TauCeti.QuantumGroups.QuantumInteger.SkewCommute

/-!
# Two-sided operators of the rank-one quantum boson algebra

Fix a parameter `p` in a field `K`. This file studies a vector space `V` with operators `l`, `r`
(multiplication on the left and on the right), `L`, `R` (removal on the left and on the right) and
`S` (a scaling), such that

`L l = 1 + p⁻² l L`, `R r = 1 + p⁻² r R`, `L r = r L + S`, `R l = l R + S`,

`l` commutes with `r`, `L` commutes with `R`, and

`S l = p⁻² l S`, `S r = p⁻² r S`, `L S = p⁻² S L`, `R S = p⁻² S R`.

The example is Lusztig's half algebra with a chosen simple root `αᵢ`: there `l` and
`r` are multiplication by `θᵢ` on the two sides, `L` and `R` are the two skew derivatives at `θᵢ`,
and `S` scales by the bicharacter with `αᵢ` (`TauCeti.halfTwoSidedBoson`). The relations are
symmetric under exchanging the two sides, `TauCeti.TwoSidedBoson.flip`. The pairs `(l, L)` and
`(r, R)` each satisfy the relation of the rank-one boson algebra; they do not commute with each
other, and `S` records the difference.

A vector `c` is *primitive of weight `m`* when `L c = R c = 0` and `S c = pᵐ c`. The operator
`r - l S` preserves the kernel of `L`, and gives the vectors `κ_s = (r - l S)ˢ c / [s]!`. The file
computes all five operators on the vectors `l^(n-s) κ_s`, where `l^(a) = lᵃ / [a]!`: `l` and `L`
change `n` and keep `s`, `S` is diagonal, and `r` and `R` have two terms.

## Main definitions

* `TauCeti.TwoSidedBoson`: the operators and their relations.
* `TauCeti.TwoSidedBoson.IsPrimitive`: primitive vectors of a given weight.
* `TauCeti.TwoSidedBoson.adString`: the vectors `κ_s`.
* `TauCeti.TwoSidedBoson.stringVec`: the vectors `l^(n-s) κ_s`.

## Main results

* `TauCeti.TwoSidedBoson.removeRight_adString_succ`:
  `R κ_(s+1) = p⁻ˢ (1 - p^(2(m-s))) κ_s`.
* `TauCeti.TwoSidedBoson.mulLeft_stringVec`, `TauCeti.TwoSidedBoson.mulRight_stringVec`: the
  matrices of `l` and `r`.
* `TauCeti.TwoSidedBoson.removeLeft_stringVec_succ`,
  `TauCeti.TwoSidedBoson.removeRight_stringVec_zero`,
  `TauCeti.TwoSidedBoson.removeRight_stringVec_succ`: the matrices of `L` and `R`.
* `TauCeti.TwoSidedBoson.scale_stringVec`: the vectors `l^(n-s) κ_s` have weight `m - 2n`.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §3, for the boson algebra acting on one side.
* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*, Duke
  Math. J. 71 (1993), for using the operators of both sides together: there the operators on the
  right are the conjugates of those on the left by the anti-automorphism `*`, and the two are
  compared on the crystal `B(∞)`.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, §1.2.13, for the two
  skew derivatives.

The matrices on the vectors `l^(n-s) κ_s` are computed here directly from the relations.
-/

public section

noncomputable section

namespace TauCeti

/-- A vector space with two actions of the rank-one boson algebra with parameter `p`, by `l`, `L`
and by `r`, `R`, whose cross relations involve a scaling operator: `L r = r L + S` and
`R l = l R + S`. On Lusztig's half
algebra these are multiplication by `θᵢ` on the two sides, the two skew derivatives at `θᵢ`, and the
scaling by the bicharacter. -/
structure TwoSidedBoson {K : Type*} [Field K] (p : K) (V : Type*) [AddCommGroup V]
    [Module K V] where
  /-- Multiplication on the left, `l`. -/
  mulLeft : Module.End K V
  /-- Multiplication on the right, `r`. -/
  mulRight : Module.End K V
  /-- Removal on the left, `L`. -/
  removeLeft : Module.End K V
  /-- Removal on the right, `R`. -/
  removeRight : Module.End K V
  /-- The scaling `S`. -/
  scale : Module.End K V
  removeLeft_mulLeft (x : V) :
    removeLeft (mulLeft x) = x + p ^ (-2 : ℤ) • mulLeft (removeLeft x)
  removeRight_mulRight (x : V) :
    removeRight (mulRight x) = x + p ^ (-2 : ℤ) • mulRight (removeRight x)
  removeLeft_mulRight (x : V) :
    removeLeft (mulRight x) = mulRight (removeLeft x) + scale x
  removeRight_mulLeft (x : V) :
    removeRight (mulLeft x) = mulLeft (removeRight x) + scale x
  mulLeft_mulRight (x : V) : mulLeft (mulRight x) = mulRight (mulLeft x)
  removeLeft_removeRight (x : V) :
    removeLeft (removeRight x) = removeRight (removeLeft x)
  scale_mulLeft (x : V) : scale (mulLeft x) = p ^ (-2 : ℤ) • mulLeft (scale x)
  scale_mulRight (x : V) : scale (mulRight x) = p ^ (-2 : ℤ) • mulRight (scale x)
  removeLeft_scale (x : V) : removeLeft (scale x) = p ^ (-2 : ℤ) • scale (removeLeft x)
  removeRight_scale (x : V) : removeRight (scale x) = p ^ (-2 : ℤ) • scale (removeRight x)

namespace TwoSidedBoson

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : K} (M : TwoSidedBoson p V)

/-- The same operators with the two sides exchanged. -/
@[expose, simps]
def flip : TwoSidedBoson p V where
  mulLeft := M.mulRight
  mulRight := M.mulLeft
  removeLeft := M.removeRight
  removeRight := M.removeLeft
  scale := M.scale
  removeLeft_mulLeft := M.removeRight_mulRight
  removeRight_mulRight := M.removeLeft_mulLeft
  removeLeft_mulRight := M.removeRight_mulLeft
  removeRight_mulLeft := M.removeLeft_mulRight
  mulLeft_mulRight x := (M.mulLeft_mulRight x).symm
  removeLeft_removeRight x := (M.removeLeft_removeRight x).symm
  scale_mulLeft := M.scale_mulRight
  scale_mulRight := M.scale_mulLeft
  removeLeft_scale := M.removeRight_scale
  removeRight_scale := M.removeLeft_scale

@[simp] theorem flip_flip : M.flip.flip = M := rfl

/-! ### Divided powers -/

/-- The divided power `l^(n) = lⁿ / [n]!` of the left multiplication. -/
def dividedLeft (n : ℕ) : Module.End K V := quantumDividedPower p M.mulLeft n

theorem dividedLeft_def (n : ℕ) : M.dividedLeft n = quantumDividedPower p M.mulLeft n := (rfl)

/-- The divided power `l^(n)` applied to a vector. -/
theorem dividedLeft_apply (n : ℕ) (x : V) :
    M.dividedLeft n x = (quantumFactorial p n)⁻¹ • (M.mulLeft ^ n) x := by
  rw [dividedLeft_def, quantumDividedPower_def, LinearMap.smul_apply]

@[simp] theorem dividedLeft_zero (x : V) : M.dividedLeft 0 x = x := by simp [dividedLeft_def]

@[simp] theorem dividedLeft_one (hp : p - p⁻¹ ≠ 0) (x : V) :
    M.dividedLeft 1 x = M.mulLeft x := by
  rw [dividedLeft_def, quantumDividedPower_one hp]

/-- `l l^(n) = [n + 1] l^(n+1)`. -/
theorem mulLeft_dividedLeft (hp : IsGenericQuantumParameter p) (n : ℕ) (x : V) :
    M.mulLeft (M.dividedLeft n x) = quantumInteger p (n + 1) • M.dividedLeft (n + 1) x := by
  rw [dividedLeft_def, dividedLeft_def, ← mul_apply_eq_comp,
    mul_quantumDividedPower_self M.mulLeft (quantumFactorial_ne_zero hp (n + 1)),
    LinearMap.smul_apply]

theorem dividedLeft_succ (hp : IsGenericQuantumParameter p) (n : ℕ) (x : V) :
    M.dividedLeft (n + 1) x =
      (quantumInteger p ((n : ℤ) + 1))⁻¹ • M.mulLeft (M.dividedLeft n x) := by
  rw [M.mulLeft_dividedLeft hp, inv_smul_smul₀ (quantumInteger_ne_zero hp (by omega))]

/-- `S l^(n) = p^(-2n) l^(n) S`. -/
theorem scale_dividedLeft (n : ℕ) (x : V) :
    M.scale (M.dividedLeft n x) = p ^ (-2 * n : ℤ) • M.dividedLeft n (M.scale x) := by
  have h : M.scale * M.mulLeft = p ^ (-2 : ℤ) • (M.mulLeft * M.scale) :=
    LinearMap.ext M.scale_mulLeft
  rw [zpow_mul, zpow_natCast, dividedLeft_def, ← mul_apply_eq_comp,
    mul_quantumDividedPower_of_mul_eq_smul_mul p h, LinearMap.smul_apply, mul_apply_eq_comp]

/-- `(∑ k ≤ n, p^(-2k)) / [n + 1] = p⁻ⁿ`. -/
private theorem sum_zpow_neg_two_pow_div (hp : IsGenericQuantumParameter p) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (p ^ (-2 : ℤ)) ^ k) / quantumInteger p (n + 1) =
      p ^ (-n : ℤ) := by
  have h := sum_range_pow_two_mul_eq_pow_mul_quantumInteger hp.inv.sub_inv_ne_zero n
  rw [quantumInteger_inv] at h
  rw [div_eq_iff (quantumInteger_ne_zero hp (by omega)), zpow_neg p n, zpow_natCast p n, ← inv_pow,
    ← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_mul, inv_pow, zpow_neg, zpow_ofNat]

/-- `L l^(n+1) = p⁻ⁿ l^(n) + p^(-2(n+1)) l^(n+1) L`. -/
theorem removeLeft_dividedLeft_succ (hp : IsGenericQuantumParameter p) (n : ℕ) (x : V) :
    M.removeLeft (M.dividedLeft (n + 1) x) = p ^ (-n : ℤ) • M.dividedLeft n x +
      p ^ (-2 * (n + 1) : ℤ) • M.dividedLeft (n + 1) (M.removeLeft x) := by
  have h : M.removeLeft * M.mulLeft = p ^ (-2 : ℤ) • (M.mulLeft * M.removeLeft) + 1 :=
    LinearMap.ext fun x => (M.removeLeft_mulLeft x).trans (add_comm _ _)
  have h1 := mul_quantumDividedPower_succ_of_mul_eq_smul_mul_add p (b := 1) h (by simp) n
  simp only [one_pow, mul_one, sum_zpow_neg_two_pow_div hp, ← dividedLeft_def] at h1
  rw [← mul_apply_eq_comp, h1, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, add_comm, zpow_mul, ← zpow_natCast (p ^ (-2 : ℤ)), Nat.cast_succ]

/-- `R l^(n+1) = l^(n+1) R + p⁻ⁿ l^(n) S`. -/
theorem removeRight_dividedLeft_succ (hp : IsGenericQuantumParameter p) (n : ℕ) (x : V) :
    M.removeRight (M.dividedLeft (n + 1) x) = M.dividedLeft (n + 1) (M.removeRight x) +
      p ^ (-n : ℤ) • M.dividedLeft n (M.scale x) := by
  have h : M.removeRight * M.mulLeft = (1 : K) • (M.mulLeft * M.removeRight) + M.scale := by
    rw [one_smul]; exact LinearMap.ext M.removeRight_mulLeft
  have h1 := mul_quantumDividedPower_succ_of_mul_eq_smul_mul_add p h
    (LinearMap.ext M.scale_mulLeft : M.scale * M.mulLeft = p ^ (-2 : ℤ) • (M.mulLeft * M.scale)) n
  have h2 := Finset.sum_range_reflect (fun k => (p ^ (-2 : ℤ)) ^ k) (n + 1)
  simp only [Nat.add_sub_cancel] at h2
  simp only [one_pow, one_mul, one_smul, h2, sum_zpow_neg_two_pow_div hp, ← dividedLeft_def] at h1
  rw [← mul_apply_eq_comp, h1, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    mul_apply_eq_comp]

/-- The divided powers of `l` commute with `r`. -/
theorem dividedLeft_mulRight (n : ℕ) (x : V) :
    M.dividedLeft n (M.mulRight x) = M.mulRight (M.dividedLeft n x) := by
  have h : Commute M.mulLeft M.mulRight := LinearMap.ext M.mulLeft_mulRight
  rw [dividedLeft_def, ← mul_apply_eq_comp, (h.quantumDividedPower_left p n).eq,
    mul_apply_eq_comp]

/-! ### Primitive vectors -/

/-- A vector `c` is primitive of weight `m` when both removal operators kill it and the scaling
acts on it by `pᵐ`. -/
structure IsPrimitive (m : ℤ) (c : V) : Prop where
  removeLeft_eq_zero : M.removeLeft c = 0
  removeRight_eq_zero : M.removeRight c = 0
  scale_eq : M.scale c = p ^ m • c

variable {M} in
theorem IsPrimitive.flip {m : ℤ} {c : V} (h : M.IsPrimitive m c) : M.flip.IsPrimitive m c :=
  ⟨h.removeRight_eq_zero, h.removeLeft_eq_zero, h.scale_eq⟩

/-- The vectors `κ_s = (r - l S)ˢ c / [s]!`. If the left removal operator kills `c`, it kills all of
them. -/
def adString (c : V) (s : ℕ) : V :=
  quantumDividedPower p (M.mulRight - M.mulLeft * M.scale) s c

theorem adString_def (c : V) (s : ℕ) :
    M.adString c s = quantumDividedPower p (M.mulRight - M.mulLeft * M.scale) s c := (rfl)

@[simp] theorem adString_zero (c : V) : M.adString c 0 = c := by simp [adString_def]

/-- `κ_(s+1) = (r - l S) κ_s / [s + 1]`. -/
theorem adString_succ (c : V) (s : ℕ) : M.adString c (s + 1) =
    (quantumInteger p ((s : ℤ) + 1))⁻¹ •
      (M.mulRight (M.adString c s) - M.mulLeft (M.scale (M.adString c s))) := by
  simp only [adString_def, quantumDividedPower_def, quantumFactorial_succ, pow_succ',
    LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.sub_apply, map_smul, ← smul_sub, smul_smul,
    mul_inv_rev]

@[simp] theorem adString_zero_left (s : ℕ) : M.adString 0 s = 0 := by
  rw [adString_def, map_zero]

theorem adString_smul (a : K) (c : V) (s : ℕ) : M.adString (a • c) s = a • M.adString c s := by
  rw [adString_def, map_smul, ← adString_def]

section primitive

variable {M} {m : ℤ} {c : V}

/-- If `c` has weight `m`, then `κ_s` has weight `m - 2s`. -/
theorem scale_adString (hp : p ≠ 0) (hS : M.scale c = p ^ m • c) (s : ℕ) :
    M.scale (M.adString c s) = p ^ (m - 2 * s) • M.adString c s := by
  induction s with
  | zero => simpa using hS
  | succ s ih =>
    have e : p ^ (m - 2 * ((s + 1 : ℕ) : ℤ)) = p ^ (-2 : ℤ) * p ^ (m - 2 * s) := by
      rw [← zpow_add₀ hp]; congr 1; push_cast; ring
    rw [adString_succ, e]
    simp only [map_smul, map_sub, M.scale_mulRight, M.scale_mulLeft, ih, smul_sub, smul_smul]
    congr 2 <;> ring

/-- `r κ_s = [s + 1] κ_(s+1) + p^(m-2s) l κ_s`. -/
theorem mulRight_adString (hp : IsGenericQuantumParameter p) (hS : M.scale c = p ^ m • c)
    (s : ℕ) :
    M.mulRight (M.adString c s) = quantumInteger p ((s : ℤ) + 1) • M.adString c (s + 1) +
      p ^ (m - 2 * s) • M.mulLeft (M.adString c s) := by
  rw [adString_succ, smul_inv_smul₀ (quantumInteger_ne_zero hp (by omega)),
    scale_adString hp.ne_zero hS, map_smul, sub_add_cancel]

/-- If the left removal operator kills `c`, it kills every `κ_s`. -/
@[simp] theorem removeLeft_adString (hL : M.removeLeft c = 0) (s : ℕ) :
    M.removeLeft (M.adString c s) = 0 := by
  induction s with
  | zero => simpa using hL
  | succ s ih =>
    rw [adString_succ, map_smul, map_sub, M.removeLeft_mulRight, M.removeLeft_mulLeft,
      M.removeLeft_scale, ih]
    simp

/-- The recursion for the coefficients `cₛ = p⁻ˢ (1 - p^(2(m-s)))` of the right removal operator:
`[s + 2] cₛ₊₁ = 1 - p^(2(m-2s-2)) + p⁻² [s + 1] cₛ`. -/
private theorem quantumInteger_mul_removeRight_coeff (hp : p - p⁻¹ ≠ 0) (m : ℤ) (s : ℕ) :
    quantumInteger p (((s + 1 : ℕ) : ℤ) + 1) *
        (p ^ (-((s + 1 : ℕ) : ℤ)) * (1 - p ^ (2 * (m - ((s + 1 : ℕ) : ℤ))))) =
      1 - p ^ (2 * (m - 2 * ((s + 1 : ℕ) : ℤ))) +
        p ^ (-2 : ℤ) * (p ^ (-s : ℤ) * (1 - p ^ (2 * (m - s)))) *
          quantumInteger p ((s : ℤ) + 1) := by
  have h0 := ne_zero_of_sub_inv_ne_zero hp
  have h1 := quantumInteger_succ_mul_zpow_neg hp s
  have h2 : quantumInteger p (((s + 1 : ℕ) : ℤ) + 1) * p ^ (-((s + 1 : ℕ) : ℤ)) =
      p ^ (-2 : ℤ) * p ^ (-s : ℤ) * quantumInteger p ((s : ℤ) + 1) + 1 := by
    have e1 : p ^ (-2 : ℤ) * p ^ (-s : ℤ) = p ^ (-1 : ℤ) * p ^ (-((s + 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ h0, ← zpow_add₀ h0]; congr 1; push_cast; ring
    have e2 : p ^ ((s + 1 : ℕ) : ℤ) * p ^ (-((s + 1 : ℕ) : ℤ)) = 1 := by
      rw [← zpow_add₀ h0, add_neg_cancel, zpow_zero]
    rw [quantumInteger_add, quantumInteger_one hp, e1]
    push_cast at e2 ⊢
    linear_combination e2
  have e3 : p ^ (2 * (m - ((s + 1 : ℕ) : ℤ))) = p ^ (-2 : ℤ) * p ^ (2 * (m - s)) := by
    rw [← zpow_add₀ h0]; congr 1; push_cast; ring
  have e4 : p ^ (2 * (m - 2 * ((s + 1 : ℕ) : ℤ))) =
      p ^ (-2 : ℤ) * p ^ (2 * (m - s)) * (p ^ (-2 : ℤ)) ^ (s + 1) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ h0, ← zpow_add₀ h0]; congr 1; push_cast; ring
  rw [e3, e4]
  linear_combination h2 - p ^ (-2 : ℤ) * p ^ (2 * (m - s)) * h1

/-- `[s + 1] R κ_(s+1) = (1 - p^(2(m-2s))) κ_s + (p⁻² r - p^(m-2s) l) R κ_s`. -/
private theorem quantumInteger_smul_removeRight_adString_succ (hp : IsGenericQuantumParameter p)
    (hS : M.scale c = p ^ m • c) (s : ℕ) :
    quantumInteger p ((s : ℤ) + 1) • M.removeRight (M.adString c (s + 1)) =
      (1 - p ^ (2 * (m - 2 * s))) • M.adString c s +
        (p ^ (-2 : ℤ) • M.mulRight (M.removeRight (M.adString c s)) -
          p ^ (m - 2 * s) • M.mulLeft (M.removeRight (M.adString c s))) := by
  have hS' := scale_adString hp.ne_zero hS s
  rw [adString_succ, map_smul, smul_inv_smul₀ (quantumInteger_ne_zero hp (by omega)), map_sub,
    M.removeRight_mulRight, hS', map_smul, map_smul, M.removeRight_mulLeft, hS', smul_add,
    smul_smul, ← zpow_add₀ hp.ne_zero, sub_smul, one_smul, ← two_mul]
  abel

/-- `R κ_(s+1) = p⁻ˢ (1 - p^(2(m-s))) κ_s`. -/
theorem removeRight_adString_succ (hp : IsGenericQuantumParameter p) (hR : M.removeRight c = 0)
    (hS : M.scale c = p ^ m • c) (s : ℕ) : M.removeRight (M.adString c (s + 1)) =
      (p ^ (-s : ℤ) * (1 - p ^ (2 * (m - s)))) • M.adString c s := by
  have h1 := hp.sub_inv_ne_zero
  induction s with
  | zero =>
    have h := quantumInteger_smul_removeRight_adString_succ hp hS 0
    simpa [hR, quantumInteger_one h1] using h
  | succ s ih =>
    have e : p ^ (m - 2 * ((s + 1 : ℕ) : ℤ)) = p ^ (-2 : ℤ) * p ^ (m - 2 * s) := by
      rw [← zpow_add₀ hp.ne_zero]; congr 1; push_cast; ring
    rw [← smul_right_inj (quantumInteger_ne_zero hp (by omega) :
        quantumInteger p (((s + 1 : ℕ) : ℤ) + 1) ≠ 0),
      quantumInteger_smul_removeRight_adString_succ hp hS, ih, smul_smul,
      quantumInteger_mul_removeRight_coeff h1, add_smul, map_smul, map_smul,
      mulRight_adString hp hS, e]
    module

/-! ### The vectors `l^(n-s) κ_s` -/

variable (M) in
/-- The vector `l^(n - s) κ_s` for `s ≤ n`, and `0` for `s > n`. -/
def stringVec (c : V) (n s : ℕ) : V :=
  if s ≤ n then M.dividedLeft (n - s) (M.adString c s) else 0

theorem stringVec_of_le {n s : ℕ} (h : s ≤ n) :
    M.stringVec c n s = M.dividedLeft (n - s) (M.adString c s) := ite_eq_left h

theorem stringVec_of_lt {n s : ℕ} (h : n < s) : M.stringVec c n s = 0 := ite_eq_right h.not_ge

@[simp] theorem stringVec_zero_left (n s : ℕ) : M.stringVec 0 n s = 0 := by
  rcases le_or_gt s n with h | h
  · rw [stringVec_of_le h, adString_zero_left, map_zero]
  · exact stringVec_of_lt h

/-- The vector `l^(a) κ_s`. -/
theorem stringVec_add_self (a s : ℕ) :
    M.stringVec c (a + s) s = M.dividedLeft a (M.adString c s) := by
  rw [stringVec_of_le (Nat.le_add_left s a), Nat.add_sub_cancel]

/-- The matrix of `l`: `l (l^(n-s) κ_s) = [n-s+1] l^(n+1-s) κ_s`. -/
theorem mulLeft_stringVec (hp : IsGenericQuantumParameter p) {n s : ℕ} (h : s ≤ n) :
    M.mulLeft (M.stringVec c n s) =
      quantumInteger p (((n - s : ℕ) : ℤ) + 1) • M.stringVec c (n + 1) s := by
  rw [stringVec_of_le h, stringVec_of_le (h.trans n.le_succ), M.mulLeft_dividedLeft hp,
    Nat.succ_sub h]

/-- The matrix of `S`: it acts on `l^(n-s) κ_s` by `p^(m-2n)`. -/
theorem scale_stringVec (hp : p ≠ 0) (hS : M.scale c = p ^ m • c) (n s : ℕ) :
    M.scale (M.stringVec c n s) = p ^ (m - 2 * n) • M.stringVec c n s := by
  rcases le_or_gt s n with h | h
  · rw [stringVec_of_le h, M.scale_dividedLeft, scale_adString hp hS, map_smul, smul_smul,
      ← zpow_add₀ hp]
    congr 2; push_cast [Nat.cast_sub h]; ring
  · rw [stringVec_of_lt h, map_zero, smul_zero]

/-- The matrix of `r`:
`r (l^(n-s) κ_s) = [s+1] l^(n-s) κ_(s+1) + p^(m-2s) [n-s+1] l^(n+1-s) κ_s`. -/
theorem mulRight_stringVec (hp : IsGenericQuantumParameter p) (hS : M.scale c = p ^ m • c)
    {n s : ℕ} (h : s ≤ n) : M.mulRight (M.stringVec c n s) =
      quantumInteger p ((s : ℤ) + 1) • M.stringVec c (n + 1) (s + 1) +
        (p ^ (m - 2 * s) * quantumInteger p (((n - s : ℕ) : ℤ) + 1)) •
          M.stringVec c (n + 1) s := by
  have hl : M.dividedLeft (n - s) (M.mulLeft (M.adString c s)) =
      M.mulLeft (M.dividedLeft (n - s) (M.adString c s)) := by
    rw [dividedLeft_def, ← mul_apply_eq_comp,
      ((Commute.refl M.mulLeft).quantumDividedPower_left p (n - s)).eq, mul_apply_eq_comp]
  rw [stringVec_of_le h, ← M.dividedLeft_mulRight, mulRight_adString hp hS, map_add, map_smul,
    map_smul, hl, stringVec_of_le (Nat.succ_le_succ h), Nat.succ_sub_succ, mul_smul,
    ← mulLeft_stringVec hp h, stringVec_of_le h]

/-- The matrix of `L`: `L (l^(k+1-s) κ_s) = p^(s-k) l^(k-s) κ_s`, so `L` keeps `s` and lowers `n`
by one. For `s = k + 1` both sides are `0`. -/
theorem removeLeft_stringVec_succ (hp : IsGenericQuantumParameter p) (hL : M.removeLeft c = 0)
    (k s : ℕ) :
    M.removeLeft (M.stringVec c (k + 1) s) = p ^ ((s : ℤ) - k) • M.stringVec c k s := by
  rcases lt_trichotomy s (k + 1) with h | rfl | h
  · have h' : s ≤ k := by omega
    rw [stringVec_of_le h.le, stringVec_of_le h', Nat.sub_add_comm h',
      M.removeLeft_dividedLeft_succ hp, removeLeft_adString hL, map_zero, smul_zero, add_zero]
    congr 2; omega
  · rw [stringVec_of_le le_rfl, stringVec_of_lt k.lt_succ_self]
    simp [removeLeft_adString hL]
  · rw [stringVec_of_lt h, stringVec_of_lt (by omega), map_zero, smul_zero]

/-- The matrix of `R` at `s = 0`: `R (l^(k+1) c) = p^(m-k) l^(k) c`. The case `s + 1` is
`removeRight_stringVec_succ`. -/
theorem removeRight_stringVec_zero (hp : IsGenericQuantumParameter p) (hR : M.removeRight c = 0)
    (hS : M.scale c = p ^ m • c) (k : ℕ) :
    M.removeRight (M.stringVec c (k + 1) 0) = p ^ (m - k) • M.stringVec c k 0 := by
  rw [stringVec_of_le (Nat.zero_le _), stringVec_of_le (Nat.zero_le _)]
  simp only [Nat.sub_zero, adString_zero]
  rw [M.removeRight_dividedLeft_succ hp, hR, hS, map_zero, zero_add, map_smul, smul_smul,
    ← zpow_add₀ hp.ne_zero]
  congr 2; ring

/-- The matrix of `R` at `s + 1`:
`R (l^(k-s) κ_(s+1)) = p⁻ˢ (1 - p^(2(m-s))) l^(k-s) κ_s + p^(m-s-1-k) l^(k-s-1) κ_(s+1)`. The case
`s = 0` is `removeRight_stringVec_zero`. -/
theorem removeRight_stringVec_succ (hp : IsGenericQuantumParameter p) (hR : M.removeRight c = 0)
    (hS : M.scale c = p ^ m • c) (k s : ℕ) :
    M.removeRight (M.stringVec c (k + 1) (s + 1)) =
      (p ^ (-s : ℤ) * (1 - p ^ (2 * (m - s)))) • M.stringVec c k s +
        p ^ (m - (s + 1) - k) • M.stringVec c k (s + 1) := by
  rcases lt_trichotomy s k with h | rfl | h
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [stringVec_of_le (by omega), stringVec_of_le (by omega), stringVec_of_le (by omega),
      show s + a + 1 + 1 - (s + 1) = a + 1 by omega, show s + a + 1 - s = a + 1 by omega,
      show s + a + 1 - (s + 1) = a by omega, M.removeRight_dividedLeft_succ hp,
      removeRight_adString_succ hp hR hS, scale_adString hp.ne_zero hS, map_smul, map_smul,
      smul_smul, ← zpow_add₀ hp.ne_zero]
    congr 3; push_cast; ring
  · rw [stringVec_of_le le_rfl, stringVec_of_le le_rfl, stringVec_of_lt s.lt_succ_self]
    simp [removeRight_adString_succ hp hR hS]
  · rw [stringVec_of_lt (by omega), stringVec_of_lt h, stringVec_of_lt (by omega), map_zero,
      smul_zero, smul_zero, add_zero]

end primitive

end TwoSidedBoson

end TauCeti
