/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial

import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Module.LinearMap.LoweringString
import TauCeti.QuantumGroups.QuantumInteger.SkewCommute

/-!
# Two-sided operators of the rank-one quantum boson algebra

Fix a parameter `p` in a field `K`. This file studies a vector space `V` with operators `l`, `r`
(multiplication on the left and on the right), `L`, `R` (removal on the left and on the right) and
`S` (a scaling), such that

`L l = 1 + p⁻² l L`, `R r = 1 + p⁻² r R`, `L r = r L + S`, `R l = l R + S`,

`l` commutes with `r`, and `L` commutes with `R`. These relations imply

`S l = p⁻² l S`, `S r = p⁻² r S`, `L S = p⁻² S L`, `R S = p⁻² S R`.

The example is Lusztig's half algebra with a chosen simple root `αᵢ`: there `l` and
`r` are multiplication by `θᵢ` on the two sides, `L` and `R` are the two skew derivatives at `θᵢ`,
and `S` scales by the bicharacter with `αᵢ` (`TauCeti.halfTwoSidedBoson`). The relations are
symmetric under exchanging the two sides, `TauCeti.TwoSidedBoson.flip`. The pairs `(l, L)` and
`(r, R)` each satisfy the relation of the rank-one boson algebra. The two actions need not commute:
`l` commutes with `r` and `L` with `R`, but `L r - r L = R l - l R = S`, so they commute exactly
when `S = 0`.

A vector `c` is *primitive of weight `m`* when `L c = R c = 0` and `S c = pᵐ c`. The operator
`r - l S` preserves the kernel of `L`, and gives the vectors `κ_s = (r - l S)ˢ c / [s]!`. The file
computes all five operators on the vectors `l^(n-s) κ_s`, where `l^(a) = lᵃ / [a]!`: `l` and `L`
change `n` and keep `s`, `S` is diagonal, and `r` and `R` have two terms.

The formula for `S` holds for every `p`. The formulas for `l`, `r`, `L` and `R` divide by quantum
integers, and assume that a quantum factorial `[n + 1]!`, with `n` depending on the formula, is not
zero. This holds for all `n` when `p` is generic (`TauCeti.IsGenericQuantumParameter`), that is,
nonzero and not a root of unity.

## Main definitions

* `TauCeti.TwoSidedBoson`: the operators and their relations.
* `TauCeti.TwoSidedBoson.IsPrimitive`: primitive vectors of a given weight.
* `TauCeti.TwoSidedBoson.adString`: the vectors `κ_s`.
* `TauCeti.TwoSidedBoson.stringVec`: the vectors `l^(n-s) κ_s`.
* `TauCeti.TwoSidedBoson.IsStringOperators`: Kashiwara's operators `F` and `E` for the left strings.

## Main results

* `TauCeti.TwoSidedBoson.scale_mulLeft`, `TauCeti.TwoSidedBoson.scale_mulRight`,
  `TauCeti.TwoSidedBoson.removeLeft_scale`, `TauCeti.TwoSidedBoson.removeRight_scale`: the
  commutation relations of `S`, which follow from the others.

* `TauCeti.TwoSidedBoson.removeRight_ad_iterate_succ`: `R` on the vectors `(r - l S)ˢ x`, for every
  `p`.

* `TauCeti.TwoSidedBoson.IsStringOperators.F_stringVec`,
  `TauCeti.TwoSidedBoson.IsStringOperators.E_stringVec_succ`: the operators `F` and `E` on the
  vectors `l^(n-s) κ_s`, if `L c = 0`.
* `TauCeti.TwoSidedBoson.IsStringOperators.isGenericQuantumParameter`: `p` is generic if `F` and `E`
  exist and the kernel of `L` is not zero.
* `TauCeti.TwoSidedBoson.IsStringOperators.E_F_eq_self_of_pow_eq_zero`,
  `TauCeti.TwoSidedBoson.IsStringOperators.E_F_eq_self_of_removeLeft_pow_eq_zero`: `E F x = x` if a
  power of `E` or a power of `L` kills `x`.

The formulas for `l`, `r`, `L` and `R` below assume that the relevant quantum factorial is not zero.

* `TauCeti.TwoSidedBoson.removeRight_adString_succ`:
  `R κ_(s+1) = p⁻ˢ (1 - p^(2(m-s))) κ_s`.
* `TauCeti.TwoSidedBoson.IsPrimitive.adString_succ`: for a primitive vector of weight `m ≥ 0`, the
  vector `κ_(m+1)` is primitive of weight `-m - 2`.
* `TauCeti.TwoSidedBoson.mulLeft_stringVec`, `TauCeti.TwoSidedBoson.mulRight_stringVec`: the
  matrices of `l` and `r`.
* `TauCeti.TwoSidedBoson.removeLeft_stringVec_succ`,
  `TauCeti.TwoSidedBoson.removeRight_stringVec_zero`,
  `TauCeti.TwoSidedBoson.removeRight_stringVec_succ`: the matrices of `L` and `R`.
* `TauCeti.TwoSidedBoson.scale_stringVec`: the vectors `l^(n-s) κ_s` have weight `m - 2n`.
* `TauCeti.TwoSidedBoson.linearIndepOn_stringVec`: for a nonzero primitive vector of weight `m ≥ 0`,
  the vectors `l^(n-s) κ_s`, `s ≤ min n m`, are linearly independent if `[m]!` and `[n]!` are not
  zero.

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

namespace TwoSidedBoson

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : K} (M : TwoSidedBoson p V)

/-- The same operators with the two sides exchanged. -/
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

@[simp] theorem flip_mulLeft : M.flip.mulLeft = M.mulRight := (rfl)

@[simp] theorem flip_mulRight : M.flip.mulRight = M.mulLeft := (rfl)

@[simp] theorem flip_removeLeft : M.flip.removeLeft = M.removeRight := (rfl)

@[simp] theorem flip_removeRight : M.flip.removeRight = M.removeLeft := (rfl)

@[simp] theorem flip_scale : M.flip.scale = M.scale := (rfl)

@[simp] theorem flip_flip : M.flip.flip = M := (rfl)

/-! ### The commutation relations of the scaling -/

/-- `S l = p⁻² l S`. This follows from `S = L r - r L`. -/
theorem scale_mulLeft (x : V) :
    M.scale (M.mulLeft x) = p ^ (-2 : ℤ) • M.mulLeft (M.scale x) := by
  have h := M.removeLeft_mulRight (M.mulLeft x)
  rw [← M.mulLeft_mulRight, M.removeLeft_mulLeft, M.removeLeft_mulLeft, M.removeLeft_mulRight,
    map_add, map_add, map_smul, ← M.mulLeft_mulRight] at h
  linear_combination (norm := module) -h

/-- `S r = p⁻² r S`. -/
theorem scale_mulRight (x : V) :
    M.scale (M.mulRight x) = p ^ (-2 : ℤ) • M.mulRight (M.scale x) :=
  M.flip.scale_mulLeft x

/-- `L S = p⁻² S L`. This follows from `S = R l - l R`. -/
theorem removeLeft_scale (x : V) :
    M.removeLeft (M.scale x) = p ^ (-2 : ℤ) • M.scale (M.removeLeft x) := by
  have h := congrArg M.removeLeft (M.removeRight_mulLeft x)
  rw [M.removeLeft_removeRight, map_add, M.removeLeft_mulLeft, M.removeLeft_mulLeft, map_add,
    map_smul, M.removeRight_mulLeft, M.removeLeft_removeRight] at h
  linear_combination (norm := module) -h

/-- `R S = p⁻² S R`. -/
theorem removeRight_scale (x : V) :
    M.removeRight (M.scale x) = p ^ (-2 : ℤ) • M.scale (M.removeRight x) :=
  M.flip.removeLeft_scale x

variable {M} in
/-- If `p ≠ 0` and `x` has weight `m`, then `L x` has weight `m + 2`. -/
theorem scale_removeLeft (hp : p ≠ 0) {m : ℤ} {x : V} (hS : M.scale x = p ^ m • x) :
    M.scale (M.removeLeft x) = p ^ (m + 2) • M.removeLeft x := by
  have h := M.removeLeft_scale x
  rw [hS, map_smul] at h
  rw [add_comm, zpow_add₀ hp, mul_smul, h, smul_smul, ← zpow_add₀ hp]
  simp

variable {M} in
/-- If `p ≠ 0` and `x` has weight `m`, then `R x` has weight `m + 2`. -/
theorem scale_removeRight (hp : p ≠ 0) {m : ℤ} {x : V} (hS : M.scale x = p ^ m • x) :
    M.scale (M.removeRight x) = p ^ (m + 2) • M.removeRight x := by
  simpa using scale_removeLeft (M := M.flip) hp (by simpa using hS)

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
theorem mulLeft_dividedLeft {n : ℕ} (hn : quantumFactorial p (n + 1) ≠ 0) (x : V) :
    M.mulLeft (M.dividedLeft n x) = quantumInteger p (n + 1) • M.dividedLeft (n + 1) x := by
  rw [dividedLeft_def, dividedLeft_def, ← mul_apply_eq_comp,
    mul_quantumDividedPower_self M.mulLeft hn,
    LinearMap.smul_apply]

/-- `l^(n+1) = l l^(n) / [n + 1]`, for every `p`: if `[n + 1]! = 0`, both sides are `0`. -/
theorem dividedLeft_succ (n : ℕ) (x : V) :
    M.dividedLeft (n + 1) x =
      (quantumInteger p ((n : ℤ) + 1))⁻¹ • M.mulLeft (M.dividedLeft n x) := by
  rw [dividedLeft_def, quantumDividedPower_succ, LinearMap.smul_apply, mul_apply_eq_comp,
    ← dividedLeft_def]

/-- `S l^(n) = p^(-2n) l^(n) S`. -/
theorem scale_dividedLeft (n : ℕ) (x : V) :
    M.scale (M.dividedLeft n x) = p ^ (-2 * n : ℤ) • M.dividedLeft n (M.scale x) := by
  have h : M.scale * M.mulLeft = p ^ (-2 : ℤ) • (M.mulLeft * M.scale) :=
    LinearMap.ext M.scale_mulLeft
  rw [zpow_mul, zpow_natCast, dividedLeft_def, ← mul_apply_eq_comp,
    mul_quantumDividedPower_of_mul_eq_smul_mul p h, LinearMap.smul_apply, mul_apply_eq_comp]

/-- `L l^(n+1) = p⁻ⁿ l^(n) + p^(-2(n+1)) l^(n+1) L`. -/
theorem removeLeft_dividedLeft_succ {n : ℕ} (hn : quantumFactorial p (n + 1) ≠ 0) (x : V) :
    M.removeLeft (M.dividedLeft (n + 1) x) = p ^ (-n : ℤ) • M.dividedLeft n x +
      p ^ (-2 * (n + 1) : ℤ) • M.dividedLeft (n + 1) (M.removeLeft x) := by
  have h : M.removeLeft * M.mulLeft = p ^ (-2 : ℤ) • (M.mulLeft * M.removeLeft) + 1 :=
    LinearMap.ext fun x => (M.removeLeft_mulLeft x).trans (add_comm _ _)
  have h1 := mul_quantumDividedPower_succ_of_mul_eq_smul_mul_add p (b := 1) h (by simp) n
  simp only [one_pow, mul_one, sum_range_zpow_neg_two_pow_div_quantumInteger hn,
    ← dividedLeft_def] at h1
  rw [← mul_apply_eq_comp, h1, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, add_comm, zpow_mul, ← zpow_natCast (p ^ (-2 : ℤ)), Nat.cast_succ]

/-- `R l^(n+1) = l^(n+1) R + p⁻ⁿ l^(n) S`. -/
theorem removeRight_dividedLeft_succ {n : ℕ} (hn : quantumFactorial p (n + 1) ≠ 0) (x : V) :
    M.removeRight (M.dividedLeft (n + 1) x) = M.dividedLeft (n + 1) (M.removeRight x) +
      p ^ (-n : ℤ) • M.dividedLeft n (M.scale x) := by
  have h : M.removeRight * M.mulLeft = (1 : K) • (M.mulLeft * M.removeRight) + M.scale := by
    rw [one_smul]; exact LinearMap.ext M.removeRight_mulLeft
  have h1 := mul_quantumDividedPower_succ_of_mul_eq_smul_mul_add p h
    (LinearMap.ext M.scale_mulLeft : M.scale * M.mulLeft = p ^ (-2 : ℤ) • (M.mulLeft * M.scale)) n
  have h2 := Finset.sum_range_reflect (fun k => (p ^ (-2 : ℤ)) ^ k) (n + 1)
  simp only [Nat.add_sub_cancel] at h2
  simp only [one_pow, one_mul, one_smul, h2, sum_range_zpow_neg_two_pow_div_quantumInteger hn,
    ← dividedLeft_def] at h1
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

variable {M} in
/-- The primitive vectors of `M` and of `M.flip` are the same. -/
@[simp] theorem isPrimitive_flip_iff {m : ℤ} {c : V} :
    M.flip.IsPrimitive m c ↔ M.IsPrimitive m c :=
  ⟨fun h => M.flip_flip ▸ h.flip, IsPrimitive.flip⟩

/-- The zero vector is primitive of every weight. -/
@[simp] theorem isPrimitive_zero (m : ℤ) : M.IsPrimitive m 0 := ⟨map_zero _, map_zero _, by simp⟩

variable {M} in
/-- Multiples of a primitive vector are primitive of the same weight. -/
theorem IsPrimitive.smul {m : ℤ} {c : V} (h : M.IsPrimitive m c) (a : K) :
    M.IsPrimitive m (a • c) where
  removeLeft_eq_zero := by rw [map_smul, h.removeLeft_eq_zero, smul_zero]
  removeRight_eq_zero := by rw [map_smul, h.removeRight_eq_zero, smul_zero]
  scale_eq := by rw [map_smul, h.scale_eq, smul_comm]

variable {M} in
/-- A primitive vector that is zero when its weight is less than `s` is primitive of a weight
`m ≥ s`: the zero vector is primitive of every weight. -/
theorem IsPrimitive.exists_le {w : ℤ} {c : V} {s : ℕ} (hc : M.IsPrimitive w c)
    (h0 : w < s → c = 0) : ∃ m : ℕ, s ≤ m ∧ M.IsPrimitive m c := by
  rcases lt_or_ge w s with h | h
  · rw [h0 h]
    exact ⟨s, le_rfl, M.isPrimitive_zero _⟩
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg s).trans h)
    exact ⟨m, by exact_mod_cast h, hc⟩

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
  rw [adString_def, quantumDividedPower_succ, LinearMap.smul_apply, mul_apply_eq_comp,
    ← adString_def, LinearMap.sub_apply, mul_apply_eq_comp]

@[simp] theorem adString_zero_left (s : ℕ) : M.adString 0 s = 0 := by
  rw [adString_def, map_zero]

theorem adString_smul (a : K) (c : V) (s : ℕ) : M.adString (a • c) s = a • M.adString c s := by
  rw [adString_def, map_smul, ← adString_def]

variable {M} in
/-- If `κ_a = 0`, then `κ_s = 0` for all `s ≥ a`. -/
theorem adString_eq_zero_of_le {c : V} {a s : ℕ} (h : M.adString c a = 0) (has : a ≤ s) :
    M.adString c s = 0 := by
  rw [adString_def, ← Module.End.smul_def] at h ⊢
  exact quantumDividedPower_smul_eq_zero_mono h has

section primitive

variable {M} {m : ℤ} {c : V}

/-- `S (r - l S) = p⁻² (r - l S) S`. -/
private theorem scale_mul_ad :
    M.scale * (M.mulRight - M.mulLeft * M.scale) =
      p ^ (-2 : ℤ) • ((M.mulRight - M.mulLeft * M.scale) * M.scale) :=
  LinearMap.ext fun x => by simp [M.scale_mulRight, M.scale_mulLeft, smul_sub]

/-- If `c` has weight `m`, then `κ_s` has weight `m - 2s`. For `p = 0` this holds because
`κ_s = 0` for `s ≠ 0`. -/
theorem scale_adString (hS : M.scale c = p ^ m • c) (s : ℕ) :
    M.scale (M.adString c s) = p ^ (m - 2 * s) • M.adString c s := by
  rw [adString_def, ← mul_apply_eq_comp,
    mul_quantumDividedPower_of_mul_eq_smul_mul p scale_mul_ad, LinearMap.smul_apply,
    mul_apply_eq_comp, hS, map_smul, smul_smul, ← zpow_natCast, ← zpow_mul]
  exact LinearMap.congr_fun (zpow_mul_zpow_smul_quantumDividedPower p
    (M.mulRight - M.mulLeft * M.scale) m s) c

/-- `r κ_s = [s + 1] κ_(s+1) + p^(m-2s) l κ_s`. -/
theorem mulRight_adString {s : ℕ} (hs : quantumFactorial p (s + 1) ≠ 0)
    (hS : M.scale c = p ^ m • c) :
    M.mulRight (M.adString c s) = quantumInteger p ((s : ℤ) + 1) • M.adString c (s + 1) +
      p ^ (m - 2 * s) • M.mulLeft (M.adString c s) := by
  rw [adString_succ, smul_inv_smul₀ (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hs),
    scale_adString hS, map_smul, sub_add_cancel]

/-- If the left removal operator kills `c`, it kills every `κ_s`. -/
@[simp] theorem removeLeft_adString (hL : M.removeLeft c = 0) (s : ℕ) :
    M.removeLeft (M.adString c s) = 0 := by
  induction s with
  | zero => simpa using hL
  | succ s ih =>
    rw [adString_succ, map_smul, map_sub, M.removeLeft_mulRight, M.removeLeft_mulLeft,
      M.removeLeft_scale, ih]
    simp

/-- Let `x` have weight `m` with `p⁻² (r - l S) (R x) = 0`, for example with `R x = 0`. Then
`R (r - l S)ˢ⁺¹ x = (1 + p⁻² + ⋯ + p⁻²ˢ) (1 - p^(2m) p⁻²ˢ) (r - l S)ˢ x`. This holds for every `p`;
`removeRight_adString_succ` is the form for the divided powers. -/
theorem removeRight_ad_iterate_succ {x : V}
    (hR : p ^ (-2 : ℤ) • (M.mulRight - M.mulLeft * M.scale) (M.removeRight x) = 0)
    (hS : M.scale x = p ^ m • x) (s : ℕ) :
    M.removeRight ((M.mulRight - M.mulLeft * M.scale)^[s + 1] x) =
      ((∑ k ∈ Finset.range (s + 1), (p ^ (-2 : ℤ)) ^ k) *
        (1 - (p ^ m) ^ 2 * (p ^ (-2 : ℤ)) ^ s)) • (M.mulRight - M.mulLeft * M.scale)^[s] x := by
  refine lower_iterate_succ (fun y => ?_) (fun y => ?_) hR hS s
  swap
  · simpa only [mul_apply_eq_comp, LinearMap.smul_apply] using LinearMap.congr_fun scale_mul_ad y
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub, M.removeRight_mulRight,
    M.removeRight_mulLeft, M.removeRight_scale, map_smul]
  module

/-- `R κ_(s+1) = p⁻ˢ (1 - p^(2(m-s))) κ_s`. -/
theorem removeRight_adString_succ {s : ℕ} (hs : quantumFactorial p (s + 1) ≠ 0)
    (hR : M.removeRight c = 0) (hS : M.scale c = p ^ m • c) : M.removeRight (M.adString c (s + 1)) =
      (p ^ (-s : ℤ) * (1 - p ^ (2 * (m - s)))) • M.adString c s := by
  have hp := ne_zero_of_quantumFactorial_ne_zero s.succ_ne_zero hs
  have h := removeRight_ad_iterate_succ (by rw [hR, map_zero, smul_zero]) hS s
  have e : p ^ (2 * (m - s)) = (p ^ m) ^ 2 * (p ^ (-2 : ℤ)) ^ s := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hp]
    congr 1; push_cast; ring
  simp only [adString_def, quantumDividedPower_def, LinearMap.smul_apply, pow_apply_eq_iterate,
    map_smul, h, smul_smul, quantumFactorial_succ]
  rw [e, ← sum_range_zpow_neg_two_pow_div_quantumInteger hs]
  congr 1
  ring

/-- For a primitive vector `c` of weight `m ≥ 0`, the vector `κ_(m+1)` is primitive of weight
`-m - 2`. If `[m + 1]! ≠ 0`, the coefficient in `R κ_(m+1) = p⁻ᵐ (1 - p^(2(m-m))) κ_m` vanishes;
otherwise `κ_(m+1) = 0`. -/
theorem IsPrimitive.adString_succ {m : ℕ} (hc : M.IsPrimitive m c) :
    M.IsPrimitive (-m - 2) (M.adString c (m + 1)) where
  removeLeft_eq_zero := removeLeft_adString hc.removeLeft_eq_zero _
  removeRight_eq_zero := by
    by_cases hm : quantumFactorial p (m + 1) = 0
    · simp [adString_def, quantumDividedPower_def, hm]
    · simp [removeRight_adString_succ hm hc.removeRight_eq_zero hc.scale_eq]
  scale_eq := by
    rw [scale_adString hc.scale_eq]
    congr 2; push_cast; ring

/-! ### The vectors `l^(n-s) κ_s` -/

variable (M) in
/-- The vector `l^(n - s) κ_s` for `s ≤ n`, and `0` for `s > n`. -/
def stringVec (c : V) (n s : ℕ) : V :=
  if s ≤ n then M.dividedLeft (n - s) (M.adString c s) else 0

theorem stringVec_of_le {n s : ℕ} (h : s ≤ n) :
    M.stringVec c n s = M.dividedLeft (n - s) (M.adString c s) := ite_eq_left h

@[simp] theorem stringVec_of_lt {n s : ℕ} (h : n < s) : M.stringVec c n s = 0 :=
  ite_eq_right h.not_ge

@[simp] theorem stringVec_zero_left (n s : ℕ) : M.stringVec 0 n s = 0 := by
  rcases le_or_gt s n with h | h
  · rw [stringVec_of_le h, adString_zero_left, map_zero]
  · exact stringVec_of_lt h

/-- If `κ_a = 0`, then `l^(n-s) κ_s = 0` for all `s ≥ a`. -/
theorem stringVec_eq_zero_of_le {a n s : ℕ} (h : M.adString c a = 0) (has : a ≤ s) :
    M.stringVec c n s = 0 := by
  rcases le_or_gt s n with hs | hs
  · rw [stringVec_of_le hs, adString_eq_zero_of_le h has, map_zero]
  · exact stringVec_of_lt hs

/-- The vector `l^(0) κ_s = κ_s`. -/
@[simp] theorem stringVec_self (s : ℕ) : M.stringVec c s s = M.adString c s := by
  rw [stringVec_of_le le_rfl, Nat.sub_self, dividedLeft_zero]

/-- The vector `l^(a) κ_s`. -/
theorem stringVec_add_self (a s : ℕ) :
    M.stringVec c (a + s) s = M.dividedLeft a (M.adString c s) := by
  rw [stringVec_of_le (Nat.le_add_left s a), Nat.add_sub_cancel]

/-- The vector `l^(a+1) κ_s`, with the degree written as for a successor. -/
private theorem stringVec_add_succ_self (a s : ℕ) :
    M.stringVec c (a + s + 1) s = M.dividedLeft (a + 1) (M.adString c s) := by
  rw [← stringVec_add_self, Nat.add_right_comm]

/-- The matrix of `l`: `l (l^(n-s) κ_s) = [n-s+1] l^(n+1-s) κ_s`. -/
theorem mulLeft_stringVec {n s : ℕ} (hn : quantumFactorial p (n + 1) ≠ 0) (h : s ≤ n) :
    M.mulLeft (M.stringVec c n s) =
      quantumInteger p (((n - s : ℕ) : ℤ) + 1) • M.stringVec c (n + 1) s := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [stringVec_add_self, stringVec_add_succ_self, Nat.add_sub_cancel,
    M.mulLeft_dividedLeft (quantumFactorial_ne_zero_of_le (by omega) hn)]

/-- The matrix of `S`: it acts on `l^(n-s) κ_s` by `p^(m-2n)`. -/
theorem scale_stringVec (hS : M.scale c = p ^ m • c) (n s : ℕ) :
    M.scale (M.stringVec c n s) = p ^ (m - 2 * n) • M.stringVec c n s := by
  rcases le_or_gt s n with h | h
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [stringVec_add_self, M.scale_dividedLeft, scale_adString hS, map_smul, smul_smul,
      dividedLeft_def, ← LinearMap.smul_apply, zpow_mul_zpow_smul_quantumDividedPower,
      LinearMap.smul_apply]
    congr 2; push_cast; ring
  · simp [h]

/-- The matrix of `r`:
`r (l^(n-s) κ_s) = [s+1] l^(n-s) κ_(s+1) + p^(m-2s) [n-s+1] l^(n+1-s) κ_s`. -/
theorem mulRight_stringVec {n s : ℕ} (hn : quantumFactorial p (n + 1) ≠ 0)
    (hS : M.scale c = p ^ m • c) (h : s ≤ n) : M.mulRight (M.stringVec c n s) =
      quantumInteger p ((s : ℤ) + 1) • M.stringVec c (n + 1) (s + 1) +
        (p ^ (m - 2 * s) * quantumInteger p (((n - s : ℕ) : ℤ) + 1)) •
          M.stringVec c (n + 1) s := by
  have hl : M.dividedLeft (n - s) (M.mulLeft (M.adString c s)) = M.mulLeft (M.stringVec c n s) := by
    rw [stringVec_of_le h, dividedLeft_def, ← mul_apply_eq_comp,
      ((Commute.refl M.mulLeft).quantumDividedPower_left p (n - s)).eq, mul_apply_eq_comp]
  have hr : M.stringVec c (n + 1) (s + 1) = M.dividedLeft (n - s) (M.adString c (s + 1)) := by
    rw [stringVec_of_le (Nat.succ_le_succ h), Nat.succ_sub_succ]
  have hs := quantumFactorial_ne_zero_of_le (Nat.succ_le_succ h) hn
  rw [stringVec_of_le h, ← M.dividedLeft_mulRight, mulRight_adString hs hS]
  simp only [map_add, map_smul, hl, hr, mulLeft_stringVec hn h, smul_smul]

/-- The matrix of `L`: `L (l^(k+1-s) κ_s) = p^(s-k) l^(k-s) κ_s`, so `L` keeps `s` and lowers `n`
by one. For `s = k + 1` both sides are `0`. -/
theorem removeLeft_stringVec_succ {k : ℕ} (hk : quantumFactorial p (k + 1) ≠ 0)
    (hL : M.removeLeft c = 0) (s : ℕ) :
    M.removeLeft (M.stringVec c (k + 1) s) = p ^ ((s : ℤ) - k) • M.stringVec c k s := by
  rcases lt_trichotomy s (k + 1) with h | rfl | h
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.1 h)
    rw [stringVec_add_succ_self, stringVec_add_self,
      M.removeLeft_dividedLeft_succ (quantumFactorial_ne_zero_of_le (by omega) hk)]
    simp only [removeLeft_adString hL, map_zero, smul_zero, add_zero]
    congr 2; push_cast; ring
  · rw [stringVec_self, stringVec_of_lt k.lt_succ_self]
    simp [removeLeft_adString hL]
  · rw [stringVec_of_lt h, stringVec_of_lt (by omega), map_zero, smul_zero]

/-- The matrix of `R` at `s = 0`: `R (l^(k+1) c) = p^(m-k) l^(k) c`. The case `s + 1` is
`removeRight_stringVec_succ`. -/
theorem removeRight_stringVec_zero {k : ℕ} (hk : quantumFactorial p (k + 1) ≠ 0)
    (hR : M.removeRight c = 0) (hS : M.scale c = p ^ m • c) :
    M.removeRight (M.stringVec c (k + 1) 0) = p ^ (m - k) • M.stringVec c k 0 := by
  have hp := ne_zero_of_quantumFactorial_ne_zero k.succ_ne_zero hk
  rw [stringVec_of_le (Nat.zero_le _), stringVec_of_le (Nat.zero_le _)]
  simp only [Nat.sub_zero, adString_zero, M.removeRight_dividedLeft_succ hk, hR, hS, map_zero,
    zero_add, map_smul, smul_smul, ← zpow_add₀ hp]
  congr 2; ring

/-- The matrix of `R` at `s + 1`:
`R (l^(k-s) κ_(s+1)) = p⁻ˢ (1 - p^(2(m-s))) l^(k-s) κ_s + p^(m-s-1-k) l^(k-s-1) κ_(s+1)`. The case
`s = 0` is `removeRight_stringVec_zero`. -/
theorem removeRight_stringVec_succ {k : ℕ} (hk : quantumFactorial p (k + 1) ≠ 0)
    (hR : M.removeRight c = 0) (hS : M.scale c = p ^ m • c) (s : ℕ) :
    M.removeRight (M.stringVec c (k + 1) (s + 1)) =
      (p ^ (-s : ℤ) * (1 - p ^ (2 * (m - s)))) • M.stringVec c k s +
        p ^ (m - (s + 1) - k) • M.stringVec c k (s + 1) := by
  have hp := ne_zero_of_quantumFactorial_ne_zero k.succ_ne_zero hk
  rcases lt_trichotomy s k with h | rfl | h
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt h)
    have h2 : M.stringVec c (a + (s + 1)) s = M.dividedLeft (a + 1) (M.adString c s) :=
      stringVec_add_succ_self a s
    have ha := quantumFactorial_ne_zero_of_le (show a + 1 ≤ a + (s + 1) + 1 by omega) hk
    have hs := quantumFactorial_ne_zero_of_le (show s + 1 ≤ a + (s + 1) + 1 by omega) hk
    rw [stringVec_add_succ_self, stringVec_add_self, h2, M.removeRight_dividedLeft_succ ha,
      removeRight_adString_succ hs hR hS, scale_adString hS]
    simp only [map_smul, smul_smul, ← zpow_add₀ hp]
    congr 3; push_cast; ring
  · rw [stringVec_self, stringVec_self, stringVec_of_lt s.lt_succ_self]
    simp [removeRight_adString_succ hk hR hS]
  · rw [stringVec_of_lt (by omega), stringVec_of_lt h, stringVec_of_lt (by omega), map_zero,
      smul_zero, smul_zero, add_zero]

end primitive

/-! ### Kashiwara's operators for the left strings -/

/-- `F` and `E` are Kashiwara's lowering and raising operators for the left strings of `M`: they
change by one the exponent `n` of a vector `l^(n) x` with `L x = 0`, and `E x = 0`. The last
condition says that `1 - F E` has values in the kernel of `L`. The operators for the right strings
are those for `M.flip`. -/
structure IsStringOperators (M : TwoSidedBoson p V) (F E : Module.End K V) : Prop where
  /-- `F l^(n) x = l^(n+1) x` if `L x = 0`. -/
  F_dividedLeft (n : ℕ) (x : V) :
    M.removeLeft x = 0 → F (M.dividedLeft n x) = M.dividedLeft (n + 1) x
  /-- `E l^(n+1) x = l^(n) x` if `L x = 0`. -/
  E_dividedLeft_succ (n : ℕ) (x : V) :
    M.removeLeft x = 0 → E (M.dividedLeft (n + 1) x) = M.dividedLeft n x
  /-- `E x = 0` if `L x = 0`. -/
  E_eq_zero (x : V) : M.removeLeft x = 0 → E x = 0
  /-- `L (x - F (E x)) = 0` for every `x`. -/
  removeLeft_sub (x : V) : M.removeLeft (x - F (E x)) = 0

namespace IsStringOperators

variable {M} {F E : Module.End K V}

/-- If `L x = 0`, then `Fⁿ x = l^(n) x`. -/
theorem F_pow_apply (hFE : M.IsStringOperators F E) {x : V} (hL : M.removeLeft x = 0) (n : ℕ) :
    (F ^ n) x = M.dividedLeft n x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hFE.F_dividedLeft n x hL]

/-- `E F x = x` for every vector `x` killed by a power of `E`. -/
theorem E_F_eq_self_of_pow_eq_zero (hFE : M.IsStringOperators F E) {j : ℕ} {x : V}
    (hx : (E ^ j) x = 0) : E (F x) = x := by
  -- `x` is the sum of `F (E x)` and a vector `y` in the kernel of `L`, and `Fⁱ y = l^(i) y`. For
  -- the induction on `j` the statement is needed for all `Fⁱ x`.
  have h (i : ℕ) : E ((F ^ (i + 1)) x) = (F ^ i) x := by
    induction j generalizing x i with
    | zero =>
      rw [pow_zero, one_apply_eq_self] at hx
      rw [hx, map_zero, map_zero, map_zero]
    | succ j ih =>
      have hL := hFE.removeLeft_sub x
      have h1 : E ((F ^ (i + 1)) (F (E x))) = (F ^ i) (F (E x)) := by
        simpa only [pow_succ, mul_apply_eq_comp] using
          ih (x := E x) (by rwa [pow_succ, mul_apply_eq_comp] at hx) (i + 1)
      rw [← sub_add_cancel x (F (E x)), map_add, map_add, map_add, h1, hFE.F_pow_apply hL,
        hFE.F_pow_apply hL, hFE.E_dividedLeft_succ i _ hL]
  simpa using h 0

variable {c : V}

/-- **The parameter is generic** if the left strings have operators `F` and `E` and the kernel of
`L` is not zero. -/
theorem isGenericQuantumParameter (hFE : M.IsStringOperators F E) (hL : M.removeLeft c = 0)
    (hc : c ≠ 0) : IsGenericQuantumParameter p := by
  -- If `[n]! = 0`, then `l^(n) c = 0`, and `Eⁿ` maps `l^(n) c` to `c`.
  refine forall_quantumFactorial_ne_zero_iff.1 fun n h => hc ?_
  have h1 : M.dividedLeft n c = 0 := by
    rw [dividedLeft_def, quantumDividedPower_eq_zero_of_quantumFactorial_eq_zero h,
      LinearMap.zero_apply]
  clear h
  induction n with
  | zero => simpa using h1
  | succ n ih => exact ih (by rw [← hFE.E_dividedLeft_succ n c hL, h1, map_zero])

/-- If `Lⁿ x = 0`, then `Eⁿ x = 0`. -/
theorem E_pow_eq_zero_of_removeLeft_pow_eq_zero (hFE : M.IsStringOperators F E) {n : ℕ} {x : V}
    (hx : (M.removeLeft ^ n) x = 0) : (E ^ n) x = 0 := by
  -- The vector `c = Lⁿ x` is in the kernel of `L`, and `Lⁿ l^(n) c` is a nonzero multiple of `c`.
  -- So a multiple of `l^(n) c`, which `Eⁿ⁺¹` kills, can be subtracted from `x`.
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    have hL : M.removeLeft ((M.removeLeft ^ n) x) = 0 := by
      rwa [pow_succ', mul_apply_eq_comp] at hx
    have hstep {y : V} (hy : (M.removeLeft ^ n) y = 0) : (E ^ (n + 1)) y = 0 := by
      rw [pow_succ', mul_apply_eq_comp, ih hy, map_zero]
    rcases eq_or_ne ((M.removeLeft ^ n) x) 0 with h0 | h0
    · exact hstep h0
    have hp := hFE.isGenericQuantumParameter hL h0
    have h1 (k : ℕ) : ∃ a : K, a ≠ 0 ∧ (M.removeLeft ^ k) (M.dividedLeft k ((M.removeLeft ^ n) x)) =
        a • (M.removeLeft ^ n) x := by
      induction k with
      | zero => exact ⟨1, one_ne_zero, by simp⟩
      | succ k ih =>
        obtain ⟨a, ha, h⟩ := ih
        refine ⟨p ^ (-k : ℤ) * a, mul_ne_zero (zpow_ne_zero _ hp.ne_zero) ha, ?_⟩
        rw [pow_succ, mul_apply_eq_comp,
          M.removeLeft_dividedLeft_succ (quantumFactorial_ne_zero hp _),
          hL, map_zero, smul_zero, add_zero, map_smul, h, smul_smul]
    have h2 (k : ℕ) : (E ^ (k + 1)) (M.dividedLeft k ((M.removeLeft ^ n) x)) = 0 := by
      induction k with
      | zero => simpa using hFE.E_eq_zero _ hL
      | succ k ih => rw [pow_succ, mul_apply_eq_comp, hFE.E_dividedLeft_succ k _ hL, ih]
    obtain ⟨a, ha, h⟩ := h1 n
    have h3 := hstep (y := x - a⁻¹ • M.dividedLeft n ((M.removeLeft ^ n) x))
      (by rw [map_sub, map_smul, h, inv_smul_smul₀ ha, sub_self])
    rwa [map_sub, map_smul, h2, smul_zero, sub_zero] at h3

/-- `E F x = x` for every vector `x` killed by a power of `L`. -/
theorem E_F_eq_self_of_removeLeft_pow_eq_zero (hFE : M.IsStringOperators F E) {n : ℕ} {x : V}
    (hx : (M.removeLeft ^ n) x = 0) : E (F x) = x :=
  hFE.E_F_eq_self_of_pow_eq_zero (hFE.E_pow_eq_zero_of_removeLeft_pow_eq_zero hx)

/-- If `L c = 0` and `s ≤ n`, then `F` maps `l^(n-s) κ_s` to `l^(n+1-s) κ_s`. -/
theorem F_stringVec (hFE : M.IsStringOperators F E) (hL : M.removeLeft c = 0) {n s : ℕ}
    (h : s ≤ n) : F (M.stringVec c n s) = M.stringVec c (n + 1) s := by
  rw [stringVec_of_le h, stringVec_of_le (h.trans n.le_succ), Nat.succ_sub h]
  exact hFE.F_dividedLeft _ _ (removeLeft_adString hL s)

/-- If `L c = 0`, then `E` maps `l^(n+1-s) κ_s` to `l^(n-s) κ_s`, which is `0` for `s > n`. -/
theorem E_stringVec_succ (hFE : M.IsStringOperators F E) (hL : M.removeLeft c = 0) (n s : ℕ) :
    E (M.stringVec c (n + 1) s) = M.stringVec c n s := by
  rcases lt_trichotomy s (n + 1) with h | rfl | h
  · have h' : s ≤ n := by omega
    rw [stringVec_of_le h.le, stringVec_of_le h', Nat.sub_add_comm h']
    exact hFE.E_dividedLeft_succ _ _ (removeLeft_adString hL s)
  · rw [stringVec_self, stringVec_of_lt n.lt_succ_self]
    exact hFE.E_eq_zero _ (removeLeft_adString hL _)
  · rw [stringVec_of_lt h, stringVec_of_lt (by omega), map_zero]

end IsStringOperators

/-! ### Linear independence of the vectors `l^(n-s) κ_s` -/

section independence

open Finset

variable {M} {m : ℕ} {c : V}

/-- If `[m]! ≠ 0`, `c` is a nonzero vector of weight `m` killed by the right removal operator, and
`s ≤ m`, then the vector `κ_s` is nonzero. -/
theorem adString_ne_zero (hR : M.removeRight c = 0) (hS : M.scale c = p ^ (m : ℤ) • c)
    (hm : quantumFactorial p m ≠ 0) (hc0 : c ≠ 0) {s : ℕ} (hs : s ≤ m) : M.adString c s ≠ 0 := by
  induction s with
  | zero => simpa
  | succ s ih =>
    intro h
    have hp := ne_zero_of_quantumFactorial_ne_zero (by omega) hm
    have h1 := removeRight_adString_succ (quantumFactorial_ne_zero_of_le hs hm) hR hS
    rw [h, map_zero, eq_comm, smul_eq_zero] at h1
    refine h1.elim (fun h2 => ?_) (ih (by omega))
    refine quantumInteger_ne_zero_of_quantumFactorial_ne_zero hm (k := (m : ℤ) - s) (by omega)
      (by omega) ?_
    rw [quantumInteger_eq_zero_iff hp]
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (zpow_ne_zero _ hp))).symm

variable (hc : M.IsPrimitive m c)
include hc

/-- If `[m]!` and `[n]!` are not `0` and `c` is a nonzero primitive vector of weight `m`, a
vanishing linear combination of the vectors `M.stringVec c n s`, `s ≤ m`, has coefficient `0` at
every `s ≤ min n m`. -/
theorem eq_zero_of_sum_stringVec_eq_zero (hm : quantumFactorial p m ≠ 0) {n : ℕ}
    (hn : quantumFactorial p n ≠ 0) (hc0 : c ≠ 0) {g : ℕ → K}
    (h : ∑ s ∈ range (m + 1), g s • M.stringVec c n s = 0) {s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n) :
    g s = 0 := by
  induction n generalizing g s with
  | zero =>
    obtain rfl : s = 0 := by omega
    rw [sum_eq_single 0 (fun s _ hs => by rw [stringVec_of_lt (by omega), smul_zero])
      (by simp)] at h
    simpa [stringVec_of_le, hc0] using h
  | succ n ih =>
    have hp := ne_zero_of_quantumFactorial_ne_zero n.succ_ne_zero hn
    have low : ∀ s, s ≤ m → s ≤ n → g s = 0 := by
      intro s h1 h2
      have h3 := congrArg M.removeLeft h
      simp only [map_sum, map_smul, removeLeft_stringVec_succ hn hc.removeLeft_eq_zero,
        smul_smul, map_zero] at h3
      exact (mul_eq_zero.1 (ih (quantumFactorial_ne_zero_of_le n.le_succ hn) h3 h1
        h2)).resolve_right (zpow_ne_zero _ hp)
    rcases hsn.eq_or_lt with rfl | hlt
    · rw [sum_eq_single (n + 1)] at h
      · rw [stringVec_self] at h
        exact (smul_eq_zero.1 h).resolve_right
          (adString_ne_zero hc.removeRight_eq_zero hc.scale_eq hm hc0 hsm)
      · intro j hj hne
        rcases lt_or_ge (n + 1) j with h' | h'
        · rw [stringVec_of_lt h', smul_zero]
        · rw [low j (by simpa [Nat.lt_succ_iff] using hj) (by omega), zero_smul]
      · intro h'; exact absurd (mem_range.2 (by omega)) h'
    · exact low s hsm (by omega)

/-- If `[m]!` and `[n]!` are not `0` and `c` is a nonzero primitive vector of weight `m`, the
vectors `M.stringVec c n s`, `s ≤ min n m`, are linearly independent. -/
theorem linearIndepOn_stringVec (hm : quantumFactorial p m ≠ 0) {n : ℕ}
    (hn : quantumFactorial p n ≠ 0) (hc0 : c ≠ 0) :
    LinearIndepOn K (M.stringVec c n) (Set.Iic (min n m)) := by
  rw [← Finset.coe_Iic, ← Nat.range_succ_eq_Iic, linearIndepOn_finset_iff]
  intro g hg s hs
  have hs' : s < min n m + 1 := mem_range.1 hs
  have h : ∑ s ∈ range (m + 1), (if s < min n m + 1 then g s else 0) • M.stringVec c n s = 0 := by
    simp only [ite_zero_smul]
    rwa [sum_range_ite_lt _ (by omega)]
  simpa [hs'] using eq_zero_of_sum_stringVec_eq_zero hc hm hn hc0 h (s := s) (by omega) (by omega)

end independence

end TwoSidedBoson

end TauCeti
