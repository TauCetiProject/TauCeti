/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial

/-!
# Bimodules over the rank-one quantum boson algebra

Fix a parameter `p` in a field `K`. This file studies a vector space `V` with operators `l`, `r`
(multiplication on the left and on the right), `L`, `R` (removal on the left and on the right) and
`S` (a scaling), such that

`L l = 1 + p⁻² l L`, `R r = 1 + p⁻² r R`, `L r = r L + S`, `R l = l R + S`,

`l` commutes with `r`, `L` commutes with `R`, and

`S l = p⁻² l S`, `S r = p⁻² r S`, `L S = p⁻² S L`, `R S = p⁻² S R`.

The example is Lusztig's half algebra with a chosen simple root `αᵢ`: there `l` and
`r` are multiplication by `θᵢ` on the two sides, `L` and `R` are the two skew derivatives at `θᵢ`,
and `S` scales by the bicharacter with `αᵢ` (`TauCeti.halfBosonBimodule`). The relations are
symmetric under exchanging the two sides, `TauCeti.BosonBimodule.flip`.

A vector `c` is *primitive of weight `m`* when `L c = R c = 0` and `S c = pᵐ c`. The operator
`r - l S` preserves the kernel of `L`, and gives the vectors `κ_s = (r - l S)ˢ c / [s]!`. The file
computes all five operators on the vectors `l^(n-s) κ_s`, where `l^(a) = lᵃ / [a]!`.

## Main definitions

* `TauCeti.BosonBimodule`: the operators and their relations.
* `TauCeti.BosonBimodule.IsPrimitive`: primitive vectors of a given weight.
* `TauCeti.BosonBimodule.adString`: the vectors `κ_s`.
* `TauCeti.BosonBimodule.stringVec`: the vectors `l^(n-s) κ_s`.

## Main results

* `TauCeti.BosonBimodule.removeRight_adString_succ`:
  `R κ_(s+1) = p⁻ˢ (1 - p^(2(m-s))) κ_s`.
* `TauCeti.BosonBimodule.removeLeft_stringVec_succ`,
  `TauCeti.BosonBimodule.removeRight_stringVec_succ`: the matrices of `L` and `R`.
* `TauCeti.BosonBimodule.scale_stringVec`: the vectors `l^(n-s) κ_s` have weight `m - 2n`.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §3, for the boson algebra acting on one side.
-/

public section

noncomputable section

namespace TauCeti

/-- A vector space with a left and a right action of the rank-one boson algebra with parameter `p`,
which commute up to a scaling operator: `L r = r L + S` and `R l = l R + S`. On Lusztig's half
algebra these are multiplication by `θᵢ` on the two sides, the two skew derivatives at `θᵢ`, and the
scaling by the bicharacter. -/
structure BosonBimodule {K : Type*} [Field K] (p : K) (V : Type*) [AddCommGroup V]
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

namespace BosonBimodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : K} (M : BosonBimodule p V)

/-- The same operators with the two sides exchanged. -/
@[expose, simps]
def flip : BosonBimodule p V where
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

@[simp] theorem dividedLeft_zero (x : V) : M.dividedLeft 0 x = x := by simp [dividedLeft]

section generic

variable (hp : IsGenericQuantumParameter p)
include hp

/-- `l l^(n) = [n + 1] l^(n+1)`. -/
theorem mulLeft_dividedLeft (n : ℕ) (x : V) :
    M.mulLeft (M.dividedLeft n x) = quantumInteger p (n + 1) • M.dividedLeft (n + 1) x := by
  simpa [dividedLeft] using LinearMap.congr_fun
    (mul_quantumDividedPower_self M.mulLeft (quantumFactorial_ne_zero hp (n + 1))) x

private theorem quantumInteger_succ_ne_zero (n : ℕ) : quantumInteger p ((n : ℤ) + 1) ≠ 0 :=
  quantumInteger_ne_zero hp (by omega)

theorem dividedLeft_succ (n : ℕ) (x : V) :
    M.dividedLeft (n + 1) x =
      (quantumInteger p ((n : ℤ) + 1))⁻¹ • M.mulLeft (M.dividedLeft n x) := by
  rw [M.mulLeft_dividedLeft hp, inv_smul_smul₀ (quantumInteger_succ_ne_zero hp n)]

omit hp in
/-- `S l^(n) = p^(-2n) l^(n) S`. -/
theorem scale_dividedLeft (n : ℕ) (x : V) :
    M.scale (M.dividedLeft n x) = p ^ (-2 * n : ℤ) • M.dividedLeft n (M.scale x) := by
  have h : ∀ n : ℕ, M.scale ((M.mulLeft ^ n) x) =
      p ^ (-2 * n : ℤ) • (M.mulLeft ^ n) (M.scale x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, M.scale_mulLeft, ih, map_smul, smul_smul,
        mul_apply_eq_comp]
      congr 1
      rcases eq_or_ne p 0 with rfl | h0
      · rw [zero_zpow (-2 : ℤ) (by norm_num), zero_mul,
          zero_zpow (-2 * ((n + 1 : ℕ) : ℤ)) (by omega)]
      · rw [← zpow_add₀ h0]; congr 1; push_cast; ring
  simp only [dividedLeft, quantumDividedPower_def, LinearMap.smul_apply, map_smul, h]
  rw [smul_comm]

/-- `L l^(n+1) = p⁻ⁿ l^(n) + p^(-2(n+1)) l^(n+1) L`. -/
theorem removeLeft_dividedLeft_succ (n : ℕ) (x : V) :
    M.removeLeft (M.dividedLeft (n + 1) x) = p ^ (-n : ℤ) • M.dividedLeft n x +
      p ^ (-2 * (n + 1) : ℤ) • M.dividedLeft (n + 1) (M.removeLeft x) := by
  have h0 := hp.ne_zero
  have h1 := hp.sub_inv_ne_zero
  have h2 : p ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hp.pow_ne_one two_pos)
  induction n with
  | zero =>
    rw [M.dividedLeft_succ hp, M.dividedLeft_succ hp]
    simp [quantumInteger_one h1, M.removeLeft_mulLeft]
  | succ n ih =>
    have e1 := quantumInteger_succ_ne_zero hp (n + 1)
    rw [M.dividedLeft_succ hp (n + 1) x, map_smul, M.removeLeft_mulLeft, ih,
      M.dividedLeft_succ hp (n + 1) (M.removeLeft x), map_add, map_smul, map_smul,
      M.mulLeft_dividedLeft hp n x]
    simp only [smul_add, smul_smul, ← add_assoc, ← add_smul]
    congr 2
    · rw [← sub_eq_zero]
      field_simp
      push_cast
      simp only [quantumInteger_def]
      field_simp
      simp only [mul_sub, mul_one, neg_add, zpow_add₀ h0, zpow_neg,
        zpow_natCast, zpow_one]
      field_simp
      ring
    · rw [← zpow_add₀ h0, mul_comm]
      congr 2; push_cast; ring

/-- `R l^(n+1) = l^(n+1) R + p⁻ⁿ l^(n) S`. -/
theorem removeRight_dividedLeft_succ (n : ℕ) (x : V) :
    M.removeRight (M.dividedLeft (n + 1) x) = M.dividedLeft (n + 1) (M.removeRight x) +
      p ^ (-n : ℤ) • M.dividedLeft n (M.scale x) := by
  have h0 := hp.ne_zero
  have h1 := hp.sub_inv_ne_zero
  have h2 : p ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hp.pow_ne_one two_pos)
  induction n with
  | zero =>
    rw [M.dividedLeft_succ hp, M.dividedLeft_succ hp]
    simp [quantumInteger_one h1, M.removeRight_mulLeft]
  | succ n ih =>
    have e1 := quantumInteger_succ_ne_zero hp (n + 1)
    rw [M.dividedLeft_succ hp (n + 1) x, map_smul, M.removeRight_mulLeft, ih,
      M.dividedLeft_succ hp (n + 1) (M.removeRight x), map_add, map_smul,
      M.mulLeft_dividedLeft hp n, M.scale_dividedLeft]
    simp only [smul_add, smul_smul, add_assoc, ← add_smul]
    congr 2
    rw [← sub_eq_zero]
    field_simp
    push_cast
    simp only [quantumInteger_def]
    field_simp
    simp only [neg_mul, two_mul, mul_add, mul_sub, mul_one, neg_add, zpow_add₀ h0, zpow_neg,
        zpow_natCast, zpow_one]
    field_simp
    ring

end generic

/-- The divided powers of `l` commute with `r`. -/
theorem dividedLeft_mulRight (n : ℕ) (x : V) :
    M.dividedLeft n (M.mulRight x) = M.mulRight (M.dividedLeft n x) :=
  LinearMap.congr_fun (Commute.quantumDividedPower_left
    (LinearMap.ext M.mulLeft_mulRight : Commute M.mulLeft M.mulRight) p n).eq x

/-! ### Primitive vectors -/

/-- A vector `c` is primitive of weight `m` when both removal operators kill it and the scaling
acts on it by `pᵐ`. -/
structure IsPrimitive (m : ℤ) (c : V) : Prop where
  removeLeft_eq_zero : M.removeLeft c = 0
  removeRight_eq_zero : M.removeRight c = 0
  scale_eq : M.scale c = p ^ m • c

variable {M} in
theorem IsPrimitive.flip {m : ℤ} {c : V} (h : M.IsPrimitive m c) : M.flip.IsPrimitive m c :=
  ⟨h.2, h.1, h.3⟩

/-- The vectors `κ_s = (r - l S)ˢ c / [s]!`. If the left removal operator kills `c`, it kills all of
them. -/
def adString (c : V) (s : ℕ) : V :=
  quantumDividedPower p (M.mulRight - M.mulLeft * M.scale) s c

@[simp] theorem adString_zero (c : V) : M.adString c 0 = c := by simp [adString]

theorem adString_succ (c : V) (s : ℕ) : M.adString c (s + 1) =
    (quantumInteger p ((s : ℤ) + 1))⁻¹ •
      (M.mulRight (M.adString c s) - M.mulLeft (M.scale (M.adString c s))) := by
  have h (x : V) : M.mulRight x - M.mulLeft (M.scale x) =
      (M.mulRight - M.mulLeft * M.scale) x := rfl
  rw [h, adString, adString, quantumDividedPower_def, quantumDividedPower_def,
    quantumFactorial_succ, pow_succ', LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    smul_smul, mul_inv, mul_comm, mul_apply_eq_comp]

@[simp] theorem adString_zero_right (s : ℕ) : M.adString 0 s = 0 := map_zero _

theorem adString_smul (a : K) (c : V) (s : ℕ) : M.adString (a • c) s = a • M.adString c s :=
  map_smul _ a c

section primitive

variable {M} {m : ℤ} {c : V} (hc : M.IsPrimitive m c) (hp : IsGenericQuantumParameter p)
include hc hp

omit hc in
/-- If `c` has weight `m`, then `κ_s` has weight `m - 2s`. -/
theorem scale_adString (hc : M.scale c = p ^ m • c) (s : ℕ) :
    M.scale (M.adString c s) = p ^ (m - 2 * s) • M.adString c s := by
  have h0 := hp.ne_zero
  induction s with
  | zero => simpa using hc
  | succ s ih =>
    rw [adString_succ, map_smul, map_sub, M.scale_mulRight, M.scale_mulLeft, ih]
    rw [map_smul M.scale, ih, map_smul, map_smul, smul_comm (p ^ (-2 : ℤ)) (p ^ (m - 2 * s)),
      smul_comm (p ^ (-2 : ℤ)) (p ^ (m - 2 * s)), ← smul_sub, ← smul_sub, smul_smul (p ^ _),
      smul_comm, ← zpow_add₀ h0]
    congr 2; push_cast; ring

omit hc in
/-- `r κ_s = [s + 1] κ_(s+1) + p^(m-2s) l κ_s`. -/
theorem mulRight_adString (hc : M.scale c = p ^ m • c) (s : ℕ) :
    M.mulRight (M.adString c s) = quantumInteger p ((s : ℤ) + 1) • M.adString c (s + 1) +
      p ^ (m - 2 * s) • M.mulLeft (M.adString c s) := by
  rw [adString_succ, smul_inv_smul₀ (quantumInteger_succ_ne_zero hp s), scale_adString hp hc,
    map_smul, sub_add_cancel]

omit hc hp in
/-- If the left removal operator kills `c`, it kills every `κ_s`. -/
@[simp] theorem removeLeft_adString (hc : M.removeLeft c = 0) (s : ℕ) :
    M.removeLeft (M.adString c s) = 0 := by
  induction s with
  | zero => simpa using hc
  | succ s ih =>
    rw [adString_succ, map_smul, map_sub, M.removeLeft_mulRight, M.removeLeft_mulLeft,
      M.removeLeft_scale, ih]
    simp

/-- `R κ_(s+1) = p⁻ˢ (1 - p^(2(m-s))) κ_s`. -/
theorem removeRight_adString_succ (s : ℕ) : M.removeRight (M.adString c (s + 1)) =
    (p ^ (-s : ℤ) * (1 - p ^ (2 * (m - s)))) • M.adString c s := by
  have h0 := hp.ne_zero
  have h1 := hp.sub_inv_ne_zero
  have h2 : p ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hp.pow_ne_one two_pos)
  have key (s : ℕ) (a : K) (y : V) (hy : M.removeRight (M.adString c s) = y)
      (h : p ^ (-2 : ℤ) • M.mulRight y - p ^ (m - 2 * s) • M.mulLeft y = a • M.adString c s) :
      M.removeRight (M.adString c (s + 1)) = ((quantumInteger p ((s : ℤ) + 1))⁻¹ *
        (1 - p ^ (2 * (m - 2 * s)) + a)) • M.adString c s := by
    rw [adString_succ, map_smul, map_sub, M.removeRight_mulRight, scale_adString hp hc.scale_eq,
      map_smul, map_smul, M.removeRight_mulLeft, scale_adString hp hc.scale_eq, hy, mul_smul]
    congr 1
    rw [add_smul, ← h, sub_smul, one_smul, smul_add, smul_smul, ← zpow_add₀ h0,
      show m - 2 * (s : ℤ) + (m - 2 * s) = 2 * (m - 2 * s) by ring]
    abel
  induction s with
  | zero =>
    rw [key 0 0 0 (by simpa using hc.removeRight_eq_zero) (by simp)]
    simp [quantumInteger_one h1]
  | succ s ih =>
    have e1 := quantumInteger_succ_ne_zero hp (s + 1)
    rw [key (s + 1) (p ^ (-2 : ℤ) * (p ^ (-s : ℤ) * (1 - p ^ (2 * (m - s)))) *
      quantumInteger p ((s : ℤ) + 1)) _ ih]
    · congr 1
      rw [← sub_eq_zero]
      field_simp
      push_cast
      simp only [quantumInteger_def]
      field_simp
      simp only [two_mul, mul_add, mul_sub, mul_one, neg_add, zpow_add₀ h0, zpow_neg, zpow_sub₀ h0,
        zpow_natCast, zpow_one]
      field_simp
      ring
    · rw [map_smul, map_smul, mulRight_adString hp hc.scale_eq,
        smul_comm (p ^ (m - 2 * ((s + 1 : ℕ) : ℤ))), smul_comm (p ^ (-2 : ℤ)),
        ← smul_sub, smul_add, smul_smul, smul_smul, ← zpow_add₀ h0,
        show (-2 : ℤ) + (m - 2 * s) = m - 2 * ((s + 1 : ℕ) : ℤ) by push_cast; ring,
        add_sub_cancel_right, smul_smul]
      congr 1; ring

/-! ### The vectors `l^(n-s) κ_s` -/

variable (M) in
/-- The vector `l^(n - s) κ_s` for `s ≤ n`, and `0` for `s > n`. -/
@[expose] def stringVec (c : V) (n s : ℕ) : V :=
  if s ≤ n then M.dividedLeft (n - s) (M.adString c s) else 0

omit hc hp in
theorem stringVec_of_le {n s : ℕ} (h : s ≤ n) :
    M.stringVec c n s = M.dividedLeft (n - s) (M.adString c s) := ite_eq_left h

omit hc hp in
theorem stringVec_of_lt {n s : ℕ} (h : n < s) : M.stringVec c n s = 0 := ite_eq_right h.not_ge

omit hc hp in
theorem stringVec_add (a s : ℕ) :
    M.stringVec c (a + s) s = M.dividedLeft a (M.adString c s) := by
  rw [stringVec_of_le (Nat.le_add_left s a), Nat.add_sub_cancel]

omit hc in
theorem mulLeft_stringVec {n s : ℕ} (h : s ≤ n) : M.mulLeft (M.stringVec c n s) =
    quantumInteger p (((n - s : ℕ) : ℤ) + 1) • M.stringVec c (n + 1) s := by
  rw [stringVec_of_le h, stringVec_of_le (h.trans n.le_succ), M.mulLeft_dividedLeft hp,
    Nat.succ_sub h]

omit hc in
/-- The operator `S` acts on `l^(n-s) κ_s` by `p^(m-2n)`. -/
theorem scale_stringVec (hc : M.scale c = p ^ m • c) (n s : ℕ) :
    M.scale (M.stringVec c n s) = p ^ (m - 2 * n) • M.stringVec c n s := by
  rcases le_or_gt s n with h | h
  · rw [stringVec_of_le h, M.scale_dividedLeft, scale_adString hp hc, map_smul, smul_smul,
      ← zpow_add₀ hp.ne_zero]
    congr 2; push_cast [Nat.cast_sub h]; ring
  · rw [stringVec_of_lt h, map_zero, smul_zero]

omit hc in
theorem mulRight_stringVec (hc : M.scale c = p ^ m • c) {n s : ℕ} (h : s ≤ n) :
    M.mulRight (M.stringVec c n s) =
    quantumInteger p ((s : ℤ) + 1) • M.stringVec c (n + 1) (s + 1) +
      (p ^ (m - 2 * s) * quantumInteger p (((n - s : ℕ) : ℤ) + 1)) • M.stringVec c (n + 1) s := by
  rw [stringVec_of_le h, ← M.dividedLeft_mulRight, mulRight_adString hp hc, map_add, map_smul,
    map_smul, stringVec_of_le (Nat.succ_le_succ h), Nat.succ_sub_succ, mul_smul,
    ← mulLeft_stringVec hp h, stringVec_of_le h]
  congr 2
  rw [dividedLeft, quantumDividedPower_def]
  simp only [LinearMap.smul_apply, map_smul]
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']

omit hc in
/-- The left removal operator is diagonal on the vectors `l^(n-s) κ_s`. -/
theorem removeLeft_stringVec_succ (hc : M.removeLeft c = 0) (k s : ℕ) :
    M.removeLeft (M.stringVec c (k + 1) s) = p ^ ((s : ℤ) - k) • M.stringVec c k s := by
  rcases lt_trichotomy s (k + 1) with h | rfl | h
  · have h' : s ≤ k := by omega
    rw [stringVec_of_le h.le, stringVec_of_le h', Nat.sub_add_comm h',
      M.removeLeft_dividedLeft_succ hp, removeLeft_adString hc, map_zero, smul_zero, add_zero]
    congr 2; omega
  · rw [stringVec_of_le le_rfl, stringVec_of_lt k.lt_succ_self]
    simp [removeLeft_adString hc]
  · rw [stringVec_of_lt h, stringVec_of_lt (by omega)]; simp

theorem removeRight_stringVec_zero (k : ℕ) :
    M.removeRight (M.stringVec c (k + 1) 0) = p ^ (m - k) • M.stringVec c k 0 := by
  rw [stringVec_of_le (Nat.zero_le _), stringVec_of_le (Nat.zero_le _)]
  simp only [Nat.sub_zero, adString_zero]
  rw [M.removeRight_dividedLeft_succ hp, hc.removeRight_eq_zero, hc.scale_eq, map_zero, zero_add,
    map_smul, smul_smul, ← zpow_add₀ hp.ne_zero]
  congr 2; ring

/-- The right removal operator on the vectors `l^(n-s) κ_s`. -/
theorem removeRight_stringVec_succ (k s : ℕ) :
    M.removeRight (M.stringVec c (k + 1) (s + 1)) =
      (p ^ (-s : ℤ) * (1 - p ^ (2 * (m - s)))) • M.stringVec c k s +
        p ^ (m - (s + 1) - k) • M.stringVec c k (s + 1) := by
  rcases lt_trichotomy s k with h | rfl | h
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [stringVec_of_le (by omega), stringVec_of_le (by omega), stringVec_of_le (by omega),
      show s + a + 1 + 1 - (s + 1) = a + 1 by omega, show s + a + 1 - s = a + 1 by omega,
      show s + a + 1 - (s + 1) = a by omega, M.removeRight_dividedLeft_succ hp,
      removeRight_adString_succ hc hp, scale_adString hp hc.scale_eq, map_smul, map_smul, smul_smul,
      ← zpow_add₀ hp.ne_zero]
    congr 3; push_cast; ring
  · rw [stringVec_of_le le_rfl, stringVec_of_le le_rfl, stringVec_of_lt s.lt_succ_self]
    simp [removeRight_adString_succ hc hp]
  · rw [stringVec_of_lt (by omega), stringVec_of_lt h, stringVec_of_lt (by omega)]; simp

end primitive

end BosonBimodule

end TauCeti
