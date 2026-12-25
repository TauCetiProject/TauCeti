/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.TensorString.Extremal
import TauCeti.LinearAlgebra.Charpoly.CyclicBlock
import TauCeti.LinearAlgebra.LinearIndependent.Recurrence
import TauCeti.QuantumGroups.QuantumInteger.Absorption
import TauCeti.QuantumGroups.QuantumInteger.Semilinear
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Tensor products of two strings

A *tensor ladder* is a family of vectors `p a b`, independent for `a ≤ l` and `b ≤ m` and zero
otherwise, with operators `F` and `E` that act on it like the generators of quantum `sl₂` on the
products of the vectors of two strings of lengths `l` and `m`:

* `F (p a b) = Q^(-(m - 2b)) [a + 1] p (a + 1) b + [b + 1] p a (b + 1)`,
* `E (p a b) = [l - a + 1] p (a - 1) b + Q^(l - 2a) [m - b + 1] p a (b - 1)`, where the first term
  is omitted if `a = 0` and the second if `b = 0`.

This file computes the strings `F^(n) w_k` through the extremal vectors `w_k`, for `k ≤ l`, `k ≤ m`
and `[m]! ≠ 0`: `E` sends `F^(n+1) w_k` to `[l + m - 2k - n] F^(n) w_k` if `[n + 1]! ≠ 0`, and
`F^(n) w_k = 0` for `n > l + m - 2k`. The conditions on the quantum factorials hold for all lengths
if `Q` is a generic parameter, that is, nonzero and not a root of unity
(`TauCeti.quantumFactorial_ne_zero`).

The definition is symmetric: the family that is `p (l - b) (m - a)` for `a ≤ m` and `b ≤ l`, and
zero otherwise, is a tensor ladder for `E`, `F` and the lengths `m`, `l`. For `k ≤ l` and `k ≤ m`,
if `[l]!`, `[m]!` and `[l + m - 2k]!` are nonzero, the last vector `F^(l+m-2k) w_k` of the string
through `w_k` is `c` times the extremal vector of that family, with a scalar `c ≠ 0`.

The formulas for the action on the strings need only those for `F` and `E`, not the independence of
the vectors. The two statements on the end of the string, that `F^(n) w_k = 0` for `n > l + m - 2k`
and that the last vector is a multiple of an extremal vector, need only the formula for `F` and that
`p a b = 0` if `a > l` or `b > m`. They are proved first for tensor ladders. The general case
follows, because the family is the image of a tensor ladder in the free vector space on the pairs
`(a, b)` with `a ≤ l` and `b ≤ m`, under a linear map that commutes with `F`. The formula for
`F` is the predicate `TauCeti.IsTensorStringF`, and that for `E` is `TauCeti.IsTensorStringE`.

There are two applications, for a generic parameter `q`. Lusztig's generators act on
`F^(a) x ⊗ F^(b) y` as a tensor ladder with `Q = q`, and Kashiwara's generators act on
`f^(b) x ⊗ f^(a) y` as a tensor ladder with `Q = q⁻¹`.

## Main definitions

* `TauCeti.IsTensorStringF`: the action of `F` on the family.
* `TauCeti.IsTensorLadder`: tensor ladders.
* `TauCeti.flipLadder`: the family `p (l - b) (m - a)` for `a ≤ m` and `b ≤ l`, extended by zero.

## Main results

* `TauCeti.IsTensorStringF.quantumDividedPower_apply`,
  `TauCeti.IsTensorStringF.isTensorStringAction`: the action of the divided powers of `F`.
* `TauCeti.exists_isTensorLadder`: every family that is independent for `a ≤ l` and `b ≤ m` and zero
  otherwise is a tensor ladder for some `F` and `E`.
* `TauCeti.IsTensorLadder.flip`: the symmetry.
* `LinearMap.flipLadder_map`: a linear map sends the flipped family to the flip of the image family.
* `TauCeti.IsTensorStringF.E_quantumDividedPower_succ`,
  `TauCeti.IsTensorStringF.quantumDividedPower_extremalVector_eq_zero`: the strings through the
  extremal vectors.
* `TauCeti.IsTensorStringF.quantumDividedPower_E_quantumDividedPower`: the divided powers of `E` on
  the vectors of such a string.
* `TauCeti.IsTensorStringF.exists_quantumDividedPower_extremalVector_eq_smul`: the last
  vector is a multiple of an extremal vector of the flipped family, by a nonzero scalar.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.3.
* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §17.1.
-/

public section

open Finset

namespace TauCeti

/-! ### The flipped family -/

section FlipLadder

variable {P : Type*} [Zero P] {l m : ℕ} {p : ℕ → ℕ → P}

/-- The family `p` read from its last vector `p l m`, with the two indices exchanged:
`p (l - b) (m - a)` for `a ≤ m` and `b ≤ l`, and zero otherwise. -/
def flipLadder (l m : ℕ) (p : ℕ → ℕ → P) (a b : ℕ) : P :=
  if a ≤ m ∧ b ≤ l then p (l - b) (m - a) else 0

@[simp]
theorem flipLadder_of_le {a b : ℕ} (ha : a ≤ m) (hb : b ≤ l) :
    flipLadder l m p a b = p (l - b) (m - a) := by
  rw [flipLadder, ite_eq_left ⟨ha, hb⟩]

@[simp]
theorem flipLadder_eq_zero {a b : ℕ} (h : m < a ∨ l < b) : flipLadder l m p a b = 0 := by
  rw [flipLadder, ite_eq_right (by omega)]

/-- Flipping twice gives back a family with `p a b = 0` for `a > l` or `b > m`. -/
theorem flipLadder_flipLadder (hp : ∀ a b, l < a ∨ m < b → p a b = 0) :
    flipLadder m l (flipLadder l m p) = p := by
  funext a b
  by_cases hab : a ≤ l ∧ b ≤ m
  · rw [flipLadder_of_le hab.1 hab.2, flipLadder_of_le (by omega) (by omega),
      Nat.sub_sub_self hab.1, Nat.sub_sub_self hab.2]
  · rw [flipLadder_eq_zero (by omega), hp a b (by omega)]

/-- A linear map sends the flipped family to the flip of the image family. -/
@[simp]
theorem _root_.LinearMap.flipLadder_map {R P P' : Type*} [Semiring R] [AddCommMonoid P]
    [Module R P] [AddCommMonoid P'] [Module R P'] (f : P →ₗ[R] P') (p : ℕ → ℕ → P) :
    flipLadder l m (fun a b => f (p a b)) = fun a b => f (flipLadder l m p a b) := by
  funext a b
  by_cases hab : a ≤ m ∧ b ≤ l
  · rw [flipLadder_of_le hab.1 hab.2, flipLadder_of_le hab.1 hab.2]
  · rw [flipLadder_eq_zero (by omega), flipLadder_eq_zero (by omega), map_zero]

end FlipLadder

/-! ### The action of the generators -/

variable {K P : Type*} [Field K] [AddCommGroup P] [Module K P] {Q : K} {l m k : ℕ}
  {p : ℕ → ℕ → P} {F E : Module.End K P}

/-- The action of the lowering generator `F` on a tensor product of two strings, the second of
length `m`. It lowers the weight and raises one of the indices `a`, `b`. -/
def IsTensorStringF (Q : K) (m : ℕ) (p : ℕ → ℕ → P) (F : P →ₗ[K] P) : Prop :=
  ∀ a b, F (p a b) =
    (Q ^ (-((m : ℤ) - 2 * b)) * quantumInteger Q ((a : ℤ) + 1)) • p (a + 1) b +
      quantumInteger Q ((b : ℤ) + 1) • p a (b + 1)

theorem isTensorStringF_iff {F : P →ₗ[K] P} : IsTensorStringF Q m p F ↔ ∀ a b,
    F (p a b) = (Q ^ (-((m : ℤ) - 2 * b)) * quantumInteger Q ((a : ℤ) + 1)) • p (a + 1) b +
      quantumInteger Q ((b : ℤ) + 1) • p a (b + 1) := by
  rw [IsTensorStringF]

/-- A **tensor ladder** of lengths `l` and `m` with parameter `Q`: vectors `p a b`, independent for
`a ≤ l` and `b ≤ m` and zero otherwise, on which `F` and `E` act like the generators of quantum
`sl₂` on the products of the vectors of two strings. -/
structure IsTensorLadder (Q : K) (l m : ℕ) (p : ℕ → ℕ → P) (F E : Module.End K P) : Prop where
  isTensorStringF : IsTensorStringF Q m p F
  isTensorStringE : IsTensorStringE Q l m p E
  eq_zero : ∀ a b, l < a ∨ m < b → p a b = 0
  linearIndepOn : LinearIndepOn K (fun r : ℕ × ℕ => p r.1 r.2) (Set.Iic l ×ˢ Set.Iic m)

/-- The formula for operators `Φ n` that act like the divided powers `F^(n)` of the generator `F`,
for a generic parameter `Q`, on a tensor product of two strings, the second of length `m`. -/
def IsTensorStringAction (Q : K) (m : ℕ) (p : ℕ → ℕ → P) (Φ : ℕ → P →ₗ[K] P) : Prop :=
  ∀ n a b, Φ n (p a b) = ∑ s ∈ range (n + 1),
    (Q ^ ((s : ℤ) * (n - s : ℕ) - s * (m - 2 * b)) *
      (quantumBinomial Q (a + s) s * quantumBinomial Q (b + (n - s)) (n - s))) •
        p (a + s) (b + (n - s))

theorem isTensorStringAction_iff {Q : K} {p : ℕ → ℕ → P} {Φ : ℕ → P →ₗ[K] P} :
    IsTensorStringAction Q m p Φ ↔ ∀ n a b, Φ n (p a b) = ∑ s ∈ range (n + 1),
      (Q ^ ((s : ℤ) * (n - s : ℕ) - s * (m - 2 * b)) *
        (quantumBinomial Q (a + s) s * quantumBinomial Q (b + (n - s)) (n - s))) •
          p (a + s) (b + (n - s)) := by
  rw [IsTensorStringAction]

/-- The splitting `[n + 1] = Q^r [s] + Q^(-s) [r]` for `s + r = n + 1`, applied to a sum over the
pairs `(s, r)`. -/
private theorem sum_quantumInteger_smul (n : ℕ) (u : ℕ → ℕ → P) :
    ∑ s ∈ range (n + 1 + 1), quantumInteger Q ((n : ℤ) + 1) • u s (n + 1 - s) =
      ∑ s ∈ range (n + 1), ((Q ^ ((n - s : ℕ) : ℤ) * quantumInteger Q (s + 1 : ℕ)) •
          u (s + 1) (n - s) +
        (Q ^ (-(s : ℤ)) * quantumInteger Q (n + 1 - s : ℕ)) • u s (n + 1 - s)) := by
  have hsplit (s : ℕ) (hs : s ∈ range (n + 1 + 1)) :
      quantumInteger Q ((n : ℤ) + 1) • u s (n + 1 - s) =
        (Q ^ ((n + 1 - s : ℕ) : ℤ) * quantumInteger Q s) • u s (n + 1 - s) +
          (Q ^ (-(s : ℤ)) * quantumInteger Q (n + 1 - s : ℕ)) • u s (n + 1 - s) := by
    have hs' : s ≤ n + 1 := by simpa [Nat.lt_succ_iff] using hs
    rw [← add_smul, ← quantumInteger_add]
    congr 2
    push_cast [Nat.cast_sub hs']
    ring
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib]
  congr 1
  · rw [sum_range_succ']
    simp
  · rw [sum_range_succ]
    simp

/-- `mul_quantumDividedPower_self` for an endomorphism, applied to a vector. -/
private theorem smul_quantumDividedPower_succ_apply {n : ℕ} (hn : quantumFactorial Q (n + 1) ≠ 0)
    (z : P) :
    quantumInteger Q (n + 1) • quantumDividedPower Q F (n + 1) z =
      F (quantumDividedPower Q F n z) := by
  rw [← mul_apply_eq_comp, mul_quantumDividedPower_self F hn, LinearMap.smul_apply]

namespace IsTensorStringF

/-- The action of the divided power `F^(n)` of an operator that acts like `F` on a tensor product of
two strings, if `[n]! ≠ 0`. -/
theorem quantumDividedPower_apply (h : IsTensorStringF Q m p F) {n : ℕ}
    (hn : quantumFactorial Q n ≠ 0) (a b : ℕ) :
    quantumDividedPower Q F n (p a b) = ∑ s ∈ range (n + 1),
      (Q ^ ((s : ℤ) * (n - s : ℕ) - s * (m - 2 * b)) *
        (quantumBinomial Q (a + s) s * quantumBinomial Q (b + (n - s)) (n - s))) •
          p (a + s) (b + (n - s)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hQ0 : Q ≠ 0 := ne_zero_of_quantumFactorial_ne_zero n.succ_ne_zero hn
    have hi := quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hn
    refine (smul_right_injective P hi) ?_
    beta_reduce
    rw [smul_quantumDividedPower_succ_apply hn,
      ih (quantumFactorial_ne_zero_of_le n.le_succ hn), map_sum, smul_sum]
    let c (s r : ℕ) : K := Q ^ ((s : ℤ) * r - s * (m - 2 * b)) *
      (quantumBinomial Q (a + s) s * quantumBinomial Q (b + r) r)
    refine .trans ?_ (sum_quantumInteger_smul n fun s r => c s r • p (a + s) (b + r)).symm
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨r, rfl⟩ : ∃ r, n = s + r := Nat.exists_eq_add_of_le (by
      simpa [Nat.lt_succ_iff] using hs)
    rw [map_smul, isTensorStringF_iff.1 h, smul_add, smul_smul, smul_smul]
    simp only [show s + r - s = r by omega, show s + r + 1 - s = r + 1 by omega, smul_smul]
    congr 1
    · rw [add_assoc a s 1]
      congr 1
      have e : quantumBinomial Q (a + (s + 1)) (s + 1) * _ = _ :=
        quantumBinomial_succ_succ_mul Q (a + s) s
      have hz : Q ^ ((r : ℤ)) * Q ^ (((s + 1 : ℕ) : ℤ) * r - (s + 1 : ℕ) * (m - 2 * b)) =
          Q ^ ((s : ℤ) * r - s * (m - 2 * b)) * Q ^ (-((m : ℤ) - 2 * (b + r : ℕ))) := by
        rw [← zpow_add₀ hQ0, ← zpow_add₀ hQ0]
        congr 1
        push_cast
        ring
      simp only [c]
      push_cast at e hz ⊢
      linear_combination (-(quantumInteger Q ((s : ℤ) + 1) *
        quantumBinomial Q (a + (s + 1)) (s + 1) * quantumBinomial Q (b + r) r)) * hz -
        (Q ^ ((s : ℤ) * r - s * (m - 2 * b)) * Q ^ (-((m : ℤ) - 2 * (b + r))) *
          quantumBinomial Q (b + r) r) * e
    · rw [add_assoc b r 1]
      congr 1
      have e : quantumBinomial Q (b + (r + 1)) (r + 1) * _ = _ :=
        quantumBinomial_succ_succ_mul Q (b + r) r
      have hz : Q ^ (-(s : ℤ)) * Q ^ ((s : ℤ) * (r + 1 : ℕ) - s * (m - 2 * b)) =
          Q ^ ((s : ℤ) * r - s * (m - 2 * b)) := by
        rw [← zpow_add₀ hQ0]
        congr 1
        push_cast
        ring
      simp only [c]
      push_cast at e hz ⊢
      linear_combination (-(quantumInteger Q ((r : ℤ) + 1) *
        quantumBinomial Q (a + s) s * quantumBinomial Q (b + (r + 1)) (r + 1))) * hz -
        (Q ^ ((s : ℤ) * r - s * (m - 2 * b)) * quantumBinomial Q (a + s) s) * e

/-- For generic `Q`, the action of all divided powers of an operator that acts like `F` on a tensor
product of two strings. -/
theorem isTensorStringAction (h : IsTensorStringF Q m p F)
    (hQ : IsGenericQuantumParameter Q) :
    IsTensorStringAction Q m p (quantumDividedPower Q F) :=
  isTensorStringAction_iff.2 fun n a b =>
    h.quantumDividedPower_apply (quantumFactorial_ne_zero hQ n) a b

/-! ### The strings through the extremal vectors -/

/-- `F` on the part of `E (p a b)` that lowers the first index. -/
private theorem F_ite_left (h : IsTensorStringF Q m p F) (a b : ℕ) :
    F (if a = 0 then 0 else quantumInteger Q ((l : ℤ) - a + 1) • p (a - 1) b) =
      (Q ^ (-((m : ℤ) - 2 * b)) * quantumInteger Q a * quantumInteger Q ((l : ℤ) - a + 1)) • p a b +
        quantumInteger Q ((b : ℤ) + 1) •
          if a = 0 then 0 else quantumInteger Q ((l : ℤ) - a + 1) • p (a - 1) (b + 1) := by
  rcases a with _ | a
  · simp
  · rw [ite_eq_right a.succ_ne_zero, ite_eq_right a.succ_ne_zero, Nat.add_sub_cancel, map_smul,
      isTensorStringF_iff.1 h]
    push_cast
    module

/-- `F` on the part of `E (p a b)` that lowers the second index, up to a power of `Q`. -/
private theorem F_ite_right (h : IsTensorStringF Q m p F) (a b : ℕ) :
    F (if b = 0 then 0 else quantumInteger Q ((m : ℤ) - b + 1) • p a (b - 1)) =
      (Q ^ (-((m : ℤ) - 2 * b)) * Q ^ (-2 : ℤ) * quantumInteger Q ((a : ℤ) + 1)) •
          (if b = 0 then 0 else quantumInteger Q ((m : ℤ) - b + 1) • p (a + 1) (b - 1)) +
        (quantumInteger Q b * quantumInteger Q ((m : ℤ) - b + 1)) • p a b := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp [quantumInteger_def]
  rcases b with _ | b
  · simp
  · rw [ite_eq_right b.succ_ne_zero, ite_eq_right b.succ_ne_zero, Nat.add_sub_cancel, map_smul,
      isTensorStringF_iff.1 h, ← zpow_add₀ hQ0,
      show -((m : ℤ) - 2 * (b + 1 : ℕ)) + -2 = -((m : ℤ) - 2 * b) by push_cast; ring]
    push_cast
    module

/-- The commutator of operators that act like `E` and `F` on a tensor product of two strings. -/
theorem commutator_apply (h : IsTensorStringF Q m p F)
    (h' : IsTensorStringE Q l m p E) (a b : ℕ) :
    E (F (p a b)) = F (E (p a b)) + quantumInteger Q ((l : ℤ) + m - 2 * (a + b)) • p a b := by
  have hF := isTensorStringF_iff.1 h
  have hE := isTensorStringE_iff.1 h'
  rcases eq_or_ne Q 0 with rfl | hQ0
  · -- All quantum integers with parameter `0` are `0`, so `E` and `F` vanish on the `p a b`.
    have hz (r : ℤ) : quantumInteger (0 : K) r = 0 := by simp [quantumInteger_def]
    simp [hF, hE, hz]
  have e1 := quantumInteger_sub Q ((l : ℤ) - a) a
  have e2 := quantumInteger_sub Q ((m : ℤ) - b) b
  have e3 : quantumInteger Q ((l : ℤ) + m - 2 * (a + b)) =
      Q ^ ((l : ℤ) - 2 * a) * quantumInteger Q ((m : ℤ) - 2 * b) +
        Q ^ (-((m : ℤ) - 2 * b)) * quantumInteger Q ((l : ℤ) - 2 * a) := by
    rw [← quantumInteger_add]
    congr 1
    ring
  rw [show (l : ℤ) - a - a = l - 2 * a by ring] at e1
  rw [show (m : ℤ) - b - b = m - 2 * b by ring] at e2
  -- The parts of `E (p a b)` that lower the first and the second index, and their images.
  let x₀ : P := if a = 0 then 0 else quantumInteger Q ((l : ℤ) - a + 1) • p (a - 1) b
  let x₁ : P := if a = 0 then 0 else quantumInteger Q ((l : ℤ) - a + 1) • p (a - 1) (b + 1)
  let y₀ : P := if b = 0 then 0 else quantumInteger Q ((m : ℤ) - b + 1) • p a (b - 1)
  let y₁ : P := if b = 0 then 0 else quantumInteger Q ((m : ℤ) - b + 1) • p (a + 1) (b - 1)
  have h₁ : E (p (a + 1) b) = quantumInteger Q ((l : ℤ) - a) • p a b +
      (Q ^ ((l : ℤ) - 2 * a) * Q ^ (-2 : ℤ)) • y₁ := by
    rw [hE, ite_eq_right a.succ_ne_zero, Nat.add_sub_cancel, ← zpow_add₀ hQ0]
    congr 1
    · congr 2
      push_cast
      ring
    · rw [smul_ite, smul_zero, smul_smul]
      congr 4
      push_cast
      ring
  have h₂ : E (p a (b + 1)) = x₁ + (Q ^ ((l : ℤ) - 2 * a) * quantumInteger Q ((m : ℤ) - b)) •
      p a b := by
    rw [hE, ite_eq_right b.succ_ne_zero, Nat.add_sub_cancel]
    congr 4
    push_cast
    ring
  have h₃ : E (p a b) = x₀ + Q ^ ((l : ℤ) - 2 * a) • y₀ := by
    rw [hE, smul_ite, smul_zero, smul_smul]
  have h₄ : F x₀ = (Q ^ (-((m : ℤ) - 2 * b)) * quantumInteger Q a *
      quantumInteger Q ((l : ℤ) - a + 1)) • p a b + quantumInteger Q ((b : ℤ) + 1) • x₁ :=
    h.F_ite_left a b
  have h₅ : F y₀ = (Q ^ (-((m : ℤ) - 2 * b)) * Q ^ (-2 : ℤ) * quantumInteger Q ((a : ℤ) + 1)) • y₁ +
      (quantumInteger Q b * quantumInteger Q ((m : ℤ) - b + 1)) • p a b :=
    h.F_ite_right a b
  rw [e3, e1, e2, hF a b]
  simp only [map_add, map_smul, h₁, h₂, h₃, h₄, h₅]
  module

/-- The span of the `p a b` on the antidiagonal `a + b = c`. In the tensor product of two strings of
lengths `l` and `m` these vectors have weight `l + m - 2c`. -/
private def weightSpan (K : Type*) {P : Type*} [Field K] [AddCommGroup P] [Module K P]
    (p : ℕ → ℕ → P) (c : ℕ) : Submodule K P :=
  Submodule.span K {z | ∃ a b, a + b = c ∧ p a b = z}

private theorem mem_weightSpan {a b c : ℕ} (h : a + b = c) : p a b ∈ weightSpan K p c :=
  Submodule.subset_span ⟨a, b, h, rfl⟩

private theorem F_mem_weightSpan (h : IsTensorStringF Q m p F) {c : ℕ} {z : P}
    (hz : z ∈ weightSpan K p c) : F z ∈ weightSpan K p (c + 1) := by
  refine (Submodule.image_span_subset F _ _).2 ?_ (Set.mem_image_of_mem F hz)
  rintro _ ⟨a, b, hab, rfl⟩
  rw [isTensorStringF_iff.1 h]
  exact add_mem (Submodule.smul_mem _ _ (mem_weightSpan (by omega)))
    (Submodule.smul_mem _ _ (mem_weightSpan (by omega)))

private theorem commutator_of_mem (h : IsTensorStringF Q m p F)
    (h' : IsTensorStringE Q l m p E) {c : ℕ} {z : P}
    (hz : z ∈ weightSpan K p c) :
    E (F z) = F (E z) + quantumInteger Q ((l : ℤ) + m - 2 * c) • z := by
  refine LinearMap.eqOn_span (f := E ∘ₗ F)
    (g := F ∘ₗ E + quantumInteger Q ((l : ℤ) + m - 2 * c) • LinearMap.id) ?_ hz
  rintro _ ⟨a, b, rfl, rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    h.commutator_apply h', Nat.cast_add]

private theorem extremalVector_mem_weightSpan :
    extremalVector Q l m k p ∈ weightSpan K p k := by
  rw [extremalVector_def]
  refine sum_mem fun b hb => Submodule.smul_mem _ _ (mem_weightSpan ?_)
  have : b ≤ k := by simpa [Nat.lt_succ_iff] using hb
  omega

private theorem quantumDividedPower_mem_weightSpan (h : IsTensorStringF Q m p F) (n : ℕ) :
    quantumDividedPower Q F n (extremalVector Q l m k p) ∈ weightSpan K p (k + n) := by
  rw [quantumDividedPower_def, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (LinearMap.mapsTo_pow_add_natCast (V := weightSpan K p)
    (fun _ _ hz => h.F_mem_weightSpan hz) n k extremalVector_mem_weightSpan)

/-- The step from `E F F^(n) w_k` to `E F^(n+1) w_k`. -/
private theorem E_quantumDividedPower_succ_of {n : ℕ} (hn : quantumFactorial Q (n + 1) ≠ 0)
    {z : P} {c : K} (h : E (F (quantumDividedPower Q F n z)) =
      (quantumInteger Q ((n : ℤ) + 1) * c) • quantumDividedPower Q F n z) :
    E (quantumDividedPower Q F (n + 1) z) = c • quantumDividedPower Q F n z := by
  refine smul_right_injective P (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hn) ?_
  beta_reduce
  rw [← map_smul, smul_quantumDividedPower_succ_apply hn, h, mul_smul]

/-- `E F F^(n) w_k = [n + 1] [l + m - 2k - n] F^(n) w_k` if `[m]!` and `[n]!` are nonzero, `k ≤ l`
and `k ≤ m`. -/
private theorem E_F_quantumDividedPower (h : IsTensorStringF Q m p F)
    (h' : IsTensorStringE Q l m p E) (hm : quantumFactorial Q m ≠ 0)
    (hkl : k ≤ l) (hkm : k ≤ m) {n : ℕ} (hn : quantumFactorial Q n ≠ 0) :
    E (F (quantumDividedPower Q F n (extremalVector Q l m k p))) =
      (quantumInteger Q ((n : ℤ) + 1) * quantumInteger Q ((l : ℤ) + m - 2 * k - n)) •
        quantumDividedPower Q F n (extremalVector Q l m k p) := by
  have e := quantumInteger_sub Q ((l : ℤ) + m - 2 * k - n) n
  rw [show (l : ℤ) + m - 2 * k - n - n = l + m - 2 * (k + n : ℕ) by push_cast; ring] at e
  rw [h.commutator_of_mem h' (h.quantumDividedPower_mem_weightSpan n), e]
  induction n with
  | zero =>
    rw [quantumDividedPower_zero, one_apply_eq_self, h'.apply_extremalVector hm hkl hkm]
    simp only [map_zero, Nat.cast_zero, quantumInteger_zero, mul_zero, sub_zero, zero_add]
    rw [mul_comm]
  | succ n ih =>
    have hn' := quantumFactorial_ne_zero_of_le n.le_succ hn
    have e' := quantumInteger_sub Q ((l : ℤ) + m - 2 * k - n) n
    rw [show (l : ℤ) + m - 2 * k - n - n = l + m - 2 * (k + n : ℕ) by push_cast; ring] at e'
    have ih' := ih hn' e'
    rw [← e', ← h.commutator_of_mem h' (h.quantumDividedPower_mem_weightSpan n)] at ih'
    rw [E_quantumDividedPower_succ_of hn ih', map_smul, ← smul_quantumDividedPower_succ_apply hn,
      smul_smul, ← add_smul]
    congr 1
    push_cast
    rw [show (l : ℤ) + m - 2 * k - (n + 1) + 1 = l + m - 2 * k - n by ring]
    ring

/-- `E F^(n+1) w_k = [l + m - 2k - n] F^(n) w_k` if `[m]!` and `[n + 1]!` are nonzero, `k ≤ l` and
`k ≤ m`. -/
theorem E_quantumDividedPower_succ (h : IsTensorStringF Q m p F)
    (h' : IsTensorStringE Q l m p E) (hm : quantumFactorial Q m ≠ 0)
    (hkl : k ≤ l) (hkm : k ≤ m) {n : ℕ} (hn : quantumFactorial Q (n + 1) ≠ 0) :
    E (quantumDividedPower Q F (n + 1) (extremalVector Q l m k p)) =
      quantumInteger Q ((l : ℤ) + m - 2 * k - n) •
        quantumDividedPower Q F n (extremalVector Q l m k p) :=
  E_quantumDividedPower_succ_of hn
    (h.E_F_quantumDividedPower h' hm hkl hkm (quantumFactorial_ne_zero_of_le n.le_succ hn))

/-- `E^(j) F^(i+j) w_k = [l + m - 2k - i choose j] F^(i) w_k` for `i ≤ l + m - 2k`, if `[m]!` and
`[i + j]!` are nonzero, `k ≤ l` and `k ≤ m`. For `i + j > l + m - 2k` both sides are zero. -/
theorem quantumDividedPower_E_quantumDividedPower (h : IsTensorStringF Q m p F)
    (h' : IsTensorStringE Q l m p E) (hm : quantumFactorial Q m ≠ 0)
    (hkl : k ≤ l) (hkm : k ≤ m) {i j : ℕ} (hij : quantumFactorial Q (i + j) ≠ 0)
    (hi : i + 2 * k ≤ l + m) :
    quantumDividedPower Q E j (quantumDividedPower Q F (i + j) (extremalVector Q l m k p)) =
      quantumBinomial Q (l + m - 2 * k - i) j •
        quantumDividedPower Q F i (extremalVector Q l m k p) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : quantumFactorial Q (j + 1) ≠ 0 := quantumFactorial_ne_zero_of_le (by omega) hij
    refine smul_right_injective P (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hj) ?_
    beta_reduce
    -- `[j + 1] E^(j+1) = E^(j) E`, and `E` maps `F^(i+j+1) w_k` to a multiple of `F^(i+j) w_k`.
    rw [← LinearMap.smul_apply, ← quantumDividedPower_mul_self E hj, mul_apply_eq_comp, ← add_assoc,
      h.E_quantumDividedPower_succ h' hm hkl hkm (n := i + j) hij, map_smul,
      ih (quantumFactorial_ne_zero_of_le (by omega) hij), smul_smul, smul_smul,
      mul_comm (quantumInteger Q ((j : ℤ) + 1)), quantumBinomial_succ_right_eq,
      mul_comm]
    congr 3
    omega

/-- If `F` kills `∑_(b ≤ k) d_b p (k - b) b`, the vectors `p (k + 1 - b) b` with `b ≤ k + 1` are
independent and `[k + 1]! ≠ 0`, then all `d_b` with `b ≤ k` are zero. -/
private theorem eq_zero_of_apply_sum_eq_zero (h : IsTensorStringF Q m p F)
    (hk : quantumFactorial Q (k + 1) ≠ 0)
    (hp : LinearIndepOn K (fun b => p (k + 1 - b) b) (range (k + 1 + 1) : Set ℕ)) {d : ℕ → K}
    (hd : F (∑ b ∈ range (k + 1), d b • p (k - b) b) = 0) {b : ℕ} (hb : b ≤ k) : d b = 0 := by
  have hQ0 : Q ≠ 0 := ne_zero_of_quantumFactorial_ne_zero k.succ_ne_zero hk
  -- The coefficients shifted by one, so that `d' 0 = 0`.
  let d' (b : ℕ) : K := if b = 0 then 0 else d (b - 1)
  let β (b : ℕ) : K := Q ^ (-((m : ℤ) - 2 * b)) * quantumInteger Q ((k : ℤ) - b + 1)
  have hsum : ∑ b ∈ range (k + 1 + 1), (d' b * quantumInteger Q b + d' (b + 1) * β b) •
      p (k + 1 - b) b = 0 := by
    rw [← hd, map_sum]
    simp only [add_smul, sum_add_distrib, map_smul, isTensorStringF_iff.1 h, smul_add]
    rw [add_comm, sum_range_succ (fun b => (d' (b + 1) * β b) • p (k + 1 - b) b),
      sum_range_succ' (fun b => (d' b * quantumInteger Q b) • p (k + 1 - b) b)]
    have h0 : β (k + 1) = 0 := by
      simp only [β]
      rw [show (k : ℤ) - (k + 1 : ℕ) + 1 = 0 by push_cast; ring, quantumInteger_zero, mul_zero]
    rw [h0, mul_zero, zero_smul, add_zero, Nat.cast_zero, quantumInteger_zero, mul_zero, zero_smul,
      add_zero]
    congr 1 <;> refine sum_congr rfl fun b hb => ?_
    · have hb' := mem_range.1 hb
      simp only [d', β, ite_eq_right b.succ_ne_zero, Nat.add_sub_cancel, smul_smul]
      rw [show k - b + 1 = k + 1 - b by omega, Nat.cast_sub (by omega : b ≤ k)]
    · simp only [d', ite_eq_right b.succ_ne_zero, Nat.add_sub_cancel, smul_smul,
        Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one]
  have hc := linearIndepOn_finset_iff.1 hp _ hsum
  have hp' := hp.mono (coe_subset.2 (range_subset_range.2 (k + 1).le_succ))
  have hz : d' (b + 1) = 0 :=
    hp'.eq_zero_of_sum_range_smul_eq_zero
      (sum_eq_zero fun i hi => by
        rw [hc i (mem_range.2 ((mem_range.1 hi).trans (k + 1).lt_succ_self)), zero_smul])
      (ite_eq_left rfl)
      (fun i hi => mul_ne_zero (zpow_ne_zero _ hQ0)
        (quantumInteger_ne_zero_of_quantumFactorial_ne_zero hk (by omega) (by omega)))
      (Nat.succ_le_succ hb)
  simpa [d'] using hz

end IsTensorStringF

/-! ### Tensor ladders -/

/-- The action of `E` on the flipped family is that of `F` on a ladder of lengths `m`, `l`. -/
theorem IsTensorStringE.isTensorStringF_flipLadder (h : IsTensorStringE Q l m p E) :
    IsTensorStringF Q l (flipLadder l m p) E := by
  refine isTensorStringF_iff.2 fun a b => ?_
  by_cases hab : a ≤ m ∧ b ≤ l
  · obtain ⟨ha, hb⟩ := hab
    rw [flipLadder_of_le ha hb, isTensorStringE_iff.1 h, add_comm]
    congr 1
    · rcases ha.eq_or_lt with rfl | ha'
      · rw [ite_eq_left (Nat.sub_self a), flipLadder_eq_zero (by omega), smul_zero]
      · rw [ite_eq_right (by omega), flipLadder_of_le ha' hb,
          show m - a - 1 = m - (a + 1) by omega]
        congr 2
        · congr 1
          push_cast [Nat.cast_sub hb]
          ring
        · congr 1
          push_cast [Nat.cast_sub ha]
          ring
    · rcases hb.eq_or_lt with rfl | hb'
      · rw [ite_eq_left (Nat.sub_self b), flipLadder_eq_zero (by omega), smul_zero]
      · rw [ite_eq_right (by omega), flipLadder_of_le ha hb',
          show l - b - 1 = l - (b + 1) by omega]
        congr 2
        push_cast [Nat.cast_sub hb]
        ring
  · rw [flipLadder_eq_zero (by omega), flipLadder_eq_zero (by omega),
      flipLadder_eq_zero (by omega), map_zero, smul_zero, smul_zero, add_zero]

/-- If `p a b = 0` for `a > l` or `b > m`, then the action of `F` on the flipped family is that of
`E` on a ladder of lengths `m`, `l`. -/
theorem IsTensorStringF.isTensorStringE_flipLadder (h : IsTensorStringF Q m p F)
    (hp : ∀ a b, l < a ∨ m < b → p a b = 0) :
    IsTensorStringE Q m l (flipLadder l m p) F := by
  refine isTensorStringE_iff.2 fun a b => ?_
  by_cases hab : a ≤ m ∧ b ≤ l
  · obtain ⟨ha, hb⟩ := hab
    rw [flipLadder_of_le ha hb, isTensorStringF_iff.1 h, add_comm]
    congr 1
    · rcases Nat.eq_zero_or_pos a with rfl | ha'
      · rw [ite_eq_left rfl, hp _ _ (by omega), smul_zero]
      · rw [ite_eq_right (by omega), flipLadder_of_le (by omega) hb,
          show m - (a - 1) = m - a + 1 by omega]
        congr 2
        push_cast [Nat.cast_sub ha]
        ring
    · rcases Nat.eq_zero_or_pos b with rfl | hb'
      · rw [ite_eq_left rfl, hp _ _ (by omega), smul_zero]
      · rw [ite_eq_right (by omega), flipLadder_of_le ha (by omega),
          show l - (b - 1) = l - b + 1 by omega]
        congr 2
        · congr 1
          push_cast [Nat.cast_sub ha]
          ring
        · congr 1
          push_cast [Nat.cast_sub hb]
          ring
  · rw [flipLadder_eq_zero (by omega), map_zero]
    have h1 : (if a = 0 then (0 : P) else quantumInteger Q ((m : ℤ) - a + 1) •
        flipLadder l m p (a - 1) b) = 0 := by
      split_ifs with h0
      · rfl
      · by_cases ha : a = m + 1
        · rw [ha, show (m : ℤ) - (m + 1 : ℕ) + 1 = 0 by push_cast; ring, quantumInteger_zero,
            zero_smul]
        · rw [flipLadder_eq_zero (by omega), smul_zero]
    have h2 : (if b = 0 then (0 : P) else (Q ^ ((m : ℤ) - 2 * a) *
        quantumInteger Q ((l : ℤ) - b + 1)) • flipLadder l m p a (b - 1)) = 0 := by
      split_ifs with h0
      · rfl
      · by_cases hb : b = l + 1
        · rw [hb, show (l : ℤ) - (l + 1 : ℕ) + 1 = 0 by push_cast; ring, quantumInteger_zero,
            mul_zero, zero_smul]
        · rw [flipLadder_eq_zero (by omega), smul_zero]
    rw [h1, h2, add_zero]

/-- Let `p a b = 0` for `a > l` or `b > m`, and let `k ≤ l + m`. Then every linear combination of
the `p a b` with `a + b = l + m - k` is a linear combination of the vectors of the flipped family on
the antidiagonal of index `k`. -/
private theorem exists_sum_of_mem (hp : ∀ a b, l < a ∨ m < b → p a b = 0) (hk : k ≤ l + m) {z : P}
    (hz : z ∈ IsTensorStringF.weightSpan K p (l + m - k)) :
    ∃ d : ℕ → K, z = ∑ b ∈ range (k + 1), d b • flipLadder l m p (k - b) b := by
  have hz' : z ∈ Submodule.span K
      ((fun b => flipLadder l m p (k - b) b) '' (range (k + 1) : Set ℕ)) := by
    refine Submodule.span_le.2 ?_ hz
    rintro _ ⟨a, b, hab, rfl⟩
    by_cases h' : l < a ∨ m < b
    · rw [hp _ _ h']
      exact zero_mem _
    · refine Submodule.subset_span ⟨l - a, mem_coe.2 (mem_range.2 (by omega)), ?_⟩
      beta_reduce
      rw [flipLadder_of_le (by omega) (by omega)]
      congr 1 <;> omega
  obtain ⟨d, hd⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).1 hz'
  exact ⟨d, hd.symm⟩

/-- The flipped family of an independent family is independent. -/
private theorem linearIndepOn_flipLadder
    (hli : LinearIndepOn K (fun r : ℕ × ℕ => p r.1 r.2) (Set.Iic l ×ˢ Set.Iic m)) :
    LinearIndepOn K (fun r : ℕ × ℕ => flipLadder l m p r.1 r.2) (Set.Iic m ×ˢ Set.Iic l) := by
  have h : LinearIndepOn K (fun r : ℕ × ℕ => p (l - r.2) (m - r.1)) (Set.Iic m ×ˢ Set.Iic l) := by
    refine (hli.mono ?_).comp_of_image (f := fun r : ℕ × ℕ => (l - r.2, m - r.1)) ?_
    · rintro _ ⟨r, -, rfl⟩
      simp
    · intro r hr r' hr' hrr
      simp only [Set.mem_prod, Set.mem_Iic, Prod.mk.injEq] at hr hr' hrr
      exact Prod.ext (by omega) (by omega)
  exact h.congr fun r hr => (flipLadder_of_le hr.1 hr.2).symm

namespace IsTensorLadder

/-- **The symmetry of tensor ladders**: read from the last vector, a tensor ladder for `F`, `E` is
one for `E`, `F`. -/
theorem flip (h : IsTensorLadder Q l m p F E) : IsTensorLadder Q m l (flipLadder l m p) E F where
  isTensorStringF := h.isTensorStringE.isTensorStringF_flipLadder
  isTensorStringE := h.isTensorStringF.isTensorStringE_flipLadder h.eq_zero
  eq_zero _ _ hab := flipLadder_eq_zero hab
  linearIndepOn := linearIndepOn_flipLadder h.linearIndepOn

/-- The vectors of a tensor ladder on a part of an antidiagonal inside the rectangle `a ≤ l`,
`b ≤ m` are independent. -/
private theorem linearIndepOn_antidiagonal (h : IsTensorLadder Q l m p F E) {c n : ℕ}
    (hn : ∀ b < n, c - b ≤ l ∧ b ≤ m) :
    LinearIndepOn K (fun b => p (c - b) b) (range n : Set ℕ) := by
  refine (h.linearIndepOn.mono ?_).comp_of_image (f := fun b => (c - b, b))
    fun b _ c _ hbc => congrArg Prod.snd hbc
  rintro _ ⟨b, hb, rfl⟩
  exact hn b (mem_range.1 (mem_coe.1 hb))

/-- `F` kills the last vector `F^(N) w_k`, `N = l + m - 2k`, of the string through `w_k`, if `[m]!`
and `[N]!` are nonzero, `k ≤ l` and `k ≤ m`. -/
private theorem apply_quantumDividedPower_eq_zero (h : IsTensorLadder Q l m p F E)
    (hm : quantumFactorial Q m ≠ 0) (hkl : k ≤ l) (hkm : k ≤ m)
    (hN : quantumFactorial Q (m - k + (l - k)) ≠ 0) :
    F (quantumDividedPower Q F (m - k + (l - k)) (extremalVector Q l m k p)) = 0 := by
  have hz := h.isTensorStringF.F_mem_weightSpan
    (h.isTensorStringF.quantumDividedPower_mem_weightSpan (l := l) (k := k) (m - k + (l - k)))
  have hE := h.isTensorStringF.E_F_quantumDividedPower h.isTensorStringE hm hkl hkm hN
  rw [show (l : ℤ) + m - 2 * k - (m - k + (l - k) : ℕ) = 0 by omega, quantumInteger_zero, mul_zero,
    zero_smul] at hE
  rw [show k + (m - k + (l - k)) + 1 = l + m + 1 - k by omega] at hz
  rcases k with _ | k
  · -- All `p a b` with `a + b = l + m + 1` are zero.
    refine (Submodule.mem_bot K).1 (Submodule.span_le.2 ?_ hz)
    rintro _ ⟨_, _, hab, rfl⟩
    exact h.eq_zero _ _ (by omega)
  · -- `E` kills the vector, and is injective on this side of the middle antidiagonal.
    rw [show l + m + 1 - (k + 1) = l + m - k by omega] at hz
    obtain ⟨d, hd⟩ := exists_sum_of_mem h.eq_zero (by omega) hz
    rw [hd] at hE ⊢
    refine sum_eq_zero fun b hb => ?_
    rw [h.flip.isTensorStringF.eq_zero_of_apply_sum_eq_zero (quantumFactorial_ne_zero_of_le hkm hm)
      (h.flip.linearIndepOn_antidiagonal fun b hb => by omega) hE
      (Nat.lt_succ_iff.1 (mem_range.1 hb)), zero_smul]

/-- `IsTensorStringF.exists_quantumDividedPower_extremalVector_eq_smul` for a tensor ladder. -/
private theorem exists_quantumDividedPower_extremalVector_eq_smul (h : IsTensorLadder Q l m p F E)
    (hl : quantumFactorial Q l ≠ 0) (hm : quantumFactorial Q m ≠ 0) (hkl : k ≤ l) (hkm : k ≤ m)
    (hN : quantumFactorial Q (m - k + (l - k)) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ quantumDividedPower Q F (m - k + (l - k)) (extremalVector Q l m k p) =
      c • extremalVector Q m l k (flipLadder l m p) := by
  have hz :=
    h.isTensorStringF.quantumDividedPower_mem_weightSpan (l := l) (k := k) (m - k + (l - k))
  rw [show k + (m - k + (l - k)) = l + m - k by omega] at hz
  obtain ⟨d, hd⟩ := exists_sum_of_mem h.eq_zero (by omega) hz
  have hli : LinearIndepOn K (fun b => flipLadder l m p (k - b - 1) b) (range k : Set ℕ) := by
    simpa only [Nat.sub_right_comm] using
      h.flip.linearIndepOn_antidiagonal (c := k - 1) (n := k) fun b hb => by omega
  have hc : quantumDividedPower Q F (m - k + (l - k)) (extremalVector Q l m k p) =
      d 0 • extremalVector Q m l k (flipLadder l m p) := by
    rw [hd]
    refine h.flip.isTensorStringE.eq_smul_extremalVector hl hkm hkl hli d ?_
    rw [← hd, h.apply_quantumDividedPower_eq_zero hm hkl hkm hN]
  refine ⟨d 0, fun h0 => ?_, hc⟩
  -- `E^(N)` maps the last vector back to `w_k`, which is not zero.
  have h1 := h.isTensorStringF.quantumDividedPower_E_quantumDividedPower h.isTensorStringE hm hkl
    hkm (i := 0) (j := m - k + (l - k)) (by rwa [zero_add]) (by omega)
  rw [zero_add, hc, h0, zero_smul, map_zero, quantumDividedPower_zero, one_apply_eq_self,
    show l + m - 2 * k - 0 = m - k + (l - k) by omega, quantumBinomial_self, one_smul] at h1
  exact h.linearIndepOn.extremalVector_ne_zero_of_le hkl h1.symm

end IsTensorLadder

/-- An operator with the action of `F` on a family that is independent for `a ≤ l` and `b ≤ m` and
zero otherwise. -/
private theorem exists_isTensorStringF (Q : K)
    (hp : ∀ a b, l < a ∨ m < b → p a b = 0)
    (hli : LinearIndepOn K (fun r : ℕ × ℕ => p r.1 r.2) (Set.Iic l ×ˢ Set.Iic m)) :
    ∃ F : Module.End K P, IsTensorStringF Q m p F := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.1 hli)
  let u (r : (Set.Iic l ×ˢ Set.Iic m : Set (ℕ × ℕ))) : P :=
    (Q ^ (-((m : ℤ) - 2 * r.val.2)) * quantumInteger Q ((r.val.1 : ℤ) + 1)) •
      p (r.val.1 + 1) r.val.2 + quantumInteger Q ((r.val.2 : ℤ) + 1) • p r.val.1 (r.val.2 + 1)
  refine ⟨Finsupp.linearCombination K u ∘ₗ g, isTensorStringF_iff.2 fun a b => ?_⟩
  by_cases hab : a ≤ l ∧ b ≤ m
  · have h1 := LinearMap.congr_fun hg (Finsupp.single ⟨(a, b), hab⟩ 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] at h1
    rw [LinearMap.comp_apply, h1, Finsupp.linearCombination_single, one_smul]
  · rw [hp a b (by omega), hp (a + 1) b (by omega), hp a (b + 1) (by omega), map_zero, smul_zero,
      smul_zero, add_zero]

/-- Every family that is independent for `a ≤ l` and `b ≤ m` and zero otherwise is a tensor ladder
for some operators `F` and `E`, whatever the parameter `Q` is. -/
theorem exists_isTensorLadder (Q : K) (hp : ∀ a b, l < a ∨ m < b → p a b = 0)
    (hli : LinearIndepOn K (fun r : ℕ × ℕ => p r.1 r.2) (Set.Iic l ×ˢ Set.Iic m)) :
    ∃ F E : Module.End K P, IsTensorLadder Q l m p F E := by
  obtain ⟨F, hF⟩ := exists_isTensorStringF Q hp hli
  have hflip : LinearIndepOn K (fun r : ℕ × ℕ => flipLadder l m p r.1 r.2)
      (Set.Iic m ×ˢ Set.Iic l) := linearIndepOn_flipLadder hli
  obtain ⟨E, hE⟩ := exists_isTensorStringF Q (fun _ _ => flipLadder_eq_zero) hflip
  have hE' := hE.isTensorStringE_flipLadder fun _ _ => flipLadder_eq_zero
  rw [flipLadder_flipLadder hp] at hE'
  exact ⟨F, E, hF, hE', hp, hli⟩

namespace IsTensorStringF

/-- A family with the action of `F` that is zero for `a > l` or `b > m` is the image of a tensor
ladder `e`, in the free vector space on the pairs `(a, b)` with `a ≤ l` and `b ≤ m`, under a linear
map `φ` that commutes with the divided powers. -/
private theorem exists_isTensorLadder_map_eq (h : IsTensorStringF Q m p F)
    (hp : ∀ a b, l < a ∨ m < b → p a b = 0) :
    ∃ (e : ℕ → ℕ → (Set.Iic l ×ˢ Set.Iic m : Set (ℕ × ℕ)) →₀ K) (F₀ E₀ : Module.End K _)
      (φ : _ →ₗ[K] P), IsTensorLadder Q l m e F₀ E₀ ∧ (∀ a b, φ (e a b) = p a b) ∧
        ∀ n z, quantumDividedPower Q F n (φ z) = φ (quantumDividedPower Q F₀ n z) := by
  classical
  let s : Set (ℕ × ℕ) := Set.Iic l ×ˢ Set.Iic m
  let e (a b : ℕ) : s →₀ K := if hab : (a, b) ∈ s then Finsupp.single ⟨(a, b), hab⟩ 1 else 0
  have he (r : s) : e r.val.1 r.val.2 = Finsupp.single r 1 := dite_eq_left r.property
  have he0 (a b : ℕ) (hab : l < a ∨ m < b) : e a b = 0 := dite_eq_right fun h0 => by
    simp only [s, Set.mem_prod, Set.mem_Iic] at h0
    omega
  obtain ⟨F₀, E₀, h₀⟩ := exists_isTensorLadder Q he0
    (by
      have h1 := Finsupp.linearIndependent_single_one K s
      simp only [← he] at h1
      exact h1)
  let φ : (s →₀ K) →ₗ[K] P := Finsupp.linearCombination K fun r => p r.val.1 r.val.2
  have hφ (a b : ℕ) : φ (e a b) = p a b := by
    by_cases hab : l < a ∨ m < b
    · rw [he0 a b hab, hp a b hab, map_zero]
    · have hs : (a, b) ∈ s := ⟨by simpa using fun h1 => hab (.inl h1), by
        simpa using fun h1 => hab (.inr h1)⟩
      rw [he ⟨(a, b), hs⟩, Finsupp.linearCombination_single, one_smul]
  have hF : F ∘ₗ φ = φ ∘ₗ F₀ := by
    refine Finsupp.lhom_ext' fun r => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ← he, hφ,
      isTensorStringF_iff.1 h, isTensorStringF_iff.1 h₀.isTensorStringF, map_add, map_smul]
  refine ⟨e, F₀, E₀, φ, h₀, hφ, fun n z => ?_⟩
  exact (φ.map_quantumDividedPower_smul (x := F₀) (x' := F)
    (fun z => (LinearMap.congr_fun hF z).symm) Q n z).symm

/-- Let `[m]! ≠ 0`, `k ≤ l` and `k ≤ m`, and let `p a b = 0` if `a > l` or `b > m`. Then
`F^(n) w_k = 0` for `n > l + m - 2k`. -/
theorem quantumDividedPower_extremalVector_eq_zero
    (h : IsTensorStringF Q m p F) (hp : ∀ a b, l < a ∨ m < b → p a b = 0)
    (hm : quantumFactorial Q m ≠ 0) (hkl : k ≤ l) (hkm : k ≤ m) {n : ℕ}
    (hn : l + m < n + 2 * k) : quantumDividedPower Q F n (extremalVector Q l m k p) = 0 := by
  obtain ⟨e, F₀, E₀, φ, h₀, hφ, hF⟩ := h.exists_isTensorLadder_map_eq hp
  have hw : extremalVector Q l m k p = φ (extremalVector Q l m k e) := by
    simp only [← LinearMap.extremalVector_map, hφ]
  rw [hw, hF]
  by_cases hn0 : quantumFactorial Q n = 0
  · rw [quantumDividedPower_def, hn0, inv_zero, zero_smul, LinearMap.zero_apply, map_zero]
  -- The first power after the end of the string kills the extremal vector of the free ladder.
  have hN : quantumFactorial Q (m - k + (l - k)) ≠ 0 :=
    quantumFactorial_ne_zero_of_le (by omega) hn0
  have hlast : F₀ ^ (m - k + (l - k) + 1) • extremalVector Q l m k e = 0 := by
    rw [pow_succ', mul_smul, ← quantumFactorial_smul_quantumDividedPower hN F₀, smul_assoc,
      smul_comm, Module.End.smul_def, Module.End.smul_def,
      h₀.apply_quantumDividedPower_eq_zero hm hkl hkm hN, smul_zero]
  exact (congrArg φ (quantumDividedPower_smul_eq_zero_of_le hlast (by omega) Q)).trans (map_zero φ)

/-- Let `p a b = 0` if `a > l` or `b > m`, let `k ≤ l` and `k ≤ m`, and let `[l]!`, `[m]!` and
`[l + m - 2k]!` be nonzero. Then the last vector `F^(l+m-2k) w_k` of the string through `w_k` is `c`
times the extremal vector of the flipped family, with a scalar `c ≠ 0`. Both vectors can be zero if
the `p a b` are dependent. -/
theorem exists_quantumDividedPower_extremalVector_eq_smul (h : IsTensorStringF Q m p F)
    (hp : ∀ a b, l < a ∨ m < b → p a b = 0) (hl : quantumFactorial Q l ≠ 0)
    (hm : quantumFactorial Q m ≠ 0) (hkl : k ≤ l) (hkm : k ≤ m)
    (hN : quantumFactorial Q (m - k + (l - k)) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ quantumDividedPower Q F (m - k + (l - k)) (extremalVector Q l m k p) =
      c • extremalVector Q m l k (flipLadder l m p) := by
  obtain ⟨e, F₀, E₀, φ, h₀, hφ, hF⟩ := h.exists_isTensorLadder_map_eq hp
  obtain ⟨c, hc, hw⟩ := h₀.exists_quantumDividedPower_extremalVector_eq_smul hl hm hkl hkm hN
  have hw₁ : extremalVector Q l m k p = φ (extremalVector Q l m k e) := by
    simp only [← LinearMap.extremalVector_map, hφ]
  have hw₂ : extremalVector Q m l k (flipLadder l m p) =
      φ (extremalVector Q m l k (flipLadder l m e)) := by
    simp only [← LinearMap.extremalVector_map, ← LinearMap.flipLadder_map, hφ]
  exact ⟨c, hc, by rw [hw₁, hF, hw, map_smul, hw₂]⟩

end IsTensorStringF

end TauCeti
