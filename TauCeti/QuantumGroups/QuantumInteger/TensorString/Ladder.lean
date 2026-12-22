/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.TensorString.Extremal

/-!
# Tensor products of two strings

A *tensor ladder* is a family of vectors `p a b`, independent for `a ≤ l` and `b ≤ m` and zero
otherwise, with operators `F` and `E` that act on it like the generators of quantum `sl₂` on the
products of the vectors of two strings of lengths `l` and `m`:

* `F (p a b) = Q^(-(m - 2b)) [a + 1] p (a + 1) b + [b + 1] p a (b + 1)`,
* `E (p a b) = [l - a + 1] p (a - 1) b + Q^(l - 2a) [m - b + 1] p a (b - 1)`.

This file computes the strings `F^(n) w_k` through the extremal vectors `w_k`, for `k ≤ l`, `k ≤ m`:
`E` sends `F^(n+1) w_k` to `[l + m - 2k - n] F^(n) w_k`, and `F^(n) w_k = 0` for `n > l + m - 2k`.

The definition is symmetric: `p (l - b) (m - a)` is a tensor ladder for `E`, `F` and the lengths
`m`, `l`. The last vector of the string through `w_k` is a nonzero multiple of the extremal vector
of that ladder.

There are two applications. Lusztig's generators act on `F^(a) x ⊗ F^(b) y` as a tensor ladder with
`Q = q`, and Kashiwara's generators act on `f^(b) x ⊗ f^(a) y` as a tensor ladder with `Q = q⁻¹`.

## Main definitions

* `TauCeti.IsTensorLadder`: tensor ladders.
* `TauCeti.flipLadder`: the family `p (l - b) (m - a)`.

## Main results

* `TauCeti.IsTensorLadder.isTensorStringAction`: the action of the divided powers of `F`.
* `TauCeti.IsTensorLadder.flip`: the symmetry.
* `TauCeti.IsTensorLadder.E_dividedPower_succ`,
  `TauCeti.IsTensorLadder.dividedPower_extremalVector_eq_zero`: the strings through the extremal
  vectors.
* `TauCeti.IsTensorLadder.dividedPower_E_dividedPower`: the divided powers of `E` on the last vector
  of such a string.
* `TauCeti.IsTensorLadder.exists_eq_smul`: the last vector is a nonzero multiple of an extremal
  vector of the flipped ladder.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.3.
* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §17.1.
-/

public section

open Finset

namespace TauCeti

variable {K P : Type*} [Field K] [AddCommGroup P] [Module K P] {Q : K} {l m k : ℕ}
  {p : ℕ → ℕ → P} {F E : Module.End K P}

/-- A **tensor ladder** of lengths `l` and `m` with parameter `Q`: vectors `p a b`, independent for
`a ≤ l` and `b ≤ m` and zero otherwise, on which `F` and `E` act like the generators of quantum
`sl₂` on the products of the vectors of two strings. -/
structure IsTensorLadder (Q : K) (l m : ℕ) (p : ℕ → ℕ → P) (F E : Module.End K P) : Prop where
  F_apply : ∀ a b, F (p a b) =
    (Q ^ (-((m : ℤ) - 2 * b)) * quantumInteger Q ((a : ℤ) + 1)) • p (a + 1) b +
      quantumInteger Q ((b : ℤ) + 1) • p a (b + 1)
  lowering : IsTensorStringLowering Q l m p E
  eq_zero : ∀ a b, l < a ∨ m < b → p a b = 0
  linearIndepOn : LinearIndepOn K (fun r : ℕ × ℕ => p r.1 r.2) (Set.Iic l ×ˢ Set.Iic m)

/-- The action of the divided powers of the generator `F` on a tensor product of two strings,
the second of length `m`. -/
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

/-- The family `p` read from its last vector `p l m`, with the two indices exchanged. -/
def flipLadder (l m : ℕ) (p : ℕ → ℕ → P) (a b : ℕ) : P :=
  if a ≤ m ∧ b ≤ l then p (l - b) (m - a) else 0

omit [Module K P] in
theorem flipLadder_of_le {a b : ℕ} (ha : a ≤ m) (hb : b ≤ l) :
    flipLadder l m p a b = p (l - b) (m - a) := by
  rw [flipLadder, ite_eq_left ⟨ha, hb⟩]

omit [Module K P] in
theorem flipLadder_eq_zero {a b : ℕ} (h : m < a ∨ l < b) : flipLadder l m p a b = 0 := by
  rw [flipLadder, ite_eq_right (by omega)]

/-- `mul_quantumDividedPower_self`, applied to a vector. -/
private theorem smul_quantumDividedPower_succ_apply (hQ : IsGenericQuantumParameter Q) (n : ℕ)
    (x : P) : quantumInteger Q ((n : ℤ) + 1) • quantumDividedPower Q F (n + 1) x =
      F (quantumDividedPower Q F n x) := by
  rw [← mul_apply_eq_comp, mul_quantumDividedPower_self F (quantumFactorial_ne_zero hQ _),
    LinearMap.smul_apply]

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

namespace IsTensorLadder

/-- The divided powers of `F` on a tensor ladder. -/
theorem isTensorStringAction (h : IsTensorLadder Q l m p F E) (hQ : IsGenericQuantumParameter Q) :
    IsTensorStringAction Q m p (quantumDividedPower Q F) := by
  have hQ0 := hQ.ne_zero
  refine isTensorStringAction_iff.2 fun n a b => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : quantumInteger Q ((n : ℤ) + 1) ≠ 0 := quantumInteger_ne_zero hQ (by omega)
    refine (smul_right_injective P hi) ?_
    beta_reduce
    rw [smul_quantumDividedPower_succ_apply hQ, ih, map_sum, smul_sum]
    let c (s r : ℕ) : K := Q ^ ((s : ℤ) * r - s * (m - 2 * b)) *
      (quantumBinomial Q (a + s) s * quantumBinomial Q (b + r) r)
    refine Eq.trans ?_
      (sum_quantumInteger_smul n fun s r => c s r • p (a + s) (b + r)).symm
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨r, rfl⟩ : ∃ r, n = s + r := Nat.exists_eq_add_of_le (by
      simpa [Nat.lt_succ_iff] using hs)
    rw [map_smul, h.F_apply, smul_add, smul_smul, smul_smul]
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

/-- The action of `E` on the flipped ladder is that of `F` on a ladder of lengths `m`, `l`. -/
private theorem apply_flipLadder (h : IsTensorLadder Q l m p F E) (a b : ℕ) :
    E (flipLadder l m p a b) =
      (Q ^ (-((l : ℤ) - 2 * b)) * quantumInteger Q ((a : ℤ) + 1)) • flipLadder l m p (a + 1) b +
        quantumInteger Q ((b : ℤ) + 1) • flipLadder l m p a (b + 1) := by
  by_cases hab : a ≤ m ∧ b ≤ l
  · obtain ⟨ha, hb⟩ := hab
    rw [flipLadder_of_le ha hb, isTensorStringLowering_iff.1 h.lowering, add_comm]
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

/-- The action of `F` on the flipped ladder is that of `E` on a ladder of lengths `m`, `l`. -/
private theorem isTensorStringLowering_flipLadder (h : IsTensorLadder Q l m p F E) :
    IsTensorStringLowering Q m l (flipLadder l m p) F := by
  refine isTensorStringLowering_iff.2 fun a b => ?_
  by_cases hab : a ≤ m ∧ b ≤ l
  · obtain ⟨ha, hb⟩ := hab
    rw [flipLadder_of_le ha hb, h.F_apply, add_comm]
    congr 1
    · rcases Nat.eq_zero_or_pos a with rfl | ha'
      · rw [ite_eq_left rfl, h.eq_zero _ _ (by omega), smul_zero]
      · rw [ite_eq_right (by omega), flipLadder_of_le (by omega) hb,
          show m - (a - 1) = m - a + 1 by omega]
        congr 2
        push_cast [Nat.cast_sub ha]
        ring
    · rcases Nat.eq_zero_or_pos b with rfl | hb'
      · rw [ite_eq_left rfl, h.eq_zero _ _ (by omega), smul_zero]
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

/-- **The symmetry of tensor ladders**: read from the last vector, a tensor ladder for `F`, `E` is
one for `E`, `F`. -/
theorem flip (h : IsTensorLadder Q l m p F E) : IsTensorLadder Q m l (flipLadder l m p) E F where
  F_apply := h.apply_flipLadder
  lowering := h.isTensorStringLowering_flipLadder
  eq_zero a b hab := flipLadder_eq_zero hab
  linearIndepOn := by
    have h' := LinearIndependent.comp h.linearIndepOn
      (fun r : (Set.Iic m ×ˢ Set.Iic l : Set (ℕ × ℕ)) =>
        ⟨(l - r.val.2, m - r.val.1), by simp⟩) (by
        intro r r' hr
        have hr₁ : l - r.val.2 = l - r'.val.2 := congrArg (fun s => s.val.1) hr
        have hr₂ : m - r.val.1 = m - r'.val.1 := congrArg (fun s => s.val.2) hr
        have hr₃ := r.property
        have hr₄ := r'.property
        simp only [Set.mem_prod, Set.mem_Iic] at hr₃ hr₄
        exact Subtype.ext (Prod.ext (by omega) (by omega)))
    have h'' : LinearIndepOn K (fun r : ℕ × ℕ => p (l - r.2) (m - r.1))
        (Set.Iic m ×ˢ Set.Iic l) := h'
    exact h''.congr fun r hr => (flipLadder_of_le hr.1 hr.2).symm

/-! ### The strings through the extremal vectors -/

/-- `F` on the part of `E (p a b)` that lowers the first index. -/
private theorem F_ite_left (h : IsTensorLadder Q l m p F E) (a b : ℕ) :
    F (if a = 0 then 0 else quantumInteger Q ((l : ℤ) - a + 1) • p (a - 1) b) =
      (Q ^ (-((m : ℤ) - 2 * b)) * quantumInteger Q a * quantumInteger Q ((l : ℤ) - a + 1)) • p a b +
        quantumInteger Q ((b : ℤ) + 1) •
          if a = 0 then 0 else quantumInteger Q ((l : ℤ) - a + 1) • p (a - 1) (b + 1) := by
  rcases a with _ | a
  · simp
  · rw [ite_eq_right a.succ_ne_zero, ite_eq_right a.succ_ne_zero, Nat.add_sub_cancel, map_smul,
      h.F_apply]
    push_cast
    module

/-- `F` on the part of `E (p a b)` that lowers the second index, up to a power of `Q`. -/
private theorem F_ite_right (h : IsTensorLadder Q l m p F E) (hQ0 : Q ≠ 0) (a b : ℕ) :
    F (if b = 0 then 0 else quantumInteger Q ((m : ℤ) - b + 1) • p a (b - 1)) =
      (Q ^ (-((m : ℤ) - 2 * b)) * Q ^ (-2 : ℤ) * quantumInteger Q ((a : ℤ) + 1)) •
          (if b = 0 then 0 else quantumInteger Q ((m : ℤ) - b + 1) • p (a + 1) (b - 1)) +
        (quantumInteger Q b * quantumInteger Q ((m : ℤ) - b + 1)) • p a b := by
  rcases b with _ | b
  · simp
  · rw [ite_eq_right b.succ_ne_zero, ite_eq_right b.succ_ne_zero, Nat.add_sub_cancel, map_smul,
      h.F_apply, ← zpow_add₀ hQ0,
      show -((m : ℤ) - 2 * (b + 1 : ℕ)) + -2 = -((m : ℤ) - 2 * b) by push_cast; ring]
    push_cast
    module

/-- The commutator of `E` and `F` on a tensor ladder. -/
theorem commutator_apply (h : IsTensorLadder Q l m p F E) (a b : ℕ) :
    E (F (p a b)) = F (E (p a b)) + quantumInteger Q ((l : ℤ) + m - 2 * (a + b)) • p a b := by
  have hE := isTensorStringLowering_iff.1 h.lowering
  rcases eq_or_ne Q 0 with rfl | hQ0
  · -- All quantum integers with parameter `0` are `0`, hence so are both operators.
    have hz (r : ℤ) : quantumInteger (0 : K) r = 0 := by simp [quantumInteger_def]
    simp [h.F_apply, hE, hz]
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
  have h₄ := h.F_ite_left a b
  have h₅ := h.F_ite_right hQ0 a b
  rw [e3, e1, e2, h.F_apply, map_add, map_smul, map_smul, h₁, h₂, h₃, map_add, map_smul, h₄, h₅]
  module

/-- Vectors of weight `c`: combinations of the `p a b` with `a + b = c`. -/
private def weightSpan (K : Type*) {P : Type*} [Field K] [AddCommGroup P] [Module K P]
    (p : ℕ → ℕ → P) (c : ℕ) : Submodule K P :=
  Submodule.span K {z | ∃ a b, a + b = c ∧ p a b = z}

private theorem mem_weightSpan {a b c : ℕ} (h : a + b = c) : p a b ∈ weightSpan K p c :=
  Submodule.subset_span ⟨a, b, h, rfl⟩

private theorem F_mem_weightSpan (h : IsTensorLadder Q l m p F E) {c : ℕ} {z : P}
    (hz : z ∈ weightSpan K p c) : F z ∈ weightSpan K p (c + 1) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, hab, rfl⟩ := hz
    rw [h.F_apply]
    exact add_mem (Submodule.smul_mem _ _ (mem_weightSpan (by omega)))
      (Submodule.smul_mem _ _ (mem_weightSpan (by omega)))
  | zero => rw [map_zero]; exact zero_mem _
  | add z w _ _ hz hw => rw [map_add]; exact add_mem hz hw
  | smul r z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz

private theorem commutator_of_mem (h : IsTensorLadder Q l m p F E) {c : ℕ} {z : P}
    (hz : z ∈ weightSpan K p c) :
    E (F z) = F (E z) + quantumInteger Q ((l : ℤ) + m - 2 * c) • z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, rfl, rfl⟩ := hz
    rw [h.commutator_apply]
    push_cast
    rfl
  | zero => simp
  | add z w _ _ hz hw =>
    simp only [map_add, hz, hw, smul_add]
    abel
  | smul r z _ hz =>
    simp only [map_smul, hz, smul_add]
    rw [smul_comm r (quantumInteger _ _)]

private theorem extremalVector_mem_weightSpan :
    extremalVector Q l m k p ∈ weightSpan K p k := by
  rw [extremalVector_def]
  refine sum_mem fun b hb => Submodule.smul_mem _ _ (mem_weightSpan ?_)
  have : b ≤ k := by simpa [Nat.lt_succ_iff] using hb
  omega

private theorem dividedPower_mem_weightSpan (h : IsTensorLadder Q l m p F E)
    (hQ : IsGenericQuantumParameter Q) (n : ℕ) :
    quantumDividedPower Q F n (extremalVector Q l m k p) ∈ weightSpan K p (k + n) := by
  induction n with
  | zero => simpa using extremalVector_mem_weightSpan
  | succ n ih =>
    rw [← (Submodule.smul_mem_iff _ (quantumInteger_ne_zero hQ (r := (n : ℤ) + 1) (by omega))),
      smul_quantumDividedPower_succ_apply hQ]
    exact h.F_mem_weightSpan ih

/-- `E F^(n+1) w_k = [l + m - 2k - n] F^(n) w_k`. -/
theorem E_dividedPower_succ (h : IsTensorLadder Q l m p F E) (hQ : IsGenericQuantumParameter Q)
    (hkl : k ≤ l) (hkm : k ≤ m) (n : ℕ) :
    E (quantumDividedPower Q F (n + 1) (extremalVector Q l m k p)) =
      quantumInteger Q ((l : ℤ) + m - 2 * k - n) •
        quantumDividedPower Q F n (extremalVector Q l m k p) := by
  have hi (n : ℕ) : quantumInteger Q ((n : ℤ) + 1) ≠ 0 := quantumInteger_ne_zero hQ (by omega)
  refine smul_right_injective P (hi n) ?_
  beta_reduce
  rw [← map_smul, smul_quantumDividedPower_succ_apply hQ,
    h.commutator_of_mem (h.dividedPower_mem_weightSpan hQ n)]
  have e := quantumInteger_sub Q ((l : ℤ) + m - 2 * k - n) n
  rw [show (l : ℤ) + m - 2 * k - n - n = l + m - 2 * (k + n : ℕ) by push_cast; ring] at e
  rw [e]
  cases n with
  | zero =>
    rw [quantumDividedPower_zero, one_apply_eq_self, h.lowering.apply_extremalVector hQ hkl hkm]
    simp only [map_zero, Nat.cast_zero, quantumInteger_zero, mul_zero, sub_zero, zero_add]
    rw [smul_smul, mul_comm]
  | succ n =>
    rw [E_dividedPower_succ h hQ hkl hkm n, map_smul, ← smul_quantumDividedPower_succ_apply hQ,
      smul_smul, smul_smul, ← add_smul]
    congr 1
    push_cast
    rw [show (l : ℤ) + m - 2 * k - (n + 1) + 1 = l + m - 2 * k - n by ring]
    ring

private theorem dividedPower_apply_eq_zero_of_le {n n' : ℕ} (hn : n ≤ n') {z : P}
    (hQ : IsGenericQuantumParameter Q) (h : quantumDividedPower Q F n z = 0) :
    quantumDividedPower Q F n' z = 0 := by
  induction n', hn using Nat.le_induction with
  | base => exact h
  | succ n' _ ih =>
    refine smul_right_injective P (quantumInteger_ne_zero hQ (r := (n' : ℤ) + 1) (by omega)) ?_
    beta_reduce
    rw [smul_quantumDividedPower_succ_apply hQ, ih, map_zero, smul_zero]

/-- The string through `w_k` has length `l + m - 2k`: longer divided powers of `F` kill `w_k`. -/
theorem dividedPower_extremalVector_eq_zero (h : IsTensorLadder Q l m p F E)
    (hQ : IsGenericQuantumParameter Q) (hkl : k ≤ l) (hkm : k ≤ m) {n : ℕ}
    (hn : l + m < n + 2 * k) : quantumDividedPower Q F n (extremalVector Q l m k p) = 0 := by
  have hbig (n : ℕ) (hn' : l + m < n) :
      quantumDividedPower Q F n (extremalVector Q l m k p) = 0 := by
    have h0 : weightSpan K p (k + n) ≤ ⊥ := by
      rw [weightSpan, Submodule.span_le]
      rintro _ ⟨a, b, hab, rfl⟩
      exact h.eq_zero _ _ (by omega)
    exact (Submodule.mem_bot K).1 (h0 (h.dividedPower_mem_weightSpan hQ n))
  -- Descend from a large divided power: the scalars `[l + m - 2k - n]` are nonzero.
  suffices H : ∀ j n, l + m < n + 2 * k → l + m < n + j →
      quantumDividedPower Q F n (extremalVector Q l m k p) = 0 from H (l + m + 1) n hn (by omega)
  intro j
  induction j with
  | zero => exact fun n _ h2 => hbig n (by omega)
  | succ j ih =>
    intro n h1 h2
    have h3 := h.E_dividedPower_succ hQ hkl hkm n
    rw [ih (n + 1) (by omega) (by omega), map_zero] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left (quantumInteger_ne_zero hQ (by omega))

/-- `E^(j) F^(N) w_k = F^(N - j) w_k` for the length `N = l + m - 2k` of the string. -/
theorem dividedPower_E_dividedPower (h : IsTensorLadder Q l m p F E)
    (hQ : IsGenericQuantumParameter Q) (hkl : k ≤ l) (hkm : k ≤ m) {i j : ℕ}
    (hij : i + j + 2 * k = l + m) :
    quantumDividedPower Q E j (quantumDividedPower Q F (i + j) (extremalVector Q l m k p)) =
      quantumDividedPower Q F i (extremalVector Q l m k p) := by
  suffices H : ∀ r i', i' + r = i + j → quantumDividedPower Q E r
      (quantumDividedPower Q F (i + j) (extremalVector Q l m k p)) =
        quantumDividedPower Q F i' (extremalVector Q l m k p) from H j i rfl
  intro r
  induction r with
  | zero =>
    intro i' hi'
    rw [quantumDividedPower_zero, one_apply_eq_self, ← hi', add_zero]
  | succ r ih =>
    intro i' hi'
    refine smul_right_injective P (quantumInteger_ne_zero hQ (r := (r : ℤ) + 1) (by omega)) ?_
    beta_reduce
    rw [smul_quantumDividedPower_succ_apply hQ, ih (i' + 1) (by omega),
      h.E_dividedPower_succ hQ hkl hkm]
    congr 2
    omega

/-- A combination of the `p a b` with `a + b = l + m - k`, in the coordinates of the flipped
ladder. -/
private theorem exists_sum_of_mem (h : IsTensorLadder Q l m p F E) (hkm : k ≤ m) {z : P}
    (hkl : k ≤ l) (hz : z ∈ weightSpan K p (l + m - k)) :
    ∃ d : ℕ → K, z = ∑ b ∈ range (k + 1), d b • flipLadder l m p (k - b) b := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, hab, rfl⟩ := hz
    by_cases h' : l < a ∨ m < b
    · exact ⟨0, by simp [h.eq_zero _ _ h']⟩
    · refine ⟨Pi.single (l - a) 1, ?_⟩
      rw [sum_eq_single (l - a)]
      · rw [Pi.single_eq_same, one_smul, flipLadder_of_le (by omega) (by omega)]
        congr 1 <;> omega
      · intro c _ hc
        rw [Pi.single_eq_of_ne hc, zero_smul]
      · intro hc
        exact absurd (mem_range.mpr (by omega)) hc
  | zero => exact ⟨0, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨d, rfl⟩ := hz
    obtain ⟨d', rfl⟩ := hw
    exact ⟨d + d', by simp only [Pi.add_apply, add_smul, sum_add_distrib]⟩
  | smul c z _ hz =>
    obtain ⟨d, rfl⟩ := hz
    exact ⟨c • d, by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum]⟩

/-- The extremal vectors of a tensor ladder are nonzero. -/
theorem extremalVector_ne_zero (h : IsTensorLadder Q l m p F E) (hkl : k ≤ l) :
    extremalVector Q l m k p ≠ 0 := by
  intro h0
  have hli : LinearIndepOn K (fun b => p (k - b) b) (range (min k m + 1) : Set ℕ) :=
    LinearIndependent.comp h.linearIndepOn
      (fun b : (range (min k m + 1) : Set ℕ) => ⟨(k - (b : ℕ), (b : ℕ)), by
        have := mem_range.1 (mem_coe.1 b.property)
        simp only [Set.mem_prod, Set.mem_Iic]
        omega⟩) fun b c hbc => Subtype.ext (congrArg (fun r => r.val.2) hbc)
  have hsum : ∑ b ∈ range (min k m + 1), tensorHighestCoeff Q l m k b • p (k - b) b = 0 := by
    rw [← h0, extremalVector_def]
    refine sum_subset (range_subset_range.2 (by omega)) fun b hb hb' => ?_
    rw [mem_range] at hb hb'
    rw [h.eq_zero _ _ (Or.inr (by omega)), smul_zero]
  have h1 := linearIndepOn_finset_iff.1 hli _ hsum 0 (by simp)
  simp [tensorHighestCoeff_def] at h1

/-- The last vector of the string through `w_k` is a nonzero multiple of the extremal vector of the
flipped ladder. -/
theorem exists_eq_smul (h : IsTensorLadder Q l m p F E) (hQ : IsGenericQuantumParameter Q)
    (hkl : k ≤ l) (hkm : k ≤ m) :
    ∃ c : K, c ≠ 0 ∧ quantumDividedPower Q F (m - k + (l - k)) (extremalVector Q l m k p) =
      c • extremalVector Q m l k (flipLadder l m p) := by
  have hz := h.dividedPower_mem_weightSpan hQ (k := k) (m - k + (l - k))
  rw [show k + (m - k + (l - k)) = l + m - k by omega] at hz
  obtain ⟨d, hd⟩ := h.exists_sum_of_mem hkm hkl hz
  have hli : LinearIndepOn K (fun b => flipLadder l m p (k - b - 1) b) (range k : Set ℕ) :=
    LinearIndependent.comp h.flip.linearIndepOn
      (fun b : (range k : Set ℕ) => ⟨(k - (b : ℕ) - 1, (b : ℕ)), by
        have := mem_range.1 (mem_coe.1 b.property)
        simp only [Set.mem_prod, Set.mem_Iic]
        omega⟩) fun b c hbc => Subtype.ext (congrArg (fun r => r.val.2) hbc)
  have hc : quantumDividedPower Q F (m - k + (l - k)) (extremalVector Q l m k p) =
      d 0 • extremalVector Q m l k (flipLadder l m p) := by
    rw [hd]
    refine h.flip.lowering.eq_smul_extremalVector hQ hkm hkl hli d ?_
    rw [← hd, ← smul_quantumDividedPower_succ_apply hQ,
      h.dividedPower_extremalVector_eq_zero hQ hkl hkm (by omega), smul_zero]
  refine ⟨d 0, fun h0 => ?_, hc⟩
  -- `E^(N)` maps the last vector back to `w_k`, which is not zero.
  have h1 := h.dividedPower_E_dividedPower hQ hkl hkm (i := 0) (j := m - k + (l - k)) (by omega)
  rw [zero_add, hc, h0, zero_smul, map_zero, quantumDividedPower_zero, one_apply_eq_self] at h1
  exact h.extremalVector_ne_zero hkl h1.symm

end IsTensorLadder

end TauCeti
