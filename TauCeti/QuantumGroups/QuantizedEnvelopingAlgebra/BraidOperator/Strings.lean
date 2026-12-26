/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
public import TauCeti.QuantumGroups.QuantumInteger.CommutatorString

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.AdString
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.ChevalleyInvolution
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.DividedPower
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.QCommString

/-!
# Lusztig's braid operators on `q`-commutator strings

Let `U = QuantizedEnvelopingAlgebra D q` with every `qⱼ = q^(dⱼ)` generic, let `Tᵢ` be Lusztig's
braid operator, and let `σ = reverse D q` be the anti-involution of `U` that fixes the `Eⱼ` and `Fⱼ`
and inverts the torus. For `N = -m aᵢⱼ`, let `y_t` be the term of length `t` of the string of the
divided power `Eⱼ^(m)` under `Eᵢ`. This file proves `Tᵢ(σ(y_t)) = y_(N-t)` for `t ≤ N`, and the same
up to an explicit scalar for the strings of `Fⱼ^(m)` under `Fᵢ`.

The string of `Eⱼ^(m)` starts at `y_0 = Eⱼ^(m)` and ends at `y_N = Tᵢ(Eⱼ^(m))`, so it connects the
divided powers of two root vectors. All its terms lie in the positive part of Lusztig's integral
form over `ℤ[v, v⁻¹]`. There the strings of `Eⱼ` alone do not suffice: for `aᵢⱼ = 0` the only
nonzero term is `Eⱼ`, and `Eⱼ^(2)` is not a multiple of `Eⱼ²` over `ℤ[v, v⁻¹]`.

## Main results

* `braidOperator_reverse_qCommString`: `Tᵢ` on the reversed string of an element `w` that commutes
  with `Fᵢ` and has weight `-N` for `Kᵢ`, given that `Tᵢ(σ(w))` is the term of length `N`.
* `braidOperator_reverse_qCommString_quantumDividedPower_e`,
  `braidOperator_reverse_qCommString_quantumDividedPower_f`: `Tᵢ` on the reversed strings of
  `Eⱼ^(m)` and `Fⱼ^(m)`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 7 and 37.
* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols algebras
  of diagonal type*, J. Algebra 323 (2010), arXiv:0710.4521, Lemma 6.7(b) (the case `m = 1`).
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- **`Tᵢ` on reversed strings.** Let every `qⱼ` be generic. Let `w` commute with `Fᵢ` and have
weight `-N` for `Kᵢ`, and suppose that `Tᵢ` sends the reversal of `w` to the term of length `N` of
the string of `w` under `Eᵢ`. Then `Tᵢ` sends the reversal of the term of length `t ≤ N` to the term
of length `N - t`. -/
theorem braidOperator_reverse_qCommString {i : ι} {N t : ℕ} {w : QuantizedEnvelopingAlgebra D q}
    (hF : w * f D q i = f D q i * w)
    (hK : simpleK D q i * w = (q ^ D.symmetrizer i) ^ (-(N : ℤ)) • (w * simpleK D q i))
    (h0 : braidOperator hgen i (reverse D q w) =
      qCommString (q ^ D.symmetrizer i) (-N) (e D q i) w N) (ht : t ≤ N) :
    braidOperator hgen i
        (reverse D q (qCommString (q ^ D.symmetrizer i) (-N) (e D q i) w t)) =
      qCommString (q ^ D.symmetrizer i) (-N) (e D q i) w (N - t) := by
  induction t with
  | zero => rw [qCommString_zero, h0, Nat.sub_zero]
  | succ t ih =>
    obtain ⟨s, rfl⟩ : ∃ s, N = s + 1 + t := ⟨N - t - 1, by omega⟩
    have hfac : quantumFactorial (q ^ D.symmetrizer i) (t + 1) ≠ 0 :=
      quantumFactorial_ne_zero (hgen i) _
    -- the raising recursion, reversed and pushed through `Tᵢ`
    have h := congrArg (fun x ↦ braidOperator hgen i (reverse D q x))
      (mul_qCommString_sub (a := -((s + 1 + t : ℕ) : ℤ)) (e D q i) w hfac)
    simp only [map_sub, map_smul, reverse_mul, reverse_e, map_mul, braidOperator_e_self,
      ih (by omega), show s + 1 + t - t = s + 1 by omega] at h
    -- the twisted commutator of the term of length `s + 1` with `Fᵢ Kᵢ`
    have hlow := qCommString_succ_mul_fK_sub hF hK s (quantumFactorial_ne_zero (hgen i) _)
    rw [show -(-((s + 1 + t : ℕ) : ℤ) + 2 * ((s : ℤ) + 1)) =
        -((s + 1 + t : ℕ) : ℤ) + 2 * (t : ℤ) by push_cast; ring,
      show -(-((s + 1 + t : ℕ) : ℤ)) - s = t + 1 by push_cast; ring] at hlow
    rw [show s + 1 + t - (t + 1) = s by omega]
    refine smul_right_injective _
      (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hfac) ?_
    simp only at h ⊢
    rw [← h]
    simp only [mul_neg, neg_mul, smul_neg]
    linear_combination (norm := module) -hlow

/-- **`Tᵢ` on the reversed strings of `Eⱼ^(m)`.** Let every `qₗ` be generic and `N = -m aᵢⱼ`. For
`t ≤ N`, the operator `Tᵢ` sends the reversal of the term of length `t` of the string of `Eⱼ^(m)`
under `Eᵢ` to the term of length `N - t`. The divided power of `Eⱼ` may be taken in any
parameter `p`. -/
theorem braidOperator_reverse_qCommString_quantumDividedPower_e {i j : ι} (p : K) {m N t : ℕ}
    (hN : (N : ℤ) = -(m * D.cartan i j)) (ht : t ≤ N) :
    braidOperator hgen i (reverse D q (qCommString (q ^ D.symmetrizer i) (m * D.cartan i j)
        (e D q i) (quantumDividedPower p (e D q j) m) t)) =
      qCommString (q ^ D.symmetrizer i) (m * D.cartan i j) (e D q i)
        (quantumDividedPower p (e D q j) m) (N - t) := by
  obtain rfl | hij := eq_or_ne i j
  · -- `aᵢᵢ = 2`, so `m = N = t = 0`
    rw [D.cartan_apply_self] at hN
    obtain ⟨rfl, rfl, rfl⟩ : m = 0 ∧ N = 0 ∧ t = 0 := by omega
    simp
  have hNm : (-D.cartan i j).toNat * m = N := by
    zify
    rw [D.natCast_toNat_neg_cartan hij, hN]
    ring
  have ha : (m : ℤ) * D.cartan i j = -(N : ℤ) := by rw [hN, neg_neg]
  rw [ha]
  refine braidOperator_reverse_qCommString hgen
    ((commute_e_f D q hij.symm).quantumDividedPower_left _ _).eq ?_ ?_ ht
  · rw [simpleK_def, k_mul_quantumDividedPower_e, zpow_pairing_simpleTorus, ← zpow_natCast,
      ← zpow_mul, mul_comm (D.cartan i j), ha]
  · rw [reverse_quantumDividedPower, reverse_e, braidOperator_quantumDividedPower_e_of_ne hgen hij,
      qCommString_def, hNm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [neg_add_cancel, zero_sub, mul_neg_one]

/-- **`Tᵢ` on the reversed strings of `Fⱼ^(m)`.** Let every `qₗ` be generic and `N = -m aᵢⱼ`. For
`t ≤ N`, the operator `Tᵢ` sends the reversal of the term of length `t` of the string of `Fⱼ^(m)`
under `Fᵢ` to `(-qᵢ)^N qᵢ^(-2t)` times the term of length `N - t`. The divided power of `Fⱼ` may be
taken in any parameter `p`. -/
theorem braidOperator_reverse_qCommString_quantumDividedPower_f {i j : ι} (p : K) {m N t : ℕ}
    (hN : (N : ℤ) = -(m * D.cartan i j)) (ht : t ≤ N) :
    braidOperator hgen i (reverse D q (qCommString (q ^ D.symmetrizer i) (m * D.cartan i j)
        (f D q i) (quantumDividedPower p (f D q j) m) t)) =
      ((-q ^ D.symmetrizer i) ^ N * (q ^ D.symmetrizer i) ^ (-2 * (t : ℤ))) •
        qCommString (q ^ D.symmetrizer i) (m * D.cartan i j) (f D q i)
          (quantumDividedPower p (f D q j) m) (N - t) := by
  have hω (r : ℕ) : qCommString (q ^ D.symmetrizer i) (m * D.cartan i j) (f D q i)
      (quantumDividedPower p (f D q j) m) r = chevalleyInvolution D q
        (qCommString (q ^ D.symmetrizer i) (m * D.cartan i j) (e D q i)
          (quantumDividedPower p (e D q j) m) r) := by simp
  have hdeg := reverse_mem_gradedPiece (qCommString_e_mem_gradedPiece (D := D) (q := q)
    (quantumDividedPower_mem_graded p (e_mem_gradedPiece j) m) (q ^ D.symmetrizer i)
    (m * D.cartan i j) i t)
  have hexp : -Finsupp.linearCombination ℤ (D.cartan i)
      (m • Finsupp.single j 1 + t • Finsupp.single i 1) = (N : ℤ) + -2 * t := by
    simp [hN]
    ring
  rw [hω, hω, reverse_chevalleyInvolution, braidOperator_chevalleyInvolution hgen i hdeg,
    braidOperator_reverse_qCommString_quantumDividedPower_e hgen p hN ht, hexp,
    zpow_add₀ (neg_ne_zero.mpr (hgen i).ne_zero), zpow_natCast,
    (even_neg_two.mul_right (t : ℤ)).neg_zpow]

end TauCeti.QuantizedEnvelopingAlgebra
