/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.InnerProductSpace.Jacobi.Recurrence
import TauCeti.Analysis.InnerProductSpace.Jacobi.Nevanlinna.Basic
import TauCeti.Analysis.Normed.Lp.VariationOfConstants

/-!
# Square summable solutions of the Jacobi recurrence at every spectral parameter

Let `pₙ`, `qₙ` be the polynomials of the first and second kind of a Jacobi matrix with real
entries `aₙ`, `bₙ`. If both sequences `p_w = (pₙ(w))ₙ` and `q_w = (qₙ(w))ₙ` are square summable for
one complex number `w`, then `p_z` and `q_z` are square summable for every complex `z`.

When all off-diagonal entries `aₙ` are nonzero, `p_z` and `q_z` are solutions of the Jacobi
recurrence, and square summability of both is the limit circle case. So the limit circle case does
not depend on the spectral parameter; for instance, it can be tested at one real point. The
assumption is on both sequences: at a real `w` it cannot be weakened to `p_w` alone, since there
`p_w` is square summable whenever `w` is an atom of a solution of the moment problem, whether or
not the problem is determinate.

The entries are unrestricted. For vanishing off-diagonal entries they are statements
about the sequences `p_z` and `q_z` as defined, with no limit circle interpretation. If some `aₘ`
vanishes, then `pₙ = qₙ = 0` for all `n > m`, and all these sequences are finitely supported.

The step from `w` to `z` is the variation of constants formula, through
`Memℓp.norm_le_of_variation_of_constants`. Its bound is uniform for `z` in a bounded set, so there
one square summable sequence dominates all `p_z` and `q_z`.

## Main results

* `TauCeti.JacobiMatrix.exists_memℓp_forall_norm_kindSeq_le`: if `p_w, q_w ∈ ℓ²` for one complex
  `w`, then one `v ∈ ℓ²` dominates `p_z` and `q_z` for all `z` in a given bounded set.
* `Memℓp.jacobiMatrix_kindSeq`: if `p_w, q_w ∈ ℓ²` for one complex `w`, then
  `p_z, q_z ∈ ℓ²` for every complex `z`.
* `TauCeti.JacobiMatrix.exists_memℓp_kindSeq_iff_forall`: the same as an equivalence.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  Lemma 6.15, p. 129, Theorem 6.16, pp. 130-131, and Lemma 7.1, p. 145.
-/

public section

namespace TauCeti.JacobiMatrix

/-- If the sequences `p_w` and `q_w` of both kinds are square summable for one complex number `w`,
then on every bounded set of `z` the sequences `p_z` and `q_z` are dominated by one square summable
sequence (Schmüdgen 2017, Lemma 7.1). -/
theorem exists_memℓp_forall_norm_kindSeq_le {a b : ℕ → ℝ}
    (h : ∃ w : ℂ, Memℓp (firstKindSeq a b w) 2 ∧ Memℓp (secondKindSeq a b w) 2) {K : Set ℂ}
    (hK : Bornology.IsBounded K) :
    ∃ v : ℕ → ℝ, Memℓp v 2 ∧
      ∀ z ∈ K, ∀ n, ‖firstKindSeq a b z n‖ ≤ v n ∧ ‖secondKindSeq a b z n‖ ≤ v n := by
  obtain ⟨w, hp, hq⟩ := h
  obtain ⟨R, hR₀, hR⟩ := hK.subset_closedBall_lt 0 w
  set T : ℝ := ∑' k, (‖firstKindSeq a b w (k + 1)‖ + ‖secondKindSeq a b w (k + 1)‖) ^ 2
  refine ⟨fun n ↦ (R + 1) * Real.exp (R * T) *
    (‖firstKindSeq a b w n‖ + ‖secondKindSeq a b w n‖), (hp.norm.add hq.norm).const_mul _,
    fun z hz n ↦ ?_⟩
  have hzw : ‖z - w‖ ≤ R := mem_closedBall_iff_norm.1 (hR hz)
  beta_reduce
  cases n with
  | zero =>
    have h₁ : 1 ≤ (R + 1) * Real.exp (R * T) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by positivity))
    simpa using ⟨h₁, zero_le_one.trans h₁⟩
  | succ n =>
    constructor
    · refine (hp.norm_le_of_variation_of_constants hq
        (fun n ↦ firstKindSeq_succ_eq_nevDPoly_mul_sub a b n z w)
        (fun n ↦ nevDPoly_succ a b n z w) (fun n ↦ nevBPoly_succ a b n z w) n).trans ?_
      rw [nevDPoly_zero, nevBPoly_zero, norm_neg, norm_one]
      gcongr
    · refine (hp.norm_le_of_variation_of_constants hq
        (fun n ↦ secondKindSeq_succ_eq_nevCPoly_mul_sub a b n z w)
        (fun n ↦ nevCPoly_succ a b n z w) (fun n ↦ nevAPoly_succ a b n z w) n).trans ?_
      rw [nevCPoly_zero, nevAPoly_zero, norm_zero, norm_one, add_comm]
      gcongr

/-- If the sequences `p_w` and `q_w` of both kinds are square summable for one complex number `w`,
then `p_z` and `q_z` are square summable for every complex `z` (Schmüdgen 2017, Theorem 6.16). -/
theorem _root_.Memℓp.jacobiMatrix_kindSeq {a b : ℕ → ℝ} {w : ℂ} (hp : Memℓp (firstKindSeq a b w) 2)
    (hq : Memℓp (secondKindSeq a b w) 2) (z : ℂ) :
    Memℓp (firstKindSeq a b z) 2 ∧ Memℓp (secondKindSeq a b z) 2 :=
  let ⟨_, hv, hle⟩ := exists_memℓp_forall_norm_kindSeq_le ⟨w, hp, hq⟩
    (Bornology.isBounded_singleton (x := z))
  ⟨hv.mono fun n ↦ (hle z rfl n).1, hv.mono fun n ↦ (hle z rfl n).2⟩

/-- The sequences of both kinds are square summable at some complex number if and only if they are
at every complex number. -/
theorem exists_memℓp_kindSeq_iff_forall {a b : ℕ → ℝ} :
    (∃ z : ℂ, Memℓp (firstKindSeq a b z) 2 ∧ Memℓp (secondKindSeq a b z) 2) ↔
      ∀ z : ℂ, Memℓp (firstKindSeq a b z) 2 ∧ Memℓp (secondKindSeq a b z) 2 :=
  ⟨fun ⟨_, hp, hq⟩ ↦ hp.jacobiMatrix_kindSeq hq, fun h ↦ ⟨0, h 0⟩⟩

end TauCeti.JacobiMatrix
