/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.InnerProductSpace.Jacobi.Recurrence
import Mathlib.Analysis.ODE.DiscreteGronwall
import TauCeti.Analysis.InnerProductSpace.Jacobi.Nevanlinna
import TauCeti.Analysis.Normed.Lp.L2Norm
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Square summable solutions of the Jacobi recurrence at every spectral parameter

Let `pₙ`, `qₙ` be the polynomials of the first and second kind of a Jacobi matrix with real
entries `aₙ`, `bₙ`. If both sequences `p_w = (pₙ(w))ₙ` and `q_w = (qₙ(w))ₙ` are square summable for
one complex number `w`, then `p_z` and `q_z` are square summable for every complex `z`. So square
summability of both solutions, the limit circle case, does not depend on the spectral parameter.
For instance, it can be tested at one real point.

The assumption is on both sequences. At a real `w` it cannot be weakened to `p_w` alone: there
`p_w` is square summable whenever `w` is an atom of a solution of the moment problem, whether or not
the problem is determinate.

No entry is assumed to be nonzero. If some `aₘ` vanishes, then `pₙ = qₙ = 0` for all `n > m`, and
all the sequences are finitely supported.

## Main results

* `TauCeti.JacobiMatrix.memℓp_kindSeq`: if `p_w, q_w ∈ ℓ²` for one complex `w`, then
  `p_z, q_z ∈ ℓ²` for every complex `z`.
* `TauCeti.JacobiMatrix.exists_memℓp_kindSeq_iff_forall`: the same as an equivalence.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  Lemma 6.15, p. 129, and Theorem 6.16, pp. 130-131.
-/

public section

open Finset

namespace TauCeti.JacobiMatrix

/-- Let `p, q ∈ ℓ²` and let `uₙ₊₁ = sₙ qₙ₊₁ - tₙ pₙ₊₁`, where the increments of the coefficients
`s` and `t` are `c uₙ₊₁ pₙ₊₁` and `c uₙ₊₁ qₙ₊₁`. Then `u ∈ ℓ²`. -/
private theorem memℓp_of_variation_of_constants {p q u s t : ℕ → ℂ} {c : ℂ} (hp : Memℓp p 2)
    (hq : Memℓp q 2) (hu : ∀ n, u (n + 1) = s n * q (n + 1) - t n * p (n + 1))
    (hs : ∀ n, s (n + 1) = s n + c * (u (n + 1) * p (n + 1)))
    (ht : ∀ n, t (n + 1) = t n + c * (u (n + 1) * q (n + 1))) : Memℓp u 2 := by
  -- `X` bounds the coefficients and `v ∈ ℓ²` bounds the solutions `p` and `q`.
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, ∀ n, X n = ‖s n‖ + ‖t n‖ := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, ∀ n, v n = ‖p (n + 1)‖ + ‖q (n + 1)‖ := ⟨_, fun _ ↦ rfl⟩
  have hX₀ (n : ℕ) : 0 ≤ X n := hX n ▸ by positivity
  have hv₀ (n : ℕ) : 0 ≤ v n := hv n ▸ by positivity
  have hv₂ : Memℓp v 2 := by
    have h := (memℓp_nat_add_iff 1).2 (hp.norm.add hq.norm)
    exact funext hv ▸ h
  have huX (n : ℕ) : ‖u (n + 1)‖ ≤ X n * v n := by
    grw [hu, norm_sub_le, norm_mul, norm_mul, hX, hv]
    nlinarith [mul_nonneg (norm_nonneg (s n)) (norm_nonneg (p (n + 1))),
      mul_nonneg (norm_nonneg (t n)) (norm_nonneg (q (n + 1)))]
  -- Grönwall's inequality for `X` has the summable rates `‖c‖ v²`, so `X` is bounded.
  have hstep (n : ℕ) : X (n + 1) ≤ (1 + ‖c‖ * v n ^ 2) * X n + 0 := by
    calc X (n + 1) ≤ X n + ‖c‖ * (‖u (n + 1)‖ * v n) := by
          have h₁ := norm_add_le (s n) (c * (u (n + 1) * p (n + 1)))
          have h₂ := norm_add_le (t n) (c * (u (n + 1) * q (n + 1)))
          rw [← hs, norm_mul, norm_mul] at h₁
          rw [← ht, norm_mul, norm_mul] at h₂
          rw [hX n, hX (n + 1), hv n]
          linarith
      _ ≤ X n + ‖c‖ * (X n * v n * v n) := by gcongr; exacts [hv₀ n, huX n]
      _ = (1 + ‖c‖ * v n ^ 2) * X n + 0 := by ring
  have hsum : Summable fun n ↦ ‖c‖ * v n ^ 2 := (memℓp_two_iff_summable_sq.1 hv₂).mul_left _
  have hbound (n : ℕ) : X n ≤ X 0 * Real.exp (∑' n, ‖c‖ * v n ^ 2) := by
    refine (discrete_gronwall (hX₀ 0) (fun n _ ↦ hstep n) (fun n _ ↦ by positivity)
      (fun _ _ ↦ le_rfl) n.zero_le).trans ?_
    rw [sum_const_zero, add_zero]
    gcongr
    · exact hX₀ 0
    · exact hsum.sum_le_tsum _ fun n _ ↦ by positivity
  refine (memℓp_nat_add_iff 1).1 ((hv₂.const_mul (X 0 * Real.exp (∑' n, ‖c‖ * v n ^ 2))).mono
    fun n ↦ (huX n).trans ?_)
  gcongr
  exacts [hv₀ n, hbound n]

/-- If the sequences `p_w` and `q_w` of both kinds are square summable for one complex number `w`,
then `p_z` and `q_z` are square summable for every complex `z` (Schmüdgen 2017, Theorem 6.16). -/
theorem memℓp_kindSeq {a b : ℕ → ℝ} {w : ℂ} (hp : Memℓp (firstKindSeq a b w) 2)
    (hq : Memℓp (secondKindSeq a b w) 2) (z : ℂ) :
    Memℓp (firstKindSeq a b z) 2 ∧ Memℓp (secondKindSeq a b z) 2 :=
  ⟨memℓp_of_variation_of_constants hp hq
      (fun n ↦ firstKindSeq_succ_eq_nevDPoly_mul_sub a b n z w)
      (fun n ↦ nevDPoly_succ a b n z w) (fun n ↦ nevBPoly_succ a b n z w),
    memℓp_of_variation_of_constants hp hq
      (fun n ↦ secondKindSeq_succ_eq_nevCPoly_mul_sub a b n z w)
      (fun n ↦ nevCPoly_succ a b n z w) (fun n ↦ nevAPoly_succ a b n z w)⟩

/-- The sequences of both kinds are square summable at some complex number if and only if they are
at every complex number. -/
theorem exists_memℓp_kindSeq_iff_forall {a b : ℕ → ℝ} :
    (∃ z : ℂ, Memℓp (firstKindSeq a b z) 2 ∧ Memℓp (secondKindSeq a b z) 2) ↔
      ∀ z : ℂ, Memℓp (firstKindSeq a b z) 2 ∧ Memℓp (secondKindSeq a b z) 2 :=
  ⟨fun ⟨_, hp, hq⟩ ↦ memℓp_kindSeq hp hq, fun h ↦ ⟨0, h 0⟩⟩

end TauCeti.JacobiMatrix
