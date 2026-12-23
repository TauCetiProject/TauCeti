/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.InnerProductSpace.Jacobi.Recurrence
import TauCeti.Analysis.InnerProductSpace.Jacobi.Nevanlinna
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

The theorems assume no entry to be nonzero; for vanishing off-diagonal entries they are statements
about the sequences `p_z` and `q_z` as defined, with no limit circle interpretation. If some `aₘ`
vanishes, then `pₙ = qₙ = 0` for all `n > m`, and all these sequences are finitely supported.

The step from `w` to `z` is the variation of constants formula, through
`TauCeti.memℓp_two_of_variation_of_constants`.

## Main results

* `TauCeti.JacobiMatrix.memℓp_kindSeq`: if `p_w, q_w ∈ ℓ²` for one complex `w`, then
  `p_z, q_z ∈ ℓ²` for every complex `z`.
* `TauCeti.JacobiMatrix.exists_memℓp_kindSeq_iff_forall`: the same as an equivalence.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  Lemma 6.15, p. 129, and Theorem 6.16, pp. 130-131.
-/

public section

namespace TauCeti.JacobiMatrix

/-- If the sequences `p_w` and `q_w` of both kinds are square summable for one complex number `w`,
then `p_z` and `q_z` are square summable for every complex `z` (Schmüdgen 2017, Theorem 6.16). -/
theorem memℓp_kindSeq {a b : ℕ → ℝ} {w : ℂ} (hp : Memℓp (firstKindSeq a b w) 2)
    (hq : Memℓp (secondKindSeq a b w) 2) (z : ℂ) :
    Memℓp (firstKindSeq a b z) 2 ∧ Memℓp (secondKindSeq a b z) 2 :=
  ⟨memℓp_two_of_variation_of_constants hp hq
      (fun n ↦ firstKindSeq_succ_eq_nevDPoly_mul_sub a b n z w)
      (fun n ↦ nevDPoly_succ a b n z w) (fun n ↦ nevBPoly_succ a b n z w),
    memℓp_two_of_variation_of_constants hp hq
      (fun n ↦ secondKindSeq_succ_eq_nevCPoly_mul_sub a b n z w)
      (fun n ↦ nevCPoly_succ a b n z w) (fun n ↦ nevAPoly_succ a b n z w)⟩

/-- The sequences of both kinds are square summable at some complex number if and only if they are
at every complex number. -/
theorem exists_memℓp_kindSeq_iff_forall {a b : ℕ → ℝ} :
    (∃ z : ℂ, Memℓp (firstKindSeq a b z) 2 ∧ Memℓp (secondKindSeq a b z) 2) ↔
      ∀ z : ℂ, Memℓp (firstKindSeq a b z) 2 ∧ Memℓp (secondKindSeq a b z) 2 :=
  ⟨fun ⟨_, hp, hq⟩ ↦ memℓp_kindSeq hp hq, fun h ↦ ⟨0, h 0⟩⟩

end TauCeti.JacobiMatrix
