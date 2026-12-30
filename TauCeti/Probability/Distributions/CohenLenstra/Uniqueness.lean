/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.CohenLenstra.Moments

import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# The moments determine the Cohen–Lenstra distribution

Fix a prime `p` and `u ≥ 0`. The Cohen–Lenstra distribution `μ_{p,u}` has the surjection moments
`⟨Sur(-, A)⟩_{μ_{p,u}} = |A| ^ (-u)` (`TauCeti.Probability.surjectionMoment_cohenLenstraWeight`).
This file proves the converse when `(p, u) ≠ (2, 0)`: a nonnegative measure `ν` on the
isomorphism classes of finite abelian `p`-groups with these moments is `μ_{p,u}`. For odd `p` and
`u = 0` this is the uniqueness statement of Ellenberg, Venkatesh and Westerland: a law all of
whose moments are one is the Cohen–Lenstra distribution. It is the uniqueness half of the
argument that convergence of moments forces convergence to `μ_{p,u}`.

## Proof

Put `c = c_{p,u}`, `w(X) = |X| ^ u |Aut X|` and `e(X) = w(X) ν(X) - c`, so that `ν = μ_{p,u}`
exactly when `e = 0`. Subtracting the moment identities of `ν` and of `μ_{p,u}`, and isolating
the term `X = A`, where `|Sur(A, A)| = |Aut A|`, gives

`e(A) = - ∑_{X ≠ A} k(A, X) e(X)`, with `k(A, X) = |A| ^ u |Sur(X, A)| / w(X) ≥ 0`.

The moment identity of `μ_{p,u}` itself says that `∑_{X ≠ A} k(A, X) = c⁻¹ - 1 =: β` for every
`A`. Since the term `X = A` of the moment of `ν` at `A` is `w(A) ν(A) |A| ^ (-u)`, we have
`0 ≤ w(A) ν(A) ≤ 1`, so `|e| ≤ 1`, and by induction `|e| ≤ β ^ n` for every `n`. When
`(p, u) ≠ (2, 0)` we have `c > 1 / 2`
(`TauCeti.Probability.half_lt_cohenLenstraConstant`), that is `β < 1`, so `e = 0`.

For `(p, u) = (2, 0)` the constant is `c_{2,0} < 1 / 2` and `β > 1`, so this contraction argument
fails; uniqueness at `p = 2` is a consequence of Wood's moment theorem instead.

## Main results

* `TauCeti.Probability.eq_cohenLenstraWeight_of_surjectionMoment_eq`: a nonnegative measure with
  the moments `|A| ^ (-u)` is the Cohen–Lenstra weight function, for `(p, u) ≠ (2, 0)`.
* `TauCeti.Probability.eq_cohenLenstraPMF_of_surjectionMoment_eq`: the same for probability mass
  functions; in particular, for odd `p`, a law all of whose moments are one is `μ_{p,0}`.

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and the
  Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), Lemma 8.2.
* M. M. Wood, *Random integral matrices and the Cohen–Lenstra heuristics*, Amer. J. Math. 141
  (2019); arXiv:1504.04391, Lemma 3.2.
-/

public section

noncomputable section

open scoped ENNReal

open TauCeti.FinAbPGroupClass

namespace TauCeti.Probability

variable {p u : ℕ}

/-- The real form of a moment identity `⟨Sur(-, A)⟩_ν = |A| ^ (-u)`. -/
private theorem hasSum_toReal_mul_surjCard (hp : p.Prime) {ν : FinAbPGroupClass → ℝ≥0∞}
    {A : FinAbPGroupClass} (h : surjectionMoment p ν A = (Nat.card (toGroup p A) : ℝ≥0∞)⁻¹ ^ u) :
    HasSum (fun X ↦ (ν X).toReal * surjCard (toGroup p X) (toGroup p A))
      ((Nat.card (toGroup p A) : ℝ)⁻¹ ^ u) := by
  rw [surjectionMoment_def] at h
  have hne : ∑' X, ν X * surjCard (toGroup p X) (toGroup p A) ≠ ∞ := by
    rw [h, card_toGroup]
    exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by simp [hp.ne_zero]))
  have h' := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hne), h] at h'
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_inv] using h'

/-- The normalized deviation `e(X) = |X| ^ u |Aut X| ν(X) - c_{p,u}` of `ν` from `μ_{p,u}`. -/
private def deviation (p u : ℕ) (ν : FinAbPGroupClass → ℝ≥0∞) (X : FinAbPGroupClass) : ℝ :=
  (ν X).toReal * ((Nat.card (toGroup p X) : ℝ) ^ u * Nat.card (toGroup p X ≃+ toGroup p X)) -
    cohenLenstraConstant p u

/-- The weights `k(A, X) = |A| ^ u |Sur(X, A)| / (|X| ^ u |Aut X|)` of the moment equations. -/
private def momentKernel (p u : ℕ) (A X : FinAbPGroupClass) : ℝ :=
  (Nat.card (toGroup p A) : ℝ) ^ u * surjCard (toGroup p X) (toGroup p A) /
    ((Nat.card (toGroup p X) : ℝ) ^ u * Nat.card (toGroup p X ≃+ toGroup p X))

private theorem momentKernel_nonneg (A X : FinAbPGroupClass) : 0 ≤ momentKernel p u A X := by
  unfold momentKernel
  positivity

private theorem momentKernel_self (hp : p.Prime) (A : FinAbPGroupClass) :
    momentKernel p u A A = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have := natCard_addEquiv_pos (p := p) A
  rw [momentKernel, surjCard_self, div_self]
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 Nat.card_pos.ne'))
    (Nat.cast_ne_zero.2 this.ne')

/-- The moment identity of `μ_{p,u}` at `A`: `∑_X k(A, X) = c_{p,u}⁻¹`. -/
private theorem hasSum_momentKernel (hp : p.Prime) (A : FinAbPGroupClass) :
    HasSum (momentKernel p u A) (cohenLenstraConstant p u)⁻¹ := by
  have hc := (cohenLenstraConstant_pos hp.one_lt.ne' u).ne'
  have hA : ((Nat.card (toGroup p A) : ℝ) ^ u) ≠ 0 := by simp [hp.ne_zero]
  have h := (hasSum_toReal_mul_surjCard hp (surjectionMoment_cohenLenstraWeight hp u A)).mul_left
    ((Nat.card (toGroup p A) : ℝ) ^ u / cohenLenstraConstant p u)
  rw [inv_pow, div_mul_eq_mul_div, mul_inv_cancel₀ hA, one_div] at h
  convert h using 2 with X
  rw [toReal_cohenLenstraWeight, momentKernel]
  field_simp

/-- The deviation of a measure with the moments of `μ_{p,u}` satisfies the moment equations
`∑_X k(A, X) e(X) = 0`. -/
private theorem hasSum_deviation_mul_momentKernel (hp : p.Prime) {ν : FinAbPGroupClass → ℝ≥0∞}
    (hν : ∀ A, surjectionMoment p ν A = (Nat.card (toGroup p A) : ℝ≥0∞)⁻¹ ^ u)
    (A : FinAbPGroupClass) :
    HasSum (fun X ↦ deviation p u ν X * momentKernel p u A X) 0 := by
  have hA : ((Nat.card (toGroup p A) : ℝ) ^ u) ≠ 0 := by simp [hp.ne_zero]
  have h := ((hasSum_toReal_mul_surjCard hp (hν A)).mul_left
    ((Nat.card (toGroup p A) : ℝ) ^ u)).sub
    ((hasSum_momentKernel (u := u) hp A).mul_left (cohenLenstraConstant p u))
  rw [inv_pow, mul_inv_cancel₀ hA, mul_inv_cancel₀ (cohenLenstraConstant_pos hp.one_lt.ne' u).ne',
    sub_self] at h
  convert h using 2 with X
  have : NeZero p := ⟨hp.ne_zero⟩
  have := natCard_addEquiv_pos (p := p) X
  have hX : ((Nat.card (toGroup p X) : ℝ) ^ u) ≠ 0 := by simp [hp.ne_zero]
  rw [deviation, momentKernel]
  field_simp

/-- The deviation of a measure with the moments of `μ_{p,u}` lies in `[-1, 1]`. -/
private theorem abs_deviation_le_one (hp : p.Prime) {ν : FinAbPGroupClass → ℝ≥0∞}
    (hν : ∀ A, surjectionMoment p ν A = (Nat.card (toGroup p A) : ℝ≥0∞)⁻¹ ^ u)
    (X : FinAbPGroupClass) : |deviation p u ν X| ≤ 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  -- The term `X` of the moment of `ν` at `X` is `ν(X) |Aut X| ≤ |X| ^ (-u)`.
  have h := le_hasSum (hasSum_toReal_mul_surjCard hp (hν X)) X fun Y _ ↦ by positivity
  have hX : (0 : ℝ) < (Nat.card (toGroup p X) : ℝ) ^ u := pow_pos (Nat.cast_pos.2 Nat.card_pos) u
  rw [surjCard_self, inv_pow] at h
  replace h := mul_le_mul_of_nonneg_right h hX.le
  rw [inv_mul_cancel₀ hX.ne'] at h
  have h₀ : 0 ≤ (ν X).toReal * ((Nat.card (toGroup p X) : ℝ) ^ u *
      Nat.card (toGroup p X ≃+ toGroup p X)) := by positivity
  have hc₀ := cohenLenstraConstant_nonneg p u
  have hc₁ := cohenLenstraConstant_lt_one hp.ne_zero u
  rw [deviation, abs_le]
  constructor <;> nlinarith

/-- One step of the contraction: for a measure with the moments of `μ_{p,u}`, a bound
`|e| ≤ M` on the deviation improves to `|e| ≤ M (c_{p,u}⁻¹ - 1)`. -/
private theorem abs_deviation_le_mul (hp : p.Prime) {ν : FinAbPGroupClass → ℝ≥0∞}
    (hν : ∀ A, surjectionMoment p ν A = (Nat.card (toGroup p A) : ℝ≥0∞)⁻¹ ^ u) {M : ℝ}
    (hM : ∀ X, |deviation p u ν X| ≤ M) (A : FinAbPGroupClass) :
    |deviation p u ν A| ≤ M * ((cohenLenstraConstant p u)⁻¹ - 1) := by
  classical
  -- Remove the term `X = A`, where `k(A, A) = 1`, from both moment equations at `A`.
  have hk := (hasSum_momentKernel (u := u) hp A).update A 0
  have he := (hasSum_deviation_mul_momentKernel hp hν A).update A 0
  rw [momentKernel_self hp, zero_sub, neg_add_eq_sub] at hk
  rw [momentKernel_self hp, mul_one, zero_sub, add_zero] at he
  rw [← abs_neg, ← Real.norm_eq_abs]
  refine he.norm_le_of_bounded (hk.mul_left M) fun X ↦ ?_
  rcases eq_or_ne X A with rfl | hXA
  · simp
  · rw [Function.update_of_ne hXA, Function.update_of_ne hXA, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (momentKernel_nonneg A X)]
    exact mul_le_mul_of_nonneg_right (hM X) (momentKernel_nonneg A X)

/-- **The moments determine the Cohen–Lenstra distribution.** Let `p` be a prime and `u ≥ 0`
with `(p, u) ≠ (2, 0)`. A nonnegative measure `ν` on the isomorphism classes of finite abelian
`p`-groups whose surjection moments are `⟨Sur(-, A)⟩_ν = |A| ^ (-u)` for every `A` is the
Cohen–Lenstra weight function `μ_{p,u}`. -/
theorem eq_cohenLenstraWeight_of_surjectionMoment_eq (hp : p.Prime) (hpu : p ≠ 2 ∨ u ≠ 0)
    {ν : FinAbPGroupClass → ℝ≥0∞}
    (hν : ∀ A, surjectionMoment p ν A = (Nat.card (toGroup p A) : ℝ≥0∞)⁻¹ ^ u) :
    ν = cohenLenstraWeight p u := by
  set c := cohenLenstraConstant p u
  set e := deviation p u ν
  have hc := half_lt_cohenLenstraConstant hp.one_lt.ne' hpu
  have hc₁ := cohenLenstraConstant_lt_one hp.ne_zero u
  -- The contraction constant `β = c⁻¹ - 1` lies in `[0, 1)`.
  set β := c⁻¹ - 1
  have hβ₀ : 0 ≤ β := by
    rw [sub_nonneg]
    exact one_le_inv₀ (by linarith) |>.2 hc₁.le
  have hβ₁ : β < 1 := by
    rw [sub_lt_iff_lt_add, one_add_one_eq_two]
    exact inv_lt_of_inv_lt₀ two_pos hc
  have hpow (n : ℕ) (X : FinAbPGroupClass) : |e X| ≤ β ^ n := by
    induction n generalizing X with
    | zero => simpa using abs_deviation_le_one hp hν X
    | succ n ih => simpa [pow_succ] using abs_deviation_le_mul hp hν ih X
  -- Hence `e = 0`, that is `|X| ^ u |Aut X| ν(X) = c`.
  funext X
  have he : e X = 0 := abs_nonpos_iff.1 <| ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁) fun n ↦ hpow n X
  -- `ν(X)` is finite, being at most the total mass `⟨Sur(-, 0)⟩_ν = 1`.
  have hfin : ν X ≠ ∞ := by
    have h0 := hν 0
    rw [surjectionMoment_zero_right, card_toGroup, fst_zero, pow_zero, Nat.cast_one, inv_one,
      one_pow] at h0
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (h0 ▸ le_tsum ν X)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hw : (0 : ℝ) < (Nat.card (toGroup p X) : ℝ) ^ u * Nat.card (toGroup p X ≃+ toGroup p X) :=
    mul_pos (pow_pos (Nat.cast_pos.2 Nat.card_pos) u) (Nat.cast_pos.2 (natCard_addEquiv_pos X))
  rw [cohenLenstraWeight_def, ← ENNReal.ofReal_toReal hfin]
  congr 1
  rw [eq_div_iff hw.ne']
  exact sub_eq_zero.1 he

/-- **The moments determine the Cohen–Lenstra distribution**, for probability mass functions: for
a prime `p` and `u ≥ 0` with `(p, u) ≠ (2, 0)`, a law on the isomorphism classes of finite abelian
`p`-groups with the surjection moments `|A| ^ (-u)` is `μ_{p,u}`. For odd `p` and `u = 0`: a law
all of whose moments are one is `μ_{p,0}`. -/
theorem eq_cohenLenstraPMF_of_surjectionMoment_eq (hp : p.Prime) (hpu : p ≠ 2 ∨ u ≠ 0)
    {ν : PMF FinAbPGroupClass}
    (hν : ∀ A, surjectionMoment p ν A = (Nat.card (toGroup p A) : ℝ≥0∞)⁻¹ ^ u) :
    ν = cohenLenstraPMF hp u :=
  PMF.ext fun A ↦ by
    rw [eq_cohenLenstraWeight_of_surjectionMoment_eq hp hpu hν, cohenLenstraPMF_apply]

end TauCeti.Probability
