/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SecondMoment.GoodTuple
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Idempotent

/-!
# The bad share of Green's tuple elements

Let `k_w`, for `w` in a finite set `ι` with `f` elements, be finite fields with `q` elements, let
`n` be a finite type with `r` elements, and let `e_(c) = ⊗_w e_{c_w}` be the central element
`TauCeti.HallAlgebra.tupleIdempotent T n c` in `ℂ[∏_w GL n (k_w)]` attached to Green's label
characters. This file bounds the coefficient at the identity of `1 - Σ e_(c)`, the sum over the
good tuples of degree `r` (`TauCeti.SecondMoment.IsGoodTuple`), by `f ε + exp(-L)`.

The bound needs only that the polynomials of the good tuples split in the fields `K w`, so the
`e_(c)` here need not be idempotent. When each `K w` is algebraically closed and each `T w` is
injective on the relevant roots of unity, as in the roadmap, they are orthogonal idempotents
(`TauCeti.HallAlgebra.orthogonalIdempotents_tupleIdempotent`), and `1 - Σ e_(c)` is then an
idempotent too.

Each good tuple contributes at least `((1 - r / q) / q ^ r) ^ f` to the coefficient at the
identity (`TauCeti.HallAlgebra.one_sub_div_div_pow_le_labelIdempotent_coeff_one_re`), and the good
tuples carry almost all of that weight
(`TauCeti.SecondMoment.one_sub_ncard_isGoodTuple_mul_le`).

## Main results

* `TauCeti.SecondMoment.re_coeff_one_sub_sum_tupleIdempotent_le_one_sub_card_mul`: the
  coefficient bound in terms of the number of tuples in a given family of labels.
* `TauCeti.SecondMoment.re_coeff_one_sub_sum_tupleIdempotent_le`: for `M ≠ 0`, `0 < r`,
  `(1 + M + 2r) / q ≤ ε ≤ 1` and `2r (2r log q + 1) L ≤ f`, the real part of the coefficient at
  the identity of `1 - Σ_{good tuples} e_(c)` is at most `f ε + exp(-L)`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* Ported from `src/New/Spanning/MainTerm/BadTypes.lean` (`New.prod_le_re_tupleIdem_coeff_one`,
  `New.re_coeff_one_sub_sum_tupleIdem_le`) in leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0),
  which descends from https://github.com/lsernau/grh-lean.
-/

public section

open Polynomial TauCeti.HallAlgebra

namespace TauCeti.SecondMoment

variable {ι : Type*} [Fintype ι] {k K : ι → Type*} [∀ w, Field (k w)] [∀ w, Finite (k w)]
  [∀ w, Field (K w)] [∀ w, Algebra (k w) (K w)]

/-- For a finset `s` of tuples of labels of degree `r`, split in the chosen extensions, the
real identity coefficient of `1 - ∑ c ∈ s, tupleIdempotent T n c` is at most one minus the
size of `s` times the uniform per-tuple weight `((1 - r / q) / q ^ r) ^ Fintype.card ι`.
Here `r = Fintype.card n`, `q` is the common base field size, and `r / q ≤ 1`. -/
theorem re_coeff_one_sub_sum_tupleIdempotent_le_one_sub_card_mul
    (T : ∀ w, MulChar (K w) ℂ) (n : Type*) [Fintype n] [DecidableEq n] {q : ℕ}
    (hk : ∀ w, Nat.card (k w) = q) (hrq : Fintype.card n / (q : ℝ) ≤ 1)
    (s : Finset (∀ w, (k w)[X]))
    (hs : ∀ c ∈ s, ∀ w, IsLabel (c w) ∧ (c w).natDegree = Fintype.card n)
    (hsplit : ∀ c ∈ s, ∀ w, ((c w).map (algebraMap (k w) (K w))).Splits) :
    ((1 - ∑ c ∈ s, tupleIdempotent T n c).coeff 1).re ≤
      1 - s.card * ((1 - Fintype.card n / (q : ℝ)) / (q : ℝ) ^ Fintype.card n) ^
        Fintype.card ι := by
  let wt : ℝ := (1 - Fintype.card n / (q : ℝ)) / (q : ℝ) ^ Fintype.card n
  have hwt : 0 ≤ wt := div_nonneg (sub_nonneg.mpr hrq) (by positivity)
  have htuple (c : ∀ w, (k w)[X]) (hc : c ∈ s) :
      wt ^ Fintype.card ι ≤ ((tupleIdempotent T n c).coeff 1).re := by
    rw [re_coeff_one_tupleIdempotent T (hsplit c hc), ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hwt) fun w _ ↦ ?_
    simpa only [wt, hk w] using one_sub_div_div_pow_le_labelIdempotent_coeff_one_re (T w)
      (hs c hc w).1 (hs c hc w).2 (hsplit c hc w)
  have hsum := Finset.card_nsmul_le_sum s _ _ htuple
  rw [nsmul_eq_mul] at hsum
  simpa only [wt, MonoidAlgebra.coeff_sub_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_one_one, Complex.sub_re, Complex.one_re, Complex.re_sum,
    sub_le_sub_iff_left] using hsum

/-- **The bad share.** Let `k w`, for `w` in a finite set `ι` with `f` elements, be finite fields
with `q` elements, let `n` have `r` elements, and let `s` be the finite set of good tuples
`(c w)_w` of degree `r` for `M`: every `c w` is an allowed label of degree `r` and some `c w` is
primitive. Suppose every polynomial of every tuple in `s` splits in `K w`. If `M ≠ 0`, `0 < r`,
`(1 + M + 2r) / q ≤ ε ≤ 1` and `2r (2r log q + 1) L ≤ f`, then the coefficient at the identity of
`1 - ∑ c ∈ s, tupleIdempotent T n c` in `ℂ[∏_w GL n (k w)]` has real part at most
`f ε + exp(-L)`. -/
theorem re_coeff_one_sub_sum_tupleIdempotent_le (T : ∀ w, MulChar (K w) ℂ) (n : Type*)
    [Fintype n] [DecidableEq n] {q M r : ℕ} {ε L : ℝ} (hk : ∀ w, Nat.card (k w) = q)
    (hn : Fintype.card n = r) (hM : M ≠ 0) (hr : 0 < r) (hε : (1 + M + 2 * r) / q ≤ ε)
    (hε1 : ε ≤ 1) (hL : 2 * r * (2 * r * Real.log q + 1) * L ≤ Fintype.card ι)
    (s : Finset (∀ w, (k w)[X]))
    (hs : ∀ c, c ∈ s ↔ (∀ w, (c w).natDegree = r) ∧ IsGoodTuple M c)
    (hsplit : ∀ c ∈ s, ∀ w, ((c w).map (algebraMap (k w) (K w))).Splits) :
    ((1 - ∑ c ∈ s, tupleIdempotent T n c).coeff 1).re ≤ Fintype.card ι * ε + Real.exp (-L) := by
  subst hn
  have hrq : Fintype.card n / (q : ℝ) ≤ 1 :=
    (div_le_div_of_nonneg_right (by linarith) q.cast_nonneg).trans (hε.trans hε1)
  have hset : {c : ∀ w, (k w)[X] | (∀ w, (c w).natDegree = Fintype.card n) ∧ IsGoodTuple M c} =
      ↑s := Set.ext fun c ↦ (hs c).symm
  have hcount := one_sub_ncard_isGoodTuple_mul_le hk hM hr hε hε1 hL
  rw [hset, Set.ncard_coe_finset] at hcount
  refine le_trans
    (re_coeff_one_sub_sum_tupleIdempotent_le_one_sub_card_mul T n hk hrq s ?_ hsplit) hcount
  intro c hc w
  obtain ⟨hdeg, hgood⟩ := (hs c).mp hc
  exact ⟨(isAllowedLabel_iff.mp ((isGoodTuple_iff.mp hgood).1 w)).1, hdeg w⟩

end TauCeti.SecondMoment
