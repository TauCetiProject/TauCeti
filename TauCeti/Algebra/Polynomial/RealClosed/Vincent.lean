/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Order.Filter.AtTopBot.Defs
public import TauCeti.Algebra.Polynomial.Homogenize.Substitution
import TauCeti.Algebra.ContinuedFractions.Denominators
import TauCeti.Algebra.Polynomial.Homogenize.SignVariations
import TauCeti.Algebra.Polynomial.RealClosed.Isolation

/-!
# Vincent's theorem

Let `f` be a squarefree polynomial of degree `n` over an archimedean ordered field `K`, and let
`c` be a simple continued fraction over `K`, finite or infinite, with numerators `pₘ` and
denominators `qₘ`, whose partial denominators are all at least `1`. Vincent's theorem says that for
all large `m` the transform

`(qₘ₊₁ y + qₘ) ^ n f((pₘ₊₁ y + pₘ) / (qₘ₊₁ y + qₘ))`

has at most one sign variation in its coefficients. The transform is `Polynomial.homogSubst` of
degree `n` along `!![pₘ₊₁, pₘ; qₘ₊₁, qₘ]`; the map `y ↦ (pₘ₊₁ y + pₘ) / (qₘ₊₁ y + qₘ)` sends
`(0, ∞)` onto the open interval between the convergents `pₘ / qₘ` and `pₘ₊₁ / qₘ₊₁` when these are
distinct. The bound is the stopping criterion of the continued fraction method for isolating real
roots: by Descartes' rule of signs, a nonzero transform with no sign variation has no positive root,
and over a real closed field a transform with one sign variation has exactly one. The transform is
zero exactly when the fraction has terminated at index `m` and its value `pₘ / qₘ` is a root of
`f`; the two convergents then coincide.

## Main results

* `Polynomial.eventually_signVariations_homogSubst_nums_dens_le_one`: **Vincent's theorem**.

## Comparison with the sources

Mignotte and Akritas state the theorem for positive integers as partial denominators, so for
infinite continued fractions. Here the partial denominators are elements of `K` that are at least
`1`, the head term is arbitrary, and the fraction may terminate, as in the formal statement of
B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, file
`POLY/RealRoots/Vincent.lean`. The proof is also different from that of the books. Mignotte
follows the roots of the transform: for an infinite fraction, after the substitution
`y = (qₘ / qₘ₊₁) t`, all of them but the image of the limit of the fraction approach `-1`. Here
the transform has the sign variations of the transform of `f` for the interval with ends
`pₘ / qₘ` and `pₘ₊₁ / qₘ₊₁`
(`Polynomial.signVariations_homogSubst_div`). The length of this interval tends to `0`
(`SimpContFract.eventually_abs_convs_sub_convs_succ_lt`), and short intervals have at most one
sign variation by the theorem of three circles
(`Polynomial.exists_pos_forall_intervalSignVariations_le_one`).

The corresponding bound for the number of roots of `f` in `K` between consecutive convergents is
`Polynomial.countP_roots_between_convs_le_one`.

## References

* M. Mignotte, *Mathematics for Computer Algebra*, Springer, 1992, Theorem 5.6, p. 202, with its
  proof, pp. 202–204.
* A. G. Akritas, *Elements of Computer Algebra with Applications*, Wiley, 1989, Theorem 7.3.8,
  p. 366.
-/

public section

namespace Polynomial

/-- **Vincent's theorem.** Let `f` be a squarefree polynomial of degree `n` over an archimedean
ordered field `K`, and let `c` be a simple continued fraction over `K`, finite or infinite, with
partial denominators at least `1`, numerators `pₘ` and denominators `qₘ`. For all sufficiently
large `m`, the transform `(qₘ₊₁ y + qₘ) ^ n f((pₘ₊₁ y + pₘ) / (qₘ₊₁ y + qₘ))` has at most one sign
variation (Mignotte, Theorem 5.6, p. 202, and Akritas, Theorem 7.3.8, p. 366, for positive integers
as partial denominators). -/
theorem eventually_signVariations_homogSubst_nums_dens_le_one {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] {f : K[X]} (hf : Squarefree f)
    (c : SimpContFract K) (hc : ∀ n b, (c : GenContFract K).partDens.get? n = some b → 1 ≤ b) :
    ∀ᶠ m in Filter.atTop, (f.homogSubst f.natDegree
      !![(c : GenContFract K).nums (m + 1), (c : GenContFract K).nums m;
         (c : GenContFract K).dens (m + 1), (c : GenContFract K).dens m]).signVariations ≤ 1 := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_intervalSignVariations_le_one hf
  filter_upwards [c.eventually_abs_convs_sub_convs_succ_lt hc hδ] with m hm
  rw [← signVariations_homogSubst_div _ _ _ _ (c.dens_pos hc _) (c.dens_pos hc _),
    ← GenContFract.conv_eq_num_div_den, ← GenContFract.conv_eq_num_div_den,
    ← intervalSignVariations_def]
  exact h _ _ hm

end Polynomial
