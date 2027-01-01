/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Coeff.IntervalSignVariations
public import TauCeti.Algebra.Polynomial.RealClosed.RuleOfSigns
import TauCeti.Data.Multiset.Filter

/-! # Descartes' rule of signs on an interval over a real closed field

Over every ordered field the Descartes bound `Polynomial.intervalSignVariations f a b`, the number
`V_{a,b}(f)` of sign variations of `(y + 1) ^ n f((b y + a) / (y + 1))`, `n = natDegree f`, is at
least the number of roots of `f` in `(a, b)`, counted with multiplicity
(`Polynomial.countP_roots_Ioo_le_intervalSignVariations`). Over a real closed field the difference
is even (`Polynomial.exists_intervalSignVariations_eq_countP_add_two_mul`): for `a ≤ b` the
positive roots of the transformed polynomial correspond to the roots of `f` in `(a, b)`, and
Descartes' rule of signs over a real closed field,
`Polynomial.exists_signVariations_eq_countP_pos_add_two_mul`, applies to it. In particular
`V_{a,b}(f) = 1` isolates exactly one root of `f` in `(a, b)`, which is simple, and
`V_{a,b}(f) = 0` excludes roots there
(`Polynomial.countP_roots_Ioo_eq_intervalSignVariations_of_le_one`); this is what makes `V_{a,b}`
usable for root isolation by bisection.

For root isolation the polynomial has coefficients in an ordered ring `K`, such as an archimedean
ordered field, and its real roots are those of its image in a real closed field `R`, such as `ℝ`,
along a strictly monotone ring homomorphism `ι : K →+* R`. When `V_{a,b}(f) ≤ 1` the image of `f`
has exactly `V_{a,b}(f)` roots in `(ι a, ι b)`
(`Polynomial.countP_roots_map_Ioo_eq_intervalSignVariations_of_le_one`). Consequently, if `V ≤ 1`
on every interval of a subdivision `t 0 < t 1 < ⋯ < t M` of `[t 0, t M]` in `K`, the roots of the
image of `f` in `[ι (t 0), ι (t M)]` are the one root in each open interval with `V = 1` and the
roots of `f` at the points `t k`, which are roots of `f` in `K`
(`countP_roots_map_Icc_eq_sum_intervalSignVariations_add_sum_rootMultiplicity_of_forall_le_one`).
This is the output of Descartes' method of bisection, whose termination for squarefree `f` is
`Polynomial.exists_forall_intervalSignVariations_le_one`.

Over `ℚ` the parity fails: `X ^ 2 - 2` on `[0, 2]` has `V_{0,2} = 1` and no rational root.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][BPR2006],
  Proposition 10.32, Remark 10.46 and Algorithm 10.4.
-/

public section

namespace Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Descartes' rule of signs on an interval.** Over a real closed field and for `a ≤ b`, the
Descartes bound `V_{a,b}(f)` is the number of roots of `f` in `(a, b)`, counted with multiplicity,
plus a nonnegative even number. -/
theorem exists_intervalSignVariations_eq_countP_add_two_mul (f : R[X]) {a b : R} (hab : a ≤ b) :
    ∃ k : ℕ, intervalSignVariations f a b = f.roots.countP (fun x => a < x ∧ x < b) + 2 * k := by
  rw [intervalSignVariations_def, ← countP_pos_roots_homogSubst le_rfl hab]
  exact exists_signVariations_eq_countP_pos_add_two_mul _

/-- Over a real closed field and for `a ≤ b`, a polynomial with Descartes bound `V_{a,b}(f) ≤ 1`
has exactly `V_{a,b}(f)` roots in `(a, b)`, counted with multiplicity: a single root, which is
simple, when `V_{a,b}(f) = 1`, and none when `V_{a,b}(f) = 0`. -/
theorem countP_roots_Ioo_eq_intervalSignVariations_of_le_one {f : R[X]} {a b : R} (hab : a ≤ b)
    (hV : intervalSignVariations f a b ≤ 1) :
    f.roots.countP (fun x => a < x ∧ x < b) = intervalSignVariations f a b := by
  obtain ⟨k, hk⟩ := exists_intervalSignVariations_eq_countP_add_two_mul f hab
  omega

/-- Let `ι : K →+* R` be a strictly monotone ring homomorphism into a real closed field. If
`a ≤ b` in `K` and `V_{a,b}(f) ≤ 1`, then the image of `f` has exactly `V_{a,b}(f)` roots in
`(ι a, ι b)`, counted with multiplicity: a single root, which is simple, when `V_{a,b}(f) = 1`,
and none when `V_{a,b}(f) = 0`. -/
theorem countP_roots_map_Ioo_eq_intervalSignVariations_of_le_one {K : Type*} [CommSemiring K]
    [LinearOrder K] {ι : K →+* R} (hι : StrictMono ι) {f : K[X]} {a b : K} (hab : a ≤ b)
    (hV : intervalSignVariations f a b ≤ 1) :
    (f.map ι).roots.countP (fun x ↦ ι a < x ∧ x < ι b) = intervalSignVariations f a b := by
  rw [← intervalSignVariations_map hι] at hV ⊢
  exact countP_roots_Ioo_eq_intervalSignVariations_of_le_one (hι.monotone hab) hV

/-- **Root isolation by sign variations.** Let `ι : K →+* R` be a strictly monotone ring
homomorphism into a real closed field and let `t 0 < t 1 < ⋯ < t M` in `K` be such that every
interval `[t k, t (k + 1)]`, `k < M`, has Descartes bound `V ≤ 1`. Then the number of roots of
the image of `f` in `[ι (t 0), ι (t M)]`, counted with multiplicity, is the sum of these bounds
plus the multiplicities of the roots of `f` at the points `t k`, `k ≤ M`.

Each open interval with `V = 1` thus holds exactly one root, which is simple, each open interval
with `V = 0` holds none, and the other roots in `[ι (t 0), ι (t M)]` are images of the points
`t k` at which `f` vanishes (Basu–Pollack–Roy, Algorithm 10.4, p. 374). For the uniform
subdivision `t k = a + k (b - a) / 2 ^ N` of `[a, b]`, `a < b`, of an archimedean ordered field,
some `N` gives `V ≤ 1` everywhere when `f` is squarefree
(`Polynomial.exists_forall_intervalSignVariations_le_one`). -/
theorem countP_roots_map_Icc_eq_sum_intervalSignVariations_add_sum_rootMultiplicity_of_forall_le_one
    {K : Type*} [CommRing K] [LinearOrder K] {ι : K →+* R} (hι : StrictMono ι) (f : K[X])
    {t : ℕ → K} {M : ℕ} (ht : ∀ k < M, t k < t (k + 1))
    (hV : ∀ k < M, intervalSignVariations f (t k) (t (k + 1)) ≤ 1) :
    (f.map ι).roots.countP (fun x ↦ ι (t 0) ≤ x ∧ x ≤ ι (t M)) =
      ∑ k ∈ Finset.range M, intervalSignVariations f (t k) (t (k + 1)) +
        ∑ k ∈ Finset.range (M + 1), f.rootMultiplicity (t k) := by
  classical
  rw [Multiset.countP_Icc_eq_sum_countP_Ioo_add_sum_count (t := fun k ↦ ι (t k)) _
    fun k hk ↦ hι (ht k hk)]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk := Finset.mem_range.1 hk
    exact countP_roots_map_Ioo_eq_intervalSignVariations_of_le_one hι (ht k hk).le (hV k hk)
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [count_roots, ← eq_rootMultiplicity_map hι.injective]

end Polynomial
