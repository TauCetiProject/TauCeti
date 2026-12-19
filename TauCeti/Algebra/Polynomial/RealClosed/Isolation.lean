/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.RealClosed.IntervalSignVariations
public import TauCeti.FieldTheory.RealClosure.Discs
import Mathlib.Algebra.Order.CompleteField
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.FieldTheory.Perfect
import TauCeti.Algebra.Polynomial.RealClosed.Normal
import TauCeti.FieldTheory.RealClosure.ThreeCircles

/-!
# The theorem of three circles and the termination of Descartes' method

For a polynomial `f` over a real closed field `R` and `a, b ∈ R`, the Descartes bound
`V_{a,b}(f)` (`Polynomial.intervalSignVariations`) is the number of sign variations of the
transform `T = (1 + y) ^ n f((a + b y)/(1 + y))`, `n = natDegree f`. The roots of `T` in
`R[i] = QuadraticAlgebra R (-1) 0` are located from those of `f` in
`TauCeti.FieldTheory.RealClosure.ThreeCircles`; this file reads off the sign variations of `T`
with Propositions 2.39, 2.40 and 2.44 of Basu–Pollack–Roy
(`Polynomial.signVariations_eq_zero_of_forall_re_nonpos`,
`Polynomial.signVariations_eq_countP_not_mem_sector`).

## Main results

* `Polynomial.intervalSignVariations_eq_zero_of_diameterDisc`: **theorem of three circles, first
  part**: if no root of `f` in `R[i]` lies in the closed disc with diameter the segment between
  `a` and `b`, then `V_{a,b}(f) = 0`.
* `Polynomial.intervalSignVariations_eq_one_of_circumscribedDiscs`: **theorem of three circles,
  second part**: if `f` is squarefree, `f(a) f(b) ≠ 0` and exactly one root of `f` in `R[i]` lies
  in the two circumscribed discs, then `V_{a,b}(f) = 1`.
* `Polynomial.intervalSignVariations_le_one_of_separated`,
  `Polynomial.intervalSignVariations_eq_countP_of_separated`: **short intervals**: if `f` is
  squarefree and `2 |b - a|` is less than the distance between any two distinct roots of `f` in
  `R[i]`, then `V_{a,b}(f) ≤ 1`, and for `a ≤ b` it is the number of roots of `f` in `(a, b)`.
* `Polynomial.exists_forall_intervalSignVariations_le_one`: **termination of Descartes'
  method**: for a squarefree `f` over an archimedean ordered field, every interval of some
  uniform subdivision of the segment between `a` and `b` into `2ᴺ` intervals has `V ≤ 1`.

No order between `a` and `b` is assumed in the theorem of three circles, in
`intervalSignVariations_le_one_of_separated` and in the termination of the bisection: the discs
and `V_{a,b}` are symmetric in `a, b`.

## Proofs

For short intervals, the roots of `f` at `b` are removed by
`Polynomial.intervalSignVariations_X_sub_C_mul_right`. Then the roots of `T` are the images
of the roots of `f` under the Möbius map `z ↦ (z - a)/(b - z)`, and the roots outside the
circumscribed discs go to the interior of the sector `B`
(`TauCeti.notMem_circumscribedDiscs_iff`). Two points of the circumscribed discs are at distance
at most `√3 |b - a|` (`TauCeti.sub_sq_add_sub_sq_le_of_mem_circumscribedDiscs`), so at most one
root lies in them, and at most one root of `T` lies outside `B`. The termination of the
bisection method is proved through the order embedding of an archimedean ordered field into `ℝ`
(`ConditionallyCompleteLinearOrderedField.inducedOrderRingHom`), which keeps `V_{a,b}`
(`Polynomial.intervalSignVariations_map`): over `ℝ` the distinct complex roots of `f` are
uniformly separated, and `2ᴺ` intervals are short enough for large `N`. Over a non-archimedean
real closed field this fails: for an infinitesimal `ε > 0`, `f = (x - ε)(x - 2ε)` and
`[a, b] = [0, 1]`, the interval `(0, 1/2ᴺ)` contains both roots for every `N`.

The file is adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, file
`POLY/RealRoots/Isolation.lean`.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer,
  2006, Propositions 2.39, 2.40 and 2.44, pp. 47–49, Theorem 10.44, p. 371, Remark 10.46,
  p. 372, and Algorithm 10.4 with its proof of correctness, pp. 373–374.
-/

public section

open TauCeti
open scoped TauCeti.RealClosure

namespace Polynomial

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The distinct points of a finite multiset in `R[i]` are uniformly separated. -/
private theorem exists_pos_forall_ne_le (s : Multiset (QuadraticAlgebra R (-1) 0)) :
    ∃ ε > 0, ∀ z ∈ s, ∀ w ∈ s, z ≠ w → ε ≤ (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  classical
  set d : QuadraticAlgebra R (-1) 0 × QuadraticAlgebra R (-1) 0 → R :=
    fun p ↦ (p.1.re - p.2.re) ^ 2 + (p.1.im - p.2.im) ^ 2
  set P := (s.toFinset ×ˢ s.toFinset).filter fun p ↦ p.1 ≠ p.2
  have hP (z w) (hz : z ∈ s) (hw : w ∈ s) (hzw : z ≠ w) : (z, w) ∈ P := by
    simp [P, hz, hw, hzw]
  rcases P.eq_empty_or_nonempty with hPe | hPn
  · exact ⟨1, one_pos, fun z hz w hw hzw ↦ absurd (hP z w hz hw hzw) (by simp [hPe])⟩
  refine ⟨P.inf' hPn d, ?_, fun z hz w hw hzw ↦ Finset.inf'_le d (hP z w hz hw hzw)⟩
  obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_inf' hPn d
  rw [hpe]
  have hne := (Finset.mem_filter.1 hp).2
  refine lt_of_le_of_ne (by positivity) fun h ↦ hne (QuadraticAlgebra.ext ?_ ?_)
  · nlinarith [sq_nonneg (p.1.re - p.2.re), sq_nonneg (p.1.im - p.2.im)]
  · nlinarith [sq_nonneg (p.1.re - p.2.re), sq_nonneg (p.1.im - p.2.im)]

end OrderedRing

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- In a multiset without repetitions whose distinct points are at distance more than
`2 |b - a|`, at most one point lies in the circumscribed discs on the segment between `a` and
`b`. -/
private theorem card_filter_mem_circumscribedDiscs_le_one
    {s : Multiset (QuadraticAlgebra R (-1) 0)} (hs : s.Nodup) {a b : R}
    [DecidablePred (· ∈ circumscribedDiscs a b)]
    (hsep : ∀ z ∈ s, ∀ w ∈ s, z ≠ w → 4 * (b - a) ^ 2 < (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) :
    (s.filter (· ∈ circumscribedDiscs a b)).card ≤ 1 := by
  rw [← Multiset.toFinset_card_of_nodup (hs.filter _)]
  refine Finset.card_le_one.2 fun z hz w hw ↦ by_contra fun hzw ↦ ?_
  rw [Multiset.mem_toFinset, Multiset.mem_filter] at hz hw
  nlinarith [sub_sq_add_sub_sq_le_of_mem_circumscribedDiscs hz.2 hw.2, hsep z hz.1 w hw.1 hzw,
    sq_nonneg (b - a)]

end OrderedField

section RealClosed

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Theorem of three circles, first part.** If `f` has no root in the closed disc of `R[i]`
with diameter the segment between `a` and `b`, then `V_{a,b}(f) = 0` (Basu–Pollack–Roy,
Theorem 10.44, p. 371, for `a < b`). The endpoints may be in either order or equal. -/
theorem intervalSignVariations_eq_zero_of_diameterDisc {f : R[X]} {a b : R}
    (h : ∀ z ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z ∉ diameterDisc a b) :
    intervalSignVariations f a b = 0 := by
  rw [intervalSignVariations_def]
  exact signVariations_eq_zero_of_forall_re_nonpos fun _ hw ↦
    (re_neg_of_mem_roots_map_homogSubst h hw).le

open scoped Classical in
/-- **Theorem of three circles, second part.** If `f` is squarefree, `f(a) f(b) ≠ 0` and exactly
one root of `f` in `R[i]` lies in the two circumscribed discs on the segment between `a` and `b`,
then `V_{a,b}(f) = 1` (Basu–Pollack–Roy, Theorem 10.44, p. 371, for `a < b`, where the condition
on the endpoints is missing). The endpoints may be in either order; the hypotheses exclude
`a = b`. -/
theorem intervalSignVariations_eq_one_of_circumscribedDiscs {f : R[X]} (hf : Squarefree f)
    {a b : R} (ha : f.eval a ≠ 0) (hb : f.eval b ≠ 0)
    (h : ∃! z, z ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots ∧
      z ∈ circumscribedDiscs a b) :
    intervalSignVariations f a b = 1 := by
  obtain ⟨c, hc, s, hs, hsB⟩ := exists_roots_map_homogSubst_eq_cons hf ha hb h
  have hcount : ((f.homogSubst f.natDegree !![b, a; 1, 1]).map
      (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.countP (· ∉ sector) = 1 := by
    rw [hs, Multiset.countP_cons_of_pos _ (by simp [hc]), Multiset.countP_eq_zero.2
      fun w hw ↦ not_not.2 (mem_sector.2 ⟨(hsB w hw).1.le, (hsB w hw).2.le⟩)]
  rw [intervalSignVariations_def, signVariations_eq_countP_not_mem_sector hcount.le, hcount]

/-- If at most one root of `f` in `R[i]`, counted with multiplicity, lies in the circumscribed
discs on the segment between `a` and `b`, then `V_{a,b}(f) ≤ 1`. -/
private theorem intervalSignVariations_le_one_of_card_filter_le_one {f : R[X]} {a b : R}
    [DecidablePred (· ∈ circumscribedDiscs a b)]
    (h : ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.filter
      (· ∈ circumscribedDiscs a b)).card ≤ 1) :
    intervalSignVariations f a b ≤ 1 := by
  classical
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  rcases eq_or_ne f 0 with rfl | hf0
  · simp [intervalSignVariations_def]
  -- The roots at `b` are not seen by `V_{a,b}`: remove them.
  obtain ⟨g, hfg, hgb⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 b
  have hV (m : ℕ) :
      intervalSignVariations ((X - C b) ^ m * g) a b = intervalSignVariations g a b := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, intervalSignVariations_X_sub_C_mul_right, ih]
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hf0 (by rw [hfg, mul_zero])
  have hle : (g.map ι).roots ≤ (f.map ι).roots := by
    rw [hfg, Polynomial.map_mul, roots_mul (by
      rw [← Polynomial.map_mul, ← hfg]; exact Polynomial.map_ne_zero hf0)]
    exact Multiset.le_add_left _ _
  rw [hfg, hV]
  have hroots := roots_map_homogSubst_natDegree_eq_map_div ι
    (IsAlgClosed.card_roots_map_eq_natDegree_of_injective g ι.injective) (a := a)
    fun h ↦ hgb (dvd_iff_isRoot.2 (by rwa [mem_roots_map hg0, eval₂_at_apply, map_eq_zero] at h))
  -- The other roots outside the discs go to the interior of the sector.
  have key : ((g.homogSubst g.natDegree !![b, a; 1, 1]).map ι).roots.countP (· ∉ sector) ≤ 1 := by
    rw [hroots, Multiset.countP_map]
    refine (Multiset.card_le_card (Multiset.monotone_filter_right _ fun z hz ↦ ?_)).trans
      ((Multiset.card_le_card (Multiset.filter_le_filter _ hle)).trans h)
    by_contra hzD
    have := notMem_circumscribedDiscs_iff.1 hzD
    exact hz (mem_sector.2 ⟨this.1.le, this.2.le⟩)
  rw [intervalSignVariations_def, signVariations_eq_countP_not_mem_sector key]
  exact key

/-- **Short intervals.** If `f` is squarefree and `2 |b - a|` is less than the distance between
any two distinct roots of `f` in `R[i]`, then `V_{a,b}(f) ≤ 1` (Basu–Pollack–Roy, Remark 10.46,
p. 372). The endpoints may be in either order or equal. -/
theorem intervalSignVariations_le_one_of_separated {f : R[X]} (hf : Squarefree f) {a b : R}
    (hsep : ∀ z ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots,
      ∀ w ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z ≠ w →
        4 * (b - a) ^ 2 < (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) :
    intervalSignVariations f a b ≤ 1 := by
  classical
  exact intervalSignVariations_le_one_of_card_filter_le_one
    (card_filter_mem_circumscribedDiscs_le_one
      (nodup_roots (PerfectField.separable_iff_squarefree.2 hf).map) hsep)

/-- **Short intervals, root count.** If `f` is squarefree, `a ≤ b`, and `2(b - a)` is less than
the distance between any two distinct roots of `f` in `R[i]`, then `V_{a,b}(f) ≤ 1` and
`V_{a,b}(f)` is the number of roots of `f` in `(a, b)` (Basu–Pollack–Roy, Remark 10.46,
p. 372). For `a = b` both numbers are `0`. -/
theorem intervalSignVariations_eq_countP_of_separated {f : R[X]} (hf : Squarefree f)
    {a b : R} (hab : a ≤ b)
    (hsep : ∀ z ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots,
      ∀ w ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z ≠ w →
        4 * (b - a) ^ 2 < (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) :
    intervalSignVariations f a b ≤ 1 ∧
      intervalSignVariations f a b = f.roots.countP (fun x => a < x ∧ x < b) := by
  have hle := intervalSignVariations_le_one_of_separated hf hsep
  obtain ⟨k, hk⟩ := exists_intervalSignVariations_eq_countP_add_two_mul f hab
  exact ⟨hle, by omega⟩

end RealClosed

/-- **Termination of Descartes' method.** For a squarefree `f` over an archimedean ordered field
and `a, b` in it, there is `N` such that every interval with endpoints `a + k(b - a)/2ᴺ` and
`a + (k + 1)(b - a)/2ᴺ`, `k < 2ᴺ`, has `V ≤ 1` (Basu–Pollack–Roy, Remark 10.46, p. 372, and
Algorithm 10.4 with its proof of correctness, pp. 373–374, for `a < b`). For `a = b` every such
interval is degenerate and has `V = 0`; `a > b` needs no separate treatment, since `V_{a,b}` is
symmetric in `a, b`. -/
theorem exists_forall_intervalSignVariations_le_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] {f : K[X]} (hf : Squarefree f) (a b : K) :
    ∃ N : ℕ, ∀ k : ℕ, k < 2 ^ N →
      intervalSignVariations f (a + k * (b - a) / 2 ^ N) (a + (k + 1) * (b - a) / 2 ^ N) ≤ 1 := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨0, fun k _ ↦ by simp⟩
  set ψ := ConditionallyCompleteLinearOrderedField.inducedOrderRingHom K ℝ
  set φ : K →+* ℝ := ψ.toRingHom
  have hφ : StrictMono φ := ψ.monotone'.strictMono_of_injective φ.injective
  have hfφ : Squarefree (f.map φ) :=
    (PerfectField.separable_iff_squarefree.2 hf).map.squarefree
  obtain ⟨ε, hε, hsep⟩ :=
    exists_pos_forall_ne_le ((f.map φ).map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0))).roots
  have hba : 0 < 4 * (φ b - φ a) ^ 2 :=
    mul_pos four_pos (sq_pos_of_ne_zero (sub_ne_zero.2 (hφ.injective.ne hab.symm)))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hba) (show (1 / 4 : ℝ) < 1 by norm_num)
  rw [lt_div_iff₀ hba] at hN
  refine ⟨N, fun k _ ↦ ?_⟩
  rw [← intervalSignVariations_map hφ]
  refine intervalSignVariations_le_one_of_separated hfφ fun z hz w hw hzw ↦ ?_
  have e : 4 * (φ (a + (k + 1) * (b - a) / 2 ^ N) - φ (a + k * (b - a) / 2 ^ N)) ^ 2 =
      (1 / 4) ^ N * (4 * (φ b - φ a) ^ 2) := by
    simp only [map_add, map_div₀, map_mul, map_sub, map_pow, map_natCast, map_one, map_ofNat]
    rw [one_div_pow, show (4 : ℝ) ^ N = (2 ^ N) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    field_simp
    ring
  rw [e]
  exact hN.trans_le (hsep z hz w hw hzw)

end Polynomial
