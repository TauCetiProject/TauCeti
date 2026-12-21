/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.FourierSequence
public import TauCeti.Algebra.Polynomial.Roots
public import TauCeti.Algebra.Polynomial.Sturm.Jumps
import TauCeti.FieldTheory.RealClosure.Basic

/-! # The Budan–Fourier theorem

Let `Der(f) = [f, f′, …, f⁽ⁿ⁾]` be the Fourier sequence of a polynomial `f` of degree `n`
(`Polynomial.fourierSequence`) and write `Var(Der f; x)` for its sign variations at `x`
(`TauCeti.Sturm.signVariationsAt`). The Budan–Fourier theorem bounds the number of roots of `f`
in a half-open interval `(a, b]`, counted with multiplicity, by the loss of sign variations
`Var(Der f; a) - Var(Der f; b)`.

Over a real closed field the difference between the loss and the number of roots is a nonnegative
even number, also on the half-lines `(a, +∞)` and `(-∞, b]`, where the Fourier sequence has no
variation at `+∞` and `deg f` variations at `-∞`. Taking `a = 0` on `(0, +∞)` recovers Descartes'
rule of signs, since the variations of `Der(f)` at `0` are those of the coefficients of `f`
(`Polynomial.signVariationsAt_fourierSequence_zero`).

Over an arbitrary ordered field only the inequality survives: `x ^ 2 - 2` loses one variation on
`(0, 2]` but has no rational root there. When `f` has `deg f` roots in the field, counted with
multiplicity, the inequality is an equality.

The proof over a real closed field sums the jumps of the variations at the roots of the entries
of `Der(f)` (`TauCeti.Sturm.signVariationsAt_sub_signVariationsAt_eq_sum`): there is no jump to
the right of any point (`Polynomial.signVariationsRight_fourierSequence`), and the jump to the left
of `c` is the multiplicity of `c` as a root of `f` plus a nonnegative even number
(`Polynomial.exists_signVariationsLeft_fourierSequence`). An ordered field embeds into a real
closed field by a strictly monotone ring homomorphism (`TauCeti.RealClosure.exists_realClosure`),
which preserves the Fourier sequence, its variations and the roots of `f`.

## Main results

* `Polynomial.budan_fourier`: the Budan–Fourier theorem over a real closed field.
* `Polynomial.budan_fourier_atTop`, `Polynomial.budan_fourier_atBot`: its half-line forms.
* `Polynomial.even_natDegree_sub_card_roots`: parity of the number of roots on the whole line.
* `Polynomial.countP_roots_Ioc_eq_sub_signVariationsAt_of_sub_le_one`: exact root counts when
  the loss of variations is at most one.
* `Polynomial.countP_roots_Ioc_add_signVariationsAt_le`: the Budan–Fourier inequality over an
  ordered field, with the half-line forms `Polynomial.countP_roots_Ioi_le_signVariationsAt` and
  `Polynomial.countP_roots_Iic_add_signVariationsAt_le`.
* `Polynomial.signVariationsAt_fourierSequence_eq_of_card_roots_eq_natDegree`: equality for a
  polynomial with `deg f` roots, with half-line forms
  `Polynomial.countP_roots_Ioi_eq_signVariationsAt_of_card_roots_eq_natDegree` and
  `Polynomial.countP_roots_Iic_add_signVariationsAt_eq_of_card_roots_eq_natDegree`.

## References

* S. Basu, R. Pollack, and M.-F. Roy,
  [Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
  second edition, Theorem 2.35 and Remark 2.38.
* M. Mignotte, *Mathematics for Computer Algebra*, Springer, 1992, Theorem 5.4.
-/

public section

namespace Polynomial

open TauCeti.Sturm Finset

/-- A finite set containing the roots of every entry of the Fourier sequence of `f`. -/
private theorem exists_finset_roots_fourierSequence {R : Type*} [CommRing R] [IsDomain R]
    (f : R[X]) :
    ∃ S : Finset R, ∀ p ∈ fourierSequence f, ∀ x ∈ p.roots, x ∈ S := by
  classical
  exact ⟨(fourierSequence f).toFinset.biUnion fun p => p.roots.toFinset, fun p hp x hx =>
    mem_biUnion.2 ⟨p, List.mem_toFinset.2 hp, Multiset.mem_toFinset.2 hx⟩⟩

section RealClosed

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

omit [IsRealClosed R] in
/-- Summed over the points of a finite set `S` containing the roots of `f` and satisfying a
predicate `P`, the jumps `V(r⁻) - V(r)` of the variations of the Fourier sequence add up to the
number of roots of `f` satisfying `P`, counted with multiplicity, plus a nonnegative even number. -/
private theorem exists_sum_signVariationsLeft_sub_fourierSequence (f : R[X]) {S : Finset R}
    (hS : ∀ x ∈ f.roots, x ∈ S) (P : R → Prop) [DecidablePred P] :
    ∃ k : ℕ, ∑ r ∈ S with P r,
      ((signVariationsLeft (fourierSequence f) r : ℤ) - signVariationsAt (fourierSequence f) r) =
        f.roots.countP P + 2 * k := by
  choose k hk using exists_signVariationsLeft_fourierSequence f
  refine ⟨∑ r ∈ S with P r, k r, ?_⟩
  -- The multiplicities of the roots satisfying `P` add up to their number.
  have hcount : ∑ r ∈ S with P r, f.rootMultiplicity r = f.roots.countP P := by
    rw [sum_filter, Multiset.countP_eq_card_filter,
      ← Multiset.sum_count_eq_card fun x hx => hS x (Multiset.mem_of_mem_filter hx)]
    exact sum_congr rfl fun r _ => by rw [Multiset.count_filter, count_roots]
  rw [← hcount]
  push_cast
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => by rw [hk r]; push_cast; ring

/-- **The Budan–Fourier theorem.** Over a real closed field and for `a ≤ b`, the loss of sign
variations `Var(Der f; a) - Var(Der f; b)` of the Fourier sequence of `f` is the number of roots
of `f` in `(a, b]`, counted with multiplicity, plus a nonnegative even number (Basu–Pollack–Roy,
Theorem 2.35). -/
theorem budan_fourier (f : R[X]) {a b : R} (hab : a ≤ b) :
    ∃ k : ℕ, signVariationsAt (fourierSequence f) a =
      signVariationsAt (fourierSequence f) b + f.roots.countP (fun x => a < x ∧ x ≤ b) +
        2 * k := by
  obtain ⟨S, hS⟩ := exists_finset_roots_fourierSequence f
  obtain ⟨k, hk⟩ := exists_sum_signVariationsLeft_sub_fourierSequence f
    (hS f (mem_fourierSequence.2 ⟨0, Nat.zero_le _, rfl⟩)) fun x => a < x ∧ x ≤ b
  have h := signVariationsAt_sub_signVariationsAt_eq_sum hab fun p hp x hx _ => hS p hp x hx
  simp only [signVariationsRight_fourierSequence, sub_self, sum_const_zero, zero_add, hk] at h
  exact ⟨k, by omega⟩

/-- **The Budan–Fourier theorem on `(a, +∞)`.** Over a real closed field, the number
`Var(Der f; a)` of sign variations of the Fourier sequence of `f` at `a` is the number of roots of
`f` in `(a, +∞)`, counted with multiplicity, plus a nonnegative even number (Basu–Pollack–Roy,
Theorem 2.35, with `b = +∞`). -/
theorem budan_fourier_atTop (f : R[X]) (a : R) :
    ∃ k : ℕ, signVariationsAt (fourierSequence f) a = f.roots.countP (a < ·) + 2 * k := by
  obtain ⟨S, hS⟩ := exists_finset_roots_fourierSequence f
  obtain ⟨k, hk⟩ := exists_sum_signVariationsLeft_sub_fourierSequence f
    (hS f (mem_fourierSequence.2 ⟨0, Nat.zero_le _, rfl⟩)) (a < ·)
  have h := signVariationsAt_sub_signVariationsAtTop_eq_sum a fun p hp x hx _ => hS p hp x hx
  simp only [signVariationsRight_fourierSequence, sub_self, sum_const_zero, zero_add, hk,
    signVariationsAtTop_fourierSequence] at h
  exact ⟨k, by omega⟩

/-- **The Budan–Fourier theorem on `(-∞, b]`.** Over a real closed field, the loss of sign
variations `Var(Der f; -∞) - Var(Der f; b)` of the Fourier sequence of `f` is the number of roots
of `f` in `(-∞, b]`, counted with multiplicity, plus a nonnegative even number (Basu–Pollack–Roy,
Theorem 2.35, with `a = -∞`). -/
theorem budan_fourier_atBot (f : R[X]) (b : R) :
    ∃ k : ℕ, signVariationsAtBot (fourierSequence f) =
      signVariationsAt (fourierSequence f) b + f.roots.countP (· ≤ b) + 2 * k := by
  obtain ⟨S, hS⟩ := exists_finset_roots_fourierSequence f
  obtain ⟨k, hk⟩ := exists_sum_signVariationsLeft_sub_fourierSequence f
    (hS f (mem_fourierSequence.2 ⟨0, Nat.zero_le _, rfl⟩)) (· ≤ b)
  have h := signVariationsAtBot_sub_signVariationsAt_eq_sum b fun p hp x hx _ => hS p hp x hx
  simp only [signVariationsRight_fourierSequence, sub_self, sum_const_zero, zero_add, hk] at h
  exact ⟨k, by omega⟩

/-- Over a real closed field, the degree of a polynomial minus its number of roots, counted
with multiplicity, is even. -/
theorem even_natDegree_sub_card_roots (f : R[X]) : Even (f.natDegree - f.roots.card) := by
  obtain ⟨k, hk⟩ := budan_fourier_atBot f 0
  obtain ⟨l, hl⟩ := budan_fourier_atTop f 0
  rw [signVariationsAtBot_fourierSequence] at hk
  have hsplit := Multiset.card_eq_countP_add_countP (p := (· ≤ (0 : R))) f.roots
  simp only [not_le] at hsplit
  exact ⟨k + l, by omega⟩

/-- Over a real closed field, a loss of at most one sign variation on `(a, b]` is exactly the
number of roots in that interval, counted with multiplicity. -/
theorem countP_roots_Ioc_eq_sub_signVariationsAt_of_sub_le_one (f : R[X]) {a b : R}
    (hab : a ≤ b)
    (h : signVariationsAt (fourierSequence f) a - signVariationsAt (fourierSequence f) b ≤ 1) :
    f.roots.countP (fun x => a < x ∧ x ≤ b) =
      signVariationsAt (fourierSequence f) a - signVariationsAt (fourierSequence f) b := by
  obtain ⟨k, hk⟩ := budan_fourier f hab
  omega

end RealClosed

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The Budan–Fourier inequality.** Over an ordered field and for `a ≤ b`, the number of roots
of `f` in `(a, b]`, counted with multiplicity, is at most the loss of sign variations
`Var(Der f; a) - Var(Der f; b)` of the Fourier sequence of `f` (Basu–Pollack–Roy, Theorem 2.35,
over a real closed field). -/
theorem countP_roots_Ioc_add_signVariationsAt_le (f : K[X]) {a b : K} (hab : a ≤ b) :
    f.roots.countP (fun x => a < x ∧ x ≤ b) + signVariationsAt (fourierSequence f) b ≤
      signVariationsAt (fourierSequence f) a := by
  obtain ⟨R, _, _, _, _, ι, hι, -⟩ := TauCeti.RealClosure.exists_realClosure K
  obtain ⟨k, hk⟩ := budan_fourier (f.map ι) (hι.monotone hab)
  have hc := countP_roots_comp_le f hι.injective fun y => ι a < y ∧ y ≤ ι b
  simp only [hι.lt_iff_lt, hι.le_iff_le] at hc
  rw [signVariationsAt_fourierSequence_map f hι, signVariationsAt_fourierSequence_map f hι] at hk
  omega

/-- **The Budan–Fourier inequality on `(a, +∞)`.** Over an ordered field, the number of roots of
`f` in `(a, +∞)`, counted with multiplicity, is at most the number `Var(Der f; a)` of sign
variations of the Fourier sequence of `f` at `a`. -/
theorem countP_roots_Ioi_le_signVariationsAt (f : K[X]) (a : K) :
    f.roots.countP (a < ·) ≤ signVariationsAt (fourierSequence f) a := by
  obtain ⟨R, _, _, _, _, ι, hι, -⟩ := TauCeti.RealClosure.exists_realClosure K
  obtain ⟨k, hk⟩ := budan_fourier_atTop (f.map ι) (ι a)
  have hc := countP_roots_comp_le f hι.injective (ι a < ·)
  simp only [hι.lt_iff_lt] at hc
  rw [signVariationsAt_fourierSequence_map f hι] at hk
  omega

/-- **The Budan–Fourier inequality on `(-∞, b]`.** Over an ordered field, the number of roots of
`f` in `(-∞, b]`, counted with multiplicity, is at most the loss of sign variations
`Var(Der f; -∞) - Var(Der f; b)` of the Fourier sequence of `f`. -/
theorem countP_roots_Iic_add_signVariationsAt_le (f : K[X]) (b : K) :
    f.roots.countP (· ≤ b) + signVariationsAt (fourierSequence f) b ≤
      signVariationsAtBot (fourierSequence f) := by
  obtain ⟨R, _, _, _, _, ι, hι, -⟩ := TauCeti.RealClosure.exists_realClosure K
  obtain ⟨k, hk⟩ := budan_fourier_atBot (f.map ι) (ι b)
  have hc := countP_roots_comp_le f hι.injective (· ≤ ι b)
  simp only [hι.le_iff_le] at hc
  rw [signVariationsAt_fourierSequence_map f hι, signVariationsAtBot_fourierSequence,
    natDegree_map_eq_of_injective hι.injective] at hk
  rw [signVariationsAtBot_fourierSequence]
  omega

/-- **The Budan–Fourier theorem for split polynomials.** If `f` has `deg f` roots in the ordered
field `K`, counted with multiplicity, and `a ≤ b`, then the loss of sign variations
`Var(Der f; a) - Var(Der f; b)` of the Fourier sequence of `f` is exactly the number of roots of
`f` in `(a, b]` (Basu–Pollack–Roy, Remark 2.38). -/
theorem signVariationsAt_fourierSequence_eq_of_card_roots_eq_natDegree (f : K[X])
    (hf : Multiset.card f.roots = f.natDegree) {a b : K} (hab : a ≤ b) :
    signVariationsAt (fourierSequence f) a =
      signVariationsAt (fourierSequence f) b + f.roots.countP (fun x => a < x ∧ x ≤ b) := by
  have h₁ := countP_roots_Iic_add_signVariationsAt_le f a
  have h₂ := countP_roots_Ioc_add_signVariationsAt_le f hab
  have h₃ := countP_roots_Ioi_le_signVariationsAt f b
  rw [signVariationsAtBot_fourierSequence] at h₁
  -- The three intervals `(-∞, a]`, `(a, b]` and `(b, +∞)` partition the roots, and the three
  -- inequalities add up to `deg f ≤ deg f`, so each is an equality.
  have hsplit : Multiset.card f.roots = f.roots.countP (· ≤ a) +
      f.roots.countP (fun x => a < x ∧ x ≤ b) + f.roots.countP (b < ·) := by
    rw [Multiset.card_eq_countP_add_countP (p := (· ≤ b)),
      Multiset.countP_eq_countP_filter_add _ (· ≤ b) (· ≤ a)]
    simp only [Multiset.countP_filter, not_le,
      and_iff_right_of_imp (fun h : _ ≤ a => h.trans hab), and_comm]
  omega

/-- For a polynomial with `deg f` roots in an ordered field, the number of roots in `(a, +∞)`,
counted with multiplicity, is exactly the number of variations of its Fourier sequence at `a`. -/
theorem countP_roots_Ioi_eq_signVariationsAt_of_card_roots_eq_natDegree (f : K[X])
    (hf : f.roots.card = f.natDegree) (a : K) :
    f.roots.countP (a < ·) = signVariationsAt (fourierSequence f) a := by
  have h₁ := countP_roots_Iic_add_signVariationsAt_le f a
  have h₂ := countP_roots_Ioi_le_signVariationsAt f a
  rw [signVariationsAtBot_fourierSequence] at h₁
  have hsplit := Multiset.card_eq_countP_add_countP (p := (· ≤ a)) f.roots
  simp only [not_le] at hsplit
  omega

/-- For a polynomial with `deg f` roots in an ordered field, the number of roots in `(-∞, b]`,
counted with multiplicity, is exactly the loss of variations from `-∞` to `b`. -/
theorem countP_roots_Iic_add_signVariationsAt_eq_of_card_roots_eq_natDegree (f : K[X])
    (hf : f.roots.card = f.natDegree) (b : K) :
    f.roots.countP (· ≤ b) + signVariationsAt (fourierSequence f) b =
      signVariationsAtBot (fourierSequence f) := by
  rw [← countP_roots_Ioi_eq_signVariationsAt_of_card_roots_eq_natDegree f hf b,
    signVariationsAtBot_fourierSequence, ← hf]
  simpa only [not_le] using
    (Multiset.card_eq_countP_add_countP (p := (· ≤ b)) f.roots).symm

end OrderedField

end Polynomial
