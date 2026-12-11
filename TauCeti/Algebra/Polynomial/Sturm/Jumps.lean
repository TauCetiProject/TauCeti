/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Sturm.Infinity
public import TauCeti.Data.Finset.Jumps

/-! # Sign variations of a polynomial list change only at zeros

Over a real closed field the sign variations `TauCeti.Sturm.signVariationsAt cs x` of a list of
polynomials are constant on every interval on which no nonzero entry vanishes, so they change
only at the finitely many zeros of the entries. At a point `r` the change splits into the
jump `V(r⁻) - V(r)` from the left-hand variations `TauCeti.Sturm.signVariationsLeft cs r` to
the variations at `r`, and the jump `V(r) - V(r⁺)` from those to the right-hand variations
`TauCeti.Sturm.signVariationsRight cs r`. This file sums these jumps: for `a ≤ b` and every
finite set `S` containing the roots in `[a, b]` of the entries (`Polynomial.roots`, so the zero
polynomial has none), `V(a) - V(b)` is the sum of the right jumps `V(r) - V(r⁺)` over
`r ∈ S ∩ [a, b)` plus the sum of the left jumps `V(r⁻) - V(r)` over `r ∈ S ∩ (a, b]`, and
similarly on half-lines with the variations at `±∞`.

Nothing is assumed of the list: it may contain zero polynomials, and its entries need not form
a Sturm chain. The decomposition reduces a count of sign variations along an interval to the
local behaviour of the list at the zeros of its entries, as in the proof of the Budan–Fourier
theorem, where the list is the sequence of derivatives of a polynomial.

## Main declarations

* `TauCeti.Sturm.signVariationsAt_sub_signVariationsAt_eq_sum`: the decomposition on `[a, b]`.
* `TauCeti.Sturm.signVariationsAt_sub_signVariationsAtTop_eq_sum`: on `[a, +∞)`.
* `TauCeti.Sturm.signVariationsAtBot_sub_signVariationsAt_eq_sum`: on `(-∞, b]`.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, proof of Theorem 2.35 (the Budan–Fourier theorem).
-/

public section

namespace TauCeti.Sturm

open Polynomial Set

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

section ForallMem

/-! The decomposition when `S` contains the zeros in `[a, b]` of every entry. For `a < b` this
forces the entries to be nonzero; the general case follows by deleting the zero entries. -/

variable {cs : List R[X]} {S : Finset R} {a b : R}

/-- Between two points of `[a, b]`, with no point of `S` between them, the variations are
constant. -/
private theorem eq_of_forall_notMem (hS : ∀ p ∈ cs, ∀ x ∈ Icc a b, p.eval x = 0 → x ∈ S)
    {c d : R} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hno : ∀ x ∈ S, x ∉ Icc c d) :
    signVariationsAt cs c = signVariationsAt cs d :=
  signVariationsAt_const cs hcd fun q hq x hx hqx =>
    hno x (hS q hq x ⟨hac.trans hx.1, hx.2.trans hdb⟩ hqx) hx

/-- If no point of `S` lies in `(r, d]`, the right-hand variations at `r` are those at `d`. -/
private theorem signVariationsRight_eq_of_forall_notMem
    (hS : ∀ p ∈ cs, ∀ x ∈ Icc a b, p.eval x = 0 → x ∈ S) {r d : R} (har : a ≤ r) (hrd : r < d)
    (hdb : d ≤ b) (hno : ∀ x ∈ S, x ∉ Ioc r d) :
    signVariationsRight cs r = signVariationsAt cs d := by
  obtain ⟨u, hru, hu⟩ := exists_signVariationsRight cs r
  obtain ⟨x, hrx, hx⟩ := exists_between (lt_min hru hrd)
  rw [← hu x ⟨hrx, hx.trans_le (min_le_left _ _)⟩]
  exact eq_of_forall_notMem hS (har.trans hrx.le) (hx.le.trans (min_le_right _ _)) hdb
    fun y hy hyI => hno y hy ⟨hrx.trans_le hyI.1, hyI.2⟩

/-- If no point of `S` lies in `[c, r)`, the variations at `c` are the left-hand variations
at `r`. -/
private theorem signVariationsLeft_eq_of_forall_notMem
    (hS : ∀ p ∈ cs, ∀ x ∈ Icc a b, p.eval x = 0 → x ∈ S) {c r : R} (hac : a ≤ c) (hcr : c < r)
    (hrb : r ≤ b) (hno : ∀ x ∈ S, x ∉ Ico c r) :
    signVariationsAt cs c = signVariationsLeft cs r := by
  obtain ⟨l, hlr, hl⟩ := exists_signVariationsLeft cs r
  obtain ⟨x, hx, hxr⟩ := exists_between (max_lt hlr hcr)
  rw [← hl x ⟨(le_max_left _ _).trans_lt hx, hxr⟩]
  exact eq_of_forall_notMem hS hac ((le_max_right _ _).trans hx.le) (hxr.le.trans hrb)
    fun y hy hyI => hno y hy ⟨hyI.1, hyI.2.trans_lt hxr⟩

/-- On `(a, b)`, the right-hand variations at `a` minus the left-hand variations at `b` is the
sum of the jumps `V(r⁻) - V(r⁺)` over the points `r` of `S` in `(a, b)`. -/
private theorem signVariationsRight_sub_signVariationsLeft_eq_sum
    (hS : ∀ p ∈ cs, ∀ x ∈ Icc a b, p.eval x = 0 → x ∈ S) (hab : a < b) :
    (signVariationsRight cs a : ℤ) - signVariationsLeft cs b =
      ∑ r ∈ S with a < r ∧ r < b, ((signVariationsLeft cs r : ℤ) - signVariationsRight cs r) := by
  -- Move the endpoints inwards to points `c < d` outside `S`, with no point of `S` in `(a, c]`
  -- or in `[d, b)`, and sum the jumps at the points of `S` in `(c, d)`.
  obtain ⟨c, hac, hcb, hc⟩ := Finset.exists_right_gap S hab
  obtain ⟨d, hcd, hdb, hd⟩ := Finset.exists_left_gap S hcb
  rw [signVariationsRight_eq_of_forall_notMem hS le_rfl hac hcb.le
      fun x hx hxI => (hc x hx hxI.1).not_ge hxI.2,
    ← signVariationsLeft_eq_of_forall_notMem hS (hac.trans hcd).le hdb le_rfl
      fun x hx hxI => (hd x hx hxI.2).not_ge hxI.1,
    ← (Finset.filter_congr fun r hr => ⟨fun h => ⟨hac.trans h.1, h.2.trans hdb⟩,
      fun h => ⟨hc r hr h.1, hd r hr h.2⟩⟩ :
        S.filter (fun r => c < r ∧ r < d) = S.filter (fun r => a < r ∧ r < b))]
  refine Finset.sum_jumps S (fun x => (signVariationsAt cs x : ℤ)) _
    (fun a' b' ha' hb' hab' hno => ?_) (fun a' r b' ha' hb' har hrb _ hsingle => ?_) hcd
    (fun h => (hc c h hac).false) (fun h => (hd d h hdb).false)
  · simp only [eq_of_forall_notMem hS (hac.le.trans ha') hab'.le (hb'.trans hdb.le) hno]
  · rw [signVariationsLeft_eq_of_forall_notMem hS (hac.le.trans ha') har
        (hrb.le.trans (hb'.trans hdb.le)) fun x hx hxI =>
          hxI.2.ne (hsingle x hx (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hrb.le) hxI)),
      signVariationsRight_eq_of_forall_notMem hS (hac.le.trans (ha'.trans har.le))
        hrb (hb'.trans hdb.le) fun x hx hxI =>
          hxI.1.ne' (hsingle x hx ⟨har.le.trans hxI.1.le, hxI.2⟩)]

/-- The decomposition on `[a, b]` when `S` contains the zeros in `[a, b]` of every entry. -/
private theorem sub_eq_sum_of_forall_mem (hab : a ≤ b)
    (hS : ∀ p ∈ cs, ∀ x ∈ Icc a b, p.eval x = 0 → x ∈ S) :
    (signVariationsAt cs a : ℤ) - signVariationsAt cs b =
      ∑ r ∈ S with a ≤ r ∧ r < b, ((signVariationsAt cs r : ℤ) - signVariationsRight cs r) +
        ∑ r ∈ S with a < r ∧ r ≤ b, ((signVariationsLeft cs r : ℤ) - signVariationsAt cs r) := by
  classical
  rcases hab.eq_or_lt with rfl | hab
  · simp [Finset.filter_false_of_mem]
  set f : R → ℤ := fun r => (signVariationsAt cs r : ℤ) - signVariationsRight cs r
  set g : R → ℤ := fun r => (signVariationsLeft cs r : ℤ) - signVariationsAt cs r
  -- Split off the endpoint `a` from `[a, b)` and the endpoint `b` from `(a, b]`. At an endpoint
  -- outside `S` no entry vanishes, so the jump there is `0`.
  have hpt (r : R) (hr : r ∈ Icc a b) (φ : R → ℤ)
      (hφ : (∀ p ∈ cs, p.eval r ≠ 0) → φ r = 0) : ∑ x ∈ S with x = r, φ x = φ r := by
    rw [Finset.sum_filter, Finset.sum_ite_eq']
    split_ifs with hrS
    · rfl
    · exact (hφ fun p hp hpr => hrS (hS p hp r hr hpr)).symm
  have hIco : ∑ r ∈ S with a ≤ r ∧ r < b, f r = f a + ∑ r ∈ S with a < r ∧ r < b, f r := by
    rw [← hpt a ⟨le_rfl, hab.le⟩ f fun h => by simp [f, signVariationsRight_eq_signVariationsAt h],
      ← Finset.sum_union (Finset.disjoint_filter.mpr fun r _ h h' => h'.1.ne' h),
      ← Finset.filter_or]
    exact Finset.sum_congr (Finset.filter_congr fun r _ => by grind) fun _ _ => rfl
  have hIoc : ∑ r ∈ S with a < r ∧ r ≤ b, g r = ∑ r ∈ S with a < r ∧ r < b, g r + g b := by
    rw [← hpt b ⟨hab.le, le_rfl⟩ g fun h => by simp [g, signVariationsLeft_eq_signVariationsAt h],
      ← Finset.sum_union (Finset.disjoint_filter.mpr fun r _ h h' => h.2.ne h'),
      ← Finset.filter_or]
    exact Finset.sum_congr (Finset.filter_congr fun r _ => by grind) fun _ _ => rfl
  have hjumps := signVariationsRight_sub_signVariationsLeft_eq_sum hS hab
  have hfg : ∑ r ∈ S with a < r ∧ r < b,
      ((signVariationsLeft cs r : ℤ) - signVariationsRight cs r) =
      ∑ r ∈ S with a < r ∧ r < b, f r + ∑ r ∈ S with a < r ∧ r < b, g r := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [f, g]; ring
  rw [hIco, hIoc]
  simp only [f, g] at hjumps hfg ⊢
  linarith

end ForallMem

variable {cs : List R[X]} {S : Finset R}

/-- **Sign variations change only at zeros.** Let `S` be a finite set containing the roots in
`[a, b]` of the entries of a polynomial list `cs` over a real closed field. Then the
variations of `cs` drop from `a` to `b` by the sum of the right jumps `V(r) - V(r⁺)` over the
points `r` of `S` in `[a, b)` and the left jumps `V(r⁻) - V(r)` over the points of `S` in
`(a, b]`. -/
theorem signVariationsAt_sub_signVariationsAt_eq_sum {a b : R} (hab : a ≤ b)
    (hS : ∀ p ∈ cs, ∀ x ∈ p.roots, x ∈ Icc a b → x ∈ S) :
    (signVariationsAt cs a : ℤ) - signVariationsAt cs b =
      ∑ r ∈ S with a ≤ r ∧ r < b, ((signVariationsAt cs r : ℤ) - signVariationsRight cs r) +
        ∑ r ∈ S with a < r ∧ r ≤ b, ((signVariationsLeft cs r : ℤ) - signVariationsAt cs r) := by
  have h := sub_eq_sum_of_forall_mem (cs := cs.filter fun p ↦ !decide (p = 0)) (S := S)
    hab (by simpa using fun p hp hp0 x hx hpx => hS p hp x ((mem_roots hp0).mpr hpx) hx)
  simpa using h

/-- **Sign variations change only at zeros, on `[a, +∞)`.** Let `S` be a finite set containing
the roots in `[a, +∞)` of the entries of a polynomial list `cs` over a real closed field. Then
the variations of `cs` drop from `a` to `+∞` by the sum of the right jumps `V(r) - V(r⁺)` over
the points `r` of `S` in `[a, +∞)` and the left jumps `V(r⁻) - V(r)` over the points of `S` in
`(a, +∞)`. -/
theorem signVariationsAt_sub_signVariationsAtTop_eq_sum (a : R)
    (hS : ∀ p ∈ cs, ∀ x ∈ p.roots, a ≤ x → x ∈ S) :
    (signVariationsAt cs a : ℤ) - signVariationsAtTop cs =
      ∑ r ∈ S with a ≤ r, ((signVariationsAt cs r : ℤ) - signVariationsRight cs r) +
        ∑ r ∈ S with a < r, ((signVariationsLeft cs r : ℤ) - signVariationsAt cs r) := by
  -- Apply the decomposition up to a point `b` beyond `S` and realizing the variations at `+∞`.
  obtain ⟨B, hB⟩ := exists_signVariationsAtTop cs
  obtain ⟨M, hM⟩ := S.bddAbove
  set b := max a (max B M) + 1
  have hab : a < b := (le_max_left _ _).trans_lt (lt_add_one _)
  have hBb : B < b := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have hSb (r : R) (hr : r ∈ S) : r < b :=
    ((hM hr).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt (lt_add_one _)
  rw [← hB b hBb, signVariationsAt_sub_signVariationsAt_eq_sum hab.le
    fun p hp x hx hxI => hS p hp x hx hxI.1]
  congr 1 <;> refine Finset.sum_congr (Finset.filter_congr fun r hr => ?_) fun _ _ => rfl
  · simp [hSb r hr]
  · simp [(hSb r hr).le]

/-- **Sign variations change only at zeros, on `(-∞, b]`.** Let `S` be a finite set containing
the roots in `(-∞, b]` of the entries of a polynomial list `cs` over a real closed field. Then
the variations of `cs` drop from `-∞` to `b` by the sum of the right jumps `V(r) - V(r⁺)` over
the points `r` of `S` in `(-∞, b)` and the left jumps `V(r⁻) - V(r)` over the points of `S` in
`(-∞, b]`. -/
theorem signVariationsAtBot_sub_signVariationsAt_eq_sum (b : R)
    (hS : ∀ p ∈ cs, ∀ x ∈ p.roots, x ≤ b → x ∈ S) :
    (signVariationsAtBot cs : ℤ) - signVariationsAt cs b =
      ∑ r ∈ S with r < b, ((signVariationsAt cs r : ℤ) - signVariationsRight cs r) +
        ∑ r ∈ S with r ≤ b, ((signVariationsLeft cs r : ℤ) - signVariationsAt cs r) := by
  -- Apply the decomposition from a point `a` below `S` and realizing the variations at `-∞`.
  obtain ⟨B, hB⟩ := exists_signVariationsAtBot cs
  obtain ⟨M, hM⟩ := S.bddBelow
  set a := min b (min B M) - 1
  have hab : a < b := (sub_one_lt _).trans_le (min_le_left _ _)
  have haB : a < B := (sub_one_lt _).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have haS (r : R) (hr : r ∈ S) : a < r :=
    (sub_one_lt _).trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (hM hr))
  rw [← hB a haB, signVariationsAt_sub_signVariationsAt_eq_sum hab.le
    fun p hp x hx hxI => hS p hp x hx hxI.2]
  congr 1 <;> refine Finset.sum_congr (Finset.filter_congr fun r hr => ?_) fun _ _ => rfl
  · simp [(haS r hr).le]
  · simp [haS r hr]

end TauCeti.Sturm
