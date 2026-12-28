/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.BesselPotential
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Basic
import TauCeti.Data.Int.Cast.Basic
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Remainder

/-!
# Exponent classes of classical symbols

The expansion `a ∼ ∑ⱼ χ(ξ) a_{m-j}(x, ξ)` of a classical symbol of order `m` runs through the
degrees `m, m - 1, m - 2, …`, which all lie in one class of `ℝ / ℤ`, its *exponent class*. This
file shows that the exponent classes do not interact: classical symbols whose orders are pairwise
incongruent modulo `ℤ` are linearly independent modulo smoothing symbols
(`TauCeti.ClassicalSymbol.isSmoothing_toSymbol_of_sum`). If a sum of such symbols is smoothing, look
at the largest degree in which one of the expansions has a nonzero term. By incongruence only one
symbol of the family has a term in that degree, so the cut-off of this term is a symbol of lower
order, and a homogeneous symbol with that property vanishes
(`TauCeti.HomogeneousSymbol.eq_zero_of_coefficient_eq_cutoffSymbol`).

Two consequences delimit the one-step classical calculus.

* The inclusions `TauCeti.ClassicalSymbol.inclusion` of the order `m - k`, `k ∈ ℕ`, in the order
  `m` are the only ones: if a classical symbol of order `m'` with nonzero principal symbol is also
  a classical symbol of order `m`, then `m' = m - k` for a natural number `k`.
* The classical symbols of all orders are not closed under addition: the sum of two classical
  symbols whose orders differ by a noninteger is classical, of any order whatsoever, only if one of
  the two is smoothing. For instance, in positive dimension, `⟨ξ / 2π⟩ ^ s + 1` is not classical
  when `s` is not an integer, although it is a symbol of order `max s 0`.

## Main results

* `TauCeti.ClassicalSymbol.isSmoothing_toSymbol_of_sum`: classical symbols of pairwise incongruent
  orders are independent modulo smoothing symbols.
* `TauCeti.ClassicalSymbol.isSmoothing_toSymbol_of_coefficient_eq`: a symbol that is classical of
  two orders with a noninteger difference is smoothing.
* `TauCeti.ClassicalSymbol.exists_nat_eq_sub_of_principal_ne_zero`: a classical symbol of order
  `m'` with nonzero principal symbol is classical of order `m` only if `m' = m - k`, `k ∈ ℕ`.
* `TauCeti.ClassicalSymbol.isSmoothing_or_isSmoothing_of_coefficient_eq_add`: a classical sum of
  two classical symbols whose orders differ by a noninteger has a smoothing summand.
* `TauCeti.ClassicalSymbol.exists_coefficient_eq_add_iff`: a sum is classical at some order
  exactly when the two orders are congruent or one summand is smoothing.
* `TauCeti.ClassicalSymbol.coefficient_ne_besselPotential_add_const`: in positive dimension,
  `⟨ξ / 2π⟩ ^ s + T` is not a classical symbol when `s` is not an integer and `T ≠ 0`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (Definition
  18.1.5 and the discussion of polyhomogeneous symbols).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter I, §3.7 (classical
  symbols and operators).
-/

public section

namespace TauCeti

open HomogeneousSymbol

namespace ClassicalSymbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m m' r : ℝ}

/-! ### Independence modulo smoothing symbols -/

/-- **Classical symbols of incongruent orders are independent modulo smoothing symbols.** Let `a i`,
`i ∈ s`, be finitely many classical symbols whose orders `m i` are pairwise incongruent modulo `ℤ`.
If the sum of their coefficients is the coefficient of a smoothing symbol, then every `a i` is
smoothing. -/
theorem isSmoothing_toSymbol_of_sum {ι : Type*} {s : Finset ι} {m : ι → ℝ}
    (hm : (s : Set ι).Pairwise fun i j ↦ ∀ k : ℤ, m i - m j ≠ k)
    {a : ∀ i, ClassicalSymbol n V W (m i)} {b : Symbol n V W r} (hb : b.IsSmoothing)
    (h : b.coefficient = ∑ i ∈ s, (a i).toSymbol.coefficient) {i : ι} (hi : i ∈ s) :
    (a i).toSymbol.IsSmoothing := by
  classical
  -- `J i` is the index of the first nonzero term of `a i`, if there is one.
  have hJ (i : ι) : ∃ J : ℕ, (∀ j < J, (a i).term j = 0) ∧
      (¬(a i).toSymbol.IsSmoothing → (a i).term J ≠ 0) := by
    by_cases ha : ∃ j, (a i).term j ≠ 0
    · exact ⟨Nat.find ha, fun j hj ↦ not_not.1 (Nat.find_min ha hj), fun _ ↦ Nat.find_spec ha⟩
    · exact ⟨0, by simp, fun h ↦ (h <| (a i).isSmoothing_toSymbol_iff.2 <| by simpa using ha).elim⟩
  choose J hJ₀ hJ₁ using hJ
  by_contra hai
  -- Among the nonsmoothing symbols, `a i₀` has the nonzero term of largest degree.
  obtain ⟨i₀, hi₀, hmax⟩ := (s.filter fun i ↦ ¬(a i).toSymbol.IsSmoothing).exists_max_image
    (fun i ↦ m i - J i) ⟨i, Finset.mem_filter.2 ⟨hi, hai⟩⟩
  obtain ⟨hi₀s, hai₀⟩ := Finset.mem_filter.1 hi₀
  refine hJ₁ i₀ hai₀ ?_
  let χ : FrequencyCutoff (CoordinateSpace n) := default
  -- All other symbols have order less than that degree: the degrees are incongruent.
  obtain ⟨r₁, hr₁, c, hc⟩ := Symbol.exists_lt_coefficient_eq_sum (s := s.erase i₀)
    (d := m i₀ - J i₀) (f := fun i ↦ (a i).toSymbol.coefficient) fun i hi ↦ by
      obtain ⟨hne, his⟩ := Finset.mem_erase.1 hi
      by_cases hs : (a i).toSymbol.IsSmoothing
      · exact ⟨_, sub_one_lt _, Symbol.isSmoothing_iff.1 hs _⟩
      · refine ⟨m i - J i, (hmax i (Finset.mem_filter.2 ⟨his, hs⟩)).lt_of_ne fun heq ↦
          hm his hi₀s hne (J i - J i₀) (by push_cast; linarith), (a i).remainder χ (J i),
          coefficient_remainder_of_forall_lt_term_eq_zero _ χ (hJ₀ i)⟩
  -- Hence so has the cut-off of the term, which therefore vanishes.
  obtain ⟨b', hb'⟩ := Symbol.isSmoothing_iff.1 hb r₁
  refine eq_zero_of_coefficient_eq_cutoffSymbol χ
    (m' := max r₁ (m i₀ - (J i₀ + 1 : ℕ))) (max_lt hr₁ (by push_cast; linarith))
    (Symbol.inclusion (le_max_left _ _) (b' - c) -
      Symbol.inclusion (le_max_right _ _) ((a i₀).remainder χ (J i₀ + 1))) ?_
  rw [Symbol.coefficient_sub, Symbol.coefficient_inclusion, Symbol.coefficient_inclusion,
    Symbol.coefficient_sub, hb', hc, h, ← Finset.add_sum_erase s _ hi₀s,
    coefficient_remainder_succ, coefficient_remainder_of_forall_lt_term_eq_zero _ χ (hJ₀ i₀)]
  abel

/-- **A symbol that is classical of two incongruent orders is smoothing.** If a classical symbol of
order `m` has the coefficient of a classical symbol of order `m'` and `m - m'` is not an integer,
then it is smoothing. -/
theorem isSmoothing_toSymbol_of_coefficient_eq (hm : ∀ k : ℤ, m - m' ≠ k)
    {a : ClassicalSymbol n V W m} {b : ClassicalSymbol n V W m'}
    (h : a.toSymbol.coefficient = b.toSymbol.coefficient) : a.toSymbol.IsSmoothing := by
  have hm' (k : ℤ) : m' - m ≠ k := fun hk ↦ hm (-k) (by push_cast; linarith)
  refine isSmoothing_toSymbol_of_sum (s := Finset.univ) (m := fun i : Bool ↦ bif i then m else m')
    (a := fun | true => a | false => -b) (i := true) ?_ (b := (0 : Symbol n V W 0))
    Symbol.isSmoothing_zero ?_ (Finset.mem_univ _)
  · rintro (_ | _) - (_ | _) - hij <;> simp_all
  · simp [h]

/-- A symbol with nonzero principal symbol cannot satisfy the estimates of any lower order. -/
theorem le_of_principal_ne_zero_of_coefficient_eq {a : ClassicalSymbol n V W m}
    (ha : a.principal ≠ 0) {s : Symbol n V W m'}
    (h : a.toSymbol.coefficient = s.coefficient) : m ≤ m' := by
  by_contra! hlt
  apply ha
  rw [← principal_zero]
  exact HomogeneousSymbol.ext_of_ne_zero fun x ξ _ ↦
    coefficient_principal_eq_of_forall_coefficient_eq_add hlt (t := s) (x := x)
      (fun η ↦ by simp [h]) ξ

/-- A nonsmoothing classical symbol has a first nonzero homogeneous term. Removing the
preceding zeros realizes the same coefficient at an order lower by a natural number. -/
theorem exists_principal_ne_zero_of_not_isSmoothing {a : ClassicalSymbol n V W m}
    (ha : ¬a.toSymbol.IsSmoothing) :
    ∃ k : ℕ, ∃ b : ClassicalSymbol n V W (m - k),
      b.toSymbol.coefficient = a.toSymbol.coefficient ∧ b.principal ≠ 0 := by
  by_contra! h
  apply ha
  rw [Symbol.isSmoothing_iff_forall_nat]
  intro k
  suffices ∃ b : ClassicalSymbol n V W (m - k),
      b.toSymbol.coefficient = a.toSymbol.coefficient from
    this.elim fun b hb ↦ ⟨b.toSymbol, hb⟩
  induction k with
  | zero =>
    rw [Nat.cast_zero, sub_zero]
    exact ⟨a, rfl⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := (principal_eq_zero_iff_exists_inclusion b).1 (h k b hb)
    rw [Nat.cast_succ, ← sub_sub]
    exact ⟨c, by rw [← hb, ← hc, toSymbol_inclusion, Symbol.coefficient_inclusion]⟩

/-- **The only inclusions of orders are in integer steps.** If a classical symbol of order `m'` with
nonzero principal symbol has the coefficient of a classical symbol of order `m`, then `m' = m - k`
for a natural number `k`. Conversely, `TauCeti.ClassicalSymbol.inclusion` includes the order `m - k`
in the order `m`. -/
theorem exists_nat_eq_sub_of_principal_ne_zero {a : ClassicalSymbol n V W m'}
    (ha : a.principal ≠ 0) {b : ClassicalSymbol n V W m}
    (h : a.toSymbol.coefficient = b.toSymbol.coefficient) : ∃ k : ℕ, m' = m - k := by
  by_contra! hk
  -- Otherwise `a` has the coefficient of a symbol of order `m' - 1`.
  refine ha (a.principal_eq_zero_iff.2 ?_)
  rcases forall_sub_ne_intCast_or_exists_nat_eq_sub_one_sub hk with hm | ⟨l, hl⟩
  · exact Symbol.isSmoothing_iff.1 (isSmoothing_toSymbol_of_coefficient_eq hm h) _
  · exact ⟨Symbol.inclusion (by linarith [l.cast_nonneg (α := ℝ)]) b.toSymbol,
      by rw [Symbol.coefficient_inclusion, h]⟩

/-! ### Sums of classical symbols -/

/-- If the order `r` of the classical sum of `a` and `b` is congruent to the order of `a`, then the
difference of the sum and `a` is classical of an order congruent to that of `a`, so `b` is
smoothing when its order is incongruent to that of `a`. -/
private theorem isSmoothing_of_coefficient_eq_add_of_sub_eq (hm : ∀ k : ℤ, m' - m ≠ k)
    {a : ClassicalSymbol n V W m} {b : ClassicalSymbol n V W m'} {c : ClassicalSymbol n V W r}
    (h : c.toSymbol.coefficient = a.toSymbol.coefficient + b.toSymbol.coefficient) {k : ℤ}
    (hk : r - m = k) : b.toSymbol.IsSmoothing := by
  obtain ⟨l, rfl | rfl⟩ := k.eq_nat_or_neg <;> push_cast at hk
  · refine isSmoothing_toSymbol_of_coefficient_eq (m' := r) (b := c - inclusion l (by linarith) a)
      (fun j hj ↦ hm (j + l) (by push_cast; linarith)) ?_
    simp [h]
  · refine isSmoothing_toSymbol_of_coefficient_eq (b := inclusion l (by linarith) c - a) hm ?_
    simp [h]

/-- **Sums of classical symbols of incongruent orders are not classical.** Let `a` and `b` be
classical symbols of orders `m` and `m'` whose difference is not an integer. If the sum of their
coefficients is the coefficient of a classical symbol, of any order `r`, then `a` or `b` is
smoothing. -/
theorem isSmoothing_or_isSmoothing_of_coefficient_eq_add (hm : ∀ k : ℤ, m - m' ≠ k)
    {a : ClassicalSymbol n V W m} {b : ClassicalSymbol n V W m'} {c : ClassicalSymbol n V W r}
    (h : c.toSymbol.coefficient = a.toSymbol.coefficient + b.toSymbol.coefficient) :
    a.toSymbol.IsSmoothing ∨ b.toSymbol.IsSmoothing := by
  by_cases hr : ∃ k : ℤ, r - m = k
  · exact .inr <| isSmoothing_of_coefficient_eq_add_of_sub_eq
      (fun k hk ↦ hm (-k) (by push_cast; linarith)) h hr.choose_spec
  by_cases hr' : ∃ k : ℤ, r - m' = k
  · exact .inl <| isSmoothing_of_coefficient_eq_add_of_sub_eq hm ((h.trans (add_comm _ _)))
      hr'.choose_spec
  -- Otherwise the three orders are pairwise incongruent and `a + b - c = 0`.
  push Not at hr hr'
  have hm₁ (k : ℤ) : m' - m ≠ k := fun hk ↦ hm (-k) (by push_cast; linarith)
  have hr₁ (k : ℤ) : m - r ≠ k := fun hk ↦ hr (-k) (by push_cast; linarith)
  have hr₂ (k : ℤ) : m' - r ≠ k := fun hk ↦ hr' (-k) (by push_cast; linarith)
  refine .inl <| isSmoothing_toSymbol_of_sum (s := Finset.univ) (m := ![m, m', r])
    (a := fun | 0 => a | 1 => b | 2 => -c) (i := 0) ?_ (b := (0 : Symbol n V W 0))
    Symbol.isSmoothing_zero ?_ (Finset.mem_univ _)
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
  · simp [Fin.sum_univ_three, h]

/-- In an identity `a + b = c`, a summand whose exponent class occurs nowhere else must
be smoothing. This applies to full coefficients, without uniform estimates in position. -/
theorem isSmoothing_of_add_eq_of_fract_ne
    {a : ClassicalSymbol n V W m} {b : ClassicalSymbol n V W m'} {c : ClassicalSymbol n V W r}
    (h : a.toSymbol.coefficient + b.toSymbol.coefficient = c.toSymbol.coefficient)
    (hl : Int.fract m ≠ Int.fract m') (hr : Int.fract m ≠ Int.fract r) :
    a.toSymbol.IsSmoothing := by
  rcases isSmoothing_or_isSmoothing_of_coefficient_eq_add
      (fun k hk ↦ hl (Int.fract_eq_fract.mpr ⟨k, hk⟩)) h.symm with ha | hb
  · exact ha
  obtain ⟨s, hs⟩ := Symbol.isSmoothing_iff.mp hb r
  refine isSmoothing_toSymbol_of_coefficient_eq (b := c - ofIsSmoothing s (hb.of_coefficient_eq hs))
    (fun k hk ↦ hr (Int.fract_eq_fract.mpr ⟨k, hk⟩)) ?_
  simp [hs, ← h]

/-- **Addition of classical symbols.** A sum has a one-step classical expansion of some
real order exactly when the orders differ by an integer or one summand is smoothing. -/
theorem exists_coefficient_eq_add_iff (a : ClassicalSymbol n V W m)
    (b : ClassicalSymbol n V W m') :
    (∃ r : ℝ, ∃ c : ClassicalSymbol n V W r,
      c.toSymbol.coefficient = a.toSymbol.coefficient + b.toSymbol.coefficient) ↔
    Int.fract m = Int.fract m' ∨ a.toSymbol.IsSmoothing ∨ b.toSymbol.IsSmoothing := by
  constructor
  · rintro ⟨r, c, hc⟩
    by_cases hl : Int.fract m = Int.fract m'
    · exact .inl hl
    exact .inr (isSmoothing_or_isSmoothing_of_coefficient_eq_add
      (fun k hk ↦ hl (Int.fract_eq_fract.mpr ⟨k, hk⟩)) hc)
  · rintro (h | ha | hb)
    · obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp h
      obtain ⟨i, j, rfl⟩ : ∃ i j : ℕ, z = (i : ℤ) - j :=
        ⟨_, _, (Int.toNat_sub_toNat_neg z).symm⟩
      push_cast at hz
      exact ⟨m + j, inclusion j (by ring) a + inclusion i (by linarith) b, by simp⟩
    · obtain ⟨s, hs⟩ := Symbol.isSmoothing_iff.mp ha m'
      exact ⟨m', ofIsSmoothing s (ha.of_coefficient_eq hs) + b, by simp [hs]⟩
    · obtain ⟨s, hs⟩ := Symbol.isSmoothing_iff.mp hb m
      exact ⟨m, a + ofIsSmoothing s (hb.of_coefficient_eq hs), by simp [hs]⟩

/-- **A symbol with two incongruent exponents that is not classical.** In positive dimension, for a
noninteger `s` and an operator `T ≠ 0`, the symbol `⟨ξ / 2π⟩ ^ s + T` of order `max s 0` is not a
classical symbol of any order `r`, although both of its summands are classical. -/
theorem coefficient_ne_besselPotential_add_const (hn : n ≠ 0) {s : ℝ} (hs : ∀ k : ℤ, s ≠ k)
    {T : V →L[ℂ] V} (hT : T ≠ 0) (c : ClassicalSymbol n V V r) :
    c.toSymbol.coefficient ≠
      fun p ↦ (Symbol.besselPotential s : Symbol n V V s).coefficient p + T := fun hc ↦ by
  rcases isSmoothing_or_isSmoothing_of_coefficient_eq_add (m := s) (m' := 0) (c := c)
    (a := besselPotential s) (b := ofSpatial (fun _ ↦ T) contDiff_const) (by simpa using hs)
    (hc.trans (by ext p; simp)) with h | h
  · -- Composing with `T` and the inverse weight gives the constant symbol `T`.
    refine hT <| (Symbol.isSmoothing_const_iff hn).1 <|
      (h.comp_left ((Symbol.const T).comp (Symbol.besselPotential (-s)))).of_coefficient_eq ?_
    rw [toSymbol_besselPotential, Symbol.coefficient_comp_besselPotential_comp_besselPotential,
      neg_add_cancel, Symbol.coefficient_comp_besselPotential_zero]
  · exact hT <| (Symbol.isSmoothing_const_iff hn).1 <| h.of_coefficient_eq (by ext p; simp)

end ClassicalSymbol

end TauCeti
