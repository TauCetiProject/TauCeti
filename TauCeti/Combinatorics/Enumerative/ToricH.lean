/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.EulerianPoset
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Reverse.Truncation
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Inversion
import TauCeti.Order.Grade

/-!
# The toric h-polynomial of an Eulerian poset

Let `P` be a locally finite poset with a least element, graded by `ℕ`, with grade `ρ`. Stanley's
**toric h-polynomial** `h(t)` and **toric g-polynomial** `g(t)` of the lower interval `[⊥, t]` are
defined together by recursion on `t`. Both are `1` at `t = ⊥`, and for `t ≠ ⊥`

* `h(t) = ∑_{s < t} g(s) (x - 1) ^ (ρ(t) - 1 - ρ(s))`,
* `g(t)` consists of the terms of `(1 - x) h(t)` in the degrees `i` with `2 i < ρ(t)`.

For the face lattice of a polytope with rational vertices, the coefficients of `h(⊤)` are the
intersection cohomology Betti numbers of a projective toric variety, whence the name. For the
lattice of subsets of a set with `d ≥ 1` elements, `h(⊤) = 1 + x + ⋯ + x ^ (d - 1)`.

A graded poset is *Eulerian* if `μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for all `s ≤ t`; this is
`TauCeti.IsEulerian`. The main result is that in an Eulerian poset the coefficients of `h(t)`,
which has degree `ρ(t) - 1`, are symmetric. For the face lattices of simplicial polytopes these
symmetries are the Dehn–Sommerville equations. The Eulerian condition cannot be dropped: for the
three-element chain, `h(⊤) = x`.

## Main definitions

* `TauCeti.toricG t`: the toric g-polynomial of the interval `[⊥, t]`.
* `TauCeti.toricH t`: the toric h-polynomial of the interval `[⊥, t]`.

## Main results

* `OrderIso.toricG_eq_toricG_of_Iic`, `OrderIso.toricH_eq_toricH_of_Iic`: the toric polynomials
  only depend on the isomorphism type of the interval `[⊥, t]`.
* `TauCeti.monic_toricH`, `TauCeti.natDegree_toricH`: `h(t)` is monic of degree `ρ(t) - 1`.
* `TauCeti.IsEulerian.reflect_toricH`, `TauCeti.IsEulerian.coeff_toricH_eq_coeff_sub`: in an
  Eulerian poset, the coefficients of `h(t)` satisfy `h_i = h_{n - i}`, where `n = ρ(t) - 1`.
* `Finset.toricG_eq_one`, `Finset.Nonempty.toricH_eq_geom_sum`: the toric polynomials of the
  lattice of finite subsets of a type.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.16, (3.74)–(3.79),
  Example 3.16.8 and Theorem 3.16.9.
* The statements and proofs, except for the invariance under order isomorphisms and the example of
  the lattice of finite sets, are adapted from the files
  `EnumerativeCombinatorics/Definitions.lean`,
  `EnumerativeCombinatorics/Poset/Eulerian/ToricH.lean` and
  `EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, by Colin Defant).
-/

public section

open Finset Polynomial IncidenceAlgebra

namespace TauCeti

variable {P : Type*} [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P] [GradeMinOrder ℕ P]

section Defs

open scoped Classical in
/-- The **toric g-polynomial** of the interval `[⊥, t]`. It is `1` for `t = ⊥`. For `t ≠ ⊥` it
consists of the terms of `(1 - X) * toricH t` in the degrees `i` with `2 * i < grade ℕ t`; see
`TauCeti.toricG_of_ne_bot` and `TauCeti.coeff_toricG`. -/
noncomputable def toricG (t : P) : ℤ[X] :=
  if t = ⊥ then 1 else
    ((1 - X) * ∑ s ∈ (Ico ⊥ t).attach, toricG s.val * (X - 1) ^ (grade ℕ t - 1 - grade ℕ s.val)) %ₘ
      X ^ ((grade ℕ t + 1) / 2)
termination_by grade ℕ t
decreasing_by exact grade_strictMono (mem_Ico.1 s.property).2

open scoped Classical in
/-- The **toric h-polynomial** of the interval `[⊥, t]`. It is `1` for `t = ⊥`, and otherwise
`∑_{s < t} toricG s * (X - 1) ^ (grade ℕ t - 1 - grade ℕ s)`. -/
noncomputable def toricH (t : P) : ℤ[X] :=
  if t = ⊥ then 1 else ∑ s ∈ Ico ⊥ t, toricG s * (X - 1) ^ (grade ℕ t - 1 - grade ℕ s)

@[simp]
theorem toricG_bot : toricG (⊥ : P) = 1 := by
  rw [toricG, ite_eq_left rfl]

@[simp]
theorem toricH_bot : toricH (⊥ : P) = 1 := by
  rw [toricH, ite_eq_left rfl]

/-- The recursion for the toric h-polynomial. -/
theorem toricH_of_ne_bot {t : P} (ht : t ≠ ⊥) :
    toricH t = ∑ s ∈ Ico ⊥ t, toricG s * (X - 1) ^ (grade ℕ t - 1 - grade ℕ s) := by
  rw [toricH, ite_eq_right ht]

/-- For `t ≠ ⊥`, the toric g-polynomial is a truncation of `(1 - X) * toricH t`. -/
theorem toricG_of_ne_bot {t : P} (ht : t ≠ ⊥) :
    toricG t = ((1 - X) * toricH t) %ₘ X ^ ((grade ℕ t + 1) / 2) := by
  rw [toricG, ite_eq_right ht, toricH_of_ne_bot ht,
    sum_attach (Ico ⊥ t) fun s => toricG s * (X - 1) ^ (grade ℕ t - 1 - grade ℕ s)]

/-- For `t ≠ ⊥`, the coefficients of the toric g-polynomial are those of `(1 - X) * toricH t` in
the degrees `i` with `2 * i < grade ℕ t`, and `0` in all other degrees. -/
theorem coeff_toricG {t : P} (ht : t ≠ ⊥) (i : ℕ) :
    (toricG t).coeff i = if 2 * i < grade ℕ t then ((1 - X) * toricH t).coeff i else 0 := by
  rw [toricG_of_ne_bot ht, coeff_modByMonic_X_pow_half]

/-- The toric g- and h-polynomials have the same constant coefficient. -/
@[simp]
theorem coeff_zero_toricG (t : P) : (toricG t).coeff 0 = (toricH t).coeff 0 := by
  by_cases ht : t = ⊥
  · simp [ht]
  · have : 0 < grade ℕ t := Nat.pos_of_ne_zero (mt grade_eq_bot_iff.1 ht)
    simp [coeff_toricG ht, sub_mul, this]

/-- In the positive degrees `j` with `2 * j < grade ℕ t`, the coefficients of the toric g-polynomial
are the differences of consecutive coefficients of the toric h-polynomial. -/
theorem coeff_succ_toricG {t : P} {i : ℕ} (hi : 2 * (i + 1) < grade ℕ t) :
    (toricG t).coeff (i + 1) = (toricH t).coeff (i + 1) - (toricH t).coeff i := by
  have ht : t ≠ ⊥ := by
    rintro rfl
    simp at hi
  simp [coeff_toricG ht, hi, sub_mul, coeff_X_mul]

end Defs

section OrderIso

variable {Q : Type*} [PartialOrder Q] [OrderBot Q] [LocallyFiniteOrder Q] [GradeMinOrder ℕ Q]
  {t : P} {t' : Q}

omit [LocallyFiniteOrder P] [LocallyFiniteOrder Q] in
private theorem apply_eq_bot_iff_of_Iic (e : Set.Iic t ≃o Set.Iic t') (s : Set.Iic t) :
    (e s : Q) = ⊥ ↔ (s : P) = ⊥ := by
  rw [← grade_eq_bot_iff (𝕆 := ℕ), e.grade_apply_of_Iic, grade_eq_bot_iff]

/-- An order isomorphism between `[⊥, t]` and `[⊥, t']` preserves `toricH` at `s` if it preserves
`toricG` below `s`. -/
private theorem toricH_apply_of_forall_lt (e : Set.Iic t ≃o Set.Iic t') (s : Set.Iic t)
    (h : ∀ u < s, toricG (e u : Q) = toricG (u : P)) :
    toricH (e s : Q) = toricH (s : P) := by
  by_cases hs : (s : P) = ⊥
  · rw [(apply_eq_bot_iff_of_Iic e s).2 hs, hs, toricH_bot, toricH_bot]
  rw [toricH_of_ne_bot hs, toricH_of_ne_bot (mt (apply_eq_bot_iff_of_Iic e s).1 hs)]
  symm
  refine sum_bij' (fun u hu => (e ⟨u, (mem_Ico.1 hu).2.le.trans s.property⟩ : Q))
    (fun v hv => (e.symm ⟨v, (mem_Ico.1 hv).2.le.trans (e s).property⟩ : P))
    (fun u hu => mem_Ico.2 ⟨bot_le,
      Subtype.coe_lt_coe.2 (e.strictMono (Subtype.mk_lt_mk.2 (mem_Ico.1 hu).2))⟩)
    (fun v hv => mem_Ico.2 ⟨bot_le,
      Subtype.coe_lt_coe.2 (e.symm_apply_lt.2 (Subtype.mk_lt_mk.2 (mem_Ico.1 hv).2))⟩)
    (by simp) (by simp) fun u hu => ?_
  rw [h _ (Subtype.mk_lt_mk.2 (mem_Ico.1 hu).2), e.grade_apply_of_Iic, e.grade_apply_of_Iic]

/-- An order isomorphism between `[⊥, t]` and `[⊥, t']` preserves `toricG` at every point. -/
private theorem toricG_apply_of_Iic (e : Set.Iic t ≃o Set.Iic t') (s : Set.Iic t) :
    toricG (e s : Q) = toricG (s : P) := by
  induction hn : grade ℕ (s : P) using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  by_cases hs : (s : P) = ⊥
  · rw [(apply_eq_bot_iff_of_Iic e s).2 hs, hs, toricG_bot, toricG_bot]
  rw [toricG_of_ne_bot hs, toricG_of_ne_bot (mt (apply_eq_bot_iff_of_Iic e s).1 hs),
    e.grade_apply_of_Iic, toricH_apply_of_forall_lt e s fun u hu =>
      ih _ (hn ▸ grade_strictMono (Subtype.coe_lt_coe.2 hu)) u rfl]

/-- The toric g-polynomial only depends on the isomorphism type of the interval: if the intervals
`[⊥, t]` of `P` and `[⊥, t']` of `Q` are order-isomorphic, then `toricG t = toricG t'`. -/
theorem _root_.OrderIso.toricG_eq_toricG_of_Iic (e : Set.Iic t ≃o Set.Iic t') :
    toricG t = toricG t' := by
  simpa [e.map_top] using (toricG_apply_of_Iic e ⊤).symm

/-- The toric h-polynomial only depends on the isomorphism type of the interval: if the intervals
`[⊥, t]` of `P` and `[⊥, t']` of `Q` are order-isomorphic, then `toricH t = toricH t'`. -/
theorem _root_.OrderIso.toricH_eq_toricH_of_Iic (e : Set.Iic t ≃o Set.Iic t') :
    toricH t = toricH t' := by
  simpa [e.map_top] using
    (toricH_apply_of_forall_lt e ⊤ fun u _ => toricG_apply_of_Iic e u).symm

/-- The toric g-polynomials are invariant under order isomorphisms. -/
@[simp]
theorem _root_.OrderIso.toricG_map (e : P ≃o Q) (t : P) : toricG (e t) = toricG t :=
  (OrderIso.toricG_eq_toricG_of_Iic
    ⟨e.toEquiv.subtypeEquiv fun _ => e.le_iff_le.symm, by simp [← Subtype.coe_le_coe]⟩).symm

/-- The toric h-polynomials are invariant under order isomorphisms. -/
@[simp]
theorem _root_.OrderIso.toricH_map (e : P ≃o Q) (t : P) : toricH (e t) = toricH t :=
  (OrderIso.toricH_eq_toricH_of_Iic
    ⟨e.toEquiv.subtypeEquiv fun _ => e.le_iff_le.symm, by simp [← Subtype.coe_le_coe]⟩).symm

end OrderIso

section Degree

/-- For `t ≠ ⊥`, twice the degree of the toric g-polynomial is less than `grade ℕ t`. -/
theorem two_mul_natDegree_toricG_lt {t : P} (ht : t ≠ ⊥) :
    2 * (toricG t).natDegree < grade ℕ t := by
  rw [toricG_of_ne_bot ht]
  exact two_mul_natDegree_modByMonic_X_pow_half_lt _
    (Nat.pos_of_ne_zero (mt grade_eq_bot_iff.1 ht))

/-- Twice the degree of the toric g-polynomial is at most `grade ℕ t`, with equality for `t = ⊥`. -/
theorem two_mul_natDegree_toricG_le (t : P) : 2 * (toricG t).natDegree ≤ grade ℕ t := by
  by_cases ht : t = ⊥
  · simp [ht]
  · exact (two_mul_natDegree_toricG_lt ht).le

/-- The toric h-polynomial of `[⊥, t]` is monic of degree `ρ(t) - 1`: for `t ≠ ⊥`, the summand of
`⊥` in the recursion is `(X - 1) ^ (ρ(t) - 1)`, and all other summands have a smaller degree. -/
private theorem isMonicOfDegree_toricH (t : P) :
    IsMonicOfDegree (toricH t) (grade ℕ t - 1) := by
  classical
  by_cases ht : t = ⊥
  · simp [ht]
  have hX (k : ℕ) : IsMonicOfDegree ((X - 1 : ℤ[X]) ^ k) k := by
    simpa using (isMonicOfDegree_X_sub_one (1 : ℤ)).pow k
  have hpow := hX (grade ℕ t - 1)
  rw [toricH_of_ne_bot ht, ← add_sum_erase _ _ (left_mem_Ico.2 (bot_lt_iff_ne_bot.2 ht)),
    toricG_bot, one_mul, grade_bot, Nat.bot_eq_zero, Nat.sub_zero]
  have hdeg : (∑ s ∈ (Ico ⊥ t).erase ⊥, toricG s * (X - 1) ^ (grade ℕ t - 1 - grade ℕ s)).degree <
      ((X - 1 : ℤ[X]) ^ (grade ℕ t - 1)).degree := by
    rw [degree_eq_natDegree hpow.ne_zero, hpow.natDegree_eq]
    refine (degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun s hs => ?_)
    obtain ⟨hs0, hst⟩ := mem_erase.1 hs
    have h1 : grade ℕ s < grade ℕ t := grade_strictMono (mem_Ico.1 hst).2
    have h2 := two_mul_natDegree_toricG_lt hs0
    refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 (natDegree_mul_le.trans_lt ?_))
    rw [(hX _).natDegree_eq, Nat.cast_id]
    omega
  exact ⟨by rw [natDegree_add_eq_left_of_degree_lt hdeg, hpow.natDegree_eq],
    hpow.monic.add_of_left hdeg⟩

/-- The toric h-polynomial is monic. -/
theorem monic_toricH (t : P) : (toricH t).Monic :=
  (isMonicOfDegree_toricH t).monic

/-- The toric h-polynomial of `[⊥, t]` has degree `grade ℕ t - 1`. For `t = ⊥` it is `1`. -/
@[simp]
theorem natDegree_toricH (t : P) : (toricH t).natDegree = grade ℕ t - 1 :=
  (isMonicOfDegree_toricH t).natDegree_eq

end Degree

section Symmetry

/-- For `t ≠ ⊥`, the recursion for `toricH t` multiplied by `X - 1`. -/
theorem X_sub_one_mul_toricH {t : P} (ht : t ≠ ⊥) :
    (X - 1) * toricH t = ∑ s ∈ Ico ⊥ t, toricG s * (X - 1) ^ (grade ℕ t - grade ℕ s) := by
  rw [toricH_of_ne_bot ht, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have : grade ℕ s < grade ℕ t := grade_strictMono (mem_Ico.1 hs).2
  rw [show grade ℕ t - grade ℕ s = grade ℕ t - 1 - grade ℕ s + 1 by omega, pow_succ]
  ring

/-- For `t ≠ ⊥`, the sum `toricG t + (X - 1) * toricH t` is a sum over the closed interval
`[⊥, t]`. -/
theorem toricG_add_X_sub_one_mul_toricH {t : P} (ht : t ≠ ⊥) :
    toricG t + (X - 1) * toricH t =
      ∑ s ∈ Icc ⊥ t, toricG s * (X - 1) ^ (grade ℕ t - grade ℕ s) := by
  rw [← add_sum_Ico_eq_sum_Icc bot_le, Nat.sub_self, pow_zero, mul_one, X_sub_one_mul_toricH ht]

/-- Reflecting the recursion for `toricH t` termwise. -/
private theorem reflect_toricH_eq_sum {t : P} (ht : t ≠ ⊥) :
    (toricH t).reflect (grade ℕ t - 1) = ∑ s ∈ Ico ⊥ t,
      (toricG s).reflect (grade ℕ s) * (-(X - 1)) ^ (grade ℕ t - 1 - grade ℕ s) := by
  calc _ = ∑ s ∈ Ico ⊥ t,
        (toricG s * (X - 1) ^ (grade ℕ t - 1 - grade ℕ s)).reflect (grade ℕ t - 1) := by
        rw [toricH_of_ne_bot ht]
        ext i
        simp only [coeff_reflect, finsetSum_coeff]
    _ = _ := by
        refine sum_congr rfl fun s hs => ?_
        have hst : grade ℕ s < grade ℕ t := grade_strictMono (mem_Ico.1 hs).2
        have hdeg := two_mul_natDegree_toricG_le s
        rw [neg_sub, ← reflect_X_sub_one_pow,
          ← reflect_mul _ _ (by omega) (by compute_degree),
          show grade ℕ s + (grade ℕ t - 1 - grade ℕ s) = grade ℕ t - 1 by omega]

/-- For `t ≠ ⊥`, if the coefficients of `toricH t` are symmetric, then adding `(X - 1) * toricH t`
to `toricG t` reverses its coefficients: `g(t) + (x - 1) h(t) = x ^ ρ(t) g(t)(1 / x)`. -/
theorem toricG_add_X_sub_one_mul_toricH_eq_reflect {t : P} (ht : t ≠ ⊥)
    (h : (toricH t).reflect (grade ℕ t - 1) = toricH t) :
    toricG t + (X - 1) * toricH t = (toricG t).reflect (grade ℕ t) := by
  have hanti : ((X - 1) * toricH t).reflect (grade ℕ t) = -((X - 1) * toricH t) := by
    have := reflect_mul ((X - 1) ^ 1) (toricH t) (F := 1) (by compute_degree)
      (natDegree_toricH t).le
    rwa [Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.2 (mt grade_eq_bot_iff.1 ht)), h,
      reflect_X_sub_one_pow, pow_one, pow_one, ← neg_sub (X : ℤ[X]), neg_mul] at this
  have hg : toricG t = -(((X - 1) * toricH t) %ₘ X ^ ((grade ℕ t + 1) / 2)) := by
    rw [← neg_modByMonic, ← neg_mul, neg_sub, toricG_of_ne_bot ht]
  rw [hg]
  symm
  rw [← sub_eq_iff_eq_add']
  exact reflect_neg_modByMonic_X_pow_half_sub_of_isAddTorsionFree hanti

variable [DecidableEq P]

/-- **Symmetry of the toric h-polynomial** (Stanley). In an Eulerian poset,
`h(t) = x ^ (ρ(t) - 1) h(t)(1 / x)`, where `h(t) = toricH t` and `ρ = grade ℕ`. -/
theorem IsEulerian.reflect_toricH (hP : IsEulerian P) (t : P) :
    (toricH t).reflect (grade ℕ t - 1) = toricH t := by
  induction t using WellFoundedLT.induction with
  | _ t ih =>
  by_cases ht : t = ⊥
  · simp [ht]
  -- The inner sums of the Möbius inversion formula, for `u < t`, are reflections of `toricG u`.
  have hF : ∀ u ∈ Ico ⊥ t, ∑ s ∈ Icc ⊥ u, toricG s * (X - 1) ^ (grade ℕ u - grade ℕ s) =
      (toricG u).reflect (grade ℕ u) := by
    intro u hu
    by_cases hu0 : u = ⊥
    · simp [hu0]
    · rw [← toricG_add_X_sub_one_mul_toricH hu0,
        toricG_add_X_sub_one_mul_toricH_eq_reflect hu0 (ih u (mem_Ico.1 hu).2)]
  -- The term `u = t` of the inversion formula contains `(X - 1) * toricH t`.
  have hinv := sum_Iic_sum_Iic_mul_neg_pow (fun u (hu : u ≤ t) => hP.mu_eq ℤ hu)
    (X - 1 : ℤ[X]) toricG
  simp only [← Icc_bot] at hinv
  rw [← add_sum_Ico_eq_sum_Icc bot_le, Nat.sub_self, pow_zero, mul_one,
    ← toricG_add_X_sub_one_mul_toricH ht] at hinv
  have hsum : ∑ u ∈ Ico ⊥ t, (∑ s ∈ Icc ⊥ u, toricG s * (X - 1) ^ (grade ℕ u - grade ℕ s)) *
      (-(X - 1)) ^ (grade ℕ t - grade ℕ u) =
        -(X - 1) * (toricH t).reflect (grade ℕ t - 1) := by
    rw [reflect_toricH_eq_sum ht, mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have : grade ℕ u < grade ℕ t := grade_strictMono (mem_Ico.1 hu).2
    rw [hF u hu, show grade ℕ t - grade ℕ u = grade ℕ t - 1 - grade ℕ u + 1 by omega, pow_succ]
    ring
  rw [hsum] at hinv
  refine mul_left_cancel₀ (a := (X - 1 : ℤ[X])) (by simpa using X_sub_C_ne_zero (1 : ℤ)) ?_
  linear_combination -hinv

/-- **Symmetry of the toric h-vector** (Stanley). In an Eulerian poset, the coefficients of the
toric h-polynomial of `[⊥, t]` satisfy `h_i = h_{n - i}` for `0 ≤ i ≤ n`, where
`n = grade ℕ t - 1` is its degree. If `t` is the greatest element of a finite Eulerian poset, these
are the generalized Dehn–Sommerville equations. -/
theorem IsEulerian.coeff_toricH_eq_coeff_sub (hP : IsEulerian P) (t : P) {i : ℕ}
    (hi : i ≤ grade ℕ t - 1) :
    (toricH t).coeff i = (toricH t).coeff (grade ℕ t - 1 - i) := by
  conv_lhs => rw [← hP.reflect_toricH t]
  rw [coeff_reflect, revAt_le hi]

end Symmetry

end TauCeti

namespace Finset

open TauCeti

variable {α : Type*} [DecidableEq α]

private theorem toricG_eq_one_and_toricH_eq (s : Finset α) :
    toricG s = 1 ∧ (s.Nonempty → toricH s = ∑ i ∈ range #s, X ^ i) := by
  induction s using Finset.strongInduction with
  | _ s ih =>
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact ⟨toricG_bot, fun h => absurd h not_nonempty_empty⟩
  have hs0 : s ≠ ⊥ := hs.ne_empty
  have hcard := hs.card_pos
  have hH : toricH s = ∑ i ∈ range #s, X ^ i := by
    refine mul_left_cancel₀ (a := (X - 1 : ℤ[X])) (by simpa using X_sub_C_ne_zero (1 : ℤ)) ?_
    have hsum : 1 + (X - 1) * toricH s = X ^ #s := by
      calc _ = ∑ u ∈ s.powerset, (1 : ℤ[X]) ^ #u * (X - 1) ^ (#s - #u) := by
            rw [X_sub_one_mul_toricH hs0, ← Iic_eq_powerset, ← Icc_bot,
              ← add_sum_Ico_eq_sum_Icc bot_le]
            congr 1
            · simp
            · exact sum_congr rfl fun u hu => by simp [(ih u (mem_Ico.1 hu).2).1]
        _ = _ := by rw [sum_pow_mul_eq_add_pow, add_sub_cancel]
    rw [mul_geom_sum, ← hsum, add_sub_cancel_left]
  refine ⟨?_, fun _ => hH⟩
  ext i
  rw [coeff_toricG hs0, hH, mul_neg_geom_sum, grade_eq, coeff_sub, coeff_X_pow]
  split_ifs with h1 h2
  · omega
  · simp
  · rw [coeff_one, ite_eq_right (by omega)]

/-- The toric g-polynomials of the lattice of finite subsets of a type are `1`. -/
@[simp]
theorem toricG_eq_one (s : Finset α) : toricG s = 1 :=
  (toricG_eq_one_and_toricH_eq s).1

/-- The toric h-polynomial of the lattice of subsets of a nonempty finite set `s` is
`1 + X + ⋯ + X ^ (#s - 1)`. -/
theorem Nonempty.toricH_eq_geom_sum {s : Finset α} (hs : s.Nonempty) :
    toricH s = ∑ i ∈ range #s, X ^ i :=
  (toricG_eq_one_and_toricH_eq s).2 hs

end Finset
