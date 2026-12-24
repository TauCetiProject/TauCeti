/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.Data.Finsupp.Weight
import TauCeti.NumberTheory.Height.Counting
import TauCeti.NumberTheory.Height.Naive
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Relations of bounded degree and height, and small hypersurfaces

A point `t ∈ F^τ` of a field of characteristic zero *has a relation of degree `κ` and height `H`*
(`TauCeti.HasRelationOfDegreeHeight`) if it is a zero of a nonzero polynomial over `F` of total
degree at most `κ` whose coefficients have absolute logarithmic height at most `H`. Geometrically,
`t` lies on a hypersurface of degree at most `κ` defined by an equation of height at most `H`.

Over `ℚ` there are only finitely many such equations, and a grid `U ^ τ` contained in the union of
their zero sets must be small: if every `τ`-tuple of elements of `U ⊆ ℚ` has a relation of degree
`κ` and height `H ≥ 1`, then `U` has at most `exp (49 (κ + 1) ^ #τ H)` elements
(`TauCeti.finite_and_ncard_le_of_small_hypersurfaces`). The product of all the candidate
equations is a nonzero polynomial vanishing on the grid, and its degree in each variable bounds
`#U` by the combinatorial Nullstellensatz (`MvPolynomial.finite_and_ncard_le_of_eval_eq_zero`).
This is the counting step that turns the statement that close rigid points have coordinates on
small hypersurfaces into a bound on their number.

## Main definitions

* `TauCeti.HasRelationOfDegreeHeight κ H t`: `t` is a zero of a nonzero polynomial of total
  degree at most `κ` with coefficients of height at most `H`.

## Main results

* `TauCeti.HasRelationOfDegreeHeight.mono`: relations persist under larger degree and height.
* `TauCeti.HasRelationOfDegreeHeight.of_comp`: a relation of the coordinates `t ∘ φ` picked out
  by an injective `φ` is a relation of `t`.
* `TauCeti.not_hasRelationOfDegreeHeight_of_isEmpty`: the empty tuple has no relation.
* `TauCeti.HasRelationOfDegreeHeight.nonneg`: a relation has height at least `0`.
* `TauCeti.finite_and_ncard_le_of_small_hypersurfaces`: small hypersurfaces over `ℚ` cover no
  large grid.

## References

The definition and the main theorem follow Luke Sernau's `abc-lean` at commit
`6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, file `src/Lib/Height/Hypersurface.lean`
(`NumberField.HasBoundedHeightRelation` and
`NumberField.cardLE_of_forall_hasBoundedHeightRelation`). The proof here counts the polynomials
directly over `ℚ` instead of through a Northcott bound.
-/

public section

open MvPolynomial NumberField Height

namespace TauCeti

section Relation

variable {F τ : Type*} [Field F] [CharZero F] {κ κ' : ℕ} {H H' : ℝ} {t : τ → F}

/-- A point `t ∈ F^τ` *has a relation of degree `κ` and height `H`* if it is a zero of a nonzero
polynomial over `F` in the variables `τ`, of total degree at most `κ`, each of whose nonzero
coefficients has absolute logarithmic height at most `H`. The notion is meant for fields
algebraic over `ℚ`, such as number fields: Mathlib's `NumberField.absLogHeight₁` takes the value
`0` at transcendental elements. -/
def HasRelationOfDegreeHeight (κ : ℕ) (H : ℝ) (t : τ → F) : Prop :=
  ∃ P : MvPolynomial τ F, P ≠ 0 ∧ P.totalDegree ≤ κ ∧
    (∀ m ∈ P.support, absLogHeight₁ (P.coeff m) ≤ H) ∧ eval t P = 0

/-- Unfolding `TauCeti.HasRelationOfDegreeHeight`: the defining nonzero polynomial. -/
theorem hasRelationOfDegreeHeight_iff :
    HasRelationOfDegreeHeight κ H t ↔ ∃ P : MvPolynomial τ F, P ≠ 0 ∧ P.totalDegree ≤ κ ∧
      (∀ m ∈ P.support, absLogHeight₁ (P.coeff m) ≤ H) ∧ eval t P = 0 :=
  Iff.rfl

/-- A relation of degree `κ` and height `H` is one of every larger degree and height. -/
theorem HasRelationOfDegreeHeight.mono (h : HasRelationOfDegreeHeight κ H t) (hκ : κ ≤ κ')
    (hH : H ≤ H') : HasRelationOfDegreeHeight κ' H' t := by
  obtain ⟨P, hP, hdeg, hht, hev⟩ := h
  exact ⟨P, hP, hdeg.trans hκ, fun m hm ↦ (hht m hm).trans hH, hev⟩

/-- If the coordinates `t ∘ φ` picked out by an injective map `φ` have a relation of degree `κ`
and height `H`, then so does `t`: renaming the variables along `φ` keeps the polynomial nonzero,
its total degree and its coefficients. -/
theorem HasRelationOfDegreeHeight.of_comp {τ' : Type*} {φ : τ' → τ} (hφ : Function.Injective φ)
    (h : HasRelationOfDegreeHeight κ H (t ∘ φ)) : HasRelationOfDegreeHeight κ H t := by
  classical
  obtain ⟨P, hP, hdeg, hht, hev⟩ := h
  refine ⟨rename φ P, fun h0 ↦ hP (rename_injective φ hφ (h0.trans (map_zero _).symm)),
    (totalDegree_rename_le φ P).trans hdeg, fun m hm ↦ ?_, by rwa [eval_rename]⟩
  rw [support_rename_of_injective hφ, Finset.mem_image] at hm
  obtain ⟨m, hm, rfl⟩ := hm
  rw [coeff_rename_mapDomain φ hφ]
  exact hht m hm

/-- The empty tuple has no relation: a nonzero polynomial in no variables is a nonzero constant,
which vanishes nowhere. -/
theorem not_hasRelationOfDegreeHeight_of_isEmpty [IsEmpty τ] :
    ¬HasRelationOfDegreeHeight κ H t := by
  rintro ⟨P, hP, -, -, hev⟩
  rw [P.eq_C_of_isEmpty, eval_C] at hev
  exact hP (by rw [P.eq_C_of_isEmpty, hev, C_0])

/-- Heights are nonnegative, so a relation of height `H` forces `0 ≤ H`. -/
theorem HasRelationOfDegreeHeight.nonneg (h : HasRelationOfDegreeHeight κ H t) : 0 ≤ H := by
  obtain ⟨P, hP, -, hht, -⟩ := h
  obtain ⟨m, hm⟩ := support_nonempty.2 hP
  exact (zero_le_absLogHeight₁ _).trans (hht m hm)

end Relation

section SmallHypersurfaces

/-- For `H ≥ 1` the rationals of height at most `H` form a finite set with at most `exp (6 H)`
elements. -/
private theorem finite_and_ncard_setOf_absLogHeight₁_le {H : ℝ} (hH : 1 ≤ H) :
    {q : ℚ | absLogHeight₁ q ≤ H}.Finite ∧
      ({q : ℚ | absLogHeight₁ q ≤ H}.ncard : ℝ) ≤ Real.exp (6 * H) := by
  have hsub : {q : ℚ | absLogHeight₁ q ≤ H} ⊆
      {z : ℚ | IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree ≤ 1 ∧ naiveHeight z ≤ Real.exp H} := by
    intro q hq
    have hq' : mulHeight₁ q ≤ Real.exp H := by
      rw [← Real.log_le_iff_le_exp (mulHeight₁_pos q), ← logHeight₁_eq_log_mulHeight₁]
      simpa using (absLogHeight₁_ratCast (F := ℚ) q).symm.trans_le hq
    refine ⟨Algebra.IsAlgebraic.isAlgebraic q, by simp [minpoly.eq_X_sub_C'], ?_⟩
    simpa using (naiveHeight_ratCast_eq_mulHeight₁ (F := ℚ) q).trans_le hq'
  obtain ⟨hfin, hcard⟩ := finite_setOf_naiveHeight_le (F := ℚ) 1 (Real.exp H)
  refine ⟨hfin.subset hsub, ?_⟩
  have hfl : (⌊Real.exp H⌋₊ : ℝ) ≤ Real.exp H := Nat.floor_le (Real.exp_pos H).le
  have h1 : 1 ≤ Real.exp H := Real.one_le_exp (by linarith)
  have h3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have hc : {q : ℚ | absLogHeight₁ q ≤ H}.ncard ≤ (2 * ⌊Real.exp H⌋₊ + 1) ^ 2 := by
    simpa using (Set.ncard_le_ncard hsub hfin).trans hcard
  have h2 : 2 * (⌊Real.exp H⌋₊ : ℝ) + 1 ≤ Real.exp 2 * Real.exp H := by nlinarith
  calc (({q : ℚ | absLogHeight₁ q ≤ H}.ncard : ℕ) : ℝ)
      ≤ (2 * (⌊Real.exp H⌋₊ : ℝ) + 1) ^ 2 := by exact_mod_cast hc
    _ ≤ (Real.exp 2 * Real.exp H) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    _ = Real.exp (2 * (2 + H)) := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul]
        norm_num
    _ ≤ Real.exp (6 * H) := Real.exp_le_exp.2 (by linarith)

/-- Over `ℚ`, the nonzero polynomials in finitely many variables `τ`, of total degree at most `κ`
and with coefficients of height at most `H ≥ 1`, form a finite set with at most
`exp (6 H) ^ (κ + 1) ^ #τ` elements. -/
private theorem finite_and_ncard_setOf_relation_le {τ : Type*} [Fintype τ] (κ : ℕ) {H : ℝ}
    (hH : 1 ≤ H) :
    {P : MvPolynomial τ ℚ | P ≠ 0 ∧ P.totalDegree ≤ κ ∧
        ∀ m ∈ P.support, absLogHeight₁ (P.coeff m) ≤ H}.Finite ∧
      ({P : MvPolynomial τ ℚ | P ≠ 0 ∧ P.totalDegree ≤ κ ∧
          ∀ m ∈ P.support, absLogHeight₁ (P.coeff m) ≤ H}.ncard : ℝ) ≤
        Real.exp (6 * H) ^ (κ + 1) ^ Fintype.card τ := by
  classical
  set S := {P : MvPolynomial τ ℚ | P ≠ 0 ∧ P.totalDegree ≤ κ ∧
    ∀ m ∈ P.support, absLogHeight₁ (P.coeff m) ≤ H}
  set Q := {q : ℚ | absLogHeight₁ q ≤ H}
  obtain ⟨hQfin, hQcard⟩ := finite_and_ncard_setOf_absLogHeight₁_le hH
  have : Finite Q := hQfin.to_subtype
  have hcoeff (P : MvPolynomial τ ℚ) (hP : P ∈ S) (s : τ →₀ ℕ) : P.coeff s ∈ Q := by
    by_cases hs : s ∈ P.support
    · exact hP.2.2 s hs
    · rw [notMem_support_iff.1 hs]
      simp only [Q, Set.mem_ofPred_eq, absLogHeight₁_zero]
      linarith
  -- A polynomial of `S` is determined by its coefficients at the exponents of degree `≤ κ`.
  let f : S → ({s : τ →₀ ℕ // s.degree ≤ κ} → Q) :=
    fun P s ↦ ⟨P.val.coeff s.val, hcoeff P.val P.property s.val⟩
  have hf : Function.Injective f := by
    intro P P' h
    ext s
    by_cases hs : s.degree ≤ κ
    · exact congrArg Subtype.val (congrFun h ⟨s, hs⟩)
    · have hmem (R : S) : R.val ∈ restrictTotalDegree τ ℚ κ :=
        (mem_restrictTotalDegree _ _ _).2 R.property.2.1
      rw [coeff_eq_zero_of_mem_restrictTotalDegree (hmem P) (not_le.1 hs),
        coeff_eq_zero_of_mem_restrictTotalDegree (hmem P') (not_le.1 hs)]
  refine ⟨Set.finite_coe_iff.1 (Finite.of_injective f hf), ?_⟩
  have h1 : S.ncard ≤ Q.ncard ^ Nat.card {s : τ →₀ ℕ // s.degree ≤ κ} := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq Q, ← Nat.card_fun]
    exact Nat.card_le_card_of_injective f hf
  have hM : Nat.card {s : τ →₀ ℕ // s.degree ≤ κ} ≤ (κ + 1) ^ Fintype.card τ :=
    (Finsupp.card_degree_le_eq_choose τ κ).trans_le (Nat.choose_add_le_add_one_pow _ _)
  calc (S.ncard : ℝ) ≤ (Q.ncard : ℝ) ^ Nat.card {s : τ →₀ ℕ // s.degree ≤ κ} := by
        exact_mod_cast h1
    _ ≤ Real.exp (6 * H) ^ Nat.card {s : τ →₀ ℕ // s.degree ≤ κ} := by gcongr
    _ ≤ Real.exp (6 * H) ^ (κ + 1) ^ Fintype.card τ :=
        pow_le_pow_right₀ (Real.one_le_exp (by linarith)) hM

/-- **Small hypersurfaces cover no large grid.** Let `τ` be a finite set of variables, `κ` a
natural number, `H ≥ 1` and `U ⊆ ℚ`. If every `τ`-tuple of elements of `U` is a zero of a nonzero
polynomial of total degree at most `κ` whose coefficients have height at most `H`, then `U` is
finite with at most `exp (49 (κ + 1) ^ #τ H)` elements. For empty `τ` the hypothesis fails at the
empty tuple, which has no relation. -/
theorem finite_and_ncard_le_of_small_hypersurfaces {τ : Type*} [Fintype τ] {κ : ℕ} {H : ℝ}
    (hH : 1 ≤ H) {U : Set ℚ}
    (hU : ∀ t : τ → ℚ, (∀ i, t i ∈ U) → HasRelationOfDegreeHeight κ H t) :
    U.Finite ∧ (U.ncard : ℝ) ≤ Real.exp (49 * (κ + 1) ^ Fintype.card τ * H) := by
  classical
  rcases isEmpty_or_nonempty τ with hτ | hτ
  · exact (not_hasRelationOfDegreeHeight_of_isEmpty (hU isEmptyElim isEmptyElim)).elim
  set S := {P : MvPolynomial τ ℚ | P ≠ 0 ∧ P.totalDegree ≤ κ ∧
    ∀ m ∈ P.support, absLogHeight₁ (P.coeff m) ≤ H}
  obtain ⟨hSfin, hScard⟩ := finite_and_ncard_setOf_relation_le (τ := τ) κ hH
  -- The product of all candidate relations is nonzero and vanishes on the grid `U ^ τ`.
  set P := ∏ p ∈ hSfin.toFinset, p
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp ↦ (hSfin.mem_toFinset.1 hp).1
  have hPdeg : P.totalDegree ≤ S.ncard * κ := by
    rw [Set.ncard_eq_toFinset_card S hSfin, ← smul_eq_mul]
    exact (totalDegree_finsetProd _ _).trans
      (Finset.sum_le_card_nsmul _ _ _ fun p hp ↦ (hSfin.mem_toFinset.1 hp).2.1)
  have hPU (x : τ → ℚ) (hx : ∀ i, x i ∈ U) : eval x P = 0 := by
    obtain ⟨p, hp0, hpdeg, hpH, hpx⟩ := hasRelationOfDegreeHeight_iff.1 (hU x hx)
    rw [map_prod]
    exact Finset.prod_eq_zero (hSfin.mem_toFinset.2 ⟨hp0, hpdeg, hpH⟩) hpx
  obtain ⟨hUfin, hUcard⟩ := finite_and_ncard_le_of_eval_eq_zero hP0
    (fun i ↦ (degreeOf_le_totalDegree P i).trans hPdeg) hPU
  refine ⟨hUfin, ?_⟩
  -- Numerics: with `T = (κ + 1) ^ #τ`, `#U ≤ #S κ ≤ exp (6 T H) exp (T H) ≤ exp (49 T H)`.
  set T : ℕ := (κ + 1) ^ Fintype.card τ
  have hκT : (κ : ℝ) ≤ T := by
    exact_mod_cast (Nat.le_succ κ).trans (Nat.le_self_pow Fintype.card_pos.ne' _)
  have hκ : (κ : ℝ) ≤ Real.exp (T * H) := by
    nlinarith [Real.add_one_le_exp ((T : ℝ) * H)]
  calc (U.ncard : ℝ) ≤ (S.ncard : ℝ) * κ := by exact_mod_cast hUcard
    _ ≤ Real.exp (6 * H) ^ T * Real.exp (T * H) := by gcongr
    _ = Real.exp (7 * T * H) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (49 * T * H) := Real.exp_le_exp.2 (by nlinarith)
    _ = Real.exp (49 * (κ + 1) ^ Fintype.card τ * H) := by
        simp [T]

end SmallHypersurfaces

end TauCeti
