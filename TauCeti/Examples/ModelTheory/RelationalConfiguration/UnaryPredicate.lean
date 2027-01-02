/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.BorelIsomorphism
public import TauCeti.ModelTheory.RelationalConfiguration.UnaryPredicate

/-!
# Examples: isomorphism classes of one unary predicate

In the language `TauCeti.unaryPredicateLanguage` of one unary predicate `P`, a configuration on
`ℕ` is a subset of `ℕ`, and two configurations are isomorphic exactly when as many elements
satisfy `P` in both and as many fail it.

* The codes of `P = 2ℕ` and of `P = 3ℕ` are isomorphic: in both, infinitely many elements satisfy
  `P` and infinitely many fail it. So back-and-forth equivalence relates them at every level.
* The isomorphism class of the code of `P = {0}` is the model class of the sentence saying that
  exactly one element satisfies `P` and infinitely many fail it, and that of the code of `P = 2ℕ`
  is the model class of the sentence saying that infinitely many elements satisfy `P` and
  infinitely many fail it.
* The codes with finitely many elements in `P` are the models of the negation of the sentence
  saying that infinitely many elements satisfy `P`; this model class is not Gδ.
* For every natural number `k`, predicates of sizes `k` and `k + 1` give nonisomorphic structures
  of internal Scott rank one which first differ at level `k + 1`.
* Every code has Scott height at most `ω`, so isomorphism of codes on `ℕ` is Borel.
-/

public section

open FirstOrder FirstOrder.Language TauCeti RelationalConfiguration Set
open scoped Ordinal

namespace TauCeti.Examples.ModelTheory.UnaryPredicate

/-- The configuration of one unary predicate on `ℕ` in which the predicate holds exactly at the
multiples of `k`. -/
noncomputable def multiplesCode (k : ℕ) : RelationalConfiguration unaryPredicateLanguage ℕ :=
  unaryPredicateHomeomorph.symm fun n => decide (k ∣ n)

/-- The subset coded by `multiplesCode k` is the set of multiples of `k`. -/
theorem codeSet_multiplesCode (k : ℕ) :
    codeSet unaryPredicateSymb (multiplesCode k) = {n | k ∣ n} := by
  simp [multiplesCode]

/-- For `k ≥ 2`, infinitely many natural numbers are multiples of `k`, and infinitely many are
not. -/
theorem encard_codeSet_multiplesCode {k : ℕ} (hk : 2 ≤ k) :
    (codeSet unaryPredicateSymb (multiplesCode k)).encard = ⊤ ∧
      (codeSet unaryPredicateSymb (multiplesCode k))ᶜ.encard = ⊤ := by
  rw [codeSet_multiplesCode, encard_eq_top_iff, encard_eq_top_iff]
  refine ⟨infinite_of_forall_exists_gt fun a => ⟨k * (a + 1), dvd_mul_right k _, ?_⟩,
    infinite_of_forall_exists_gt fun a => ⟨k * (a + 1) + 1, fun h => ?_, ?_⟩⟩
  · nlinarith
  · have := Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right k _)).1 h)
    omega
  · nlinarith

/-- The codes of `P = 2ℕ` and of `P = 3ℕ` are isomorphic. -/
theorem isoSetoid_multiplesCode_two_three :
    isoSetoid unaryPredicateLanguage ℕ (multiplesCode 2) (multiplesCode 3) := by
  obtain ⟨h₂, h₂'⟩ := encard_codeSet_multiplesCode (le_refl 2)
  obtain ⟨h₃, h₃'⟩ := encard_codeSet_multiplesCode (by norm_num : 2 ≤ 3)
  exact isoSetoid_unaryPredicateLanguage_iff_encard.2 ⟨h₂.trans h₃.symm, h₂'.trans h₃'.symm⟩

-- So back-and-forth equivalence relates the codes of `P = 2ℕ` and of `P = 3ℕ` at every level.
example (β : Ordinal) :
    bfEquivSetoid unaryPredicateLanguage ℕ β (multiplesCode 2) (multiplesCode 3) :=
  isoSetoid_le_bfEquivSetoid β isoSetoid_multiplesCode_two_three

-- The codes isomorphic to the code of `P = 2ℕ` are the models of the sentence saying that
-- infinitely many elements satisfy `P` and infinitely many fail it.
example :
    {d | isoSetoid unaryPredicateLanguage ℕ (multiplesCode 2) d} =
      modelsOf ((unaryPredicateSymb.formula₁ (Term.var 0)).cardEq ⊤ ⊓
        (unaryPredicateSymb.formula₁ (Term.var 0)).not.cardEq ⊤) := by
  obtain ⟨h, h'⟩ := encard_codeSet_multiplesCode (le_refl 2)
  rw [setOf_isoSetoid_unaryPredicateLanguage_eq_modelsOf, h, h']

/-- The configuration of one unary predicate on `ℕ` in which the predicate holds only at `0`. -/
noncomputable def zeroCode : RelationalConfiguration unaryPredicateLanguage ℕ :=
  unaryPredicateHomeomorph.symm fun n => decide (n = 0)

-- The codes isomorphic to the code of `P = {0}` are the models of the sentence saying that exactly
-- one element satisfies `P` and infinitely many fail it.
example :
    {d | isoSetoid unaryPredicateLanguage ℕ zeroCode d} =
      modelsOf ((unaryPredicateSymb.formula₁ (Term.var 0)).cardEq 1 ⊓
        (unaryPredicateSymb.formula₁ (Term.var 0)).not.cardEq ⊤) := by
  have h : codeSet unaryPredicateSymb zeroCode = {0} := by
    ext n
    simp [zeroCode]
  rw [setOf_isoSetoid_unaryPredicateLanguage_eq_modelsOf, h, encard_singleton,
    encard_eq_top_iff.2 (finite_singleton 0).infinite_compl]

-- The codes with finitely many elements in `P` are the models of the negation of the sentence
-- saying that infinitely many elements satisfy `P`, and this model class is not Gδ.
example :
    ¬ IsGδ (modelsOf (V := ℕ) ((unaryPredicateSymb.formula₁ (Term.var 0)).cardEq ⊤).not) := by
  rw [modelsOf_not_cardEq_top_formula₁]
  exact not_isGδ_setOf_finite_codeSet unaryPredicateSymb

-- At k = 2 these are the predicates of sizes two and three with infinite complements.
-- Both structures have internal Scott rank one, yet even level two misses the difference.
example (k : ℕ) :
    ∃ c d : RelationalConfiguration unaryPredicateLanguage ℕ,
      (codeSet unaryPredicateSymb c).encard = k ∧ (codeSet unaryPredicateSymb d).encard = ↑(k + 1) ∧
      @internalScottRank unaryPredicateLanguage _ ℕ c.toStructure = 1 ∧
      @internalScottRank unaryPredicateLanguage _ ℕ d.toStructure = 1 ∧
      bfEquivSetoid unaryPredicateLanguage ℕ (k : Ordinal.{0}) c d ∧
      ¬ bfEquivSetoid unaryPredicateLanguage ℕ (↑(k + 1) : Ordinal.{0}) c d ∧
      ¬ isoSetoid unaryPredicateLanguage ℕ c d := by
  have realize (m : ℕ) : ∃ c : RelationalConfiguration unaryPredicateLanguage ℕ,
      (codeSet unaryPredicateSymb c).encard = m ∧ (codeSet unaryPredicateSymb c)ᶜ.encard = ⊤ := by
    have hm : ((m : ℕ∞), ⊤) ∈ {p : ℕ∞ × ℕ∞ | p.1 + p.2 = ENat.card ℕ} := by simp
    rw [← range_encard_codeSet_unaryPredicateSymb] at hm
    obtain ⟨c, hc⟩ := hm
    exact ⟨c, Prod.mk.inj hc⟩
  obtain ⟨c, hc, hc'⟩ := realize k
  obtain ⟨d, hd, hd'⟩ := realize (k + 1)
  have hlt := ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k)
  have hsep : ¬ bfEquivSetoid unaryPredicateLanguage ℕ (↑(k + 1) : Ordinal.{0}) c d := by
    rw [bfEquivSetoid_unaryPredicateLanguage_natCast_iff, hc, hd, min_eq_left hlt.le, min_self]
    exact fun h => hlt.ne h.1
  refine ⟨c, d, hc, hd,
    @internalScottRank_eq_one_of_unary unaryPredicateLanguage _ _ ℕ c.toStructure,
    @internalScottRank_eq_one_of_unary unaryPredicateLanguage _ _ ℕ d.toStructure, ?_, hsep,
    fun h => hsep (isoSetoid_le_bfEquivSetoid _ h)⟩
  rw [bfEquivSetoid_unaryPredicateLanguage_natCast_iff, hc, hd, hc', hd', min_self,
    min_eq_right hlt.le]
  exact ⟨rfl, rfl⟩

-- Every code has Scott height at most `ω`, so isomorphism on the model class of `⊤`, the whole
-- coding space on `ℕ`, is Borel.
example :
    MeasurableSet
      ({p : RelationalConfiguration unaryPredicateLanguage ℕ ×
          RelationalConfiguration unaryPredicateLanguage ℕ |
          isoSetoid unaryPredicateLanguage ℕ p.1 p.2} ∩
        modelsOf (⊤ : unaryPredicateLanguage.Sentenceω) ×ˢ
          modelsOf (⊤ : unaryPredicateLanguage.Sentenceω)) :=
  measurableSet_iso_inter_of_scottHeight_le (measurableSet_modelsOf ⊤) Ordinal.omega0_lt_omega_one
    fun c _ => scottHeight_toStructure_unaryPredicateLanguage_le_omega0 c

end TauCeti.Examples.ModelTheory.UnaryPredicate
