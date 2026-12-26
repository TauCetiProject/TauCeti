/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.MeasurableLogarithm

/-!
# Axiomatic characterization of relative entropy

This file formalizes Leinster's axiomatic characterization of relative entropy (Kullback–Leibler
divergence) on dominated pairs of finite probability distributions, showing in fact that
permutation invariance is redundant and binary regularity, vanishing, and chain-rule axioms
already determine the functional up to a real constant multiple.

## Main definitions

* `TauCeti.InformationTheory.RelEntropy.IsDistribution`: probability distributions on `ι` as
  weight vectors of Mathlib's standard simplex `Convexity.StdSimplex ℝ ι`.
* `TauCeti.InformationTheory.RelEntropy.IsDominatedPair`: pairs `(p, r)` of probability
  distributions with `r i = 0 → p i = 0`.
* `TauCeti.InformationTheory.RelEntropy.composite`: lexicographic composition
  `w ∘ (p¹, …, pⁿ)` of vectors on `Fin (∑ i, k i)`.
* `TauCeti.InformationTheory.RelEntropy.relEntropy`: finite relative entropy
  `∑ i, p i * Real.log (p i / r i)`.

## Main results

* `TauCeti.InformationTheory.RelEntropy.relEntropy_composite`: chain rule for relative entropy on
  composite vectors (requiring only block-sum `1` and zero-preservation, without nonnegativity).
* `TauCeti.InformationTheory.RelEntropy.exists_eq_mul_relEntropy_of_binary`: any sequence `I`
  measurable in `r` at `(2, ![1, 0])`, vanishing on the diagonal for `Fin 2`, and obeying the
  binary chain rule is a real multiple of `relEntropy` on all dominated pairs (no symmetry
  assumed).
* `TauCeti.InformationTheory.RelEntropy.exists_eq_mul_relEntropy`: the global-axiom form matching
  Leinster's characterization (without needing permutation invariance).
* `TauCeti.InformationTheory.RelEntropy.relEntropy_characterization`: biconditional
  characterization equating measurability in the second argument, vanishing on the diagonal, and
  the chain rule with being a real multiple of `relEntropy`.

## Implementation notes

Rather than assuming permutation invariance and interleaving `Fin (2 * n)` as in Leinster's
proof, we evaluate `I` on `Fin 3` in two binary groupings to deduce first that both
`α ↦ I 2 ![1, 0] ![α, 1 - α]` and `α ↦ I 2 ![0, 1] ![1 - α, α]` equal `-c * Real.log α` via
`TauCeti.exists_eq_mul_log_of_map_mul_Ioc`, then that `I 2 p r = c * relEntropy p r` on all
dominated pairs on `Fin 2`, and finally induct on `n` by splitting off the last coordinate.

## References

* Tom Leinster, *Entropy and Diversity: The Axiomatic Approach*, Cambridge University Press, 2021;
  arXiv:2012.02113v4, Section 3.5, Theorem 3.5.1. https://arxiv.org/abs/2012.02113v4
-/

public section

noncomputable section

open Finset Set

namespace TauCeti.InformationTheory.RelEntropy

section Definitions

variable {ι : Type*}

/-- A probability distribution on `ι`: the weight vector of a point of Mathlib's standard simplex
`Convexity.StdSimplex ℝ ι`. For finite `ι`, this is equivalent to having nonnegative entries
summing to `1` (`isDistribution_iff`). -/
def IsDistribution (p : ι → ℝ) : Prop :=
  p ∈ Set.range fun s : Convexity.StdSimplex ℝ ι ↦ ⇑s.weights

/-- A dominated pair `(p, r)` of distributions: both `p` and `r` are probability distributions
and `r i = 0` forces `p i = 0`. -/
def IsDominatedPair (p r : ι → ℝ) : Prop :=
  IsDistribution p ∧ IsDistribution r ∧ ∀ i, r i = 0 → p i = 0

/-- The composite distribution `w ∘ (p¹, …, pⁿ)` on `Fin (∑ i, k i)`, whose entry at the
lexicographic position of `⟨i, j⟩` (`finSigmaFinEquiv`) is `w i * p i j`. -/
def composite {n : ℕ} {k : Fin n → ℕ} (w : Fin n → ℝ) (p : (i : Fin n) → Fin (k i) → ℝ) :
    Fin (∑ i, k i) → ℝ :=
  fun m ↦ w (finSigmaFinEquiv.symm m).fst *
    p (finSigmaFinEquiv.symm m).fst (finSigmaFinEquiv.symm m).snd

/-- The relative entropy `∑ i, p i * Real.log (p i / r i)` of real vectors `p` and `r` on a
finite type `ι`, used on dominated pairs. -/
def relEntropy [Fintype ι] (p r : ι → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / r i)

end Definitions

section BasicProperties

variable {ι κ : Type*}

/-- On a finite type, `IsDistribution p` holds iff all entries are nonnegative and sum to `1`. -/
theorem isDistribution_iff [Fintype ι] {p : ι → ℝ} :
    IsDistribution p ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := by
  rw [IsDistribution, Convexity.StdSimplex.range_toFun_comp_weights]
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]

/-- Entries of a probability distribution are nonnegative. -/
theorem IsDistribution.nonneg {p : ι → ℝ} (hp : IsDistribution p) (i : ι) : 0 ≤ p i := by
  obtain ⟨s, rfl⟩ := hp
  exact s.weights_nonneg i

/-- Entries of a probability distribution on a finite type sum to `1`. -/
theorem IsDistribution.sum_eq_one [Fintype ι] {p : ι → ℝ} (hp : IsDistribution p) :
    ∑ i, p i = 1 :=
  (isDistribution_iff.mp hp).right

/-- Entries of a probability distribution are at most `1`. -/
theorem IsDistribution.le_one {p : ι → ℝ} (hp : IsDistribution p) (i : ι) : p i ≤ 1 := by
  obtain ⟨s, rfl⟩ := hp
  exact s.weights_apply_le_one i

/-- Every probability distribution forms a dominated pair with itself. -/
theorem IsDominatedPair.refl {p : ι → ℝ} (hp : IsDistribution p) : IsDominatedPair p p :=
  ⟨hp, hp, fun _ ↦ id⟩

/-- If `(p, r)` is a dominated pair and `0 < p i`, then `0 < r i`. -/
theorem IsDominatedPair.pos_of_pos {p r : ι → ℝ} (h : IsDominatedPair p r) {i : ι}
    (hpi : 0 < p i) : 0 < r i := by
  obtain ⟨_, hr, hdom⟩ := h
  refine lt_of_le_of_ne (hr.nonneg i) fun hri ↦ ?_
  linarith [hdom i hri.symm]

/-- Reindexing along an equivalence preserves `IsDistribution`. -/
theorem isDistribution_comp_equiv (e : κ ≃ ι) {p : ι → ℝ} :
    IsDistribution (p ∘ e) ↔ IsDistribution p := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map e, funext fun i ↦ ?_⟩
    rw [← e.apply_symm_apply i]
    simpa [Convexity.StdSimplex.map, Finsupp.mapDomain_apply_of_injective e.injective] using
      congrFun hs (e.symm i)
  · rintro ⟨s, hs⟩
    refine ⟨s.map e.symm, funext fun j ↦ ?_⟩
    have hm : (s.map e.symm).weights (e.symm (e j)) = s.weights (e j) :=
      Finsupp.mapDomain_apply_of_injective e.symm.injective s.weights (e j)
    simpa only [Equiv.symm_apply_apply, Function.comp_apply] using hm.trans (congrFun hs (e j))

/-- Reindexing along an equivalence preserves `IsDominatedPair`. -/
theorem isDominatedPair_comp_equiv (e : κ ≃ ι) {p r : ι → ℝ} :
    IsDominatedPair (p ∘ e) (r ∘ e) ↔ IsDominatedPair p r := by
  simp only [IsDominatedPair, isDistribution_comp_equiv, Function.comp_apply]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h i hi ↦ by simpa using h (e.symm i) (by simpa using hi), fun h i hi ↦ h (e i) hi⟩)

/-- Evaluating `composite w p` at `finSigmaFinEquiv ⟨i, j⟩` returns `w i * p i j`. -/
@[simp]
theorem composite_apply {n : ℕ} {k : Fin n → ℕ} (w : Fin n → ℝ)
    (p : (i : Fin n) → Fin (k i) → ℝ) (i : Fin n) (j : Fin (k i)) :
    composite w p (finSigmaFinEquiv ⟨i, j⟩) = w i * p i j := by
  dsimp only [composite]
  rw [Equiv.symm_apply_apply]

/-- The composite of probability distributions is a probability distribution. -/
theorem isDistribution_composite {n : ℕ} {k : Fin n → ℕ} {w : Fin n → ℝ}
    {p : (i : Fin n) → Fin (k i) → ℝ} (hw : IsDistribution w)
    (hp : ∀ i, IsDistribution (p i)) : IsDistribution (composite w p) := by
  rw [isDistribution_iff]
  refine ⟨fun m ↦ mul_nonneg (hw.nonneg _) ((hp _).nonneg _), ?_⟩
  rw [← Equiv.sum_comp finSigmaFinEquiv]
  simp only [composite_apply, Fintype.sum_sigma, ← mul_sum, (hp _).sum_eq_one, mul_one,
    hw.sum_eq_one]

/-- The composite of dominated pairs is a dominated pair. -/
theorem isDominatedPair_composite {n : ℕ} {k : Fin n → ℕ} {w w' : Fin n → ℝ}
    {p p' : (i : Fin n) → Fin (k i) → ℝ} (hw : IsDominatedPair w w')
    (hp : ∀ i, IsDominatedPair (p i) (p' i)) :
    IsDominatedPair (composite w p) (composite w' p') := by
  obtain ⟨hw1, hw2, hwdom⟩ := hw
  refine ⟨isDistribution_composite hw1 fun i ↦ (hp i).left,
    isDistribution_composite hw2 fun i ↦ (hp i).right.left, fun m hm ↦ ?_⟩
  simp only [composite, mul_eq_zero] at hm ⊢
  exact hm.imp (hwdom _) ((hp _).right.right _)

end BasicProperties

section RelEntropyProperties

variable {ι κ : Type*} [Fintype ι]

/-- Relative entropy vanishes on the diagonal `p = r` for any real vector `p`. -/
@[simp]
theorem relEntropy_self (p : ι → ℝ) : relEntropy p p = 0 := by
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases h : p i = 0 <;> simp [h]

/-- Reindexing both arguments by an equivalence preserves `relEntropy`. -/
theorem relEntropy_comp_equiv [Fintype κ] (e : κ ≃ ι) (p r : ι → ℝ) :
    relEntropy (p ∘ e) (r ∘ e) = relEntropy p r :=
  e.sum_comp fun i ↦ p i * Real.log (p i / r i)

/-- For any fixed `p`, `r ↦ relEntropy p r` is measurable on `ι → ℝ`. -/
theorem measurable_relEntropy (p : ι → ℝ) : Measurable (relEntropy p) :=
  Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (Real.measurable_log.comp (measurable_const.div (measurable_pi_apply i)))

/-- Chain rule for relative entropy on composite vectors, requiring only zero-preservation and
block sums equal to `1`. -/
theorem relEntropy_composite {n : ℕ} {k : Fin n → ℕ} {w w' : Fin n → ℝ}
    {p p' : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, w' i = 0 → w i = 0)
    (hp_dom : ∀ i j, p' i j = 0 → p i j = 0) (hp_sum : ∀ i, ∑ j, p i j = 1) :
    relEntropy (composite w p) (composite w' p') =
      relEntropy w w' + ∑ i, w i * relEntropy (p i) (p' i) := by
  rw [relEntropy, ← Equiv.sum_comp finSigmaFinEquiv]
  simp only [composite_apply, Fintype.sum_sigma, relEntropy, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hwi : w i = 0
  · simp [hwi]
  have hw'i : w' i ≠ 0 := fun h ↦ hwi (hw i h)
  have hterm : ∀ j, w i * p i j * Real.log (w i * p i j / (w' i * p' i j)) =
      p i j * (w i * Real.log (w i / w' i)) + w i * (p i j * Real.log (p i j / p' i j)) := by
    intro j
    by_cases hpij : p i j = 0
    · simp [hpij]
    have hp'ij : p' i j ≠ 0 := fun h ↦ hpij (hp_dom i j h)
    rw [mul_div_mul_comm, Real.log_mul (div_ne_zero hwi hw'i) (div_ne_zero hpij hp'ij)]
    ring
  simp only [hterm, sum_add_distrib, ← sum_mul, ← mul_sum, hp_sum i, one_mul]

/-- Chain rule for relative entropy on dominated pairs. -/
theorem IsDominatedPair.relEntropy_composite {n : ℕ} {k : Fin n → ℕ} {w w' : Fin n → ℝ}
    {p p' : (i : Fin n) → Fin (k i) → ℝ} (hw : IsDominatedPair w w')
    (hp : ∀ i, IsDominatedPair (p i) (p' i)) :
    relEntropy (composite w p) (composite w' p') =
      relEntropy w w' + ∑ i, w i * relEntropy (p i) (p' i) :=
  RelEntropy.relEntropy_composite hw.right.right (fun i ↦ (hp i).right.right)
    fun i ↦ (hp i).left.sum_eq_one

/-- Relative entropy of a distribution `p` with respect to the uniform distribution on `ι` equals
`Real.log (Fintype.card ι) + ∑ i, p i * Real.log (p i)`. -/
theorem relEntropy_uniform {p : ι → ℝ} (hp : IsDistribution p) :
    relEntropy p (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) =
      Real.log (Fintype.card ι) + ∑ i, p i * Real.log (p i) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := fun h0 ↦ by
    have hsum := hp.sum_eq_one
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp h0)
    simp at hsum
  have hterm : ∀ i, p i * Real.log (p i / (Fintype.card ι : ℝ)⁻¹) =
      p i * Real.log (Fintype.card ι) + p i * Real.log (p i) := fun i ↦ by
    by_cases hpi : p i = 0
    · simp [hpi]
    rw [div_inv_eq_mul, Real.log_mul hpi hcard]; ring
  simp only [relEntropy, hterm, sum_add_distrib, ← sum_mul, hp.sum_eq_one, one_mul]

end RelEntropyProperties

section BinaryHelpers

private abbrev BinaryChain (I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (k : Fin 2 → ℕ) (w w' : Fin 2 → ℝ) (p p' : (i : Fin 2) → Fin (k i) → ℝ),
    IsDominatedPair w w' → (∀ i, IsDominatedPair (p i) (p' i)) →
      I _ (composite w p) (composite w' p') = I 2 w w' + ∑ i, w i * I (k i) (p i) (p' i)

private lemma isDistribution_finOne {p : Fin 1 → ℝ} : IsDistribution p ↔ p = ![1] := by
  rw [isDistribution_iff]
  constructor
  · rintro ⟨_, hsum⟩; ext i; fin_cases i; simpa [Fin.sum_univ_one] using hsum
  · rintro rfl; refine ⟨fun i ↦ ?_, by simp⟩; fin_cases i; exact zero_le_one

private lemma isDistribution_finTwo {a b : ℝ} :
    IsDistribution ![a, b] ↔ 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 := by
  rw [isDistribution_iff]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨fun ⟨hnn, hsum⟩ ↦ ⟨hnn 0, hnn 1, hsum⟩, fun ⟨ha, hb, hsum⟩ ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  fin_cases i <;> assumption

private lemma isDominatedPair_finTwo_one_zero {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) :
    IsDominatedPair ![1, 0] ![α, 1 - α] := by
  refine ⟨isDistribution_finTwo.mpr ⟨zero_le_one, le_rfl, add_zero 1⟩,
    isDistribution_finTwo.mpr ⟨hα.left.le, sub_nonneg.mpr hα.right, add_sub_cancel α 1⟩,
    fun i hi ↦ ?_⟩
  fin_cases i
  · exact absurd hi hα.left.ne'
  · rfl

private lemma isDominatedPair_finTwo_zero_one {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) :
    IsDominatedPair ![0, 1] ![1 - α, α] := by
  refine ⟨isDistribution_finTwo.mpr ⟨le_rfl, zero_le_one, zero_add 1⟩,
    isDistribution_finTwo.mpr ⟨sub_nonneg.mpr hα.right, hα.left.le, sub_add_cancel 1 α⟩,
    fun i hi ↦ ?_⟩
  fin_cases i
  · rfl
  · exact absurd hi hα.left.ne'

private def pairFam {a b : ℕ} (p₀ : Fin a → ℝ) (p₁ : Fin b → ℝ) :
    (i : Fin 2) → Fin (![a, b] i) → ℝ
  | ⟨0, _⟩ => p₀
  | ⟨1, _⟩ => p₁

private lemma sum_finTwo_pair (a b : ℕ) : (∑ i : Fin 2, ![a, b] i) = a + b := by
  simp [Fin.sum_univ_two]

private lemma composite_pairFam_eq_append {a b : ℕ} (w : Fin 2 → ℝ) (p₀ : Fin a → ℝ)
    (p₁ : Fin b → ℝ) (m : Fin (∑ i : Fin 2, ![a, b] i)) :
    composite w (pairFam p₀ p₁) m =
      Fin.append (w 0 • p₀) (w 1 • p₁) (m.cast (sum_finTwo_pair a b)) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective m
  rw [composite_apply]
  match i, j with
  | ⟨0, _⟩, j =>
    let j' : Fin a := j
    have hcast : (finSigmaFinEquiv (⟨⟨0, by decide⟩, j⟩ : (i : Fin 2) × Fin (![a, b] i))).cast
        (sum_finTwo_pair a b) = Fin.castAdd b j' := by
      apply Fin.ext; simp [finSigmaFinEquiv_apply]; rfl
    rw [hcast, Fin.append_left]; rfl
  | ⟨1, _⟩, j =>
    let j' : Fin b := j
    have hcast : (finSigmaFinEquiv (⟨⟨1, by decide⟩, j⟩ : (i : Fin 2) × Fin (![a, b] i))).cast
        (sum_finTwo_pair a b) = Fin.natAdd a j' := by
      apply Fin.ext; simp [finSigmaFinEquiv_apply]; rfl
    rw [hcast, Fin.append_right]; rfl

private lemma apply_eq_of_eq (I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {m n : ℕ}
    (h : m = n) {p r : Fin m → ℝ} {p' r' : Fin n → ℝ}
    (hp : ∀ i, p i = p' (i.cast h)) (hr : ∀ i, r i = r' (i.cast h)) : I m p r = I n p' r' := by
  subst h
  have hp' : p = p' := funext hp
  have hr' : r = r' := funext hr
  rw [hp', hr']

private lemma pairFam_dominated {a b : ℕ} {p₀ r₀ : Fin a → ℝ} {p₁ r₁ : Fin b → ℝ}
    (h0 : IsDominatedPair p₀ r₀) (h1 : IsDominatedPair p₁ r₁) :
    ∀ i : Fin 2, IsDominatedPair (pairFam p₀ p₁ i) (pairFam r₀ r₁ i)
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma hchain_append {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hchain : BinaryChain I) {a b : ℕ} {w w' : Fin 2 → ℝ} {p₀ r₀ : Fin a → ℝ} {p₁ r₁ : Fin b → ℝ}
    (hw : IsDominatedPair w w') (h0 : IsDominatedPair p₀ r₀) (h1 : IsDominatedPair p₁ r₁) :
    I (a + b) (Fin.append (w 0 • p₀) (w 1 • p₁)) (Fin.append (w' 0 • r₀) (w' 1 • r₁)) =
      I 2 w w' + w 0 * I a p₀ r₀ + w 1 * I b p₁ r₁ := by
  have h := hchain ![a, b] w w' (pairFam p₀ p₁) (pairFam r₀ r₁) hw (pairFam_dominated h0 h1)
  rw [apply_eq_of_eq I (sum_finTwo_pair a b) (composite_pairFam_eq_append w p₀ p₁)
    (composite_pairFam_eq_append w' r₀ r₁)] at h
  rw [h, Fin.sum_univ_two, add_assoc]; rfl

private lemma relEntropy_append {a b : ℕ} {w w' : Fin 2 → ℝ} {p₀ r₀ : Fin a → ℝ}
    {p₁ r₁ : Fin b → ℝ} (hw : IsDominatedPair w w') (h0 : IsDominatedPair p₀ r₀)
    (h1 : IsDominatedPair p₁ r₁) :
    relEntropy (Fin.append (w 0 • p₀) (w 1 • p₁)) (Fin.append (w' 0 • r₀) (w' 1 • r₁)) =
      relEntropy w w' + w 0 * relEntropy p₀ r₀ + w 1 * relEntropy p₁ r₁ := by
  have h := hw.relEntropy_composite (pairFam_dominated h0 h1)
  have heq : relEntropy (composite w (pairFam p₀ p₁)) (composite w' (pairFam r₀ r₁)) =
      relEntropy (Fin.append (w 0 • p₀) (w 1 • p₁)) (Fin.append (w' 0 • r₀) (w' 1 • r₁)) := by
    rw [← relEntropy_comp_equiv (finCongr (sum_finTwo_pair a b))]
    refine congrArg₂ relEntropy ?_ ?_ <;> ext m
    · exact composite_pairFam_eq_append w p₀ p₁ m
    · exact composite_pairFam_eq_append w' r₀ r₁ m
  rw [heq, Fin.sum_univ_two, ← add_assoc] at h
  exact h

private lemma hchain_two_one {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hchain : BinaryChain I) {w w' p₀ r₀ : Fin 2 → ℝ} (hw : IsDominatedPair w w')
    (h0 : IsDominatedPair p₀ r₀) :
    I 3 ![w 0 * p₀ 0, w 0 * p₀ 1, w 1] ![w' 0 * r₀ 0, w' 0 * r₀ 1, w' 1] =
      I 2 w w' + w 0 * I 2 p₀ r₀ + w 1 * I 1 ![1] ![1] := by
  have h1 : IsDominatedPair ![1] ![1] := IsDominatedPair.refl (isDistribution_finOne.mpr rfl)
  have h := hchain_append hchain hw h0 h1
  have hmk : ∀ (u v : Fin 2 → ℝ), Fin.append (u 0 • v) (u 1 • ![(1 : ℝ)]) =
      ![u 0 * v 0, u 0 * v 1, u 1] := fun u v ↦ by
    ext i; fin_cases i <;> simp [Fin.append, Fin.addCases]
  rwa [hmk w p₀, hmk w' r₀] at h

private lemma hchain_one_two {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hchain : BinaryChain I) {w w' p₁ r₁ : Fin 2 → ℝ} (hw : IsDominatedPair w w')
    (h1 : IsDominatedPair p₁ r₁) :
    I 3 ![w 0, w 1 * p₁ 0, w 1 * p₁ 1] ![w' 0, w' 1 * r₁ 0, w' 1 * r₁ 1] =
      I 2 w w' + w 0 * I 1 ![1] ![1] + w 1 * I 2 p₁ r₁ := by
  have h0 : IsDominatedPair ![1] ![1] := IsDominatedPair.refl (isDistribution_finOne.mpr rfl)
  have h := hchain_append hchain hw h0 h1
  have hmk : ∀ (u v : Fin 2 → ℝ), Fin.append (u 0 • ![(1 : ℝ)]) (u 1 • v) =
      ![u 0, u 1 * v 0, u 1 * v 1] := fun u v ↦ by
    ext i; fin_cases i <;> simp [Fin.append, Fin.addCases]
  rwa [hmk w p₁, hmk w' r₁] at h

end BinaryHelpers

section CharacterizationProof

private lemma eval_finOne_eq_zero {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hchain : BinaryChain I) : I 1 ![1] ![1] = 0 := by
  have h1 : IsDominatedPair ![1] ![1] := IsDominatedPair.refl (isDistribution_finOne.mpr rfl)
  have hw : IsDominatedPair ![1, 0] ![1, 0] :=
    IsDominatedPair.refl (isDistribution_finTwo.mpr ⟨zero_le_one, le_rfl, add_zero 1⟩)
  have h := hchain_append hchain hw h1 h1
  have happ : Fin.append ((1 : ℝ) • ![(1 : ℝ)]) ((0 : ℝ) • ![(1 : ℝ)]) = ![1, 0] := by
    ext i; fin_cases i <;> simp [Fin.append, Fin.addCases]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, happ, one_mul,
    zero_mul, add_zero] at h
  linarith

private lemma map_mul_left {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hvan : ∀ p : Fin 2 → ℝ, IsDistribution p → I 2 p p = 0) (hchain : BinaryChain I)
    {α β : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hβ : β ∈ Ioc (0 : ℝ) 1) :
    I 2 ![1, 0] ![α * β, 1 - α * β] = I 2 ![1, 0] ![α, 1 - α] + I 2 ![1, 0] ![β, 1 - β] := by
  have hαβ : α * β ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hα.left hβ.left, by nlinarith [hα.left, hα.right, hβ.left, hβ.right]⟩
  by_cases h1 : α * β = 1
  · have hα1 : α = 1 := by nlinarith [hα.left, hα.right, hβ.left, hβ.right]
    have hβ1 : β = 1 := by nlinarith [hα.left, hα.right, hβ.left, hβ.right]
    subst hα1; subst hβ1
    simp [hvan ![1, 0] (isDistribution_finTwo.mpr ⟨zero_le_one, le_rfl, add_zero 1⟩)]
  have hpos : 0 < 1 - α * β := sub_pos.mpr (lt_of_le_of_ne hαβ.right h1)
  let q : Fin 2 → ℝ := ![α * (1 - β) / (1 - α * β), (1 - α) / (1 - α * β)]
  have hq : IsDistribution q := isDistribution_finTwo.mpr
    ⟨div_nonneg (mul_nonneg hα.left.le (sub_nonneg.mpr hβ.right)) hpos.le,
     div_nonneg (sub_nonneg.mpr hα.right) hpos.le, by field_simp [hpos.ne']; ring⟩
  have hA := hchain_two_one hchain (isDominatedPair_finTwo_one_zero hα)
    (isDominatedPair_finTwo_one_zero hβ)
  have hB := hchain_one_two hchain (isDominatedPair_finTwo_one_zero hαβ) (IsDominatedPair.refl hq)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, q,
    mul_div_cancel₀ _ hpos.ne', one_mul, zero_mul, add_zero, eval_finOne_eq_zero hchain] at hA hB
  linarith

private lemma map_mul_right {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hvan : ∀ p : Fin 2 → ℝ, IsDistribution p → I 2 p p = 0) (hchain : BinaryChain I)
    {α β : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hβ : β ∈ Ioc (0 : ℝ) 1) :
    I 2 ![0, 1] ![1 - α * β, α * β] = I 2 ![0, 1] ![1 - α, α] + I 2 ![0, 1] ![1 - β, β] := by
  have hαβ : α * β ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hα.left hβ.left, by nlinarith [hα.left, hα.right, hβ.left, hβ.right]⟩
  by_cases h1 : α * β = 1
  · have hα1 : α = 1 := by nlinarith [hα.left, hα.right, hβ.left, hβ.right]
    have hβ1 : β = 1 := by nlinarith [hα.left, hα.right, hβ.left, hβ.right]
    subst hα1; subst hβ1
    simp [hvan ![0, 1] (isDistribution_finTwo.mpr ⟨le_rfl, zero_le_one, zero_add 1⟩)]
  have hpos : 0 < 1 - α * β := sub_pos.mpr (lt_of_le_of_ne hαβ.right h1)
  let q : Fin 2 → ℝ := ![(1 - α) / (1 - α * β), α * (1 - β) / (1 - α * β)]
  have hq : IsDistribution q := isDistribution_finTwo.mpr
    ⟨div_nonneg (sub_nonneg.mpr hα.right) hpos.le,
     div_nonneg (mul_nonneg hα.left.le (sub_nonneg.mpr hβ.right)) hpos.le,
     by field_simp [hpos.ne']; ring⟩
  have hA := hchain_one_two hchain (isDominatedPair_finTwo_zero_one hα)
    (isDominatedPair_finTwo_zero_one hβ)
  have hB := hchain_two_one hchain (isDominatedPair_finTwo_zero_one hαβ) (IsDominatedPair.refl hq)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, q,
    mul_div_cancel₀ _ hpos.ne', one_mul, zero_mul, add_zero, eval_finOne_eq_zero hchain] at hA hB
  linarith

private lemma exists_eq_neg_mul_log_left {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hmeas : Measurable
      ({r : Fin 2 → ℝ | IsDominatedPair ![1, 0] r}.domRestrict (I 2 ![1, 0])))
    (hvan : ∀ p : Fin 2 → ℝ, IsDistribution p → I 2 p p = 0) (hchain : BinaryChain I) :
    ∃ c : ℝ, ∀ α ∈ Ioc (0 : ℝ) 1, I 2 ![1, 0] ![α, 1 - α] = -c * Real.log α := by
  let φ : Ioc (0 : ℝ) 1 → {r : Fin 2 → ℝ | IsDominatedPair ![1, 0] r} :=
    fun x ↦ ⟨![x.val, 1 - x.val], isDominatedPair_finTwo_one_zero x.property⟩
  have hφ : Measurable φ := by
    refine Measurable.subtype_mk (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact measurable_subtypeVal
    · exact measurable_const.sub measurable_subtypeVal
  obtain ⟨c', hc'⟩ := TauCeti.exists_eq_mul_log_of_map_mul_Ioc
    (f := fun α ↦ I 2 ![1, 0] ![α, 1 - α]) (hmeas.comp hφ) fun α hα β hβ ↦
      map_mul_left hvan hchain hα hβ
  exact ⟨-c', fun α hα ↦ by rw [hc' α hα, neg_neg]⟩

private lemma right_shift_eq {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {c : ℝ}
    (hchain : BinaryChain I)
    (hL0 : ∀ α ∈ Ioc (0 : ℝ) 1, I 2 ![1, 0] ![α, 1 - α] = -c * Real.log α)
    {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    I 2 ![0, 1] ![1 - β, β] + c * Real.log β =
      I 2 ![0, 1] ![α * (1 - β), 1 - α * (1 - β)] + c * Real.log (1 - α * (1 - β)) := by
  set γ : ℝ := 1 - α * (1 - β)
  have hγpos : 0 < γ := by nlinarith [hα.left, hα.right, hβ.left, hβ.right]
  have hγ : γ ∈ Ioc (0 : ℝ) 1 := ⟨hγpos, by nlinarith [hα.left, hβ.right]⟩
  have hq : α * β / γ ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (mul_pos hα.left hβ.left) hγpos,
     (div_le_one hγpos).mpr (by simp only [γ]; linarith [hα.right])⟩
  have hA := hchain_two_one hchain (isDominatedPair_finTwo_one_zero ⟨hα.left, hα.right.le⟩)
    (isDominatedPair_finTwo_zero_one ⟨hβ.left, hβ.right.le⟩)
  have hB := hchain_one_two hchain (isDominatedPair_finTwo_zero_one hγ)
    (isDominatedPair_finTwo_one_zero hq)
  have htail : γ * (1 - α * β / γ) = 1 - α := by field_simp [hγpos.ne']; simp only [γ]; ring
  have hhead : 1 - γ = α * (1 - β) := by simp [γ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_div_cancel₀ _ hγpos.ne', htail, hhead, one_mul, zero_mul, add_zero,
    eval_finOne_eq_zero hchain] at hA hB
  rw [hL0 α ⟨hα.left, hα.right.le⟩] at hA
  rw [hL0 (α * β / γ) hq, Real.log_div (mul_pos hα.left hβ.left).ne' hγpos.ne',
    Real.log_mul hα.left.ne' hβ.left.ne'] at hB
  linarith

private lemma eq_neg_mul_log_right {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {c : ℝ}
    (hvan : ∀ p : Fin 2 → ℝ, IsDistribution p → I 2 p p = 0) (hchain : BinaryChain I)
    (hL0 : ∀ α ∈ Ioc (0 : ℝ) 1, I 2 ![1, 0] ![α, 1 - α] = -c * Real.log α)
    {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) :
    I 2 ![0, 1] ![1 - β, β] = -c * Real.log β := by
  by_cases h1 : β = 1
  · subst h1
    simp [hvan ![0, 1] (isDistribution_finTwo.mpr ⟨le_rfl, zero_le_one, zero_add 1⟩)]
  have hβlt : β < 1 := lt_of_le_of_ne hβ.right h1
  let g : ℝ → ℝ := fun x ↦ I 2 ![0, 1] ![1 - x, x] + c * Real.log x
  have hlt : ∀ {x y : ℝ}, 0 < x → x < y → y < 1 → g x = g y := by
    intro x y hx hxy hy
    have hα : (1 - y) / (1 - x) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr hy) (sub_pos.mpr (hxy.trans hy)),
       (div_lt_one (sub_pos.mpr (hxy.trans hy))).mpr (by linarith)⟩
    have h := right_shift_eq hchain hL0 hα ⟨hx, hxy.trans hy⟩
    rwa [div_mul_cancel₀ _ (by linarith : 1 - x ≠ 0), sub_sub_cancel] at h
  have hconst : ∀ x ∈ Ioo (0 : ℝ) 1, g x = g (1 / 2) := fun x hx ↦ by
    rcases lt_trichotomy x (1 / 2) with h | rfl | h
    · exact hlt hx.left h (by norm_num)
    · rfl
    · exact (hlt (by norm_num) h hx.right).symm
  have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
  have hmul := map_mul_right hvan hchain hhalf hhalf
  have hgq := hconst ((1 / 2) * (1 / 2)) (by norm_num)
  have hgx := hconst β ⟨hβ.left, hβlt⟩
  dsimp only [g] at hgq hgx
  rw [Real.log_mul (by norm_num) (by norm_num)] at hgq
  linarith

private lemma eq_mul_relEntropy_finTwo_of_le {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {c : ℝ}
    (hvan : ∀ p : Fin 2 → ℝ, IsDistribution p → I 2 p p = 0) (hchain : BinaryChain I)
    (hL0 : ∀ α ∈ Ioc (0 : ℝ) 1, I 2 ![1, 0] ![α, 1 - α] = -c * Real.log α)
    (hL1 : ∀ α ∈ Ioc (0 : ℝ) 1, I 2 ![0, 1] ![1 - α, α] = -c * Real.log α)
    {p r : Fin 2 → ℝ} (hpr : IsDominatedPair p r) (hp0 : 0 < p 0) (hp1 : 0 < p 1)
    (hle : r 0 ≤ p 0) : I 2 p r = c * relEntropy p r := by
  have hr0 : 0 < r 0 := hpr.pos_of_pos hp0
  have hr1 : 0 < r 1 := hpr.pos_of_pos hp1
  have hpsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hpr.left.sum_eq_one
  have hrsum : r 0 + r 1 = 1 := by simpa [Fin.sum_univ_two] using hpr.right.left.sum_eq_one
  have hq0 : r 0 / p 0 ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hr0 hp0, (div_le_one hp0).mpr hle⟩
  have hq1 : p 1 / r 1 ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hp1 hr1, (div_le_one hr1).mpr (by linarith)⟩
  have hA := hchain_two_one hchain (IsDominatedPair.refl hpr.left)
    (isDominatedPair_finTwo_one_zero hq0)
  have hB := hchain_one_two hchain hpr (isDominatedPair_finTwo_zero_one hq1)
  have hmA : p 0 * (1 - r 0 / p 0) = p 0 - r 0 := by field_simp [hp0.ne']
  have hmB : r 1 * (1 - p 1 / r 1) = p 0 - r 0 := by field_simp [hr1.ne']; linarith
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_div_cancel₀ _ hp0.ne', mul_div_cancel₀ _ hr1.ne', hmA, hmB, mul_one, mul_zero,
    hvan p hpr.left, hL0 _ hq0, hL1 _ hq1, eval_finOne_eq_zero hchain, zero_add, add_zero] at hA hB
  rw [show Real.log (r 0 / p 0) = -Real.log (p 0 / r 0) by
    rw [Real.log_div hr0.ne' hp0.ne', Real.log_div hp0.ne' hr0.ne']; ring] at hA
  have hEq : I 2 p r = p 0 * (-c * -Real.log (p 0 / r 0)) - p 1 * (-c * Real.log (p 1 / r 1)) := by
    linarith
  rw [hEq, relEntropy, Fin.sum_univ_two]; ring

private lemma eq_mul_relEntropy_finTwo_of_ge {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {c : ℝ}
    (hvan : ∀ p : Fin 2 → ℝ, IsDistribution p → I 2 p p = 0) (hchain : BinaryChain I)
    (hL0 : ∀ α ∈ Ioc (0 : ℝ) 1, I 2 ![1, 0] ![α, 1 - α] = -c * Real.log α)
    (hL1 : ∀ α ∈ Ioc (0 : ℝ) 1, I 2 ![0, 1] ![1 - α, α] = -c * Real.log α)
    {p r : Fin 2 → ℝ} (hpr : IsDominatedPair p r) (hp0 : 0 < p 0) (hp1 : 0 < p 1)
    (hge : p 0 ≤ r 0) : I 2 p r = c * relEntropy p r := by
  have hr0 : 0 < r 0 := hpr.pos_of_pos hp0
  have hr1 : 0 < r 1 := hpr.pos_of_pos hp1
  have hpsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hpr.left.sum_eq_one
  have hrsum : r 0 + r 1 = 1 := by simpa [Fin.sum_univ_two] using hpr.right.left.sum_eq_one
  have hq0 : p 0 / r 0 ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hp0 hr0, (div_le_one hr0).mpr hge⟩
  have hq1 : r 1 / p 1 ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hr1 hp1, (div_le_one hp1).mpr (by linarith)⟩
  have hA := hchain_two_one hchain hpr (isDominatedPair_finTwo_one_zero hq0)
  have hB := hchain_one_two hchain (IsDominatedPair.refl hpr.left)
    (isDominatedPair_finTwo_zero_one hq1)
  have hmA : r 0 * (1 - p 0 / r 0) = r 0 - p 0 := by field_simp [hr0.ne']
  have hmB : p 1 * (1 - r 1 / p 1) = r 0 - p 0 := by field_simp [hp1.ne']; linarith
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_div_cancel₀ _ hr0.ne', mul_div_cancel₀ _ hp1.ne', hmA, hmB, mul_one, mul_zero,
    hvan p hpr.left, hL0 _ hq0, hL1 _ hq1, eval_finOne_eq_zero hchain, zero_add, add_zero] at hA hB
  rw [show Real.log (r 1 / p 1) = -Real.log (p 1 / r 1) by
    rw [Real.log_div hr1.ne' hp1.ne', Real.log_div hp1.ne' hr1.ne']; ring] at hB
  have hEq : I 2 p r = p 1 * (-c * -Real.log (p 1 / r 1)) - p 0 * (-c * Real.log (p 0 / r 0)) := by
    linarith
  rw [hEq, relEntropy, Fin.sum_univ_two]; ring

private lemma eq_mul_relEntropy_finTwo {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {c : ℝ}
    (hvan : ∀ p : Fin 2 → ℝ, IsDistribution p → I 2 p p = 0) (hchain : BinaryChain I)
    (hL0 : ∀ α ∈ Ioc (0 : ℝ) 1, I 2 ![1, 0] ![α, 1 - α] = -c * Real.log α)
    (hL1 : ∀ α ∈ Ioc (0 : ℝ) 1, I 2 ![0, 1] ![1 - α, α] = -c * Real.log α)
    {p r : Fin 2 → ℝ} (hpr : IsDominatedPair p r) : I 2 p r = c * relEntropy p r := by
  have hpsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hpr.left.sum_eq_one
  have hrsum : r 0 + r 1 = 1 := by simpa [Fin.sum_univ_two] using hpr.right.left.sum_eq_one
  by_cases hp0 : p 0 = 0
  · have hr1 : r 1 ∈ Ioc (0 : ℝ) 1 := ⟨hpr.pos_of_pos (by linarith), hpr.right.left.le_one 1⟩
    rw [show p = ![0, 1] by ext i; fin_cases i <;> simp [hp0]; linarith,
      show r = ![1 - r 1, r 1] by ext i; fin_cases i <;> simp; linarith,
      hL1 _ hr1, relEntropy, Fin.sum_univ_two]
    simp [Real.log_inv]
  by_cases hp1 : p 1 = 0
  · have hr0 : r 0 ∈ Ioc (0 : ℝ) 1 := ⟨hpr.pos_of_pos (by linarith), hpr.right.left.le_one 0⟩
    rw [show p = ![1, 0] by ext i; fin_cases i <;> simp [hp1]; linarith,
      show r = ![r 0, 1 - r 0] by ext i; fin_cases i <;> simp; linarith,
      hL0 _ hr0, relEntropy, Fin.sum_univ_two]
    simp [Real.log_inv]
  have hp0pos : 0 < p 0 := lt_of_le_of_ne (hpr.left.nonneg 0) (Ne.symm hp0)
  have hp1pos : 0 < p 1 := lt_of_le_of_ne (hpr.left.nonneg 1) (Ne.symm hp1)
  rcases le_total (r 0) (p 0) with hle | hge
  · exact eq_mul_relEntropy_finTwo_of_le hvan hchain hL0 hL1 hpr hp0pos hp1pos hle
  · exact eq_mul_relEntropy_finTwo_of_ge hvan hchain hL0 hL1 hpr hp0pos hp1pos hge

private lemma eq_zero_succ_of_last_eq_one {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hvan : ∀ p : Fin 2 → ℝ, IsDistribution p → I 2 p p = 0) (hchain : BinaryChain I)
    {n : ℕ} (hn : 0 < n) {p r : Fin (n + 1) → ℝ} (hpr : IsDominatedPair p r)
    (hb : r (Fin.last n) = 1) : I (n + 1) p r = 0 ∧ p = r := by
  have hrsum : ∑ i : Fin n, r i.castSucc = 0 := by
    have h := hpr.right.left.sum_eq_one; rw [Fin.sum_univ_castSucc, hb] at h; linarith
  have hr0 : ∀ i : Fin n, r i.castSucc = 0 := fun i ↦
    (sum_eq_zero_iff_of_nonneg fun j _ ↦ hpr.right.left.nonneg j.castSucc).mp hrsum i (mem_univ i)
  have hp0 : ∀ i : Fin n, p i.castSucc = 0 := fun i ↦ hpr.right.right i.castSucc (hr0 i)
  have ha : p (Fin.last n) = 1 := by
    have h := hpr.left.sum_eq_one
    rw [Fin.sum_univ_castSucc, sum_eq_zero fun i _ ↦ hp0 i, zero_add] at h; exact h
  have hpeq : p = r := by
    ext i; exact Fin.lastCases (by rw [ha, hb]) (fun j ↦ by rw [hp0 j, hr0 j]) i
  have hu : IsDistribution (fun _ : Fin n ↦ (n : ℝ)⁻¹) := isDistribution_iff.mpr
    ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n), by simp [Nat.cast_ne_zero.mpr hn.ne']⟩
  have hw : IsDominatedPair ![0, 1] ![0, 1] :=
    IsDominatedPair.refl (isDistribution_finTwo.mpr ⟨le_rfl, zero_le_one, zero_add 1⟩)
  have h := hchain_append hchain hw (IsDominatedPair.refl hu)
    (IsDominatedPair.refl (isDistribution_finOne.mpr rfl))
  have happ : Fin.append ((0 : ℝ) • fun _ : Fin n ↦ (n : ℝ)⁻¹) ((1 : ℝ) • ![(1 : ℝ)]) = r := by
    rw [Fin.append_right_eq_snoc]; ext i
    exact Fin.lastCases (by simp [hb]) (fun j ↦ by simp [hr0 j]) i
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, happ, zero_mul,
    hvan ![0, 1] hw.left, eval_finOne_eq_zero hchain, add_zero, mul_zero] at h
  exact ⟨by rwa [hpeq], hpeq⟩

private lemma split_last_dominated {n : ℕ} {p r : Fin (n + 1) → ℝ} (hpr : IsDominatedPair p r)
    (hb : r (Fin.last n) ≠ 1) :
    ∃ p' r' : Fin n → ℝ, IsDominatedPair p' r' ∧
      Fin.append ((1 - p (Fin.last n)) • p') (p (Fin.last n) • ![1]) = p ∧
      Fin.append ((1 - r (Fin.last n)) • r') (r (Fin.last n) • ![1]) = r := by
  set a : ℝ := p (Fin.last n); set b : ℝ := r (Fin.last n)
  have hpsum : ∑ i : Fin n, p i.castSucc = 1 - a := by
    have h := hpr.left.sum_eq_one; rw [Fin.sum_univ_castSucc] at h; linarith
  have hrsum : ∑ i : Fin n, r i.castSucc = 1 - b := by
    have h := hpr.right.left.sum_eq_one; rw [Fin.sum_univ_castSucc] at h; linarith
  have hbpos : 0 < 1 - b := sub_pos.mpr (lt_of_le_of_ne (hpr.right.left.le_one _) hb)
  let r' : Fin n → ℝ := fun i ↦ r i.castSucc / (1 - b)
  have hr' : IsDistribution r' := isDistribution_iff.mpr
    ⟨fun i ↦ div_nonneg (hpr.right.left.nonneg _) hbpos.le, by
      simp_rw [r', div_eq_mul_inv]; rw [← sum_mul, hrsum, mul_inv_cancel₀ hbpos.ne']⟩
  let p' : Fin n → ℝ := if a = 1 then r' else fun i ↦ p i.castSucc / (1 - a)
  refine ⟨p', r', ?_, ?_, ?_⟩
  · by_cases ha1 : a = 1
    · simp only [p', ha1, ↓reduceIte]; exact IsDominatedPair.refl hr'
    have hapos : 0 < 1 - a := sub_pos.mpr (lt_of_le_of_ne (hpr.left.le_one _) ha1)
    simp only [p', ha1, ↓reduceIte]
    refine ⟨isDistribution_iff.mpr ⟨fun i ↦ div_nonneg (hpr.left.nonneg _) hapos.le, by
      simp_rw [div_eq_mul_inv]; rw [← sum_mul, hpsum, mul_inv_cancel₀ hapos.ne']⟩, hr',
      fun i hi ↦ by
        simp [hpr.right.right i.castSucc ((div_eq_zero_iff.mp hi).resolve_right hbpos.ne')]⟩
  · rw [Fin.append_right_eq_snoc]; ext i
    refine Fin.lastCases (by simp [a]) (fun j ↦ ?_) i
    rw [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
    by_cases ha1 : a = 1
    · have h0 : p j.castSucc = 0 :=
        (sum_eq_zero_iff_of_nonneg fun k _ ↦ hpr.left.nonneg k.castSucc).mp
          (by rw [hpsum, ha1, sub_self]) j (mem_univ j)
      rw [ha1, sub_self, zero_mul, h0]
    · simp only [p', ha1, ↓reduceIte]; exact mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm ha1))
  · rw [Fin.append_right_eq_snoc]; ext i
    refine Fin.lastCases (by simp [b]) (fun j ↦ ?_) i
    rw [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]; exact mul_div_cancel₀ _ hbpos.ne'

private lemma eq_mul_relEntropy_succ {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {c : ℝ}
    (hvan : ∀ p : Fin 2 → ℝ, IsDistribution p → I 2 p p = 0) (hchain : BinaryChain I)
    (h2 : ∀ p r : Fin 2 → ℝ, IsDominatedPair p r → I 2 p r = c * relEntropy p r)
    {n : ℕ} (hn : 0 < n)
    (ih : ∀ p r : Fin n → ℝ, IsDominatedPair p r → I n p r = c * relEntropy p r)
    {p r : Fin (n + 1) → ℝ} (hpr : IsDominatedPair p r) :
    I (n + 1) p r = c * relEntropy p r := by
  by_cases hb1 : r (Fin.last n) = 1
  · obtain ⟨hI0, rfl⟩ := eq_zero_succ_of_last_eq_one hvan hchain hn hpr hb1
    rw [hI0, relEntropy_self, mul_zero]
  obtain ⟨p', r', hp'r', hpapp, hrapp⟩ := split_last_dominated hpr hb1
  have hbpos : 0 < 1 - r (Fin.last n) :=
    sub_pos.mpr (lt_of_le_of_ne (hpr.right.left.le_one _) hb1)
  have hw : IsDominatedPair ![1 - p (Fin.last n), p (Fin.last n)]
      ![1 - r (Fin.last n), r (Fin.last n)] :=
    ⟨isDistribution_finTwo.mpr ⟨sub_nonneg.mpr (hpr.left.le_one _), hpr.left.nonneg _, by ring⟩,
     isDistribution_finTwo.mpr ⟨hbpos.le, hpr.right.left.nonneg _, by ring⟩, fun i hi ↦ by
      fin_cases i
      · exact absurd hi hbpos.ne'
      · exact hpr.right.right (Fin.last n) hi⟩
  have h1d : IsDominatedPair ![1] ![1] := IsDominatedPair.refl (isDistribution_finOne.mpr rfl)
  have hI := hchain_append hchain hw hp'r' h1d
  have hR := relEntropy_append hw hp'r' h1d
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hpapp, hrapp,
    eval_finOne_eq_zero hchain, relEntropy_self, mul_zero, add_zero] at hI hR
  rw [hI, h2 _ _ hw, ih _ _ hp'r', hR]
  ring

end CharacterizationProof

section MainTheorems

/-- Sharp binary-axiom characterization of relative entropy: if `I` is measurable in its second
argument at `(2, ![1, 0])`, vanishes on the diagonal of `Fin 2`, and satisfies the binary chain
rule, then `I n p r = c * relEntropy p r` on all dominated pairs `(p, r)` for a single real
constant `c`. No permutation invariance is assumed. -/
theorem exists_eq_mul_relEntropy_of_binary
    {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hmeas : Measurable
      ({r : Fin 2 → ℝ | IsDominatedPair ![1, 0] r}.domRestrict (I 2 ![1, 0])))
    (hvan : ∀ p : Fin 2 → ℝ, IsDistribution p → I 2 p p = 0)
    (hchain : ∀ (k : Fin 2 → ℕ) (w w' : Fin 2 → ℝ) (p p' : (i : Fin 2) → Fin (k i) → ℝ),
      IsDominatedPair w w' → (∀ i, IsDominatedPair (p i) (p' i)) →
        I _ (composite w p) (composite w' p') = I 2 w w' + ∑ i, w i * I (k i) (p i) (p' i)) :
    ∃ c : ℝ, ∀ n (p r : Fin n → ℝ), IsDominatedPair p r → I n p r = c * relEntropy p r := by
  obtain ⟨c, hL0⟩ := exists_eq_neg_mul_log_left hmeas hvan hchain
  have hL1 : ∀ β ∈ Ioc (0 : ℝ) 1, I 2 ![0, 1] ![1 - β, β] = -c * Real.log β := fun β hβ ↦
    eq_neg_mul_log_right hvan hchain hL0 hβ
  have h2 : ∀ p r : Fin 2 → ℝ, IsDominatedPair p r → I 2 p r = c * relEntropy p r := fun p r hpr ↦
    eq_mul_relEntropy_finTwo hvan hchain hL0 hL1 hpr
  refine ⟨c, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro p r hpr; have hsum := hpr.left.sum_eq_one; simp at hsum
  | succ m ih =>
    cases m with
    | zero =>
      intro p r hpr
      rw [isDistribution_finOne.mp hpr.left, isDistribution_finOne.mp hpr.right.left,
        eval_finOne_eq_zero hchain, relEntropy_self, mul_zero]
    | succ k =>
      intro p r hpr
      exact eq_mul_relEntropy_succ hvan hchain h2 (Nat.succ_pos k) ih hpr

/-- Characterization of relative entropy (Leinster, Theorem 3.5.1, strengthened by dropping
permutation invariance): a functional `I` that is measurable in its second argument on dominated
pairs, vanishes on the diagonal, and satisfies the chain rule is a constant multiple of
`relEntropy`. -/
theorem exists_eq_mul_relEntropy {I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hmeas : ∀ n (p : Fin n → ℝ), IsDistribution p →
      Measurable ({r | IsDominatedPair p r}.domRestrict (I n p)))
    (hvan : ∀ n (p : Fin n → ℝ), IsDistribution p → I n p p = 0)
    (hchain : ∀ n (k : Fin n → ℕ) (w w' : Fin n → ℝ) (p p' : (i : Fin n) → Fin (k i) → ℝ),
      IsDominatedPair w w' → (∀ i, IsDominatedPair (p i) (p' i)) →
        I _ (composite w p) (composite w' p') = I n w w' + ∑ i, w i * I (k i) (p i) (p' i)) :
    ∃ c : ℝ, ∀ n (p r : Fin n → ℝ), IsDominatedPair p r → I n p r = c * relEntropy p r :=
  exists_eq_mul_relEntropy_of_binary
    (hmeas 2 ![1, 0] (isDistribution_finTwo.mpr ⟨zero_le_one, le_rfl, add_zero 1⟩))
    (hvan 2) (hchain 2)

/-- Biconditional characterization of relative entropy: a functional on dominated pairs is
measurable in its second argument, vanishes on the diagonal, and obeys the chain rule if and only
if it is a real constant multiple of `relEntropy`. -/
theorem relEntropy_characterization (I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    ((∀ n (p : Fin n → ℝ), IsDistribution p →
        Measurable ({r | IsDominatedPair p r}.domRestrict (I n p))) ∧
      (∀ n (p : Fin n → ℝ), IsDistribution p → I n p p = 0) ∧
      ∀ n (k : Fin n → ℕ) (w w' : Fin n → ℝ) (p p' : (i : Fin n) → Fin (k i) → ℝ),
        IsDominatedPair w w' → (∀ i, IsDominatedPair (p i) (p' i)) →
          I _ (composite w p) (composite w' p') = I n w w' + ∑ i, w i * I (k i) (p i) (p' i)) ↔
      ∃ c : ℝ, ∀ n (p r : Fin n → ℝ), IsDominatedPair p r → I n p r = c * relEntropy p r := by
  constructor
  · rintro ⟨hmeas, hvan, hchain⟩
    exact exists_eq_mul_relEntropy hmeas hvan hchain
  · rintro ⟨c, hc⟩
    refine ⟨fun n p _ ↦ ?_, fun n p hp ↦ ?_, fun n k w w' p p' hw hp ↦ ?_⟩
    · have hcongr : ({r | IsDominatedPair p r}.domRestrict (I n p)) =
          ({r | IsDominatedPair p r}.domRestrict fun r ↦ c * relEntropy p r) := by
        ext ⟨r, hr⟩; exact hc n p r hr
      rw [hcongr]
      exact (measurable_const.mul (measurable_relEntropy p)).comp measurable_subtypeVal
    · rw [hc n p p (IsDominatedPair.refl hp), relEntropy_self, mul_zero]
    · rw [hc _ _ _ (isDominatedPair_composite hw hp), hc n w w' hw]
      simp_rw [fun i ↦ hc (k i) (p i) (p' i) (hp i)]
      rw [hw.relEntropy_composite hp, mul_add, mul_sum]
      exact congrArg _ (sum_congr rfl fun i _ ↦ by ring)

end MainTheorems

section SharpnessChecks

/-- Sharpness of `hvan`: cross entropy `(p, r) ↦ -∑ i, p i * Real.log (r i)` is measurable in `r`,
permutation-invariant, and satisfies the full chain rule on dominated pairs, yet is not a constant
multiple of `relEntropy`. -/
example : ∃ I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
    (∀ n (p : Fin n → ℝ), IsDistribution p →
      Measurable ({r | IsDominatedPair p r}.domRestrict (I n p))) ∧
    (∀ n (σ : Equiv.Perm (Fin n)) (p r : Fin n → ℝ), IsDominatedPair p r →
      I n (p ∘ σ) (r ∘ σ) = I n p r) ∧
    (∀ n (k : Fin n → ℕ) (w w' : Fin n → ℝ) (p p' : (i : Fin n) → Fin (k i) → ℝ),
      IsDominatedPair w w' → (∀ i, IsDominatedPair (p i) (p' i)) →
        I _ (composite w p) (composite w' p') = I n w w' + ∑ i, w i * I (k i) (p i) (p' i)) ∧
    ¬ ∃ c : ℝ, ∀ n (p r : Fin n → ℝ), IsDominatedPair p r → I n p r = c * relEntropy p r := by
  refine ⟨fun _ p r ↦ -∑ i, p i * Real.log (r i), fun _ p _ ↦
    (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
      (Real.measurable_log.comp (measurable_pi_apply i))).neg.comp measurable_subtypeVal,
    fun _ σ p r _ ↦ congrArg Neg.neg (Equiv.sum_comp σ fun i ↦ p i * Real.log (r i)), ?_, ?_⟩
  · intro n k w w' p p' hw hp
    dsimp only; rw [← Equiv.sum_comp finSigmaFinEquiv]
    simp only [composite_apply, Fintype.sum_sigma, mul_neg, sum_neg_distrib, ← neg_add,
      ← sum_add_distrib]
    refine congrArg Neg.neg (sum_congr rfl fun i _ ↦ ?_)
    by_cases hwi : w i = 0
    · simp [hwi]
    have hw'i : w' i ≠ 0 := fun h ↦ hwi (hw.right.right i h)
    have hterm : ∀ j, w i * p i j * Real.log (w' i * p' i j) =
        p i j * (w i * Real.log (w' i)) + w i * (p i j * Real.log (p' i j)) := fun j ↦ by
      by_cases hpij : p i j = 0
      · simp [hpij]
      rw [Real.log_mul hw'i fun h ↦ hpij ((hp i).right.right j h)]; ring
    simp only [hterm, sum_add_distrib, ← sum_mul, ← mul_sum, (hp i).left.sum_eq_one, one_mul]
  · rintro ⟨c, hc⟩
    have hu : IsDistribution ![(1 / 2 : ℝ), 1 / 2] :=
      isDistribution_finTwo.mpr ⟨by norm_num, by norm_num, by norm_num⟩
    have hval := hc 2 ![1 / 2, 1 / 2] ![1 / 2, 1 / 2] (IsDominatedPair.refl hu)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, relEntropy_self, mul_zero, one_div, Real.log_inv] at hval
    linarith [Real.log_pos one_lt_two]

/-- Sharpness of `hchain`: squared Euclidean distance `∑ i, (p i - r i) ^ 2` is measurable in `r`,
permutation-invariant, and vanishes on the diagonal, yet is not a multiple of `relEntropy`. -/
example : ∃ I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
    (∀ n (p : Fin n → ℝ), IsDistribution p →
      Measurable ({r | IsDominatedPair p r}.domRestrict (I n p))) ∧
    (∀ n (σ : Equiv.Perm (Fin n)) (p r : Fin n → ℝ), IsDominatedPair p r →
      I n (p ∘ σ) (r ∘ σ) = I n p r) ∧
    (∀ n (p : Fin n → ℝ), IsDistribution p → I n p p = 0) ∧
    ¬ ∃ c : ℝ, ∀ n (p r : Fin n → ℝ), IsDominatedPair p r → I n p r = c * relEntropy p r := by
  refine ⟨fun _ p r ↦ ∑ i, (p i - r i) ^ 2, fun _ p _ ↦
    (Finset.measurable_sum _ fun i _ ↦
      (measurable_const.sub (measurable_pi_apply i)).pow_const 2).comp measurable_subtypeVal,
    fun _ σ p r _ ↦ Equiv.sum_comp σ fun i ↦ (p i - r i) ^ 2, fun _ p _ ↦ by simp, ?_⟩
  rintro ⟨c, hc⟩
  have h1 := hc 2 ![1, 0] ![1 / 2, 1 - 1 / 2] (isDominatedPair_finTwo_one_zero (by norm_num))
  have h2 := hc 2 ![1, 0] ![1 / 4, 1 - 1 / 4] (isDominatedPair_finTwo_one_zero (by norm_num))
  simp only [relEntropy, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, add_zero, one_mul, one_div, div_inv_eq_mul] at h1 h2
  rw [show Real.log (4 : ℝ) = 2 * Real.log 2 by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num] at h2
  linarith

/-- Sharpness of `hmeas`: any additive map `a : ℝ →+ ℝ` with `a (Real.log 2) = 0` and
`a (Real.log 3) = 1` produces a permutation-invariant functional vanishing on the diagonal and
satisfying the full chain rule that is not a multiple of `relEntropy`. -/
example (a : ℝ →+ ℝ) (h2 : a (Real.log 2) = 0) (h3 : a (Real.log 3) = 1) :
    ∃ I : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
      (∀ n (σ : Equiv.Perm (Fin n)) (p r : Fin n → ℝ), IsDominatedPair p r →
        I n (p ∘ σ) (r ∘ σ) = I n p r) ∧
      (∀ n (p : Fin n → ℝ), IsDistribution p → I n p p = 0) ∧
      (∀ n (k : Fin n → ℕ) (w w' : Fin n → ℝ) (p p' : (i : Fin n) → Fin (k i) → ℝ),
        IsDominatedPair w w' → (∀ i, IsDominatedPair (p i) (p' i)) →
          I _ (composite w p) (composite w' p') = I n w w' + ∑ i, w i * I (k i) (p i) (p' i)) ∧
      ¬ ∃ c : ℝ, ∀ n (p r : Fin n → ℝ), IsDominatedPair p r → I n p r = c * relEntropy p r := by
  refine ⟨fun _ p r ↦ ∑ i, p i * a (Real.log (p i / r i)),
    fun _ σ p r _ ↦ Equiv.sum_comp σ fun i ↦ p i * a (Real.log (p i / r i)),
    fun _ p _ ↦ sum_eq_zero fun i _ ↦ by by_cases h : p i = 0 <;> simp [h], ?_, ?_⟩
  · intro n k w w' p p' hw hp
    dsimp only; rw [← Equiv.sum_comp finSigmaFinEquiv]
    simp only [composite_apply, Fintype.sum_sigma, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    have hw'i : w' i ≠ 0 := fun h ↦ hwi (hw.right.right i h)
    have hterm : ∀ j, w i * p i j * a (Real.log (w i * p i j / (w' i * p' i j))) =
        p i j * (w i * a (Real.log (w i / w' i))) +
          w i * (p i j * a (Real.log (p i j / p' i j))) := fun j ↦ by
      by_cases hpij : p i j = 0
      · simp [hpij]
      have hp'ij : p' i j ≠ 0 := fun h ↦ hpij ((hp i).right.right j h)
      rw [mul_div_mul_comm, Real.log_mul (div_ne_zero hwi hw'i) (div_ne_zero hpij hp'ij), map_add]
      ring
    simp only [hterm, sum_add_distrib, ← sum_mul, ← mul_sum, (hp i).left.sum_eq_one, one_mul]
  · rintro ⟨c, hc⟩
    have hc2 := hc 2 ![1, 0] ![1 / 2, 1 - 1 / 2] (isDominatedPair_finTwo_one_zero (by norm_num))
    have hc3 := hc 2 ![1, 0] ![1 / 3, 1 - 1 / 3] (isDominatedPair_finTwo_one_zero (by norm_num))
    simp only [relEntropy, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero, one_mul, one_div, div_inv_eq_mul, h2, h3]
      at hc2 hc3
    have hc0 : c = 0 := (mul_eq_zero.mp hc2.symm).resolve_right (Real.log_pos one_lt_two).ne'
    rw [hc0, zero_mul] at hc3
    norm_num at hc3

end SharpnessChecks

end TauCeti.InformationTheory.RelEntropy
