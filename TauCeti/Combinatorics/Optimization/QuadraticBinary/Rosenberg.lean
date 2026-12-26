/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rosenberg quadratization of pseudo-Boolean functions

Every real-valued pseudo-Boolean function `f : (ι → Bool) → ℝ` on a finite type `ι` can be reduced
to a quadratic pseudo-Boolean function by introducing auxiliary binary variables and minimizing over
them (Rosenberg 1975).

The elementary step replaces a product `x₁ x₂` inside a cubic term `c x₁ x₂ x₃` by a fresh variable
`y` penalized by `rosenbergPenalty x₁ x₂ y = x₁ x₂ - 2 x₁ y - 2 x₂ y + 3 y`:

* `TauCeti.rosenbergPenalty_nonneg`, `TauCeti.rosenbergPenalty_eq_zero_iff`,
  `TauCeti.one_le_rosenbergPenalty_of_ne`: the penalty vanishes precisely when `y = (x₁ && x₂)` and
  is at least `1` otherwise.
* `TauCeti.isLeast_rosenberg_iff`: minimizing `c y x₃ + M p(x₁, x₂, y)` over `y : Bool` equals
  `c x₁ x₂ x₃` for all bits `x₁, x₂, x₃` if and only if `|c| ≤ M`.
* `TauCeti.isUniqueMin_rosenberg_iff`: `y = (x₁ && x₂)` is the unique minimizer for all bits
  `x₁, x₂, x₃` if and only if `|c| < M`.
* `TauCeti.exists_quadratization`: iterating this substitution on the multilinear expansion of any
  `f : (ι → Bool) → ℝ` yields `m : ℕ`, `Q : Matrix (ι ⊕ Fin m) (ι ⊕ Fin m) ℝ`, and `c : ℝ` such
  that `f x` is the minimum of `y ↦ qubo Q (Sum.elim x y) + c` over `y : Fin m → Bool`.

## References

* I. G. Rosenberg, *Reduction of bivalent maximization to the quadratic case*, Cahiers du Centre
  d'Études de Recherche Opérationnelle **17** (1975), 71–74.
-/

noncomputable section

public section

open Finset Matrix

namespace TauCeti

/-! ### The Rosenberg penalty and single substitution step -/

/-- The Rosenberg quadratic penalty `x₁ x₂ - 2 x₁ y - 2 x₂ y + 3 y` enforcing `y = (x₁ && x₂)`. -/
def rosenbergPenalty (x₁ x₂ y : Bool) : ℝ :=
  (if x₁ then (1 : ℝ) else 0) * (if x₂ then 1 else 0) -
    2 * (if x₁ then 1 else 0) * (if y then 1 else 0) -
    2 * (if x₂ then 1 else 0) * (if y then 1 else 0) +
    3 * (if y then 1 else 0)

/-- The Rosenberg penalty is always nonnegative. -/
theorem rosenbergPenalty_nonneg (x₁ x₂ y : Bool) : 0 ≤ rosenbergPenalty x₁ x₂ y := by
  cases x₁ <;> cases x₂ <;> cases y <;> norm_num [rosenbergPenalty]

/-- The Rosenberg penalty vanishes if and only if `y = (x₁ && x₂)`. -/
theorem rosenbergPenalty_eq_zero_iff (x₁ x₂ y : Bool) :
    rosenbergPenalty x₁ x₂ y = 0 ↔ y = (x₁ && x₂) := by
  cases x₁ <;> cases x₂ <;> cases y <;> norm_num [rosenbergPenalty]

/-- Whenever `y ≠ (x₁ && x₂)`, the Rosenberg penalty is at least `1`. -/
theorem one_le_rosenbergPenalty_of_ne {x₁ x₂ y : Bool} (h : y ≠ (x₁ && x₂)) :
    1 ≤ rosenbergPenalty x₁ x₂ y := by
  cases x₁ <;> cases x₂ <;> cases y <;> simp_all [rosenbergPenalty] <;> norm_num

/-- **Rosenberg's substitution lemma (value equality).** Minimizing
`c y x₃ + M * rosenbergPenalty x₁ x₂ y` over `y : Bool` yields `c x₁ x₂ x₃` for all bits
`x₁, x₂, x₃` if and only if `|c| ≤ M`. -/
theorem isLeast_rosenberg_iff (c M : ℝ) :
    (∀ x₁ x₂ x₃ : Bool, IsLeast
        (Set.range fun y : Bool ↦
          c * (if y then 1 else 0) * (if x₃ then 1 else 0) + M * rosenbergPenalty x₁ x₂ y)
        (c * (if x₁ then 1 else 0) * (if x₂ then 1 else 0) * (if x₃ then 1 else 0))) ↔
      |c| ≤ M := by
  constructor
  · intro h
    have h1 := (h true true true).2 ⟨false, rfl⟩
    have h2 := (h true false true).2 ⟨true, rfl⟩
    simp only [rosenbergPenalty, ↓reduceIte, Bool.false_eq_true] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  · intro hM x₁ x₂ x₃
    rw [abs_le] at hM
    refine ⟨⟨x₁ && x₂, ?_⟩, ?_⟩
    · cases x₁ <;> cases x₂ <;> cases x₃ <;> norm_num [rosenbergPenalty]
    · rintro _ ⟨y, rfl⟩
      cases x₁ <;> cases x₂ <;> cases x₃ <;> cases y <;>
        simp only [rosenbergPenalty, ↓reduceIte, Bool.false_eq_true] <;> linarith

/-- **Rosenberg's substitution lemma (unique minimizer).** The assignment `y = (x₁ && x₂)` is the
unique minimizer of `c y x₃ + M * rosenbergPenalty x₁ x₂ y` for all bits `x₁, x₂, x₃` if and only
if `|c| < M`. -/
theorem isUniqueMin_rosenberg_iff (c M : ℝ) :
    (∀ x₁ x₂ x₃ y : Bool, y ≠ (x₁ && x₂) →
        c * (if x₁ then 1 else 0) * (if x₂ then 1 else 0) * (if x₃ then 1 else 0) <
          c * (if y then 1 else 0) * (if x₃ then 1 else 0) + M * rosenbergPenalty x₁ x₂ y) ↔
      |c| < M := by
  constructor
  · intro h
    have h1 := h true true true false (by decide)
    have h2 := h true false true true (by decide)
    simp only [rosenbergPenalty, ↓reduceIte, Bool.false_eq_true] at h1 h2
    rw [abs_lt]
    constructor <;> linarith
  · intro hM x₁ x₂ x₃ y hne
    rw [abs_lt] at hM
    cases x₁ <;> cases x₂ <;> cases x₃ <;> cases y <;>
      simp only [Bool.and_true, Bool.and_false, ne_eq, not_true_eq_false, Bool.false_eq_true,
        rosenbergPenalty, ↓reduceIte] at hne ⊢ <;> linarith

/-! ### General quadratization of pseudo-Boolean functions -/

private def excessDegree {α : Type*} [Fintype α] (d : Finset α → ℝ) : ℕ :=
  open scoped Classical in ∑ S : Finset α, if d S ≠ 0 then S.card - 2 else 0

private theorem prod_bit_eq_decide_ite {α : Type*} (R : Finset α) (x : α → Bool) :
    ∏ i ∈ R, bit x i = if decide (∀ i ∈ R, x i = true) then (1 : ℝ) else 0 := by
  by_cases h : ∀ i ∈ R, x i = true
  · simp only [decide_eq_true_eq.mpr h, ↓reduceIte]
    exact prod_eq_one fun i hi ↦ bit_of_true (h i hi)
  · simp only [decide_eq_false_iff_not.mpr h, Bool.false_eq_true, ↓reduceIte]
    push Not at h
    obtain ⟨i, hi, hxi⟩ := h
    exact prod_eq_zero hi (bit_of_false (Bool.eq_false_iff.mpr hxi))

private theorem qubo_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (Q : Matrix β β ℝ) (z : α → Bool) :
    qubo (Matrix.of fun i j ↦ Q (e i) (e j)) z = qubo Q (z ∘ e.symm) := by
  simp only [qubo_def, Matrix.of_apply]
  rw [← e.sum_comp]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← e.sum_comp]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [bit_def]

private theorem exists_quadratization_of_excess_zero {α : Type*} [Fintype α]
    {d : Finset α → ℝ} (hd : excessDegree d = 0) :
    ∃ (m : ℕ) (Q : Matrix (α ⊕ Fin m) (α ⊕ Fin m) ℝ) (c : ℝ),
      ∀ x, IsLeast (Set.range fun y : Fin m → Bool ↦ qubo Q (Sum.elim x y) + c)
        (∑ S : Finset α, d S * ∏ i ∈ S, bit x i) := by
  classical
  have hdeg : ∀ S : Finset α, 2 < S.card → d S = 0 := by
    intro S hS
    have h0 := (sum_eq_zero_iff.mp hd) S (mem_univ S)
    by_contra hne
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at h0
    omega
  obtain ⟨Q₀, c₀, hQ₀⟩ := (exists_qubo_add_const_iff (f := fun x ↦ ∑ S : Finset α,
    d S * ∏ i ∈ S, bit x i) (fun _ ↦ rfl)).mpr hdeg
  let Q : Matrix (α ⊕ Fin 0) (α ⊕ Fin 0) ℝ :=
    Matrix.of fun i j ↦ Sum.elim (fun a ↦ Sum.elim (Q₀ a) Fin.elim0 j) Fin.elim0 i
  refine ⟨0, Q, c₀, fun x ↦ ?_⟩
  have hval (y : Fin 0 → Bool) : qubo Q (Sum.elim x y) + c₀ =
      ∑ S : Finset α, d S * ∏ i ∈ S, bit x i := by
    rw [hQ₀ x]
    congr 1
    have hbit (i : α) : bit (Sum.elim x y) (Sum.inl i) = bit x i := by
      cases h : x i <;> simp [h]
    simp only [qubo_def, Q, Matrix.of_apply, Fintype.sum_sum_type, univ_eq_empty, sum_empty,
      add_zero, Sum.elim_inl, hbit]
  exact ⟨⟨Fin.elim0, hval Fin.elim0⟩, by rintro _ ⟨y, rfl⟩; dsimp only; rw [hval y]⟩

private def rosenbergStepCoeff {α : Type*} [Fintype α] [DecidableEq α]
    (d : Finset α → ℝ) (S₀ : Finset α) (a b : α) (T : Finset (Option α)) : ℝ :=
  let emb : α ↪ Option α := ⟨some, Option.some_injective α⟩
  let T₀ : Finset (Option α) := insert none (((S₀.erase a).erase b).map emb)
  let M : ℝ := |d S₀|
  (if T = T₀ then d S₀ else 0) + (if T = {some a, some b} then M else 0) +
  (if T = {some a, none} then -2 * M else 0) + (if T = {some b, none} then -2 * M else 0) +
  (if T = {none} then 3 * M else 0) +
  ∑ S : Finset α, if S ≠ S₀ ∧ S.map emb = T then d S else 0

private theorem rosenberg_step_eval {α : Type*} [Fintype α] [DecidableEq α]
    (d : Finset α → ℝ) {S₀ : Finset α} {a b : α} (hab : a ≠ b) (x : α → Bool) (y : Bool) :
    ∑ T : Finset (Option α), rosenbergStepCoeff d S₀ a b T * ∏ j ∈ T, bit (Option.elim' y x) j =
      (∑ S ∈ univ.erase S₀, d S * ∏ i ∈ S, bit x i) +
        (d S₀ * (if y then 1 else 0) *
            (if decide (∀ i ∈ (S₀.erase a).erase b, x i = true) then 1 else 0) +
          |d S₀| * rosenbergPenalty (x a) (x b) y) := by
  let emb : α ↪ Option α := ⟨some, Option.some_injective α⟩
  let R : Finset α := (S₀.erase a).erase b
  let T₀ : Finset (Option α) := insert none (R.map emb)
  let M : ℝ := |d S₀|
  let z := Option.elim' y x
  have hzn : bit z none = if y then (1 : ℝ) else 0 := by cases y <;> simp [z, bit_def]
  have hzs (i : α) : bit z (some i) = bit x i := by cases h : x i <;> simp [z, h]
  have hnot : none ∉ R.map emb := by simp [emb]
  have hT₀ : ∏ j ∈ T₀, bit z j =
      (if y then (1 : ℝ) else 0) * (if decide (∀ i ∈ R, x i = true) then 1 else 0) := by
    rw [prod_insert hnot, prod_map, hzn]
    congr 1
    simp only [emb, Function.Embedding.coeFn_mk]
    rw [prod_congr rfl fun i _ ↦ hzs i, prod_bit_eq_decide_ite]
    by_cases h : ∀ i ∈ R, x i = true <;> simp [h]
  have hpen :
      M * (∏ j ∈ ({some a, some b} : Finset (Option α)), bit z j) +
      (-2 * M) * (∏ j ∈ ({some a, none} : Finset (Option α)), bit z j) +
      (-2 * M) * (∏ j ∈ ({some b, none} : Finset (Option α)), bit z j) +
      (3 * M) * (∏ j ∈ ({none} : Finset (Option α)), bit z j) =
      M * rosenbergPenalty (x a) (x b) y := by
    rw [prod_pair (Option.some_injective α |>.ne hab), prod_pair (Option.some_ne_none a),
      prod_pair (Option.some_ne_none b), prod_singleton, hzn, hzs a, hzs b, bit_def, bit_def,
      rosenbergPenalty]
    ring
  have hrest :
      ∑ T : Finset (Option α), (∑ S : Finset α, if S ≠ S₀ ∧ S.map emb = T then d S else 0) *
          ∏ j ∈ T, bit z j =
        ∑ S ∈ univ.erase S₀, d S * ∏ i ∈ S, bit x i := by
    simp_rw [sum_mul]
    rw [sum_comm, ← filter_ne' univ S₀, sum_filter]
    refine sum_congr rfl fun S _ ↦ ?_
    by_cases hS : S = S₀
    · simp [hS]
    · simp only [hS, ne_eq, not_false_eq_true, true_and, ite_mul, zero_mul, sum_ite_eq, mem_univ,
        ↓reduceIte, prod_map]
      congr 1
      exact prod_congr rfl fun i _ ↦ hzs i
  simp only [rosenbergStepCoeff, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, ↓reduceIte]
  rw [show ∏ j ∈ T₀, bit z j = _ from hT₀, hrest]
  linarith [hpen]

private theorem rosenberg_d'_high {α : Type*} [Fintype α] [DecidableEq α]
    (d : Finset α → ℝ) (S₀ : Finset α) (a b : α) {T : Finset (Option α)} (hT : 2 < T.card) :
    let emb : α ↪ Option α := ⟨some, Option.some_injective α⟩
    let T₀ : Finset (Option α) := insert none (((S₀.erase a).erase b).map emb)
    rosenbergStepCoeff d S₀ a b T = (if T = T₀ then d S₀ else 0) +
      ∑ S : Finset α, if S ≠ S₀ ∧ S.map emb = T then d S else 0 := by
  have hne1 : T ≠ {some a, some b} := fun h ↦ by
    have := h ▸ card_le_two (a := some a) (b := some b); omega
  have hne2 : T ≠ {some a, none} := fun h ↦ by
    have := h ▸ card_le_two (a := some a) (b := none); omega
  have hne3 : T ≠ {some b, none} := fun h ↦ by
    have := h ▸ card_le_two (a := some b) (b := none); omega
  have hne4 : T ≠ {none} := fun h ↦ by simp [h] at hT
  simp [rosenbergStepCoeff, hne1, hne2, hne3, hne4]

private theorem rosenberg_excess_eq_subset {α : Type*} [Fintype α] [DecidableEq α]
    (d : Finset α → ℝ) (S₀ : Finset α) (a b : α) :
    let emb : α ↪ Option α := ⟨some, Option.some_injective α⟩
    let T₀ : Finset (Option α) := insert none (((S₀.erase a).erase b).map emb)
    excessDegree (rosenbergStepCoeff d S₀ a b) =
      ∑ T ∈ insert T₀ ((univ.erase S₀).image (Finset.map emb)),
        open scoped Classical in if rosenbergStepCoeff d S₀ a b T ≠ 0 then T.card - 2 else 0 := by
  classical
  intro emb T₀
  refine (sum_subset (subset_univ _) fun T _ hTnot ↦ ?_).symm
  by_cases hT2 : T.card ≤ 2
  · split_ifs <;> omega
  · push Not at hT2
    have hTne : T ≠ T₀ := fun h ↦ hTnot (h ▸ mem_insert_self _ _)
    have hsum0 : ∑ S : Finset α, (if S ≠ S₀ ∧ S.map emb = T then d S else 0) = 0 :=
      sum_eq_zero fun S _ ↦ by
        have hnot' : ¬(S ≠ S₀ ∧ S.map emb = T) := fun ⟨h1, h2⟩ ↦ hTnot (mem_insert_of_mem
          (mem_image.mpr ⟨S, mem_erase.mpr ⟨h1, mem_univ S⟩, h2⟩))
        simp [hnot']
    have : rosenbergStepCoeff d S₀ a b T = 0 := by
      rw [rosenberg_d'_high d S₀ a b hT2]
      rw [show (if T = T₀ then d S₀ else 0) = 0 by simp [hTne], hsum0, add_zero]
    simp [this]

private theorem rosenberg_step_excess_lt {α : Type*} [Fintype α] [DecidableEq α]
    (d : Finset α → ℝ) {S₀ : Finset α} (hdS₀ : d S₀ ≠ 0) (hcard : 2 < S₀.card)
    {a b : α} (ha : a ∈ S₀) (hb : b ∈ S₀) (hab : a ≠ b) :
    excessDegree (rosenbergStepCoeff d S₀ a b) < excessDegree d := by
  classical
  let emb : α ↪ Option α := ⟨some, Option.some_injective α⟩
  let T₀ : Finset (Option α) := insert none (((S₀.erase a).erase b).map emb)
  have hT₀card : T₀.card = S₀.card - 1 := by
    have hnot : none ∉ ((S₀.erase a).erase b).map emb := by simp [emb]
    have hb' : b ∈ S₀.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
    rw [card_insert_of_notMem hnot, card_map, card_erase_of_mem hb', card_erase_of_mem ha]
    omega
  have hnotmem : T₀ ∉ (univ.erase S₀).image (Finset.map emb) := by
    rintro h
    obtain ⟨S, -, hS⟩ := mem_image.mp h
    have hnone : none ∈ S.map emb := hS ▸ mem_insert_self none _
    simp [emb] at hnone
  have hle_sum : excessDegree (rosenbergStepCoeff d S₀ a b) ≤
      (T₀.card - 2) + ∑ S ∈ univ.erase S₀, if d S ≠ 0 then S.card - 2 else 0 := by
    rw [rosenberg_excess_eq_subset d S₀ a b, sum_insert hnotmem,
      sum_image (fun S₁ _ S₂ _ h ↦ Finset.map_injective emb h)]
    refine Nat.add_le_add (by split_ifs <;> omega) (sum_le_sum fun S hS ↦ ?_)
    have hS' : S ≠ S₀ := (mem_erase.mp hS).1
    by_cases hSc : S.card ≤ 2
    · rw [card_map]; split_ifs <;> omega
    · push Not at hSc
      have hTne : S.map emb ≠ T₀ := fun h ↦ hnotmem (mem_image.mpr ⟨S, hS, h⟩)
      have hval : rosenbergStepCoeff d S₀ a b (S.map emb) = d S := by
        rw [rosenberg_d'_high d S₀ a b (by rw [card_map]; exact hSc)]
        rw [show (if S.map emb = T₀ then d S₀ else 0) = 0 by simp [hTne], zero_add]
        rw [sum_eq_single S (fun U _ hne ↦ by
          refine ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ False.elim (hne (Finset.map_injective emb h)))
          (by simp)]
        simp [hS', emb]
      rw [hval, card_map]
  have hd_split : excessDegree d = (S₀.card - 2) + ∑ S ∈ univ.erase S₀,
      if d S ≠ 0 then S.card - 2 else 0 := by
    rw [excessDegree, ← add_sum_erase _ _ (mem_univ S₀)]
    simp [hdS₀]
  omega

private theorem rosenberg_step {α : Type*} [Fintype α]
    (d : Finset α → ℝ) (hpos : 0 < excessDegree d) :
    ∃ d' : Finset (Option α) → ℝ, excessDegree d' < excessDegree d ∧
      ∀ x : α → Bool, IsLeast
        (Set.range fun y : Bool ↦
          ∑ T : Finset (Option α), d' T * ∏ j ∈ T, bit (Option.elim' y x) j)
        (∑ S : Finset α, d S * ∏ i ∈ S, bit x i) := by
  classical
  have hex : ∃ S : Finset α, d S ≠ 0 ∧ 2 < S.card := by
    by_contra h
    push Not at h
    have h0 : excessDegree d = 0 := sum_eq_zero fun S _ ↦ by
      split_ifs with hne
      · have := h S hne; omega
      · rfl
    omega
  obtain ⟨S₀, hdS₀, hcard⟩ := hex
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < S₀.card)
  let R : Finset α := (S₀.erase a).erase b
  refine ⟨rosenbergStepCoeff d S₀ a b, rosenberg_step_excess_lt d hdS₀ hcard ha hb hab, fun x ↦ ?_⟩
  have hS₀prod : ∏ i ∈ S₀, bit x i =
      (if x a then (1 : ℝ) else 0) * (if x b then 1 else 0) *
        (if decide (∀ i ∈ R, x i = true) then 1 else 0) := by
    have hba : b ∈ S₀.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
    rw [← mul_prod_erase S₀ (bit x) ha, ← mul_prod_erase (S₀.erase a) (bit x) hba, ← mul_assoc,
      bit_def, bit_def, prod_bit_eq_decide_ite R x]
    congr 1
    by_cases h : ∀ i ∈ R, x i = true <;> simp [h]
  have hsplit : ∑ S : Finset α, d S * ∏ i ∈ S, bit x i =
      (∑ S ∈ univ.erase S₀, d S * ∏ i ∈ S, bit x i) +
        d S₀ * (if x a then 1 else 0) * (if x b then 1 else 0) *
          (if decide (∀ i ∈ R, x i = true) then 1 else 0) := by
    rw [← add_sum_erase _ _ (mem_univ S₀), hS₀prod]
    ring
  obtain ⟨⟨y₀, hy₀⟩, hlb⟩ := (isLeast_rosenberg_iff (d S₀) |d S₀|).mpr le_rfl (x a) (x b)
    (decide (∀ i ∈ R, x i = true))
  dsimp only at hy₀
  refine ⟨⟨y₀, ?_⟩, ?_⟩
  · dsimp only
    rw [rosenberg_step_eval d hab x y₀, hy₀, hsplit]
  · rintro _ ⟨y, rfl⟩
    dsimp only
    rw [rosenberg_step_eval d hab x y, hsplit]
    have hle : _ ≤ _ := hlb ⟨y, rfl⟩
    dsimp only at hle
    linarith

private theorem compose_option_quadratization {α : Type*} [Fintype α] {m : ℕ}
    {Q : Matrix (Option α ⊕ Fin m) (Option α ⊕ Fin m) ℝ} {c : ℝ}
    {f : (α → Bool) → ℝ} {g : (Option α → Bool) → ℝ}
    (hstep : ∀ x : α → Bool, IsLeast (Set.range fun y : Bool ↦ g (Option.elim' y x)) (f x))
    (hih : ∀ z : Option α → Bool,
      IsLeast (Set.range fun y : Fin m → Bool ↦ qubo Q (Sum.elim z y) + c) (g z)) :
    ∃ Q' : Matrix (α ⊕ Fin (m + 1)) (α ⊕ Fin (m + 1)) ℝ,
      ∀ x : α → Bool, IsLeast (Set.range fun y : Fin (m + 1) → Bool ↦
        qubo Q' (Sum.elim x y) + c) (f x) := by
  let e : α ⊕ Fin (m + 1) ≃ Option α ⊕ Fin m :=
    { toFun := Sum.elim (fun a ↦ Sum.inl (some a))
        (Fin.cases (Sum.inl none) fun k ↦ Sum.inr k)
      invFun := Sum.elim (Option.elim' (Sum.inr 0) Sum.inl) fun k ↦ Sum.inr k.succ
      left_inv := fun s ↦ by
        rcases s with a | j
        · rfl
        · refine Fin.cases rfl (fun k ↦ rfl) j
      right_inv := fun s ↦ by
        rcases s with o | k
        · cases o <;> rfl
        · rfl }
  let Q' : Matrix (α ⊕ Fin (m + 1)) (α ⊕ Fin (m + 1)) ℝ := Matrix.of fun i j ↦ Q (e i) (e j)
  refine ⟨Q', fun x ↦ ?_⟩
  have hval (y : Fin (m + 1) → Bool) :
      qubo Q' (Sum.elim x y) + c =
        qubo Q (Sum.elim (Option.elim' (y 0) x) (Fin.tail y)) + c := by
    rw [qubo_reindex e Q (Sum.elim x y)]
    congr 2
    ext s
    rcases s with o | k
    · cases o <;> rfl
    · rfl
  obtain ⟨⟨y₀, hy₀⟩, hlb₀⟩ := hstep x
  obtain ⟨⟨y', hy'⟩, -⟩ := hih (Option.elim' y₀ x)
  dsimp only at hy₀ hy'
  refine ⟨⟨Fin.cons y₀ y', ?_⟩, ?_⟩
  · dsimp only
    rw [hval, Fin.cons_zero, Fin.tail_cons, hy', hy₀]
  · rintro _ ⟨y, rfl⟩
    dsimp only
    rw [hval]
    exact (hlb₀ ⟨y 0, rfl⟩).trans ((hih (Option.elim' (y 0) x)).2 ⟨Fin.tail y, rfl⟩)

private theorem exists_quadratization_aux :
    ∀ n : ℕ, ∀ {α : Type*} [Fintype α] (d : Finset α → ℝ), excessDegree d ≤ n →
      ∃ (m : ℕ) (Q : Matrix (α ⊕ Fin m) (α ⊕ Fin m) ℝ) (c : ℝ),
        ∀ x, IsLeast (Set.range fun y : Fin m → Bool ↦ qubo Q (Sum.elim x y) + c)
          (∑ S : Finset α, d S * ∏ i ∈ S, bit x i)
  | 0, _, _, d, hd => exists_quadratization_of_excess_zero (Nat.le_zero.mp hd)
  | n + 1, α, _, d, hd => by
    classical
    rcases Nat.eq_zero_or_pos (excessDegree d) with h0 | hpos
    · exact exists_quadratization_of_excess_zero h0
    · obtain ⟨d', hlt, hstep⟩ := rosenberg_step d hpos
      obtain ⟨m, Q, c, hih⟩ := exists_quadratization_aux n d' (by omega)
      obtain ⟨Q', hQ'⟩ := compose_option_quadratization hstep hih
      exact ⟨m + 1, Q', c, hQ'⟩

/-- **Quadratization of pseudo-Boolean functions (Rosenberg 1975).** Every pseudo-Boolean function
`f : (ι → Bool) → ℝ` on a finite type `ι` is the minimum over finitely many auxiliary binary
variables of a quadratic pseudo-Boolean function plus a constant. -/
theorem exists_quadratization {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    ∃ (m : ℕ) (Q : Matrix (ι ⊕ Fin m) (ι ⊕ Fin m) ℝ) (c : ℝ),
      ∀ x, IsLeast (Set.range fun y : Fin m → Bool ↦ qubo Q (Sum.elim x y) + c) (f x) := by
  obtain ⟨d, hd, -⟩ := existsUnique_sum_prod_bit f
  obtain ⟨m, Q, c, hQ⟩ := exists_quadratization_aux (excessDegree d) d le_rfl
  exact ⟨m, Q, c, fun x ↦ by simpa only [← hd x] using hQ x⟩

/-! ### Sharpness checks -/

-- At the threshold `M = |c|` (`c = 1, M = 1`), `y = false` also attains the minimum `1` when
-- `x₁ = x₂ = x₃ = true`, showing `|c| < M` is necessary for uniqueness.
example :
    (1 : ℝ) * (if false then 1 else 0) * (if true then 1 else 0) +
      1 * rosenbergPenalty true true false =
    1 * (if true then 1 else 0) * (if true then 1 else 0) * (if true then 1 else 0) := by
  norm_num [rosenbergPenalty]

end TauCeti
