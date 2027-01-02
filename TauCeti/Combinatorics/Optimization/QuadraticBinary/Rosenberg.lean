/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic

/-!
# Rosenberg quadratization of pseudo-Boolean functions

Every real-valued pseudo-Boolean function `f : (ι → Bool) → ℝ` on a finite type `ι` can be reduced
to a quadratic pseudo-Boolean function by introducing auxiliary binary variables and minimizing over
them (Rosenberg 1975).

The elementary step replaces a product `x₁ x₂` inside a cubic term `c x₁ x₂ x₃` by a fresh variable
`y` penalized by `TauCeti.rosenbergPenalty x₁ x₂ y = x₁ x₂ - 2 x₁ y - 2 x₂ y + 3 y`. Iterating
this substitution on the multilinear expansion of `f` decreases the total excess degree
`∑_{c S ≠ 0} (#S - 2)` until all surviving terms have degree at most `2`.

## Main definitions

* `TauCeti.rosenbergPenalty`: the quadratic penalty `x₁ x₂ - 2 x₁ y - 2 x₂ y + 3 y` enforcing
  `y = (x₁ && x₂)`.

## Main results

* `TauCeti.rosenbergPenalty_nonneg`, `TauCeti.rosenbergPenalty_eq_zero_iff`,
  `TauCeti.one_le_rosenbergPenalty_of_ne`: the penalty vanishes precisely when `y = (x₁ && x₂)` and
  is at least `1` otherwise.
* `TauCeti.isLeast_rosenberg_iff`: minimizing `c y x₃ + M * rosenbergPenalty x₁ x₂ y` over
  `y : Bool` yields `c x₁ x₂ x₃` for all bits `x₁, x₂, x₃` if and only if `|c| ≤ M`.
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

/-- The defining formula of `TauCeti.rosenbergPenalty`. -/
theorem rosenbergPenalty_def (x₁ x₂ y : Bool) :
    rosenbergPenalty x₁ x₂ y =
      (if x₁ then (1 : ℝ) else 0) * (if x₂ then 1 else 0) -
        2 * (if x₁ then 1 else 0) * (if y then 1 else 0) -
        2 * (if x₂ then 1 else 0) * (if y then 1 else 0) +
        3 * (if y then 1 else 0) :=
  (rfl)

/-- The Rosenberg penalty is symmetric in its first two arguments. -/
theorem rosenbergPenalty_comm (x₁ x₂ y : Bool) :
    rosenbergPenalty x₁ x₂ y = rosenbergPenalty x₂ x₁ y := by
  rw [rosenbergPenalty_def, rosenbergPenalty_def]
  ring

/-- The Rosenberg penalty is always nonnegative. -/
theorem rosenbergPenalty_nonneg (x₁ x₂ y : Bool) : 0 ≤ rosenbergPenalty x₁ x₂ y := by
  cases x₁ <;> cases x₂ <;> cases y <;> norm_num [rosenbergPenalty_def]

/-- The Rosenberg penalty vanishes if and only if `y = (x₁ && x₂)`. -/
@[simp]
theorem rosenbergPenalty_eq_zero_iff (x₁ x₂ y : Bool) :
    rosenbergPenalty x₁ x₂ y = 0 ↔ y = (x₁ && x₂) := by
  cases x₁ <;> cases x₂ <;> cases y <;> norm_num [rosenbergPenalty_def]

/-- The Rosenberg penalty vanishes when `y = (x₁ && x₂)`. -/
@[simp]
theorem rosenbergPenalty_and (x₁ x₂ : Bool) : rosenbergPenalty x₁ x₂ (x₁ && x₂) = 0 :=
  (rosenbergPenalty_eq_zero_iff x₁ x₂ (x₁ && x₂)).mpr rfl

/-- Whenever `y ≠ (x₁ && x₂)`, the Rosenberg penalty is at least `1`. -/
theorem one_le_rosenbergPenalty_of_ne {x₁ x₂ y : Bool} (h : y ≠ (x₁ && x₂)) :
    1 ≤ rosenbergPenalty x₁ x₂ y := by
  cases x₁ <;> cases x₂ <;> cases y <;> simp_all [rosenbergPenalty_def] <;> norm_num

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
    have h1 := (h true true true).right ⟨false, rfl⟩
    have h2 := (h true false true).right ⟨true, rfl⟩
    simp only [rosenbergPenalty_def, ↓reduceIte, Bool.false_eq_true] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  · intro hM x₁ x₂ x₃
    rw [abs_le] at hM
    refine ⟨⟨x₁ && x₂, ?_⟩, ?_⟩
    · cases x₁ <;> cases x₂ <;> cases x₃ <;> norm_num [rosenbergPenalty_def]
    · rintro _ ⟨y, rfl⟩
      cases x₁ <;> cases x₂ <;> cases x₃ <;> cases y <;>
        simp only [rosenbergPenalty_def, ↓reduceIte, Bool.false_eq_true] <;> linarith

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
    simp only [rosenbergPenalty_def, ↓reduceIte, Bool.false_eq_true] at h1 h2
    rw [abs_lt]
    constructor <;> linarith
  · intro hM x₁ x₂ x₃ y hne
    rw [abs_lt] at hM
    cases x₁ <;> cases x₂ <;> cases x₃ <;> cases y <;>
      simp only [Bool.and_true, Bool.and_false, ne_eq, not_true_eq_false, Bool.false_eq_true,
        rosenbergPenalty_def, ↓reduceIte] at hne ⊢ <;> linarith

/-! ### General quadratization of pseudo-Boolean functions -/

private def excessDegree {α : Type*} [Fintype α] (d : Finset α → ℝ) : ℕ :=
  open scoped Classical in ∑ S : Finset α, if d S ≠ 0 then S.card - 2 else 0

private theorem exists_quadratization_zero_of_excess_zero {α : Type*} [Fintype α]
    {d : Finset α → ℝ} (hd : excessDegree d = 0) :
    ∃ (Q : Matrix (α ⊕ Fin 0) (α ⊕ Fin 0) ℝ) (c : ℝ),
      ∀ x, IsLeast (Set.range fun y : Fin 0 → Bool ↦ qubo Q (Sum.elim x y) + c)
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
  let e : α ⊕ Fin 0 ≃ α := Equiv.sumEmpty α (Fin 0)
  refine ⟨Q₀.submatrix e e, c₀, fun x ↦ ?_⟩
  have hval (y : Fin 0 → Bool) :
      qubo (Q₀.submatrix e e) (Sum.elim x y) + c₀ = ∑ S : Finset α, d S * ∏ i ∈ S, bit x i := by
    have hcomp : Sum.elim x y ∘ e.symm = x := funext fun a ↦ by simp [e]
    rw [qubo_submatrix_equiv, hcomp, ← hQ₀ x]
  exact ⟨⟨Fin.elim0, hval Fin.elim0⟩, by rintro _ ⟨y, rfl⟩; exact (hval y).ge⟩

private def rosenbergStepCoeff {α : Type*} [DecidableEq α]
    (d : Finset α → ℝ) (S₀ : Finset α) (a b : α) (T : Finset (Option α)) : ℝ :=
  let M : ℝ := |d S₀|
  (if T = insertNone ((S₀.erase a).erase b) then d S₀ else 0) +
  (if T = {some a, some b} then M else 0) +
  (if T = {some a, none} then -2 * M else 0) +
  (if T = {some b, none} then -2 * M else 0) +
  (if T = {none} then 3 * M else 0) +
  (if none ∉ T ∧ T.eraseNone ≠ S₀ then d T.eraseNone else 0)

private theorem rosenberg_step_eval {α : Type*} [Fintype α] [DecidableEq α]
    (d : Finset α → ℝ) (S₀ : Finset α) (a b : α) (x : α → Bool) (y : Bool) :
    ∑ T : Finset (Option α), rosenbergStepCoeff d S₀ a b T * ∏ j ∈ T, bit (Option.elim' y x) j =
      (∑ S ∈ univ.erase S₀, d S * ∏ i ∈ S, bit x i) +
        (d S₀ * (if y then 1 else 0) * (∏ i ∈ (S₀.erase a).erase b, bit x i) +
          |d S₀| * rosenbergPenalty (x a) (x b) y) := by
  let M : ℝ := |d S₀|
  let z := Option.elim' y x
  have hzn : bit z none = if y then 1 else 0 := by cases y <;> simp [z, bit_def]
  have hzs (i : α) : bit z (some i) = bit x i := by cases h : x i <;> simp [z, h]
  have hT₀ : ∏ j ∈ insertNone ((S₀.erase a).erase b), bit z j =
      (if y then 1 else 0) * ∏ i ∈ (S₀.erase a).erase b, bit x i := by
    rw [prod_insertNone, hzn]
    simp [hzs]
  have hpair : ∏ j ∈ ({some a, some b} : Finset (Option α)), bit z j = bit x a * bit x b := by
    rcases eq_or_ne a b with rfl | hab
    · simp [hzs]
    · rw [prod_pair (Option.some_injective α |>.ne hab), hzs a, hzs b]
  have hpen :
      M * (∏ j ∈ ({some a, some b} : Finset (Option α)), bit z j) +
      (-2 * M) * (∏ j ∈ ({some a, none} : Finset (Option α)), bit z j) +
      (-2 * M) * (∏ j ∈ ({some b, none} : Finset (Option α)), bit z j) +
      (3 * M) * (∏ j ∈ ({none} : Finset (Option α)), bit z j) =
      M * rosenbergPenalty (x a) (x b) y := by
    rw [hpair, prod_pair (Option.some_ne_none a), prod_pair (Option.some_ne_none b),
      prod_singleton, hzn, hzs a, hzs b, bit_def, bit_def, rosenbergPenalty_def]
    ring
  have hrest :
      (∑ T : Finset (Option α),
          if none ∉ T ∧ T.eraseNone ≠ S₀ then d T.eraseNone * ∏ j ∈ T, bit z j else 0) =
        ∑ S ∈ univ.erase S₀, d S * ∏ i ∈ S, bit x i := by
    rw [← sum_filter]
    symm
    refine sum_nbij (Finset.map Function.Embedding.some)
      (fun S hS ↦ by simp [ne_of_mem_erase hS])
      (Finset.map_injective _).injOn
      (fun T hT ↦ ⟨T.eraseNone, mem_erase.mpr ⟨(mem_filter.mp hT).right.right, mem_univ _⟩,
        by rw [map_some_eraseNone, erase_eq_of_notMem (mem_filter.mp hT).right.left]⟩)
      fun S _ ↦ by
        rw [eraseNone_map_some, prod_map]
        exact congrArg (d S * ·) (prod_congr rfl fun i _ ↦ (hzs i).symm)
  simp only [rosenbergStepCoeff, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, ↓reduceIte]
  rw [hT₀, hrest]
  linarith [hpen]

private theorem rosenbergStepCoeff_of_two_lt_card {α : Type*} [DecidableEq α]
    (d : Finset α → ℝ) (S₀ : Finset α) (a b : α) {T : Finset (Option α)} (hT : 2 < T.card) :
    rosenbergStepCoeff d S₀ a b T =
      (if T = insertNone ((S₀.erase a).erase b) then d S₀ else 0) +
      if none ∉ T ∧ T.eraseNone ≠ S₀ then d T.eraseNone else 0 := by
  have hne_pair (u v : Option α) : T ≠ {u, v} := fun h ↦ by
    have := h ▸ card_le_two (a := u) (b := v)
    omega
  have hne4 : T ≠ {none} := fun h ↦ by simp [h] at hT
  simp [rosenbergStepCoeff, hne_pair, hne4]

private theorem excessDegree_rosenbergStepCoeff {α : Type*} [Fintype α] [DecidableEq α]
    (d : Finset α → ℝ) (S₀ : Finset α) (a b : α) :
    excessDegree (rosenbergStepCoeff d S₀ a b) =
      ∑ T ∈ insert (insertNone ((S₀.erase a).erase b))
          ((univ.erase S₀).image (Finset.map Function.Embedding.some)),
        open scoped Classical in if rosenbergStepCoeff d S₀ a b T ≠ 0 then T.card - 2 else 0 := by
  classical
  refine (sum_subset (subset_univ _) fun T _ hTnot ↦ ?_).symm
  by_cases hT2 : T.card ≤ 2
  · split_ifs <;> omega
  · push Not at hT2
    have hTne : T ≠ insertNone ((S₀.erase a).erase b) := fun h ↦ hTnot (h ▸ mem_insert_self _ _)
    have hnot : ¬(none ∉ T ∧ T.eraseNone ≠ S₀) := fun ⟨h1, h2⟩ ↦ hTnot <| mem_insert_of_mem <|
      mem_image.mpr ⟨T.eraseNone, mem_erase.mpr ⟨h2, mem_univ _⟩,
        by rw [map_some_eraseNone, erase_eq_of_notMem h1]⟩
    have : rosenbergStepCoeff d S₀ a b T = 0 := by
      rw [rosenbergStepCoeff_of_two_lt_card d S₀ a b hT2]
      simp [hTne, hnot]
    simp [this]

private theorem excessDegree_rosenbergStepCoeff_lt {α : Type*} [Fintype α] [DecidableEq α]
    (d : Finset α → ℝ) {S₀ : Finset α} (hdS₀ : d S₀ ≠ 0) (hcard : 2 < S₀.card)
    {a b : α} (ha : a ∈ S₀) (hb : b ∈ S₀) (hab : a ≠ b) :
    excessDegree (rosenbergStepCoeff d S₀ a b) < excessDegree d := by
  classical
  let T₀ : Finset (Option α) := insertNone ((S₀.erase a).erase b)
  have hT₀card : T₀.card = S₀.card - 1 := by
    have hb' : b ∈ S₀.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
    rw [card_insertNone, card_erase_of_mem hb', card_erase_of_mem ha]
    omega
  have hnotmem : T₀ ∉ (univ.erase S₀).image (Finset.map Function.Embedding.some) := by
    intro h
    obtain ⟨S, -, hS⟩ := mem_image.mp h
    have hnone : none ∈ S.map Function.Embedding.some := hS ▸ none_mem_insertNone
    simp at hnone
  have hle_sum : excessDegree (rosenbergStepCoeff d S₀ a b) ≤
      (T₀.card - 2) + ∑ S ∈ univ.erase S₀, if d S ≠ 0 then S.card - 2 else 0 := by
    rw [excessDegree_rosenbergStepCoeff d S₀ a b, sum_insert hnotmem,
      sum_image (fun _ _ _ _ h ↦ Finset.map_injective _ h)]
    refine Nat.add_le_add (by split_ifs <;> omega) (sum_le_sum fun S hS ↦ ?_)
    by_cases hSc : S.card ≤ 2
    · rw [card_map]; split_ifs <;> omega
    · push Not at hSc
      have hTne : S.map Function.Embedding.some ≠ insertNone ((S₀.erase a).erase b) :=
        fun h ↦ hnotmem (mem_image.mpr ⟨S, hS, h⟩)
      have hval : rosenbergStepCoeff d S₀ a b (S.map Function.Embedding.some) = d S := by
        rw [rosenbergStepCoeff_of_two_lt_card d S₀ a b (by rw [card_map]; exact hSc)]
        simp [hTne, ne_of_mem_erase hS]
      rw [hval, card_map]
  have hd_split : excessDegree d = (S₀.card - 2) + ∑ S ∈ univ.erase S₀,
      if d S ≠ 0 then S.card - 2 else 0 := by
    rw [excessDegree, ← add_sum_erase _ _ (mem_univ S₀)]
    simp [hdS₀]
  omega

private theorem exists_rosenberg_step {α : Type*} [Fintype α]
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
  refine ⟨rosenbergStepCoeff d S₀ a b,
    excessDegree_rosenbergStepCoeff_lt d hdS₀ hcard ha hb hab, fun x ↦ ?_⟩
  have hR : ∏ i ∈ R, bit x i = if decide (∀ i ∈ R, x i = true) then 1 else 0 := by
    rw [prod_bit_eq_ite]
    simp
  have hS₀prod : ∏ i ∈ S₀, bit x i =
      (if x a then (1 : ℝ) else 0) * (if x b then 1 else 0) * ∏ i ∈ R, bit x i := by
    have hba : b ∈ S₀.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
    rw [← mul_prod_erase S₀ (bit x) ha, ← mul_prod_erase (S₀.erase a) (bit x) hba, ← mul_assoc,
      bit_def, bit_def]
  have hsplit : ∑ S : Finset α, d S * ∏ i ∈ S, bit x i =
      (∑ S ∈ univ.erase S₀, d S * ∏ i ∈ S, bit x i) +
        d S₀ * (if x a then 1 else 0) * (if x b then 1 else 0) * ∏ i ∈ R, bit x i := by
    rw [← add_sum_erase _ _ (mem_univ S₀), hS₀prod]
    ring
  obtain ⟨⟨y₀, hy₀⟩, hlb⟩ := (isLeast_rosenberg_iff (d S₀) |d S₀|).mpr le_rfl (x a) (x b)
    (decide (∀ i ∈ R, x i = true))
  simp only [← hR] at hy₀
  refine ⟨⟨y₀, by dsimp only; rw [rosenberg_step_eval, hsplit]; exact congrArg (_ + ·) hy₀⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hle : _ ≤ _ := hlb ⟨y, rfl⟩
  simp only [← hR] at hle
  simp only [rosenberg_step_eval, hsplit]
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
    (Equiv.sumCongr (.refl α)
      ((finSuccEquiv m).trans ((Equiv.optionEquivSumPUnit.{0} (Fin m)).trans
        (Equiv.sumComm _ _)))).trans
      ((Equiv.sumAssoc α PUnit.{1} (Fin m)).symm.trans
        (Equiv.sumCongr (Equiv.optionEquivSumPUnit.{0} α).symm (.refl (Fin m))))
  refine ⟨Q.submatrix e e, fun x ↦ ?_⟩
  have hval (y : Fin (m + 1) → Bool) :
      qubo (Q.submatrix e e) (Sum.elim x y) + c =
        qubo Q (Sum.elim (Option.elim' (y 0) x) (Fin.tail y)) + c := by
    rw [qubo_submatrix_equiv]
    congr 2
    ext s
    rcases s with (_ | a) | k <;> simp [e, Fin.tail]
  obtain ⟨⟨y₀, hy₀⟩, hlb₀⟩ := hstep x
  obtain ⟨⟨y', hy'⟩, -⟩ := hih (Option.elim' y₀ x)
  dsimp only at hy₀ hy'
  refine ⟨⟨Fin.cons y₀ y', ?_⟩, ?_⟩
  · dsimp only
    rw [hval, Fin.cons_zero, Fin.tail_cons, hy', hy₀]
  · rintro _ ⟨y, rfl⟩
    dsimp only
    rw [hval]
    exact (hlb₀ ⟨y 0, rfl⟩).trans ((hih (Option.elim' (y 0) x)).right ⟨Fin.tail y, rfl⟩)

private theorem exists_quadratization_aux :
    ∀ n : ℕ, ∀ {α : Type*} [Fintype α] (d : Finset α → ℝ), excessDegree d ≤ n →
      ∃ (m : ℕ), m ≤ n ∧ ∃ (Q : Matrix (α ⊕ Fin m) (α ⊕ Fin m) ℝ) (c : ℝ),
        ∀ x, IsLeast (Set.range fun y : Fin m → Bool ↦ qubo Q (Sum.elim x y) + c)
          (∑ S : Finset α, d S * ∏ i ∈ S, bit x i)
  | 0, _, _, d, hd =>
    let ⟨Q, c, hQ⟩ := exists_quadratization_zero_of_excess_zero (Nat.le_zero.mp hd)
    ⟨0, le_rfl, Q, c, hQ⟩
  | n + 1, _, _, d, hd => by
    classical
    rcases Nat.eq_zero_or_pos (excessDegree d) with h0 | hpos
    · obtain ⟨Q, c, hQ⟩ := exists_quadratization_zero_of_excess_zero h0
      exact ⟨0, Nat.zero_le _, Q, c, hQ⟩
    · obtain ⟨d', hlt, hstep⟩ := exists_rosenberg_step d hpos
      obtain ⟨m, hm, Q, c, hih⟩ := exists_quadratization_aux n d' (by omega)
      obtain ⟨Q', hQ'⟩ := compose_option_quadratization hstep hih
      exact ⟨m + 1, Nat.succ_le_succ hm, Q', c, hQ'⟩

/-- **Quadratization of pseudo-Boolean functions (Rosenberg 1975).** Every pseudo-Boolean function
`f : (ι → Bool) → ℝ` on a finite type `ι` is the minimum over finitely many auxiliary binary
variables of a quadratic pseudo-Boolean function plus a constant. -/
theorem exists_quadratization {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    ∃ (m : ℕ) (Q : Matrix (ι ⊕ Fin m) (ι ⊕ Fin m) ℝ) (c : ℝ),
      ∀ x, IsLeast (Set.range fun y : Fin m → Bool ↦ qubo Q (Sum.elim x y) + c) (f x) := by
  obtain ⟨d, hd, -⟩ := existsUnique_sum_prod_bit f
  obtain ⟨m, -, Q, c, hQ⟩ := exists_quadratization_aux (excessDegree d) d le_rfl
  exact ⟨m, Q, c, fun x ↦ by simpa only [← hd x] using hQ x⟩

/-! ### Sharpness checks -/

-- At the threshold `M = |c|` (`c = 1, M = 1`), `y = false` also attains the minimum `1` when
-- `x₁ = x₂ = x₃ = true`, showing `|c| < M` is necessary for uniqueness.
example :
    (1 : ℝ) * (if false then 1 else 0) * (if true then 1 else 0) +
      1 * rosenbergPenalty true true false =
    1 * (if true then 1 else 0) * (if true then 1 else 0) * (if true then 1 else 0) := by
  norm_num [rosenbergPenalty_def]

end TauCeti
