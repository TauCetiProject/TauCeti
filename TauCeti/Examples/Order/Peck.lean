/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Peck.Chain
public import TauCeti.Order.Peck.Stanley
import Mathlib.Tactic.DeriveFintype

/-!
# Examples of Peck orders and of orders that are not Peck

These examples exercise the Peck predicate `TauCeti.IsPeck`, Stanley's criterion
`Module.End.IsOrderRaising.isPeck_of_bijOn` and the Proctor structures on chains
(`TauCeti.exists_isProctorStructure_fin`). The examples on Young's lattice are in
`TauCeti.Examples.Combinatorics.Young.BoxLattice`.

* `TauCeti.Examples.Peck.Hourglass` has two minimal elements, one middle element above both and
  two maximal elements above it. Its levels have sizes `2, 1, 2`: the rank numbers are symmetric
  but not unimodal, so it is not Peck of any total rank.
* `TauCeti.Examples.Peck.MatchedNonPeck` has levels `{a₁, a₂}`, `{b₁, b₂, b₃}`, `{c₁, c₂}` and
  covers `a₁ ⋖ b₁`, `a₂ ⋖ b₂`, `b₂ ⋖ c₂`, `b₃ ⋖ c₁`. Its rank numbers `2, 3, 2` are symmetric
  and unimodal, and the raising operator along these covers is injective on the span of level
  `0` and maps the span of level `1` onto the span of level `2`. So consecutive levels are
  matched, but its square kills `e_{a₁}`, and indeed the order is not Peck: the six elements
  `a₁, a₂, b₁, b₃, c₁, c₂` contain no chain of three, while the two largest levels hold five.
  Stanley's criterion needs the bijectivity of `U ^ (R - 2 i)` across several levels, not only
  between consecutive ones.
* On the two-element chain `∅ ⊂ {0}`, the operator `e_∅ ↦ e_{0}` satisfies the hypothesis of
  Stanley's criterion with total rank `1`, which recovers `TauCeti.isPeck_finset_fin_one`.
* On the chain `Fin 3`, the Proctor structure raises with weights `2, 2`, and its commutator acts
  on levels `0, 1, 2` by `-2, 0, 2`.

## References

* R. P. Stanley, *Weyl groups, the hard Lefschetz theorem, and the Sperner property*,
  SIAM J. Algebraic Discrete Methods 1 (1980), 168–184.
* R. A. Proctor, *Solution of two difficult combinatorial problems with linear algebra*,
  Amer. Math. Monthly 89 (1982), 721–734.
* R. P. Stanley, *Algebraic Combinatorics: Walks, Trees, Tableaux, and More*, Springer, 2013,
  Chapter 4.
* K. Engel, *Sperner Theory*, Cambridge University Press, 1997.
-/

public section

open Finset

namespace TauCeti.Examples.Peck

/-! ### A rank-symmetric order that is not rank-unimodal -/

/-- An order with two minimal elements `a₁, a₂`, one middle element `b` above both, and two
maximal elements `c₁, c₂` above it. -/
inductive Hourglass : Type
  | a₁ | a₂ | b | c₁ | c₂
  deriving DecidableEq, Fintype

namespace Hourglass

/-- The level of an element: `0` for `a₁, a₂`, `1` for `b` and `2` for `c₁, c₂`. -/
def level : Hourglass → ℕ
  | a₁ | a₂ => 0
  | b => 1
  | c₁ | c₂ => 2

@[simp] theorem level_a₁ : a₁.level = 0 := (rfl)
@[simp] theorem level_a₂ : a₂.level = 0 := (rfl)
@[simp] theorem level_b : b.level = 1 := (rfl)
@[simp] theorem level_c₁ : c₁.level = 2 := (rfl)
@[simp] theorem level_c₂ : c₂.level = 2 := (rfl)

instance : LE Hourglass := ⟨fun x y ↦ x = y ∨ x.level < y.level⟩

/-- One element of the hourglass lies below another exactly when they are equal or the first has
the smaller level. -/
theorem le_iff {x y : Hourglass} : x ≤ y ↔ x = y ∨ x.level < y.level := Iff.rfl

instance : DecidableRel (α := Hourglass) (· ≤ ·) := fun x y ↦
  inferInstanceAs (Decidable (x = y ∨ x.level < y.level))

instance : PartialOrder Hourglass where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (α := Hourglass) (· < ·) := decidableLTOfDecidableLE

instance : GradeOrder ℕ Hourglass where
  grade := level
  grade_strictMono x y := by
    revert x y
    decide
  covBy_grade x y h := by
    have key : ∀ x y : Hourglass, x < y → (∀ z, x < z → ¬ z < y) → x.level + 1 = y.level := by
      decide
    exact Nat.covBy_iff_add_one_eq.2 (key x y h.1 fun z ↦ @h.2 z)

@[simp]
theorem grade_eq (x : Hourglass) : grade ℕ x = x.level := (rfl)

/-- The levels of the hourglass have sizes `2, 1, 2`. -/
example : ∀ i ≤ 2, #{x : Hourglass | grade ℕ x = i} = [2, 1, 2].getD i 0 := by decide

/-- The hourglass is not Peck of any total rank: its rank numbers `2, 1, 2` are symmetric but not
unimodal. -/
theorem not_isPeck (R : ℕ) : ¬ IsPeck Hourglass R := by
  intro h
  obtain rfl := h.eq_of_forall_grade_le (n := 2) (by decide) (x₀ := c₁) (y₀ := a₁) rfl rfl
  have := h.rank_unimodal (a := 0) (b := 1) (by simp) (by simp) zero_le_one
  revert this
  decide

end Hourglass

/-! ### Matchings between consecutive levels do not suffice -/

/-- An order with levels `{a₁, a₂}`, `{b₁, b₂, b₃}`, `{c₁, c₂}` and covers `a₁ ⋖ b₁`,
`a₂ ⋖ b₂`, `b₂ ⋖ c₂` and `b₃ ⋖ c₁`. -/
inductive MatchedNonPeck : Type
  | a₁ | a₂ | b₁ | b₂ | b₃ | c₁ | c₂
  deriving DecidableEq, Fintype

namespace MatchedNonPeck

/-- The level of an element: `0` for the `aᵢ`, `1` for the `bᵢ` and `2` for the `cᵢ`. -/
def level : MatchedNonPeck → ℕ
  | a₁ | a₂ => 0
  | b₁ | b₂ | b₃ => 1
  | c₁ | c₂ => 2

@[simp] theorem level_a₁ : a₁.level = 0 := (rfl)
@[simp] theorem level_a₂ : a₂.level = 0 := (rfl)
@[simp] theorem level_b₁ : b₁.level = 1 := (rfl)
@[simp] theorem level_b₂ : b₂.level = 1 := (rfl)
@[simp] theorem level_b₃ : b₃.level = 1 := (rfl)
@[simp] theorem level_c₁ : c₁.level = 2 := (rfl)
@[simp] theorem level_c₂ : c₂.level = 2 := (rfl)

/-- The strict order relation: `a₁ < b₁`, `a₂ < b₂ < c₂` and `b₃ < c₁`. -/
def below : MatchedNonPeck → MatchedNonPeck → Bool
  | a₁, b₁ | a₂, b₂ | b₂, c₂ | b₃, c₁ | a₂, c₂ => true
  | _, _ => false

instance : LE MatchedNonPeck := ⟨fun x y ↦ x = y ∨ below x y = true⟩

instance : DecidableRel (α := MatchedNonPeck) (· ≤ ·) := fun x y ↦
  inferInstanceAs (Decidable (x = y ∨ below x y = true))

instance : PartialOrder MatchedNonPeck where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (α := MatchedNonPeck) (· < ·) := decidableLTOfDecidableLE

instance : GradeOrder ℕ MatchedNonPeck where
  grade := level
  grade_strictMono x y := by
    revert x y
    decide
  covBy_grade x y h := by
    have key : ∀ x y : MatchedNonPeck, x < y → (∀ z, x < z → ¬ z < y) → x.level + 1 = y.level := by
      decide
    exact Nat.covBy_iff_add_one_eq.2 (key x y h.1 fun z ↦ @h.2 z)

@[simp]
theorem grade_eq (x : MatchedNonPeck) : grade ℕ x = x.level := (rfl)

/-- The strict order is `a₁ < b₁`, `a₂ < b₂ < c₂` and `b₃ < c₁`. -/
theorem lt_iff {x y : MatchedNonPeck} : x < y ↔ x = a₁ ∧ y = b₁ ∨ x = a₂ ∧ y = b₂ ∨
    x = b₂ ∧ y = c₂ ∨ x = b₃ ∧ y = c₁ ∨ x = a₂ ∧ y = c₂ := by
  revert x y
  decide

theorem a₁_covBy_b₁ : a₁ ⋖ b₁ := ⟨by decide, by decide⟩
theorem a₂_covBy_b₂ : a₂ ⋖ b₂ := ⟨by decide, by decide⟩
theorem b₂_covBy_c₂ : b₂ ⋖ c₂ := ⟨by decide, by decide⟩
theorem b₃_covBy_c₁ : b₃ ⋖ c₁ := ⟨by decide, by decide⟩

/-- The rank numbers `2, 3, 2` are symmetric and unimodal. -/
example : ∀ i ≤ 2, #{x : MatchedNonPeck | grade ℕ x = i} = [2, 3, 2].getD i 0 := by decide

/-- Six elements, two from each level, containing no chain of three elements. -/
private def family : Finset MatchedNonPeck := {a₁, a₂, b₁, b₃, c₁, c₂}

/-- The order is not Peck of any total rank: the six elements `a₁, a₂, b₁, b₃, c₁, c₂` contain no
chain of three, while the two largest levels hold five elements. -/
theorem not_isPeck (R : ℕ) : ¬ IsPeck MatchedNonPeck R := by
  intro h
  obtain rfl := h.eq_of_forall_grade_le (n := 2) (by decide) (x₀ := c₁) (y₀ := a₁) rfl rfl
  -- Within the family, each element is comparable to at most one other element.
  have key : ∀ x ∈ family, ∃ p, ∀ y ∈ family, x ≠ y → x ≤ y ∨ y ≤ x → y = p := by decide
  have := h.card_le_sum_of_forall_isChain (s := family) (k := 2) (by omega) fun t hts ht ↦ by
    obtain rfl | ⟨x, hx⟩ := t.eq_empty_or_nonempty
    · simp
    obtain ⟨p, hp⟩ := key x (hts hx)
    refine (card_le_card fun y hy ↦ ?_).trans (card_insert_le x {p})
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hp y (hts hy) hxy (ht hx hy hxy)]
  revert this
  decide

/-- The element whose basis vector `up` sends to `e_y`, if there is one: `b₁ ↦ a₁`, `b₂ ↦ a₂`,
`c₁ ↦ b₃`, `c₂ ↦ b₂`, and `none` for `a₁`, `a₂` and `b₃`. -/
private def source : MatchedNonPeck → Option MatchedNonPeck
  | b₁ => some a₁
  | b₂ => some a₂
  | c₁ => some b₃
  | c₂ => some b₂
  | _ => none

/-- The raising operator `e_{a₁} ↦ e_{b₁}`, `e_{a₂} ↦ e_{b₂}`, `e_{b₂} ↦ e_{c₂}`,
`e_{b₃} ↦ e_{c₁}`, killing `e_{b₁}`, `e_{c₁}` and `e_{c₂}`. -/
def up : Module.End ℚ (MatchedNonPeck → ℚ) :=
  LinearMap.pi fun y ↦ (source y).elim 0 fun x ↦ LinearMap.proj x

/-- Each coordinate of `up v` is the coordinate of `v` at its `source`, or zero. -/
private theorem up_apply (v : MatchedNonPeck → ℚ) (y : MatchedNonPeck) :
    up v y = (source y).elim 0 v := by
  rw [up, LinearMap.pi_apply]
  cases source y <;> rfl

/-! The action of `up` on basis vectors. -/

@[simp] theorem up_single_a₁ (c : ℚ) : up (Pi.single a₁ c) = Pi.single b₁ c := by
  ext y
  cases y <;> simp [up_apply, source]

@[simp] theorem up_single_a₂ (c : ℚ) : up (Pi.single a₂ c) = Pi.single b₂ c := by
  ext y
  cases y <;> simp [up_apply, source]

@[simp] theorem up_single_b₁ (c : ℚ) : up (Pi.single b₁ c) = 0 := by
  ext y
  cases y <;> simp [up_apply, source]

@[simp] theorem up_single_b₂ (c : ℚ) : up (Pi.single b₂ c) = Pi.single c₂ c := by
  ext y
  cases y <;> simp [up_apply, source]

@[simp] theorem up_single_b₃ (c : ℚ) : up (Pi.single b₃ c) = Pi.single c₁ c := by
  ext y
  cases y <;> simp [up_apply, source]

@[simp] theorem up_single_c₁ (c : ℚ) : up (Pi.single c₁ c) = 0 := by
  ext y
  cases y <;> simp [up_apply, source]

@[simp] theorem up_single_c₂ (c : ℚ) : up (Pi.single c₂ c) = 0 := by
  ext y
  cases y <;> simp [up_apply, source]

/-- `up` moves each basis vector along a cover. -/
theorem isOrderRaising_up : up.IsOrderRaising := by
  have key : ∀ x y : MatchedNonPeck, source y = some x → x < y ∧ ∀ z, x < z → ¬ z < y := by decide
  rw [Module.End.isOrderRaising_iff]
  intro x y hxy
  rw [up_apply] at hxy
  rcases hs : source y with _ | x'
  · simp [hs] at hxy
  rw [hs, Option.elim_some] at hxy
  obtain rfl : x' = x := by
    by_contra hne
    exact hxy (Pi.single_eq_of_ne hne 1)
  exact ⟨(key _ _ hs).1, fun z ↦ (key _ _ hs).2 z⟩

/-- `up` is injective on the span of level `0`. -/
theorem injOn_up : Set.InjOn up (piDegreePiece ℚ (fun _ : MatchedNonPeck ↦ ℚ) (grade ℕ) 0) := by
  intro v hv w hw h
  simp only [SetLike.mem_coe, mem_piDegreePiece_iff] at hv hw
  ext x
  cases x
  · simpa [up_apply, source] using congrFun h b₁
  · simpa [up_apply, source] using congrFun h b₂
  all_goals rw [hv _ (by decide), hw _ (by decide)]

/-- `up` maps the span of level `1` onto the span of level `2`. -/
theorem surjOn_up : Set.SurjOn up (piDegreePiece ℚ (fun _ : MatchedNonPeck ↦ ℚ) (grade ℕ) 1)
    (piDegreePiece ℚ (fun _ : MatchedNonPeck ↦ ℚ) (grade ℕ) 2) := by
  intro w hw
  simp only [SetLike.mem_coe, mem_piDegreePiece_iff] at hw
  refine ⟨Pi.single b₃ (w c₁) + Pi.single b₂ (w c₂), ?_, ?_⟩
  · simp only [SetLike.mem_coe, mem_piDegreePiece_iff]
    intro x hx
    cases x <;> simp_all [level]
  · ext y
    cases y <;> simp [up_apply, source, hw, level]

/-- `up ^ 2` kills `e_{a₁}`. -/
theorem up_pow_two_single : (up ^ 2) (Pi.single a₁ 1) = 0 := by
  simp [pow_two]

/-- `up ^ 2` is not injective on the span of level `0`, so `up` does not satisfy the hypothesis
of Stanley's criterion. -/
theorem not_injOn_up_pow_two :
    ¬ Set.InjOn ⇑(up ^ 2) (piDegreePiece ℚ (fun _ : MatchedNonPeck ↦ ℚ) (grade ℕ) 0) := by
  intro h
  have ha₁ : Pi.single a₁ (1 : ℚ) ∈ piDegreePiece ℚ (fun _ : MatchedNonPeck ↦ ℚ) (grade ℕ) 0 :=
    single_mem_piDegreePiece (grade ℕ) a₁ 1
  have := h ha₁ (zero_mem _)
    (by rw [up_pow_two_single, map_zero])
  simpa using congrFun this a₁

end MatchedNonPeck

/-! ### Stanley's hypothesis on the two-element chain -/

namespace TwoChain

/-- The raising operator `e_∅ ↦ e_{0}`, `e_{0} ↦ 0` on the chain `∅ ⊂ {0}`. -/
def up : Module.End ℚ (Finset (Fin 1) → ℚ) :=
  LinearMap.single ℚ (fun _ ↦ ℚ) {0} ∘ₗ LinearMap.proj ∅

/-- The coordinate of `up v` at `{0}` is the coordinate of `v` at `∅`; the others vanish. -/
theorem up_apply (v : Finset (Fin 1) → ℚ) (y : Finset (Fin 1)) :
    up v y = if y = {0} then v ∅ else 0 := by
  simp [up, Pi.single_apply]

/-- `up` moves `e_∅` along the cover `∅ ⋖ {0}`. -/
theorem isOrderRaising_up : up.IsOrderRaising := by
  rw [Module.End.isOrderRaising_iff]
  intro x y hxy
  by_cases hy : y = {0}
  · by_cases hx : x = ∅
    · simp [hx, hy]
    · simp [up_apply, hy, Pi.single_eq_of_ne' hx] at hxy
  · simp [up_apply, hy] at hxy

/-- `up` maps the span of level `0` bijectively onto the span of level `1`. -/
theorem bijOn_up : Set.BijOn up (piDegreePiece ℚ (fun _ : Finset (Fin 1) ↦ ℚ) (grade ℕ) 0)
    (piDegreePiece ℚ (fun _ : Finset (Fin 1) ↦ ℚ) (grade ℕ) 1) := by
  have hsingle : ∀ y : Finset (Fin 1), y ≠ ∅ → y = {0} := fun y hy ↦
    (Finset.ne_empty_iff_nonempty.1 hy).eq_univ
  refine ⟨isOrderRaising_up.mapsTo_piDegreePiece 0, fun v hv w hw h ↦ ?_, fun w hw ↦ ?_⟩
  · simp only [SetLike.mem_coe, mem_piDegreePiece_iff, Finset.grade_eq] at hv hw
    ext y
    by_cases hy : y = ∅
    · simpa [up_apply, hy] using congrFun h {0}
    · rw [hv y (by simpa using hy), hw y (by simpa using hy)]
  · simp only [SetLike.mem_coe, mem_piDegreePiece_iff, Finset.grade_eq] at hw
    refine ⟨Pi.single ∅ (w {0}), ?_, ?_⟩
    · exact single_mem_piDegreePiece (V := fun _ : Finset (Fin 1) ↦ ℚ) (grade ℕ) ∅ (w {0})
    · ext y
      by_cases hy : y = ∅
      · simp [up_apply, hy, hw ∅ (by simp)]
      · simp [up_apply, hsingle y hy]

/-- The two-element chain satisfies the hypothesis of Stanley's criterion with total rank `1`,
which therefore proves it Peck. -/
example : IsPeck (Finset (Fin 1)) 1 :=
  isOrderRaising_up.isPeck_of_bijOn (fun x ↦ by simpa using x.card_le_univ) fun {i} hi ↦ by
    obtain rfl : i = 0 := by omega
    simpa using bijOn_up

end TwoChain

/-! ### The Proctor structure on the chain `Fin 3` -/

/-- On `Fin 3`, the chain Proctor structure of total rank `2` raises with weights `2, 2`,
and its commutator acts on levels `0, 1, 2` by `-2, 0, 2`. -/
example : ∃ U D : Module.End ℚ (Fin 3 → ℚ), U.IsProctorStructure D 2 ∧
    U (Pi.single 0 1) = 2 • Pi.single 1 1 ∧ U (Pi.single 1 1) = 2 • Pi.single 2 1 ∧
    (U * D - D * U) (Pi.single 0 1) = (-2 : ℚ) • Pi.single 0 1 ∧
    (U * D - D * U) (Pi.single 1 1) = 0 ∧
    (U * D - D * U) (Pi.single 2 1) = (2 : ℚ) • Pi.single 2 1 := by
  obtain ⟨U, D, h, hUD⟩ := exists_isProctorStructure_fin ℚ 2
  refine ⟨U, D, h, ?_, ?_, ?_⟩
  · ext w
    fin_cases w <;> simp [(hUD _ _).1]
  · ext w
    fin_cases w <;> norm_num [(hUD _ _).1]
  · simp only [h.mul_sub_mul, gradeOp_single, Fin.grade_eq_val]
    norm_num

end TauCeti.Examples.Peck
