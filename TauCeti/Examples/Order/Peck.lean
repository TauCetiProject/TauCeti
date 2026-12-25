/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.BoxLattice.Operators
public import TauCeti.Order.Peck.Chain
public import TauCeti.Order.Peck.Stanley
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Polynomial.CoeffList
import TauCeti.Combinatorics.Young.BoxLattice.RankGeneratingFunction
import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic

/-!
# Examples of Peck orders and of orders that are not Peck

These examples exercise the Peck predicate `TauCeti.IsPeck`, Stanley's criterion
`Module.End.IsOrderRaising.isPeck_of_bijOn`, the Proctor structures on chains
(`TauCeti.exists_isProctorStructure_fin`) and the explicit `sl₂` structure on Young's lattice
`L(m, n)` (`TauCeti.YoungBox.isProctorStructure_raising_cornerWeight_lowering`).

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
* The rank numbers of `L(2, 2)` are `1, 1, 2, 1, 1` and those of `L(3, 4)` are
  `1, 1, 2, 3, 4, 4, 5, 4, 4, 3, 2, 1, 1`, the coefficients of `[4 2]` and `[7 3]`.
* In `L(1, n)`, the raising coefficients are the chain weights `(v + 1)(n - v)`. In `L(2, 2)`,
  the raising operator sends `e_∅` to `4 e_{(1)}`, and the commutator acts on `e_∅` by `-4`.

## References

* R. P. Stanley, *Weyl groups, the hard Lefschetz theorem, and the Sperner property*,
  SIAM J. Algebraic Discrete Methods 1 (1980), 168–184.
* R. A. Proctor, *Solution of two difficult combinatorial problems with linear algebra*,
  Amer. Math. Monthly 89 (1982), 721–734.
* R. P. Stanley, *Algebraic Combinatorics: Walks, Trees, Tableaux, and More*, Springer, 2013,
  Chapters 4 and 6.
* K. Engel, *Sperner Theory*, Cambridge University Press, 1997.
-/

public section

open Finset Polynomial

namespace TauCeti.Examples.Peck

/-- An order whose grades are at most `2`, with an element of grade `2` and a nonempty level `0`,
can only be Peck of total rank `2`. -/
private theorem eq_two_of_isPeck {α : Type*} [Preorder α] [Fintype α] [GradeOrder ℕ α] {R : ℕ}
    (h : IsPeck α R) (hle : ∀ x : α, grade ℕ x ≤ 2) {x₀ : α} (hx₀ : grade ℕ x₀ = 2)
    (h0 : #{x : α | grade ℕ x = 0} ≠ 0) : R = 2 := by
  have h2R := hx₀ ▸ h.grade_le x₀
  by_contra hR
  have hsymm := h.rank_symmetric (Nat.zero_le R)
  rw [Nat.sub_zero, card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ hx ↦ by
    have := hle x
    omega)] at hsymm
  exact h0 hsymm.symm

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

instance : LE Hourglass := ⟨fun x y ↦ x = y ∨ x.level < y.level⟩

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
  obtain rfl := eq_two_of_isPeck h (by decide) (x₀ := c₁) rfl (by decide)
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

/-- The rank numbers `2, 3, 2` are symmetric and unimodal. -/
example : ∀ i ≤ 2, #{x : MatchedNonPeck | grade ℕ x = i} = [2, 3, 2].getD i 0 := by decide

/-- Six elements, two from each level, containing no chain of three elements. -/
def family : Finset MatchedNonPeck := {a₁, a₂, b₁, b₃, c₁, c₂}

/-- The order is not Peck of any total rank: `family` has six elements and no chain of three,
while its two largest levels hold five elements. -/
theorem not_isPeck (R : ℕ) : ¬ IsPeck MatchedNonPeck R := by
  intro h
  obtain rfl := eq_two_of_isPeck h (by decide) (x₀ := c₁) rfl (by decide)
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

/-- The source of the cover along which the raising operator `up` feeds each element:
`a₁ ↦ b₁`, `a₂ ↦ b₂`, `b₂ ↦ c₂` and `b₃ ↦ c₁`. The element `b₁` is sent to zero. -/
def source : MatchedNonPeck → Option MatchedNonPeck
  | b₁ => some a₁
  | b₂ => some a₂
  | c₁ => some b₃
  | c₂ => some b₂
  | _ => none

/-- The raising operator `e_{a₁} ↦ e_{b₁}`, `e_{a₂} ↦ e_{b₂}`, `e_{b₂} ↦ e_{c₂}`,
`e_{b₃} ↦ e_{c₁}`, killing `e_{b₁}`, `e_{c₁}` and `e_{c₂}`. -/
def up : Module.End ℚ (MatchedNonPeck → ℚ) where
  toFun v y := (source y).elim 0 v
  map_add' v w := by
    funext y
    simp only [Pi.add_apply]
    cases source y <;> simp
  map_smul' c v := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply]
    cases source y <;> simp

/-- Each coordinate of `up v` is the coordinate of `v` at its `source`, or zero. -/
theorem up_apply (v : MatchedNonPeck → ℚ) (y : MatchedNonPeck) :
    up v y = (source y).elim 0 v := (rfl)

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
  · exact congrFun h b₁
  · exact congrFun h b₂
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
  ext y
  cases y <;> simp [pow_two, up_apply, source]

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
def up : Module.End ℚ (Finset (Fin 1) → ℚ) where
  toFun v y := if y = {0} then v ∅ else 0
  map_add' v w := by
    funext y
    by_cases hy : y = {0} <;> simp [hy]
  map_smul' c v := by
    funext y
    by_cases hy : y = {0} <;> simp [hy]

/-- The coordinate of `up v` at `{0}` is the coordinate of `v` at `∅`; the others vanish. -/
theorem up_apply (v : Finset (Fin 1) → ℚ) (y : Finset (Fin 1)) :
    up v y = if y = {0} then v ∅ else 0 := (rfl)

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
  refine ⟨fun v _ ↦ ?_, fun v hv w hw h ↦ ?_, fun w hw ↦ ?_⟩
  · simp only [SetLike.mem_coe, mem_piDegreePiece_iff, Finset.grade_eq]
    intro y hy
    have hy' : y ≠ {0} := by
      rintro rfl
      simp at hy
    simp [up_apply, hy']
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

/-! ### Rank numbers of Young's lattice -/

open YoungBox

/-- The rank numbers of `L(2, 2)` are `1, 1, 2, 1, 1`. -/
example :
    (List.range 5).map (fun j ↦ #{l : YoungBox 2 2 | grade ℕ l = j}) = [1, 1, 2, 1, 1] := by
  have h : gaussianPoly 4 2 = ofCoeffList [1, 1, 2, 1, 1] := by
    simp [gaussianPoly_succ_succ, ofCoeffList_cons]
    ring
  simp only [card_filter_grade_eq_coeff_gaussianPoly, Nat.reduceAdd, h, coeff_ofCoeffList]
  rfl

/-- The rank numbers of `L(3, 4)` are `1, 1, 2, 3, 4, 4, 5, 4, 4, 3, 2, 1, 1`. -/
example : (List.range 13).map (fun j ↦ #{l : YoungBox 3 4 | grade ℕ l = j}) =
    [1, 1, 2, 3, 4, 4, 5, 4, 4, 3, 2, 1, 1] := by
  have h : gaussianPoly 7 3 = ofCoeffList [1, 1, 2, 3, 4, 4, 5, 4, 4, 3, 2, 1, 1] := by
    simp [gaussianPoly_succ_succ, ofCoeffList_cons]
    ring
  simp only [card_filter_grade_eq_coeff_gaussianPoly, Nat.reduceAdd, h, coeff_ofCoeffList]
  rfl

/-! ### The explicit `sl₂` structure on Young's lattice -/

/-- In a one-row rectangle `L(1, n)`, adding the box in column `v + 1` has coefficient
`(v + 1)(n - v)`, the weight of the edge from `v` to `v + 1` in the chain Proctor structure
`TauCeti.exists_isProctorStructure_fin` with `t = n`. -/
example {n : ℕ} (x : YoungBox 1 n) (h : x.IsAddable 0) :
    raising (fun (r : Fin 1) c ↦ cornerWeight 1 n ((c : ℚ) - r.val - 1)) n (Pi.single x 1)
        (x.addCell 0 h) =
      ((x.val 0 : ℚ) + 1) * (n - (x.val 0 : ℚ)) := by
  simp [cornerWeight_def]
  ring

/-- The partition `(1)` in `L(2, 2)`. -/
def oneBox : YoungBox 2 2 := ⟨![1, 0], by decide⟩

/-- In `L(2, 2)`, the raising operator sends `e_∅` to `4 e_{(1)}`. -/
example : raising (fun (r : Fin 2) c ↦ cornerWeight 2 2 ((c : ℚ) - r.val - 1)) 2
    (Pi.single ⊥ 1) = (4 : ℚ) • Pi.single oneBox 1 := by
  have h0 : (⊥ : YoungBox 2 2).IsAddable 0 := by decide
  have hadd : ∀ r : Fin 2, (⊥ : YoungBox 2 2).IsAddable r → r = 0 := by decide
  have hcell : (⊥ : YoungBox 2 2).addCell 0 h0 = oneBox := by
    ext r : 2
    fin_cases r <;> apply Fin.ext <;> simp [oneBox, addCell_apply_self, addCell_apply_of_ne]
  rw [raising_single_one, Fintype.sum_eq_single ⟨0, h0⟩ fun r hr ↦
    (hr (Subtype.ext (hadd r.val r.property))).elim]
  ext y
  simp [hcell, cornerWeight_def, Pi.single_apply]
  norm_num

/-- In `L(2, 2)`, the commutator of the raising and lowering operators acts on `e_∅` by
`2 · 0 - 4 = -4`. -/
example : (raising (fun (r : Fin 2) c ↦ cornerWeight 2 2 ((c : ℚ) - r.val - 1)) 2 *
      lowering ℚ 2 2 - lowering ℚ 2 2 *
      raising (fun (r : Fin 2) c ↦ cornerWeight 2 2 ((c : ℚ) - r.val - 1)) 2)
      (Pi.single ⊥ 1) = (-4 : ℚ) • Pi.single ⊥ 1 := by
  rw [(isProctorStructure_raising_cornerWeight_lowering 2 2).mul_sub_mul, gradeOp_single]
  norm_num

end TauCeti.Examples.Peck
