/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Quotient.Defs

import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Data.Int.Sign
import TauCeti.LinearAlgebra.Matrix.Determinant.SeparatingRows
import TauCeti.LinearAlgebra.Matrix.DotProduct.Rounding

/-!
# Sign types and the integer vectors representing them

In the combinatorics of the intersection graphs of Dehn surgery (Gordon–Luecke, Gordon), a set of
faces of one graph is recorded by integer vectors indexed by a finite set `ι` of labels (the
intervals between consecutive labels around a vertex), and what matters is which *sign types*
these vectors realise.

A **type** is a function `τ : ι → ℤˣ`, a choice of sign for every coordinate. An integer vector
`a : ι → ℤ` **represents** `τ` (`TauCeti.RepresentsType`) if `Σ |aᵢ| ≥ 2` and `a` lies in the
closed orthant of `τ` or of `-τ`: there is a global sign `η` with `0 ≤ η τᵢ aᵢ` for every `i`,
equivalently `sign aᵢ = η τᵢ` whenever `aᵢ ≠ 0` (`TauCeti.representsType_iff_sign`). A set of
vectors **represents all types** (`Set.RepresentsAllTypes`) if each type is represented by
one of its elements. Since `τ` and `-τ` are represented by the same vectors, types are in effect
taken up to sign. The condition `Σ |aᵢ| ≥ 2` excludes `0` and the vectors `±eᵢ`, which would
otherwise represent every type they are compatible with.

The notion depends only on the coordinates the vectors use: if every vector of `A` vanishes off
the range of an injection `f : κ → ι`, then `A` represents all `ι`-types exactly when its
restriction along `f` represents all `κ`-types
(`Function.Injective.representsAllTypes_comp_iff`).

The main result is the **basis lemma** of Gordon–Luecke: a set `A` representing all types either
contains `|ι|` vectors that are linearly independent over `ℚ`, or has a subset representing all
types on which some coordinate vanishes
(`Set.RepresentsAllTypes.linearIndependent_or_exists_coord_eq_zero`).
The proof is that a nonzero vector `y` orthogonal to `A` forces every representative of a type
agreeing with the signs of `y` on the support of `y` to vanish there. Consequently a minimal set
representing all types contains a linearly independent family indexed by the coordinates its
vectors use (`Minimal.exists_linearIndependent_of_representsAllTypes`).

The other main result is Parry's theorem, **all types implies torsion**: if `A` represents all
types, some finite `A₀ ⊆ A` spans a sublattice of `ℤ^ι` whose quotient has a nonzero torsion
element (`Set.RepresentsAllTypes.exists_finite_not_isTorsionFree`). The proof is not Parry's. A
representative `a` of the type of signs of an integer vector `y` with no zero coordinate has
`|y ⬝ᵥ a| ≥ 2` (`TauCeti.RepresentsType.two_le_abs_dotProduct`). If every finite subset of `A`
spanned a sublattice with torsion-free quotient, simultaneous rounding
(`TauCeti.exists_forall_abs_intCast_dotProduct_sub_lt_one`) of `a ↦ -(Σ aᵢ) / 2` on a finite
subset representing all types would give an integer vector `y` with `|(2y + 1) ⬝ᵥ a| ≤ 1` for all
of its vectors `a`; the vector `2y + 1` has odd, hence nonzero, coordinates.

These are the algebraic inputs from which a set of faces representing all types produces a summand
with finite nonzero first homology.

## Main definitions

* `TauCeti.RepresentsType a τ`: the integer vector `a` represents the type `τ`.
* `Set.RepresentsAllTypes A`: every type is represented by an element of `A`.

## Main results

* `TauCeti.representsType_iff_sign`: the formulation through the signs of the coordinates.
* `TauCeti.representsType_neg_right`, `TauCeti.representsType_neg_left`: `a` represents `τ`
  exactly when it represents `-τ`, and exactly when `-a` represents `τ`.
* `Set.representsAllTypes_iff_forall_exists_mem_union_neg`: Parry's formulation through closed
  orthants.
* `Function.Injective.representsAllTypes_comp_iff`: representing all types depends only on the
  coordinates used.
* `TauCeti.representsAllTypes_singleton_single`: `{k eᵢ}` represents all types when `|k| ≥ 2`.
* `Set.RepresentsAllTypes.linearIndependent_or_exists_coord_eq_zero`: the basis lemma.
* `Minimal.exists_linearIndependent_of_representsAllTypes`: a minimal set representing all
  types contains a linearly independent family indexed by the coordinates it uses.
* `TauCeti.RepresentsType.two_le_abs_dotProduct`: a representative of `τ` pairs to at least `2`
  in absolute value with every integer vector having the signs of `τ`.
* `Set.RepresentsAllTypes.exists_two_le_abs_dotProduct`: a set representing all types pairs to
  at least `2` in absolute value with every integer vector with no zero coordinate.
* `Set.RepresentsAllTypes.exists_finite_not_isTorsionFree`: all types implies torsion.

## References

* C. McA. Gordon and J. Luecke, *Reducible manifolds and Dehn surgery*, Topology 35 (1996),
  385–409, Lemma 4.4.
* C. McA. Gordon, *Combinatorial methods in Dehn surgery*, in *Lectures at KNOTS '96*, World
  Scientific (1997), §3 (the definitions, and Lemma 3.2).
* W. Parry, *All types implies torsion*, Proc. Amer. Math. Soc. 110 (1990), 871–875, the
  theorem `Set.RepresentsAllTypes.exists_finite_not_isTorsionFree`.
-/

public section

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace TauCeti

/-- An integer vector `a : ι → ℤ` **represents** the type `τ : ι → ℤˣ` if `Σ |aᵢ| ≥ 2` and `a`
lies in the closed orthant of `τ` or of `-τ`: for some global sign `η`, `0 ≤ η τᵢ aᵢ` for every
coordinate `i`. Equivalently every nonzero coordinate has sign `η τᵢ`
(`TauCeti.representsType_iff_sign`). -/
def RepresentsType (a : ι → ℤ) (τ : ι → ℤˣ) : Prop :=
  2 ≤ ∑ i, |a i| ∧ ∃ η : ℤˣ, ∀ i, 0 ≤ ((η * τ i : ℤˣ) : ℤ) * a i

/-- The defining form of `TauCeti.RepresentsType`: `Σ |aᵢ| ≥ 2` and `a` lies in the closed orthant
of `η τ` for some global sign `η`. -/
theorem representsType_def {a : ι → ℤ} {τ : ι → ℤˣ} :
    RepresentsType a τ ↔ 2 ≤ ∑ i, |a i| ∧ ∃ η : ℤˣ, ∀ i, 0 ≤ ((η * τ i : ℤˣ) : ℤ) * a i :=
  Iff.rfl

/-- A vector representing a type has `Σ |aᵢ| ≥ 2`. -/
theorem RepresentsType.two_le_sum_abs {a : ι → ℤ} {τ : ι → ℤˣ} (h : RepresentsType a τ) :
    2 ≤ ∑ i, |a i| :=
  h.1

/-- The zero vector represents no type. -/
theorem RepresentsType.ne_zero {a : ι → ℤ} {τ : ι → ℤˣ} (h : RepresentsType a τ) : a ≠ 0 := by
  rintro rfl
  have := h.two_le_sum_abs
  simp at this

/-- The zero vector represents no type. -/
@[simp]
theorem not_representsType_zero (τ : ι → ℤˣ) : ¬ RepresentsType (0 : ι → ℤ) τ :=
  fun h ↦ h.ne_zero rfl

/-- `a` represents `τ` exactly when `Σ |aᵢ| ≥ 2` and, for some global sign `η`, every nonzero
coordinate `aᵢ` has sign `η τᵢ`. -/
theorem representsType_iff_sign {a : ι → ℤ} {τ : ι → ℤˣ} :
    RepresentsType a τ ↔
      2 ≤ ∑ i, |a i| ∧ ∃ η : ℤˣ, ∀ i, a i ≠ 0 → Int.sign (a i) = ((η * τ i : ℤˣ) : ℤ) := by
  refine and_congr Iff.rfl (exists_congr fun η ↦ forall_congr' fun i ↦ ?_)
  by_cases hi : a i = 0
  · simp [hi]
  · simp only [ne_eq, hi, not_false_eq_true, forall_const]
    rw [Int.sign_eq_units_iff hi]

/-- A vector represents `-τ` exactly when it represents `τ`: types matter only up to sign. -/
@[simp]
theorem representsType_neg_right {a : ι → ℤ} {τ : ι → ℤˣ} :
    RepresentsType a (-τ) ↔ RepresentsType a τ := by
  exact and_congr Iff.rfl ((Equiv.neg ℤˣ).exists_congr (by simp))

/-- `-a` represents `τ` exactly when `a` does. -/
@[simp]
theorem representsType_neg_left {a : ι → ℤ} {τ : ι → ℤˣ} :
    RepresentsType (-a) τ ↔ RepresentsType a τ := by
  exact and_congr (by simp) ((Equiv.neg ℤˣ).exists_congr (by simp))

end TauCeti

namespace Set

open TauCeti

/-- A set `A` of integer vectors **represents all types** if every type `τ : ι → ℤˣ` is
represented (`TauCeti.RepresentsType`) by some element of `A`. -/
def RepresentsAllTypes (A : Set (ι → ℤ)) : Prop :=
  ∀ τ : ι → ℤˣ, ∃ a ∈ A, RepresentsType a τ

/-- The defining form of `Set.RepresentsAllTypes`: every type is represented by an element of
the set. -/
theorem representsAllTypes_def {A : Set (ι → ℤ)} :
    A.RepresentsAllTypes ↔ ∀ τ : ι → ℤˣ, ∃ a ∈ A, RepresentsType a τ :=
  Iff.rfl

open scoped Pointwise in
/-- **Parry's orthant form**: `A` represents all types exactly when every closed orthant of `ℤ^ι`
meets `A' ∪ -A'`, where `A'` is the set of vectors of `A` with `Σ |aᵢ| ≥ 2`. -/
theorem representsAllTypes_iff_forall_exists_mem_union_neg {A : Set (ι → ℤ)} :
    A.RepresentsAllTypes ↔ ∀ τ : ι → ℤˣ, ∃ b ∈ {a ∈ A | 2 ≤ ∑ i, |a i|} ∪
      -{a ∈ A | 2 ≤ ∑ i, |a i|}, ∀ i, 0 ≤ (τ i : ℤ) * b i := by
  refine forall_congr' fun τ ↦ ⟨?_, ?_⟩
  · rintro ⟨a, ha, h2, η, hη⟩
    rcases Int.units_eq_one_or η with rfl | rfl
    · exact ⟨a, .inl ⟨ha, h2⟩, by simpa using hη⟩
    · exact ⟨-a, .inr (by simpa using And.intro ha h2), by simpa using hη⟩
  · rintro ⟨b, (⟨hb, h2⟩ | ⟨hb, h2⟩), hτ⟩
    · exact ⟨b, hb, h2, 1, by simpa using hτ⟩
    · exact ⟨-b, hb, by simpa using h2, -1, by simpa using hτ⟩

/-- A superset of a set representing all types represents all types. -/
theorem RepresentsAllTypes.mono {A B : Set (ι → ℤ)} (hA : A.RepresentsAllTypes) (hAB : A ⊆ B) :
    B.RepresentsAllTypes := fun τ ↦
  let ⟨a, ha, h⟩ := hA τ
  ⟨a, hAB ha, h⟩

/-- With no coordinates there is no type to represent but the empty one, and no vector
represents it. -/
@[simp]
theorem not_representsAllTypes_of_isEmpty [IsEmpty ι] (A : Set (ι → ℤ)) :
    ¬ A.RepresentsAllTypes := fun h ↦ by
  obtain ⟨a, -, ha⟩ := h isEmptyElim
  simpa using ha.two_le_sum_abs

end Set

namespace TauCeti

/-- If `|k| ≥ 2`, the single vector `k eᵢ` represents all types. -/
theorem representsAllTypes_singleton_single [DecidableEq ι] (i : ι) {k : ℤ} (hk : 2 ≤ |k|) :
    ({Pi.single i k} : Set (ι → ℤ)).RepresentsAllTypes := by
  intro τ
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [Fintype.sum_eq_single i fun j hj ↦ by simp [hj]]
    simpa using hk
  obtain ⟨η, hη⟩ : ∃ η : ℤˣ, 0 ≤ ((η * τ i : ℤˣ) : ℤ) * k := by
    rcases le_total 0 k with h | h
    · exact ⟨τ i, by simpa [Int.units_mul_self] using h⟩
    · exact ⟨-τ i, by simpa [Int.units_mul_self] using h⟩
  -- The product of the sign vector with `k eᵢ` is supported at `i`.
  have h : 0 ≤ (fun j ↦ ((η * τ j : ℤˣ) : ℤ)) * Pi.single i k := by
    rw [← Pi.single_mul_right, Pi.single_nonneg]
    exact hη
  exact ⟨η, h⟩

end TauCeti

/-! ### Representing types depends only on the coordinates used -/

namespace Function.Injective

open TauCeti

/-- If `a` vanishes off the range of an injection `f : κ → ι`, then `a` represents `τ` exactly when
its restriction `a ∘ f` represents `τ ∘ f`. -/
theorem representsType_comp_iff {f : κ → ι} (hf : f.Injective) {a : ι → ℤ}
    (ha : ∀ i ∉ Set.range f, a i = 0) (τ : ι → ℤˣ) :
    RepresentsType (a ∘ f) (τ ∘ f) ↔ RepresentsType a τ := by
  have hsum : ∑ k, |a (f k)| = ∑ i, |a i| :=
    Fintype.sum_of_injective f hf _ _ (fun i hi ↦ by simp [ha i hi]) fun _ ↦ rfl
  refine and_congr (by simp [hsum]) (exists_congr fun η ↦ ⟨fun h i ↦ ?_, fun h k ↦ h (f k)⟩)
  by_cases hi : i ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hi
    exact h k
  · simp [ha i hi]

/-- If every vector of `A` vanishes off the range of an injection `f : κ → ι`, then `A` represents
all `ι`-types exactly when its restriction along `f` represents all `κ`-types. In particular adding
coordinates on which all vectors vanish does not change whether a set represents all types. -/
theorem representsAllTypes_comp_iff {f : κ → ι} (hf : f.Injective) {A : Set (ι → ℤ)}
    (hA : ∀ a ∈ A, ∀ i ∉ Set.range f, a i = 0) :
    ((· ∘ f) '' A).RepresentsAllTypes ↔ A.RepresentsAllTypes := by
  rw [Set.representsAllTypes_def, Set.representsAllTypes_def,
    (hf.surjective_comp_right (γ := ℤˣ)).forall]
  exact forall_congr' fun τ ↦ Set.exists_mem_image.trans <|
    exists_congr fun a ↦ and_congr_right fun ha ↦ hf.representsType_comp_iff (hA a ha) τ

end Function.Injective

/-! ### The basis lemma -/

namespace TauCeti

/-- If `y : ι → ℚ` is orthogonal to `a`, and `a` lies in the closed orthant of `η τ` where `τ`
has the signs of `y` on the support of `y`, then `a` vanishes on the support of `y`. -/
private theorem eq_zero_of_sum_mul_eq_zero {y : ι → ℚ} {a : ι → ℤ} {τ : ι → ℤˣ} {η : ℤˣ}
    (hy : ∑ i, y i * a i = 0) (hτ : ∀ i, y i ≠ 0 → 0 < ((τ i : ℤ) : ℚ) * y i)
    (ha : ∀ i, 0 ≤ ((η * τ i : ℤˣ) : ℤ) * a i) {i : ι} (hi : y i ≠ 0) : a i = 0 := by
  -- The terms `η yⱼ aⱼ` are nonnegative and sum to zero, so each of them vanishes.
  have hnonneg : ∀ j, 0 ≤ ((η : ℤ) : ℚ) * (y j * a j) := fun j ↦ by
    by_cases hj : y j = 0
    · simp [hj]
    have h2 : (0 : ℚ) ≤ ((τ j : ℤ) : ℚ) * (((η : ℤ) : ℚ) * a j) := by
      have := ha j
      rw [Units.val_mul, mul_comm (η : ℤ), mul_assoc] at this
      exact_mod_cast this
    have := mul_nonneg (hτ j hj).le h2
    rwa [Int.cast_units_mul_mul_cast, mul_left_comm] at this
  have hsum : ∑ j, ((η : ℤ) : ℚ) * (y j * a j) = 0 := by rw [← mul_sum, hy, mul_zero]
  have := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).1 hsum i (mem_univ i)
  exact_mod_cast (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (Int.cast_units_ne_zero η))).resolve_left hi

end TauCeti

namespace Set.RepresentsAllTypes

open TauCeti

/-- If a set `A` representing all types is orthogonal to a vector `y : ι → ℚ`, then for every
coordinate `k` in the support of `y`, the vectors of `A` vanishing at `k` still represent all
types. -/
theorem sep_apply_eq_zero {A : Set (ι → ℤ)}
    (hA : A.RepresentsAllTypes) {y : ι → ℚ} (hy : ∀ a ∈ A, ∑ i, y i * a i = 0) {k : ι}
    (hk : y k ≠ 0) : {a ∈ A | a k = 0}.RepresentsAllTypes := by
  classical
  intro τ
  -- Replace `τ` by the type `τ'` with the signs of `y` on the support of `y`.
  set τ' : ι → ℤˣ := fun i ↦ if y i = 0 then τ i else if 0 < y i then 1 else -1 with hτ'
  have hτ'y : ∀ i, y i ≠ 0 → 0 < ((τ' i : ℤ) : ℚ) * y i := fun i hi ↦ by
    rcases lt_or_gt_of_ne hi with h | h
    · simp [hτ', hi, h.not_gt, h]
    · simp [hτ', hi, h]
  obtain ⟨a, haA, h2, η, hη⟩ := hA τ'
  have hzero : ∀ i, y i ≠ 0 → a i = 0 := fun i hi ↦
    eq_zero_of_sum_mul_eq_zero (hy a haA) hτ'y hη hi
  refine ⟨a, ⟨haA, hzero k hk⟩, h2, η, fun i ↦ ?_⟩
  by_cases hi : y i = 0
  · simpa [hτ', hi] using hη i
  · simp [hzero i hi]

/-- **The basis lemma** (Gordon–Luecke, *Reducible manifolds and Dehn surgery*, Lemma 4.4): a set
`A ⊆ ℤ^ι` representing all types either contains `|ι|` vectors linearly independent over `ℚ`, or
has a subset `A₁` representing all types on which some coordinate vanishes. -/
theorem linearIndependent_or_exists_coord_eq_zero {A : Set (ι → ℤ)}
    (hA : A.RepresentsAllTypes) :
    (∃ v : ι → ι → ℤ, (∀ i, v i ∈ A) ∧ LinearIndependent ℚ (fun i j ↦ (v i j : ℚ))) ∨
      ∃ A₁ ⊆ A, A₁.RepresentsAllTypes ∧ ∃ i, ∀ a ∈ A₁, a i = 0 := by
  classical
  by_cases hsep : ∀ t : ι → ℚ, (∀ x ∈ (fun a i ↦ (a i : ℚ)) '' A, t ⬝ᵥ x = 0) → t = 0
  · -- The rational images of `A` contain the rows of a nonsingular matrix.
    obtain ⟨N, hN, hrows⟩ := Matrix.exists_det_ne_zero_of_forall_dotProduct_eq_zero _ hsep
    choose v hvA hv using hrows
    refine .inl ⟨v, hvA, ?_⟩
    convert Matrix.linearIndependent_rows_of_det_ne_zero hN using 1
    ext i j
    exact congrFun (hv i) j
  · -- Otherwise a nonzero vector `y` is orthogonal to `A`.
    push Not at hsep
    obtain ⟨y, hy, hy0⟩ := hsep
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hy0
    exact .inr ⟨_, Set.sep_subset A _, hA.sep_apply_eq_zero (fun a ha ↦ hy _ ⟨a, ha, rfl⟩) hk,
      k, fun a ha ↦ ha.2⟩

end Set.RepresentsAllTypes

namespace Minimal

/-- A minimal set `A ⊆ ℤ^ι` representing all types contains a family of vectors, linearly
independent over `ℚ`, indexed by the coordinates `i` used by `A` (those with `aᵢ ≠ 0` for some
`a ∈ A`). This is the rational formulation of Gordon's Lemma 3.2 (*Combinatorial methods in Dehn
surgery*), which phrases it as `A` containing a basis of the real coordinate subspace `ℝ^{c(A)}`
of the coordinates used; for integer vectors, linear independence over `ℚ` and over `ℝ` agree. -/
theorem exists_linearIndependent_of_representsAllTypes {A : Set (ι → ℤ)}
    (hA : Minimal Set.RepresentsAllTypes A) :
    ∃ v : {i // ∃ a ∈ A, a i ≠ 0} → ι → ℤ,
      (∀ i, v i ∈ A) ∧ LinearIndependent ℚ (fun i j ↦ (v i j : ℚ)) := by
  classical
  set f : {i // ∃ a ∈ A, a i ≠ 0} → ι := Subtype.val
  have hf : f.Injective := Subtype.val_injective
  have hvan : ∀ B ⊆ A, ∀ a ∈ B, ∀ i ∉ Set.range f, a i = 0 := fun B hB a ha i hi ↦ by
    by_contra h
    exact hi ⟨⟨i, a, hB ha, h⟩, rfl⟩
  have hres := (hf.representsAllTypes_comp_iff (hvan A le_rfl)).2 hA.prop
  rcases hres.linearIndependent_or_exists_coord_eq_zero with ⟨v, hvA, hv⟩ | ⟨A₁, hA₁, h₁, k, hk⟩
  · -- Lift each restricted vector to a vector of `A`; restriction is linear, so the lifts are
    -- linearly independent.
    choose w hwA hw using hvA
    refine ⟨w, hwA, LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ f) ?_⟩
    convert hv using 2 with i
    ext j
    simp [LinearMap.funLeft, ← hw i]
  · -- `A₁` is the restriction of some `B ⊆ A`, which represents all types, so by minimality it is
    -- all of `A`; then the used coordinate `k` vanishes on `A`, a contradiction.
    obtain ⟨B, hBA, hB⟩ := Set.subset_image_iff.mp hA₁
    have hBrep : B.RepresentsAllTypes :=
      (hf.representsAllTypes_comp_iff (hvan B hBA)).1 (hB ▸ h₁)
    obtain ⟨a, ha, hak⟩ := k.property
    have haB : a ∘ f ∈ (· ∘ f) '' B := ⟨a, hA.le_of_le hBrep hBA ha, rfl⟩
    exact absurd (hk _ (hB ▸ haB)) hak

end Minimal

/-! ### All types implies torsion -/

namespace TauCeti

/-- If `a` represents `τ` and `y` is an integer vector with the signs of `τ` (`τᵢ yᵢ > 0` for every
`i`), then `|y ⬝ᵥ a| ≥ 2`. -/
theorem RepresentsType.two_le_abs_dotProduct {a : ι → ℤ} {τ : ι → ℤˣ} (h : RepresentsType a τ)
    {y : ι → ℤ} (hy : ∀ i, 0 < (τ i : ℤ) * y i) : 2 ≤ |y ⬝ᵥ a| := by
  obtain ⟨h2, η, hη⟩ := h
  -- With `η` the global sign, each term `η yᵢ aᵢ = (τᵢ yᵢ) (η τᵢ aᵢ)` is at least `|aᵢ|`.
  have hterm (i : ι) : |a i| ≤ (η : ℤ) * (y i * a i) := by
    have hτ : (τ i : ℤ) * τ i = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    calc |a i| = ((η * τ i : ℤˣ) : ℤ) * a i := by
          rw [← Int.abs_units_mul (η * τ i), abs_of_nonneg (hη i)]
      _ ≤ ((τ i : ℤ) * y i) * (((η * τ i : ℤˣ) : ℤ) * a i) :=
          le_mul_of_one_le_left (hη i) (by linarith [hy i])
      _ = (η : ℤ) * (y i * a i) := by
          rw [Units.val_mul]
          linear_combination ((η : ℤ) * y i * a i) * hτ
  calc 2 ≤ ∑ i, |a i| := h2
    _ ≤ ∑ i, (η : ℤ) * (y i * a i) := sum_le_sum fun i _ ↦ hterm i
    _ = (η : ℤ) * (y ⬝ᵥ a) := by rw [dotProduct, mul_sum]
    _ ≤ |(η : ℤ) * (y ⬝ᵥ a)| := le_abs_self _
    _ = |y ⬝ᵥ a| := Int.abs_units_mul η _

end TauCeti

namespace Set.RepresentsAllTypes

open TauCeti

/-- If `A` represents all types, then for every integer vector `y` with no zero coordinate some
`a ∈ A` has `|y ⬝ᵥ a| ≥ 2`. -/
theorem exists_two_le_abs_dotProduct {A : Set (ι → ℤ)} (hA : A.RepresentsAllTypes) {y : ι → ℤ}
    (hy : ∀ i, y i ≠ 0) : ∃ a ∈ A, 2 ≤ |y ⬝ᵥ a| := by
  obtain ⟨a, ha, hrep⟩ := hA fun i ↦ if 0 < y i then 1 else -1
  refine ⟨a, ha, hrep.two_le_abs_dotProduct fun i ↦ ?_⟩
  split_ifs with h
  · simpa using h
  · simpa using lt_of_le_of_ne (not_lt.mp h) (hy i)

/-- **All types implies torsion** (Parry; Gordon, *Combinatorial methods in Dehn surgery*,
Theorem 3.1): if `A ⊆ ℤ^ι` represents all types, then some finite `A₀ ⊆ A` spans a sublattice
whose quotient `ℤ^ι ⧸ ⟨A₀⟩` has a nonzero torsion element. -/
theorem exists_finite_not_isTorsionFree {A : Set (ι → ℤ)} (hA : A.RepresentsAllTypes) :
    ∃ A₀ ⊆ A, A₀.Finite ∧ ¬ Module.IsTorsionFree ℤ ((ι → ℤ) ⧸ Submodule.span ℤ A₀) := by
  classical
  -- A finite subset `A₁` of `A` still represents all types.
  choose g hgA hg using hA
  set A₁ : Finset (ι → ℤ) := Finset.univ.image g
  have hA₁ : (A₁ : Set (ι → ℤ)) ⊆ A := by
    simpa [A₁, Set.range_subset_iff] using hgA
  have hrep : (A₁ : Set (ι → ℤ)).RepresentsAllTypes := fun τ ↦ ⟨g τ, by simp [A₁], hg τ⟩
  -- Otherwise every subset of `A₁` spans a sublattice with torsion-free quotient. Rounding
  -- `a ↦ -(Σ aᵢ) / 2` simultaneously on `A₁` gives `y` with `|(2y + 1) ⬝ᵥ a| ≤ 1` on `A₁`,
  -- although `2y + 1` has no zero coordinate.
  by_contra! h
  obtain ⟨y, hy⟩ := exists_forall_abs_intCast_dotProduct_sub_lt_one (K := ℚ) (A := A₁)
    (fun B hB ↦ h B ((Finset.coe_subset.mpr hB).trans hA₁) B.finite_toSet) fun _ ↦ -1 / 2
  obtain ⟨a, ha, h2⟩ := hrep.exists_two_le_abs_dotProduct (y := fun i ↦ 2 * y i + 1)
    fun i ↦ by omega
  -- `(2y + 1) ⬝ᵥ a` is twice `y ⬝ᵥ a - w ⬝ᵥ a` for `w = -1/2`, so it has absolute value `< 2`.
  have heq : (((fun i ↦ 2 * y i + 1) ⬝ᵥ a : ℤ) : ℚ) =
      2 * (((y ⬝ᵥ a : ℤ) : ℚ) - (fun _ ↦ (-1 / 2 : ℚ)) ⬝ᵥ (Int.cast ∘ a)) := by
    simp only [dotProduct, Function.comp_apply]
    push_cast
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have h2' : (2 : ℚ) ≤ |(((fun i ↦ 2 * y i + 1) ⬝ᵥ a : ℤ) : ℚ)| := by exact_mod_cast h2
  rw [heq, abs_mul, abs_two] at h2'
  linarith [hy a ha]

end Set.RepresentsAllTypes
