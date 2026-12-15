/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TauCeti.Combinatorics.Poset.OrderChainPolytope.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Order.Chain

/-!
# Stanley's transfer map between the order and chain polytopes

For a finite poset `P`, Stanley's *transfer map* `φ` sends `f : P → ℝ` to
`φ(f)(x) = f(x) - max({0} ∪ {f(y) : y < x})`, the zero entering at minimal elements, and its
inverse `ψ` sends `g : P → ℝ` to `ψ(g)(x)`, the largest sum of `g` over a chain whose greatest
element is `x` (Stanley, *Two poset polytopes*, Definition 3.1 and Theorem 3.2).

For finite `P` the two maps are inverse bijections of `P → ℝ`, with no condition on the functions:
`ψ(g)` satisfies the recursion `ψ(g)(x) = g(x) + max({0} ∪ {ψ(g)(y) : y < x})`, which says
`φ(ψ(g)) = g`, and `φ` is injective by well-founded induction. Both maps then preserve
integrality of every dilate: each coordinate of `φ(f)` is a coordinate of `f` or a difference of
two coordinates of `f`, and each coordinate of `ψ(g)` is a sum of coordinates of `g`.

With suprema in place of the maxima, two statements hold for infinite posets as well. The transfer
map sends the order polytope into the chain polytope, since a chain sum of `φ(f)` is at most the
value of `f` at the top of the chain. The map `ψ` sends the chain polytope into the order polytope,
since adding `x` to a chain ending at some `y ≤ x` gives a chain ending at `x`.

## Main definitions

* `TauCeti.transfer`: Stanley's transfer map `φ`.
* `TauCeti.inverseTransfer`: the map `ψ`, the supremum of the chain sums ending at a point.

## Main results

* `TauCeti.transfer_inverseTransfer`, `TauCeti.inverseTransfer_transfer`: `φ` and `ψ` are
  inverse to each other, for finite `P`.
* `TauCeti.transfer_mem`: `φ` maps the order polytope into the chain polytope.
* `TauCeti.inverseTransfer_mem`: `ψ` maps the chain polytope into the order polytope.
* `Nat.transfer_integral`, `Nat.inverseTransfer_integral`: for finite `P` and every `m : ℕ`,
  `m • f` is integral if and only if `m • φ(f)` is, and `m • g` if and only if `m • ψ(g)` is.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23.
-/

public section

open Set

namespace TauCeti

section Defs

variable {P : Type*}

/-- **Stanley's transfer map** `φ(f)(x) = f(x) - sSup ({0} ∪ {f(y) : y < x})`. The zero makes
`φ(f)(x) = f(x)` at a minimal element `x`. For finite `P` the supremum is a maximum. -/
noncomputable def transfer [LT P] (f : P → ℝ) (x : P) : ℝ :=
  f x - sSup (insert 0 (f '' {y : P | y < x}))

theorem transfer_def [LT P] (f : P → ℝ) (x : P) :
    transfer f x = f x - sSup (insert 0 (f '' {y : P | y < x})) := (rfl)

/-- **The inverse transfer map**: `ψ(g)(x)` is the supremum `sSup` of the sums of `g` over the
finite chains whose greatest element is `x`. For a finite poset `P` it is the largest such sum, and
`ψ` is the inverse of the transfer map. -/
noncomputable def inverseTransfer [LE P] (g : P → ℝ) (x : P) : ℝ :=
  sSup {r : ℝ | ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧
    (∀ y ∈ s, y ≤ x) ∧ r = ∑ y ∈ s, g y}

theorem inverseTransfer_def [LE P] (g : P → ℝ) (x : P) :
    inverseTransfer g x = sSup {r : ℝ | ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧
      (∀ y ∈ s, y ≤ x) ∧ r = ∑ y ∈ s, g y} := (rfl)

end Defs

variable {P : Type*} {f g : P → ℝ} {x y : P}

/-- At a minimal element the transfer map does not change the value. -/
@[simp]
theorem transfer_of_isMin [Preorder P] (f : P → ℝ) (hx : IsMin x) : transfer f x = f x := by
  have : {y : P | y < x} = ∅ := eq_empty_of_forall_notMem fun y hy ↦ hx.not_lt hy
  rw [transfer_def, this, image_empty, insert_empty_eq, csSup_singleton, sub_zero]

section LT

variable [LT P]

/-- The transfer map is at most the value: `φ(f)(x) ≤ f(x)`. -/
theorem transfer_le (f : P → ℝ) (x : P) : transfer f x ≤ f x := by
  rw [transfer_def, sub_le_self_iff]
  exact Real.sSup_nonneg' ⟨0, mem_insert 0 _, le_rfl⟩

private theorem transfer_le_sub_of_bddAbove (hf : BddAbove (range f)) (h : y < x) :
    transfer f x ≤ f x - f y := by
  rw [transfer_def]
  gcongr
  exact le_csSup ((hf.mono (image_subset_range _ _)).insert 0) (mem_insert_of_mem 0 ⟨y, h, rfl⟩)

/-- Below `x`, the transfer map is bounded by differences: `φ(f)(x) ≤ f(x) - f(y)` for `y < x`. -/
theorem transfer_le_sub [Finite P] (f : P → ℝ) (h : y < x) : transfer f x ≤ f x - f y :=
  transfer_le_sub_of_bddAbove (finite_range f).bddAbove h

/-- The maximum in the transfer map is attained: `φ(f)(x)` is `f(x)` or `f(x) - f(y)` for some
`y < x`. -/
theorem transfer_eq_or_exists [Finite P] (f : P → ℝ) (x : P) :
    transfer f x = f x ∨ ∃ y < x, transfer f x = f x - f y := by
  rw [transfer_def]
  rcases (insert_nonempty 0 (f '' {y : P | y < x})).csSup_mem (toFinite _) with h | ⟨y, hy, h⟩
  · exact .inl (by rw [h, sub_zero])
  · exact .inr ⟨y, hy, by rw [← h]⟩

/-- The transfer map is injective when `<` is well-founded: `f(x)` is recovered from `φ(f)(x)`
and the values of `f` below `x`, by well-founded induction. -/
theorem transfer_injective [WellFoundedLT P] :
    Function.Injective (transfer : (P → ℝ) → P → ℝ) := by
  intro f₁ f₂ h
  funext x
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    have hx := congr_fun h x
    rw [transfer_def, transfer_def, image_congr fun y hy ↦ ih y hy] at hx
    linarith

end LT

/-- On a finite type, the set of chain sums in the inverse transfer map is finite. -/
private theorem finite_chainSums [LE P] [Finite P] (g : P → ℝ) (x : P) :
    {r : ℝ | ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧
      (∀ y ∈ s, y ≤ x) ∧ r = ∑ y ∈ s, g y}.Finite := by
  have := Fintype.ofFinite P
  refine (finite_range fun t : Finset P ↦ ∑ y ∈ t, g y).subset ?_
  rintro _ ⟨t, -, -, -, rfl⟩
  exact ⟨t, rfl⟩

/-- The chain `{x}` contributes the value `g x` to the chain sums ending at `x`. -/
private theorem mem_chainSums [Preorder P] (g : P → ℝ) (x : P) :
    g x ∈ {r : ℝ | ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧
      (∀ y ∈ s, y ≤ x) ∧ r = ∑ y ∈ s, g y} := by
  rw [mem_ofPred_eq]
  exact ⟨{x}, Finset.mem_singleton_self x, by simp, by simp, by simp⟩

end TauCeti

/-- For finite `P`, the largest chain sum `ψ(g)(x)` bounds the sum of `g` over every finite chain
whose greatest element is `x`. -/
theorem IsChain.le_inverseTransfer {P : Type*} [LE P] [Finite P] {g : P → ℝ} {x : P} {s : Finset P}
    (hs : IsChain (· ≤ ·) (s : Set P)) (hx : x ∈ s) (hsx : ∀ y ∈ s, y ≤ x) :
    ∑ y ∈ s, g y ≤ TauCeti.inverseTransfer g x :=
  le_csSup (TauCeti.finite_chainSums g x).bddAbove ⟨s, hx, hs, hsx, rfl⟩

namespace TauCeti

variable {P : Type*} {f g : P → ℝ} {x y : P}

/-- For finite `P`, the largest chain sum `ψ(g)(x)` is attained by a finite chain whose greatest
element is `x`. -/
theorem exists_inverseTransfer_eq [Preorder P] [Finite P] (g : P → ℝ) (x : P) :
    ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧ (∀ y ∈ s, y ≤ x) ∧
      inverseTransfer g x = ∑ y ∈ s, g y :=
  Set.Nonempty.csSup_mem ⟨g x, mem_chainSums g x⟩ (finite_chainSums g x)

section PartialOrder

variable [PartialOrder P]

/-- At a minimal element the inverse transfer map does not change the value: `{x}` is the only
chain with greatest element `x`. -/
@[simp]
theorem inverseTransfer_of_isMin (g : P → ℝ) (hx : IsMin x) : inverseTransfer g x = g x := by
  rw [inverseTransfer_def]
  refine (congrArg sSup ?_).trans (csSup_singleton (g x))
  refine eq_singleton_iff_unique_mem.2 ⟨mem_chainSums g x, ?_⟩
  rintro _ ⟨s, hxs, -, hsx, rfl⟩
  rw [Finset.eq_singleton_iff_unique_mem.2 ⟨hxs, fun y hy ↦ hx.eq_of_le (hsx y hy)⟩,
    Finset.sum_singleton]

/-- **The transfer map undoes the inverse transfer map**, `φ(ψ(g)) = g`, for every `g`. This
is the recursion `ψ(g)(x) = g(x) + max({0} ∪ {ψ(g)(y) : y < x})`: a chain with greatest element
`x` is `{x}` or a chain with greatest element some `y < x`, with `x` added. -/
@[simp]
theorem transfer_inverseTransfer [Finite P] (g : P → ℝ) : transfer (inverseTransfer g) = g := by
  classical
  ext x
  rw [transfer_def, sub_eq_iff_eq_add']
  have hS := (toFinite (insert 0 (inverseTransfer g '' {y : P | y < x}))).bddAbove
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hxs, hs, hsx, hψ⟩ := exists_inverseTransfer_eq g x
    rw [hψ, ← Finset.add_sum_erase s g hxs, add_comm]
    gcongr
    have hs' : IsChain (· ≤ ·) ((s.erase x : Finset P) : Set P) :=
      hs.mono (Finset.coe_subset.2 (s.erase_subset x))
    rcases (s.erase x).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty]
      exact le_csSup hS (mem_insert 0 _)
    · -- The rest of the chain has a greatest element `y < x`.
      obtain ⟨y, hy, hy'⟩ := hs'.exists_isGreatest (s.erase x).finite_toSet hne
      have hyx : y < x := lt_of_le_of_ne (hsx y (Finset.mem_of_mem_erase hy))
        (Finset.ne_of_mem_erase hy)
      exact (hs'.le_inverseTransfer hy fun z hz ↦ hy' hz).trans
        (le_csSup hS (mem_insert_of_mem 0 ⟨y, hyx, rfl⟩))
  · rw [← le_sub_iff_add_le]
    refine csSup_le (insert_nonempty _ _) ?_
    rintro _ (rfl | ⟨y, hyx, rfl⟩)
    · have : g x ≤ inverseTransfer g x :=
        le_csSup (finite_chainSums g x).bddAbove (mem_chainSums g x)
      linarith
    · -- Adding `x` on top of a chain attaining `ψ(g)(y)` gives a chain ending at `x`.
      obtain ⟨s, -, hs, hsy, hψ⟩ := exists_inverseTransfer_eq g y
      have hxs : x ∉ s := fun h ↦ (hsy x h).not_gt hyx
      have hs' : IsChain (· ≤ ·) ((insert x s : Finset P) : Set P) := by
        rw [Finset.coe_insert]
        exact hs.insert fun b hb _ ↦ .inr ((hsy b hb).trans hyx.le)
      have := hs'.le_inverseTransfer (g := g) (Finset.mem_insert_self x s)
        ((Finset.forall_mem_insert _ _ _).2 ⟨le_rfl, fun b hb ↦ (hsy b hb).trans hyx.le⟩)
      rw [Finset.sum_insert hxs] at this
      linarith

/-- **The inverse transfer map undoes the transfer map**, `ψ(φ(f)) = f`, for every `f`. -/
@[simp]
theorem inverseTransfer_transfer [Finite P] (f : P → ℝ) : inverseTransfer (transfer f) = f :=
  transfer_injective (transfer_inverseTransfer _)

/-- For `f` bounded above, a chain sum of `φ(f)` is at most the value of `f` at the greatest
element of the chain. -/
private theorem sum_transfer_le (hf : BddAbove (range f)) {s : Finset P}
    (hs : IsChain (· ≤ ·) (s : Set P)) (hx : x ∈ s) (hsx : ∀ y ∈ s, y ≤ x) :
    ∑ y ∈ s, transfer f y ≤ f x := by
  classical
  induction s using Finset.strongInduction generalizing x with
  | _ s ih =>
    rw [← Finset.add_sum_erase s _ hx]
    have hs' : IsChain (· ≤ ·) ((s.erase x : Finset P) : Set P) :=
      hs.mono (Finset.coe_subset.2 (s.erase_subset x))
    rcases (s.erase x).eq_empty_or_nonempty with he | hne
    · simpa [he] using transfer_le f x
    · -- The rest of the chain has a greatest element `y < x`.
      obtain ⟨y, hy, hy'⟩ := hs'.exists_isGreatest (s.erase x).finite_toSet hne
      have hyx : y < x := lt_of_le_of_ne (hsx y (Finset.mem_of_mem_erase hy))
        (Finset.ne_of_mem_erase hy)
      linarith [transfer_le_sub_of_bddAbove hf hyx,
        ih _ (Finset.erase_ssubset hx) hs' hy fun z hz ↦ hy' hz]

/-- **The transfer map sends the order polytope into the chain polytope.** -/
theorem transfer_mem (f : P → ℝ) (hf : f ∈ orderPolytope) : transfer f ∈ chainPolytope := by
  rw [mem_orderPolytope_iff] at hf
  rw [mem_chainPolytope_iff]
  refine ⟨fun x ↦ ?_, fun s hs ↦ ?_⟩
  · rw [transfer_def, sub_nonneg]
    refine csSup_le (insert_nonempty _ _) ?_
    rintro _ (rfl | ⟨y, hy, rfl⟩)
    · exact (hf.1 x).1
    · exact hf.2 (le_of_lt hy)
  · rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨x, hx, hx'⟩ := hs.exists_isGreatest s.finite_toSet hne
    exact (sum_transfer_le ⟨1, forall_mem_range.2 fun y ↦ (hf.1 y).2⟩ hs hx
      fun y hy ↦ hx' hy).trans (hf.1 x).2

end PartialOrder

/-- **The inverse transfer map sends the chain polytope into the order polytope.** -/
theorem inverseTransfer_mem [Preorder P] (g : P → ℝ) (hg : g ∈ chainPolytope) :
    inverseTransfer g ∈ orderPolytope := by
  classical
  rw [mem_chainPolytope_iff] at hg
  rw [mem_orderPolytope_iff]
  have hb (x : P) : BddAbove {r : ℝ | ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧
      (∀ y ∈ s, y ≤ x) ∧ r = ∑ y ∈ s, g y} :=
    ⟨1, by rintro _ ⟨s, -, hs, -, rfl⟩; exact hg.2 s hs⟩
  refine ⟨fun x ↦ ⟨(hg.1 x).trans (le_csSup (hb x) (mem_chainSums g x)),
    csSup_le ⟨g x, mem_chainSums g x⟩ ?_⟩, fun y x hyx ↦ csSup_le ⟨g y, mem_chainSums g y⟩ ?_⟩
  · rintro _ ⟨s, -, hs, -, rfl⟩
    exact hg.2 s hs
  · -- Adding `x` on top of a chain ending at `y` gives a chain ending at `x`.
    rintro _ ⟨s, -, hs, hsy, rfl⟩
    have hs' : IsChain (· ≤ ·) ((insert x s : Finset P) : Set P) := by
      rw [Finset.coe_insert]
      exact hs.insert fun b hb _ ↦ .inr ((hsy b hb).trans hyx)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert x s)
      fun z _ _ ↦ hg.1 z).trans (le_csSup (hb x) ⟨insert x s, Finset.mem_insert_self x s, hs',
        (Finset.forall_mem_insert _ _ _).2 ⟨le_rfl, fun b hb ↦ (hsy b hb).trans hyx⟩, rfl⟩)

end TauCeti

namespace Nat

open TauCeti

variable {P : Type*} [Finite P]

/-- **The transfer map preserves integral dilates**: for finite `P` and every `m : ℕ`, `m • f` has
integral coordinates if and only if `m • φ(f)` does. -/
theorem transfer_integral [Preorder P] (m : ℕ) (f : P → ℝ) :
    (∀ x, ∃ z : ℤ, (m : ℝ) * f x = z) ↔ (∀ x, ∃ z : ℤ, (m : ℝ) * transfer f x = z) := by
  refine ⟨fun hf x ↦ ?_, fun hg x ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hf x
    rcases transfer_eq_or_exists f x with h | ⟨y, -, h⟩
    · exact ⟨a, by rw [h, ha]⟩
    · obtain ⟨b, hb⟩ := hf y
      exact ⟨a - b, by rw [h, mul_sub, ha, hb, Int.cast_sub]⟩
  · induction x using WellFoundedLT.induction with
    | _ x ih =>
      obtain ⟨a, ha⟩ := hg x
      rcases transfer_eq_or_exists f x with h | ⟨y, hy, h⟩
      · exact ⟨a, by rw [← h, ha]⟩
      · obtain ⟨b, hb⟩ := ih y hy
        exact ⟨a + b, by rw [Int.cast_add, ← ha, ← hb, h, mul_sub, sub_add_cancel]⟩

/-- **The inverse transfer map preserves integral dilates**: for finite `P` and every `m : ℕ`,
`m • g` has integral coordinates if and only if `m • ψ(g)` does. -/
theorem inverseTransfer_integral [PartialOrder P] (m : ℕ) (g : P → ℝ) :
    (∀ x, ∃ z : ℤ, (m : ℝ) * g x = z) ↔
      (∀ x, ∃ z : ℤ, (m : ℝ) * inverseTransfer g x = z) := by
  conv_lhs => rw [← transfer_inverseTransfer g]
  exact (transfer_integral m _).symm

end Nat
