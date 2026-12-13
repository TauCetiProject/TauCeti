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
import Mathlib.Data.Fintype.Card
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Order.Chain

/-!
# Stanley's transfer map between the order and chain polytopes

For a finite poset `P`, Stanley's *transfer map* `φ` sends `f : P → ℝ` to
`φ(f)(x) = f(x) - max({0} ∪ {f(y) : y < x})`, the zero entering at minimal elements, and its
inverse `ψ` sends `g : P → ℝ` to `ψ(g)(x)`, the largest sum of `g` over a chain whose greatest
element is `x` (Stanley, *Two poset polytopes*, Definition 3.1 and Theorem 3.2).

The two maps are inverse bijections of `P → ℝ`, with no condition on the functions: `ψ(g)`
satisfies the recursion `ψ(g)(x) = g(x) + max({0} ∪ {ψ(g)(y) : y < x})`, which says
`φ(ψ(g)) = g`, and `φ` is injective by well-founded induction. The transfer map sends the order
polytope into the chain polytope, since a chain sum of `φ(f)` is bounded by `ψ(φ(f)) = f` at the
top of the chain, and `ψ` sends the chain polytope into the order polytope, since
`ψ(g)(y) ≤ ψ(g)(x) - g(x)` for `y < x`. Both maps preserve integrality of every dilate: the
coordinates of `φ(f)` are differences of coordinates of `f` and those of `ψ(g)` are sums of
coordinates of `g`.

## Main definitions

* `TauCeti.transfer`: Stanley's transfer map `φ`.
* `TauCeti.inverseTransfer`: its inverse `ψ`, the largest chain sum ending at a point.

## Main results

* `TauCeti.transfer_inverseTransfer`, `TauCeti.inverseTransfer_transfer`: `φ` and `ψ` are
  inverse to each other.
* `TauCeti.transfer_mem`: `φ` maps the order polytope into the chain polytope.
* `TauCeti.inverseTransfer_mem`: `ψ` maps the chain polytope into the order polytope.
* `TauCeti.transfer_integral`, `TauCeti.inverseTransfer_integral`: for every `m : ℕ`, `m • f` is
  integral if and only if `m • φ(f)` is, and `m • g` if and only if `m • ψ(g)` is.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23.
-/

public section

open Set

namespace TauCeti

section Defs

variable {P : Type*}

/-- **Stanley's transfer map** `φ(f)(x) = f(x) - max({0} ∪ {f(y) : y < x})`. The zero makes
`φ(f)(x) = f(x)` at a minimal element `x`. -/
noncomputable def transfer [LT P] (f : P → ℝ) (x : P) : ℝ :=
  f x - sSup (insert 0 (f '' {y : P | y < x}))

theorem transfer_def [LT P] (f : P → ℝ) (x : P) :
    transfer f x = f x - sSup (insert 0 (f '' {y : P | y < x})) := (rfl)

/-- **The inverse transfer map**: `ψ(g)(x)` is the largest sum of `g` over a finite chain whose
greatest element is `x`. -/
noncomputable def inverseTransfer [LE P] (g : P → ℝ) (x : P) : ℝ :=
  sSup {r : ℝ | ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧
    (∀ y ∈ s, y ≤ x) ∧ r = ∑ y ∈ s, g y}

theorem inverseTransfer_def [LE P] (g : P → ℝ) (x : P) :
    inverseTransfer g x = sSup {r : ℝ | ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧
      (∀ y ∈ s, y ≤ x) ∧ r = ∑ y ∈ s, g y} := (rfl)

end Defs

variable {P : Type*} [PartialOrder P]

/-- At a minimal element the transfer map does not change the value. -/
theorem transfer_of_isMin (f : P → ℝ) {x : P} (hx : IsMin x) : transfer f x = f x := by
  have : {y : P | y < x} = ∅ := eq_empty_of_forall_notMem fun y hy ↦ hx.not_lt hy
  rw [transfer_def, this, image_empty, insert_empty_eq, csSup_singleton, sub_zero]

variable [Finite P] {f g : P → ℝ} {x y : P}

/-- The transfer map is at most the value: `φ(f)(x) ≤ f(x)`. -/
theorem transfer_le (f : P → ℝ) (x : P) : transfer f x ≤ f x := by
  rw [transfer_def, sub_le_self_iff]
  exact le_csSup (toFinite _).bddAbove (mem_insert 0 _)

/-- Below `x`, the transfer map is bounded by differences: `φ(f)(x) ≤ f(x) - f(y)` for `y < x`. -/
theorem transfer_le_sub (f : P → ℝ) (h : y < x) : transfer f x ≤ f x - f y := by
  rw [transfer_def]
  gcongr
  exact le_csSup (toFinite _).bddAbove (mem_insert_of_mem 0 ⟨y, h, rfl⟩)

/-- The maximum in the transfer map is attained: `φ(f)(x)` is `f(x)` or `f(x) - f(y)` for some
`y < x`. -/
theorem transfer_eq_or_exists (f : P → ℝ) (x : P) :
    transfer f x = f x ∨ ∃ y < x, transfer f x = f x - f y := by
  rw [transfer_def]
  rcases (insert_nonempty 0 (f '' {y : P | y < x})).csSup_mem (toFinite _) with h | ⟨y, hy, h⟩
  · exact .inl (by rw [h, sub_zero])
  · exact .inr ⟨y, hy, by rw [← h]⟩

/-- The largest chain sum `ψ(g)(x)` bounds the sum of `g` over every finite chain whose
greatest element is `x`. -/
theorem le_inverseTransfer {s : Finset P} (hs : IsChain (· ≤ ·) (s : Set P)) (hx : x ∈ s)
    (hsx : ∀ y ∈ s, y ≤ x) : ∑ y ∈ s, g y ≤ inverseTransfer g x := by
  have := Fintype.ofFinite P
  refine le_csSup (((finite_range fun t : Finset P ↦ ∑ y ∈ t, g y).subset ?_).bddAbove)
    ⟨s, hx, hs, hsx, rfl⟩
  rintro _ ⟨t, -, -, -, rfl⟩
  exact ⟨t, rfl⟩

/-- The largest chain sum `ψ(g)(x)` is attained by a finite chain whose greatest element is
`x`. -/
theorem exists_inverseTransfer_eq (g : P → ℝ) (x : P) :
    ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧ (∀ y ∈ s, y ≤ x) ∧
      inverseTransfer g x = ∑ y ∈ s, g y := by
  have := Fintype.ofFinite P
  have hne : Set.Nonempty {r : ℝ | ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧
      (∀ y ∈ s, y ≤ x) ∧ r = ∑ y ∈ s, g y} := by
    refine ⟨g x, ?_⟩
    rw [mem_ofPred_eq]
    exact ⟨{x}, Finset.mem_singleton_self x, by simp, by simp, by simp⟩
  refine hne.csSup_mem ((finite_range fun t : Finset P ↦ ∑ y ∈ t, g y).subset ?_)
  rintro _ ⟨t, -, -, -, rfl⟩
  exact ⟨t, rfl⟩

/-- **The transfer map undoes the inverse transfer map**, `φ(ψ(g)) = g`, for every `g`. This
is the recursion `ψ(g)(x) = g(x) + max({0} ∪ {ψ(g)(y) : y < x})`: a chain with greatest element
`x` is `{x}` or a chain with greatest element some `y < x`, with `x` added. -/
theorem transfer_inverseTransfer (g : P → ℝ) : transfer (inverseTransfer g) = g := by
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
      exact (le_inverseTransfer hs' hy fun z hz ↦ hy' hz).trans
        (le_csSup hS (mem_insert_of_mem 0 ⟨y, hyx, rfl⟩))
  · rw [← le_sub_iff_add_le]
    refine csSup_le (insert_nonempty _ _) ?_
    rintro _ (rfl | ⟨y, hyx, rfl⟩)
    · have := le_inverseTransfer (g := g) (s := {x}) (by simp) (Finset.mem_singleton_self x)
        (by simp)
      rw [Finset.sum_singleton] at this
      linarith
    · -- Adding `x` on top of a chain attaining `ψ(g)(y)` gives a chain ending at `x`.
      obtain ⟨s, -, hs, hsy, hψ⟩ := exists_inverseTransfer_eq g y
      have hxs : x ∉ s := fun h ↦ (hsy x h).not_gt hyx
      have := le_inverseTransfer (g := g) (s := insert x s)
        (by rw [Finset.coe_insert]; exact hs.insert fun b hb _ ↦ .inr ((hsy b hb).trans hyx.le))
        (Finset.mem_insert_self x s)
        ((Finset.forall_mem_insert _ _ _).2 ⟨le_rfl, fun b hb ↦ (hsy b hb).trans hyx.le⟩)
      rw [Finset.sum_insert hxs] at this
      linarith

/-- The transfer map is injective: `f(x)` is recovered from `φ(f)(x)` and the values of `f`
below `x`, by well-founded induction. -/
theorem transfer_injective : Function.Injective (transfer : (P → ℝ) → P → ℝ) := by
  intro f₁ f₂ h
  funext x
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    have hx := congr_fun h x
    rw [transfer_def, transfer_def, image_congr fun y hy ↦ ih y hy] at hx
    linarith

/-- **The inverse transfer map undoes the transfer map**, `ψ(φ(f)) = f`, for every `f`. -/
theorem inverseTransfer_transfer (f : P → ℝ) : inverseTransfer (transfer f) = f :=
  transfer_injective (transfer_inverseTransfer _)

/-- At a minimal element the inverse transfer map does not change the value. -/
theorem inverseTransfer_of_isMin (g : P → ℝ) (hx : IsMin x) : inverseTransfer g x = g x := by
  conv_rhs => rw [← transfer_inverseTransfer g]
  rw [transfer_of_isMin _ hx]

/-- **The transfer map sends the order polytope into the chain polytope.** -/
theorem transfer_mem (f : P → ℝ) (hf : f ∈ orderPolytope) : transfer f ∈ chainPolytope := by
  rw [mem_orderPolytope_iff] at hf
  rw [mem_chainPolytope_iff]
  refine ⟨fun x ↦ ?_, fun s hs ↦ ?_⟩
  · rcases transfer_eq_or_exists f x with h | ⟨y, hy, h⟩
    · exact h ▸ (hf.1 x).1
    · exact h ▸ sub_nonneg.2 (hf.2 hy.le)
  · rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    -- A chain sum of `φ(f)` is at most `ψ(φ(f)) = f` at the greatest element of the chain.
    obtain ⟨x, hx, hx'⟩ := hs.exists_isGreatest s.finite_toSet hne
    calc ∑ y ∈ s, transfer f y ≤ inverseTransfer (transfer f) x :=
          le_inverseTransfer hs hx fun y hy ↦ hx' hy
      _ = f x := by rw [inverseTransfer_transfer]
      _ ≤ 1 := (hf.1 x).2

/-- **The inverse transfer map sends the chain polytope into the order polytope.** -/
theorem inverseTransfer_mem (g : P → ℝ) (hg : g ∈ chainPolytope) :
    inverseTransfer g ∈ orderPolytope := by
  have hφ := transfer_inverseTransfer g
  rw [mem_chainPolytope_iff] at hg
  rw [mem_orderPolytope_iff]
  refine ⟨fun x ↦ ⟨?_, ?_⟩, fun y x hyx ↦ ?_⟩
  · have := transfer_le (inverseTransfer g) x
    rw [hφ] at this
    exact (hg.1 x).trans this
  · obtain ⟨s, -, hs, -, h⟩ := exists_inverseTransfer_eq g x
    exact h ▸ hg.2 s hs
  · rcases hyx.lt_or_eq with hyx | rfl
    · have := transfer_le_sub (inverseTransfer g) hyx
      rw [hφ] at this
      linarith [hg.1 x]
    · exact le_rfl

/-- **The transfer map preserves integral dilates**: for every `m : ℕ`, `m • f` has integral
coordinates if and only if `m • φ(f)` does. -/
theorem transfer_integral (m : ℕ) (f : P → ℝ) :
    (∀ x, ∃ z : ℤ, (m : ℝ) * f x = z) ↔ (∀ x, ∃ z : ℤ, (m : ℝ) * transfer f x = z) := by
  refine ⟨fun hf x ↦ ?_, fun hg x ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hf x
    rcases transfer_eq_or_exists f x with h | ⟨y, -, h⟩
    · exact ⟨a, by rw [h, ha]⟩
    · obtain ⟨b, hb⟩ := hf y
      exact ⟨a - b, by rw [h, mul_sub, ha, hb, Int.cast_sub]⟩
  · -- `f(x) = ψ(φ(f))(x)` is a sum of coordinates of `φ(f)`.
    obtain ⟨s, -, -, -, h⟩ := exists_inverseTransfer_eq (transfer f) x
    rw [inverseTransfer_transfer] at h
    choose z hz using hg
    refine ⟨∑ y ∈ s, z y, ?_⟩
    rw [h, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun y _ ↦ hz y

/-- **The inverse transfer map preserves integral dilates**: for every `m : ℕ`, `m • g` has
integral coordinates if and only if `m • ψ(g)` does. -/
theorem inverseTransfer_integral (m : ℕ) (g : P → ℝ) :
    (∀ x, ∃ z : ℤ, (m : ℝ) * g x = z) ↔
      (∀ x, ∃ z : ℤ, (m : ℝ) * inverseTransfer g x = z) := by
  conv_lhs => rw [← transfer_inverseTransfer g]
  exact (transfer_integral m _).symm

end TauCeti
