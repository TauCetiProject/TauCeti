/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Atoms
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Combinatorics.PosetPolytope.Basic
public import TauCeti.Order.Antichain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Pointwise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Order.Chain
import TauCeti.Order.Interval.Set.Basic
import TauCeti.Topology.Order.Lattice

/-!
# Stanley's transfer map between the order and chain polytopes

For a partial order `P`, Stanley's *transfer map* sends `f : P → ℝ` to
`TauCeti.transfer f`, whose value at `x` is `f x` minus the supremum of `0` and the values `f y` at
the elements `y < x`. This definition needs only the relation `<`. The inverse
`TauCeti.inverseTransfer` sends `g` to the function whose value at `x` is the supremum of the sums
of `g` over the finite chains whose greatest element is `x`.
When `P` is finite both suprema are maxima; in general they are taken in the conditionally
complete lattice `ℝ`, so they are the junk value `0` when the values are unbounded above.

The value `0` in the definition of `transfer` is essential: it makes `transfer f x = f x` at a
minimal element `x`, where the set of values below `x` is empty.

## Main results

For any relation `<` on `P`:

* `TauCeti.transfer_le`: `transfer f x ≤ f x`.
* `TauCeti.transfer_smul`: `transfer (c • f) = c • transfer f` for `0 ≤ c`.
* `TauCeti.transfer_injective`: the transfer map is injective when `<` is well-founded.
* `TauCeti.transfer_le_sub_of_bddAbove`: `transfer f x ≤ f x - f y` for `y < x`, when `f` is
  bounded above below `x`; `TauCeti.transfer_le_sub` is the form for finite `P`.
* `TauCeti.transfer_eq_or_exists_of_finite`: `transfer f x` is `f x` or `f x - f y` for some
  `y < x`, when the values of `f` below `x` form a finite set; `TauCeti.transfer_eq_or_exists` is
  the form for finite `P`.
* `TauCeti.transfer_integral`: for finite `P` with a well-founded `<` and every real `m`, the
  function `x ↦ m * f x` takes integer values if and only if `x ↦ m * transfer f x` does.

* `TauCeti.continuous_posetTransfer`: for finite `P` the transfer map is continuous.

For a preorder `P`:

* `TauCeti.transfer_eq_self_of_isAntichain`: transfer is the identity when `P` is an antichain.
* `TauCeti.transfer_apply_of_forall_eq_or_eq`: on a two-element chain `x < y`, transfer is
  `(f x, f y - f x)`, once the value at `x` is nonnegative.

For any partial order `P`:

* `TauCeti.inverseTransfer_apply_of_isMin`: at a minimal element `x`,
  `inverseTransfer g x = g x`.
* `TauCeti.inverseTransfer_apply_of_Iio_eq_singleton`: if `x` is the only strict predecessor of
  `y` and `0 ≤ g x`, then `inverseTransfer g y = g x + g y`.
* `TauCeti.inverseTransfer_eq_self_of_isAntichain`: the inverse transfer is the identity when
  `P` is an antichain.
* `TauCeti.inverseTransfer_apply_of_forall_eq_or_eq`: on a two-element chain `x < y`, the inverse
  transfer is partial summation, once the value at `x` is nonnegative.

For a finite partial order `P`:

* `TauCeti.inverseTransfer_eq_add`: the recursion
  `inverseTransfer g x = g x + max (0, max_{y < x} inverseTransfer g y)`.
* `TauCeti.transfer_inverseTransfer`, `TauCeti.inverseTransfer_transfer`: the two maps are
  mutually inverse on all of `P → ℝ`; `TauCeti.transferEquiv` packages them as an equivalence.
* `TauCeti.transfer_mem_chainPolytope`, `TauCeti.inverseTransfer_mem_orderPolytope`: the maps
  send the order polytope into the chain polytope and back; these two hold for every partial
  order. Hence `TauCeti.image_transfer_orderPolytope`: transfer maps the order polytope onto the
  chain polytope.
* `TauCeti.inverseTransfer_integral`: for every real `m`, the function `x ↦ m * g x` takes
  integer values if and only if `x ↦ m * inverseTransfer g x` does; with
  `TauCeti.transfer_integral`, the transfer map matches the lattice points of the dilates of the
  two polytopes.
* `TauCeti.continuous_inverseTransfer`: the inverse transfer map is continuous.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23,
  Definition 3.1 and Theorem 3.2.
-/

public section

namespace TauCeti

open Finset

variable {P : Type*}

section LT

variable [LT P]

/-- Stanley's *transfer map*: `transfer f x` is `f x` minus the supremum of `0` and the values of
`f` strictly below `x`. This supremum is the largest such value when `P` is finite, and the junk
value `0` when the values are unbounded above. -/
noncomputable def transfer (f : P → ℝ) (x : P) : ℝ :=
  f x - sSup (insert 0 (f '' {y | y < x}))

theorem transfer_apply (f : P → ℝ) (x : P) :
    transfer f x = f x - sSup (insert 0 (f '' {y | y < x})) :=
  (rfl)

/-- The transfer map is at most the value: `transfer f x ≤ f x`. -/
theorem transfer_le (f : P → ℝ) (x : P) : transfer f x ≤ f x := by
  rw [transfer_apply, sub_le_self_iff]
  exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩

open scoped Pointwise in
/-- The transfer map commutes with scaling by a nonnegative real number. -/
theorem transfer_smul {c : ℝ} (hc : 0 ≤ c) (f : P → ℝ) :
    transfer (c • f) = c • transfer f := by
  funext x
  have hset : insert 0 ((c • f) '' {y | y < x}) = c • insert 0 (f '' {y | y < x}) := by
    rw [Set.smul_set_insert, smul_zero, ← Set.image_smul, Set.image_image]
    rfl
  rw [Pi.smul_apply, transfer_apply, transfer_apply, hset, Real.sSup_smul_of_nonneg hc, smul_sub,
    Pi.smul_apply]

/-- The transfer map is injective when `<` is well-founded: `f x` is recovered from
`transfer f x` and the values of `f` below `x`, by well-founded induction. For finite `P` this is
also the injectivity of `TauCeti.transferEquiv`. -/
theorem transfer_injective [WellFoundedLT P] :
    Function.Injective (transfer : (P → ℝ) → P → ℝ) := by
  intro f₁ f₂ h
  funext x
  induction x using WellFoundedLT.induction with
  | _ x ih =>
  have hx := congr_fun h x
  rwa [transfer_apply, transfer_apply, Set.image_congr fun y hy ↦ ih y hy, sub_left_inj] at hx

/-- Below `x`, the transfer map is bounded by differences: if the values of `f` below `x` are
bounded above, then `transfer f x ≤ f x - f y` for `y < x`. -/
theorem transfer_le_sub_of_bddAbove {f : P → ℝ} {x y : P} (hf : BddAbove (f '' {y | y < x}))
    (h : y < x) : transfer f x ≤ f x - f y := by
  rw [transfer_apply]
  gcongr
  exact le_csSup (hf.insert 0) (Set.mem_insert_of_mem 0 ⟨y, h, rfl⟩)

/-- For finite `P`, the transfer map is bounded by differences: `transfer f x ≤ f x - f y` for
`y < x`. -/
theorem transfer_le_sub [Finite P] (f : P → ℝ) {x y : P} (h : y < x) :
    transfer f x ≤ f x - f y :=
  transfer_le_sub_of_bddAbove (Set.toFinite _).bddAbove h

/-- When the values of `f` below `x` form a finite set, the maximum in the transfer map is
attained: `transfer f x` is `f x` or `f x - f y` for some `y < x`. -/
theorem transfer_eq_or_exists_of_finite {f : P → ℝ} {x : P} (hf : (f '' {y | y < x}).Finite) :
    transfer f x = f x ∨ ∃ y < x, transfer f x = f x - f y := by
  rw [transfer_apply]
  rcases (Set.insert_nonempty 0 (f '' {y | y < x})).csSup_mem (hf.insert 0) with h | ⟨y, hy, h⟩
  · exact .inl (by rw [h, sub_zero])
  · exact .inr ⟨y, hy, by rw [← h]⟩

/-- For finite `P`, the maximum in the transfer map is attained: `transfer f x` is `f x` or
`f x - f y` for some `y < x`. -/
theorem transfer_eq_or_exists [Finite P] (f : P → ℝ) (x : P) :
    transfer f x = f x ∨ ∃ y < x, transfer f x = f x - f y :=
  transfer_eq_or_exists_of_finite (Set.toFinite _)

/-- For every real `m`, the function `x ↦ m * f x` takes integer values if and only if
`x ↦ m * transfer f x` does, for finite `P` with a well-founded `<`. Together with
`TauCeti.image_transfer_orderPolytope`, for a natural number `m` this matches the lattice points of
the `m`-th dilates of the two polytopes. -/
theorem transfer_integral [Finite P] [WellFoundedLT P] (m : ℝ) (f : P → ℝ) :
    (∀ x, ∃ z : ℤ, m * f x = z) ↔ ∀ x, ∃ z : ℤ, m * transfer f x = z := by
  constructor
  · intro h x
    obtain ⟨a, ha⟩ := h x
    rcases transfer_eq_or_exists f x with h0 | ⟨y, -, hy⟩
    · exact ⟨a, by rw [h0, ha]⟩
    · obtain ⟨b, hb⟩ := h y
      exact ⟨a - b, by rw [hy, mul_sub, ha, hb, Int.cast_sub]⟩
  · intro h x
    induction x using WellFoundedLT.induction with
    | _ x ih =>
    obtain ⟨a, ha⟩ := h x
    rcases transfer_eq_or_exists f x with h0 | ⟨y, hyx, hy⟩
    · exact ⟨a, by rw [← h0, ha]⟩
    · obtain ⟨b, hb⟩ := ih y hyx
      rw [hy, mul_sub, sub_eq_iff_eq_add] at ha
      exact ⟨a + b, by rw [ha, hb, Int.cast_add]⟩

/-- The transfer map of a finite type is continuous. -/
@[fun_prop]
theorem continuous_posetTransfer [Finite P] : Continuous (transfer : (P → ℝ) → P → ℝ) :=
  continuous_pi fun x ↦ by
    simp_rw [transfer_apply, Set.image_eq_range, ← Option.range_elim]
    exact (continuous_apply x).sub (continuous_ciSup_of_finite (Option.forall.2
      ⟨continuous_const, fun y ↦ continuous_apply y.val⟩))

end LT

/-- At a minimal element the transfer map does not change the value. -/
theorem transfer_apply_of_isMin [Preorder P] (f : P → ℝ) {x : P} (hx : IsMin x) :
    transfer f x = f x := by
  simp [transfer_apply, Set.Iio_def, hx.Iio_eq]

/-- **On an antichain, Stanley's transfer map is the identity.** Every element is minimal, so
the supremum subtracted at each coordinate is zero. -/
@[simp]
theorem transfer_eq_self_of_isAntichain [Preorder P]
    (hP : IsAntichain (· ≤ ·) (Set.univ : Set P)) (f : P → ℝ) : transfer f = f :=
  funext fun _ ↦ transfer_apply_of_isMin f hP.isMin

/-- **Transfer at an element with a single strict predecessor.** If `x` is the only element
strictly below `y` and `0 ≤ f x`, then transfer replaces the value at `y` by `f y - f x`. -/
theorem transfer_apply_of_Iio_eq_singleton [Preorder P] {x y : P} (h : Set.Iio y = {x})
    (f : P → ℝ) (hx : 0 ≤ f x) : transfer f y = f y - f x := by
  rw [transfer_apply, Set.Iio_def, h, Set.image_singleton, sSup_pair, sup_eq_right.2 hx]

/-- **Transfer on a two-element chain.** If `x < y` are the only elements of `P` and `0 ≤ f x`,
then transfer leaves the value at `x` unchanged and replaces the value at `y` by `f y - f x`.
The nonnegativity hypothesis is needed: if `f x < 0`, the zero endpoint in the definition of
transfer gives `transfer f y = f y`. -/
theorem transfer_apply_of_forall_eq_or_eq [Preorder P] {x y : P} (hxy : x < y)
    (hP : ∀ z, z = x ∨ z = y) (f : P → ℝ) (hx : 0 ≤ f x) :
    transfer f x = f x ∧ transfer f y = f y - f x :=
  ⟨transfer_apply_of_isMin f (isMin_of_forall_eq_or_eq hxy hP),
    transfer_apply_of_Iio_eq_singleton (Set.Iio_eq_singleton_of_forall_eq_or_eq hxy hP) f hx⟩

/-- **Stanley's cover formula.** For a monotone function, transfer subtracts the supremum of
zero and the values at the lower covers. This also works on infinite orders in which every
strict predecessor lies below a lower cover. -/
theorem _root_.Monotone.transfer_apply_eq_sub_sSup_covBy [Preorder P] [IsStronglyCoatomic P]
    {f : P → ℝ} (hf : Monotone f) (x : P) :
    transfer f x = f x - sSup (insert 0 (f '' {y | y ⋖ x})) := by
  rw [transfer_apply]
  congr 1
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro _ (rfl | ⟨z, hz, rfl⟩)
    · exact ⟨0, Set.mem_insert _ _, le_rfl⟩
    obtain ⟨y, hzy, hyx⟩ := exists_le_covBy_of_lt hz
    exact ⟨f y, Set.mem_insert_of_mem _ ⟨y, hyx, rfl⟩, hf hzy⟩
  · exact fun r hr ↦
      ⟨r, Set.insert_subset_insert (Set.image_mono fun _ h ↦ CovBy.lt h) hr, le_rfl⟩

variable [PartialOrder P]

/-- The sums of `g` over the finite chains whose greatest element is `x`. -/
private def chainSums (g : P → ℝ) (x : P) : Set ℝ :=
  {r | ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧ (∀ y ∈ s, y ≤ x) ∧
    ∑ y ∈ s, g y = r}

private theorem mem_chainSums {g : P → ℝ} {x : P} {r : ℝ} :
    r ∈ chainSums g x ↔ ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧
      (∀ y ∈ s, y ≤ x) ∧ ∑ y ∈ s, g y = r :=
  Iff.rfl

/-- The inverse of Stanley's transfer map: `inverseTransfer g x` is the supremum of the sums of
`g` over the finite chains whose greatest element is `x`. When `P` is finite this supremum is
attained (`TauCeti.exists_sum_eq_inverseTransfer`); in general it is the junk value `0` when the
sums are unbounded above. -/
noncomputable def inverseTransfer (g : P → ℝ) (x : P) : ℝ :=
  sSup (chainSums g x)

theorem inverseTransfer_apply (g : P → ℝ) (x : P) :
    inverseTransfer g x = sSup {r | ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧
      (∀ y ∈ s, y ≤ x) ∧ ∑ y ∈ s, g y = r} :=
  (rfl)

/-- A sum of `transfer f` over a finite chain is at most every nonnegative upper bound of `f` on
the chain, as long as `f` is bounded above below every element: the sum telescopes. -/
private theorem sum_transfer_le {f : P → ℝ} (hf : ∀ x, BddAbove (f '' Set.Iio x))
    {s : Finset P} (hs : IsChain (· ≤ ·) (s : Set P)) {c : ℝ} (hc : 0 ≤ c)
    (hfc : ∀ y ∈ s, f y ≤ c) : ∑ y ∈ s, transfer f y ≤ c := by
  classical
  induction s using Finset.strongInduction generalizing c with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using hc
  -- Split off the greatest element `a` of the chain; the rest of the chain lies below `a`.
  obtain ⟨a, has, ha⟩ := hs.exists_isGreatest s.finite_toSet (coe_nonempty.mpr hne)
  have hbdd := (hf a).insert 0
  have hlt : ∀ y ∈ s.erase a, y < a := fun y hy ↦
    lt_of_le_of_ne (ha (mem_of_mem_erase hy)) (ne_of_mem_erase hy)
  have hrest : ∑ y ∈ s.erase a, transfer f y ≤ sSup (insert 0 (f '' Set.Iio a)) :=
    ih _ (erase_ssubset has) (hs.mono (coe_subset.mpr (erase_subset a s)))
      (le_csSup hbdd (Set.mem_insert 0 _))
      fun y hy ↦ le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨y, hlt y hy, rfl⟩)
  rw [← add_sum_erase s _ has, transfer_apply, Set.Iio_def]
  linarith [hfc a has]

/-- Transfer sends the order polytope into the chain polytope. -/
theorem transfer_mem_chainPolytope {f : P → ℝ} (hf : f ∈ orderPolytope P) :
    transfer f ∈ chainPolytope P := by
  obtain ⟨hf01, hfmono⟩ := mem_orderPolytope.1 hf
  have hbdd : ∀ x, BddAbove (f '' Set.Iio x) := fun x ↦
    ⟨1, by rintro _ ⟨y, -, rfl⟩; exact (hf01 y).2⟩
  refine mem_chainPolytope.2
    ⟨fun x ↦ ?_, fun s hs ↦ sum_transfer_le hbdd hs zero_le_one fun y _ ↦ (hf01 y).2⟩
  rw [transfer_apply, sub_nonneg]
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro _ (rfl | ⟨y, hy, rfl⟩)
  exacts [(hf01 x).1, hfmono hy.le]

/-- Every element `x` is the greatest element of the chain `{x}`, so the set of chain sums whose
supremum defines `inverseTransfer g x` is nonempty. -/
private theorem nonempty_chainSums (g : P → ℝ) (x : P) : (chainSums g x).Nonempty :=
  ⟨g x, mem_chainSums.2 ⟨{x}, mem_singleton_self x, by simp, by simp, sum_singleton g x⟩⟩

/-- A chain lying below `x` extends by `x` to a chain whose greatest element is `x`. -/
private theorem isChain_insert_of_forall_le [DecidableEq P] {s : Finset P} {x : P}
    (hs : IsChain (· ≤ ·) (s : Set P)) (hsx : ∀ y ∈ s, y ≤ x) :
    IsChain (· ≤ ·) ((insert x s : Finset P) : Set P) ∧ ∀ y ∈ insert x s, y ≤ x := by
  refine ⟨?_, by simpa using hsx⟩
  rw [coe_insert]
  exact hs.insert fun y hy _ ↦ Or.inr (hsx y hy)

/-- Inverse transfer sends the chain polytope into the order polytope. -/
theorem inverseTransfer_mem_orderPolytope {g : P → ℝ} (hg : g ∈ chainPolytope P) :
    inverseTransfer g ∈ orderPolytope P := by
  obtain ⟨hg0, hg1⟩ := mem_chainPolytope.1 hg
  have hbdd (x : P) : BddAbove (chainSums g x) :=
    ⟨1, by rintro _ ⟨s, -, hs, -, rfl⟩; exact hg1 s hs⟩
  refine mem_orderPolytope.2 ⟨fun x ↦ ⟨?_, csSup_le (nonempty_chainSums g x) ?_⟩,
    fun x x' hxx' ↦ csSup_le (nonempty_chainSums g x) ?_⟩
  · exact (hg0 x).trans (le_csSup (hbdd x) (mem_chainSums.2 ⟨{x}, mem_singleton_self x,
      by simp, by simp, sum_singleton g x⟩))
  · rintro _ ⟨s, -, hs, -, rfl⟩
    exact hg1 s hs
  -- A chain ending at `x` extends to a chain ending at `x'` with no smaller sum.
  rintro _ ⟨s, -, hs, hsx, rfl⟩
  classical
  obtain ⟨hs', hsx'⟩ := isChain_insert_of_forall_le hs fun y hy ↦ (hsx y hy).trans hxx'
  exact le_csSup_of_le (hbdd x') (mem_chainSums.2 ⟨insert x' s, mem_insert_self x' s, hs', hsx',
    rfl⟩) (sum_le_sum_of_subset_of_nonneg (subset_insert x' s) fun y _ _ ↦ hg0 y)

/-- At a minimal element the inverse transfer map does not change the value. -/
theorem inverseTransfer_apply_of_isMin (g : P → ℝ) {x : P} (hx : IsMin x) :
    inverseTransfer g x = g x := by
  have hsums : chainSums g x = {g x} := by
    refine (nonempty_chainSums g x).subset_singleton_iff.1 ?_
    rintro _ ⟨t, hxt, -, htx, rfl⟩
    have ht : t = {x} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hxt, fun y hy ↦ hx.eq_of_le (htx y hy)⟩
    simp [ht]
  rw [inverseTransfer, hsums, csSup_singleton]

section Finite

variable [Finite P]

private theorem finite_chainSums (g : P → ℝ) (x : P) : (chainSums g x).Finite := by
  have : Finite (Finset P) := Finite.of_injective _ coe_injective
  refine (Set.finite_range fun s : Finset P ↦ ∑ y ∈ s, g y).subset ?_
  rintro _ ⟨s, -, -, -, rfl⟩
  exact ⟨s, rfl⟩

/-- The sum of `g` over a chain whose greatest element is `x` is at most `inverseTransfer g x`. -/
theorem sum_le_inverseTransfer {g : P → ℝ} {x : P} {s : Finset P} (hxs : x ∈ s)
    (hs : IsChain (· ≤ ·) (s : Set P)) (hsx : ∀ y ∈ s, y ≤ x) :
    ∑ y ∈ s, g y ≤ inverseTransfer g x :=
  le_csSup (finite_chainSums g x).bddAbove (mem_chainSums.2 ⟨s, hxs, hs, hsx, rfl⟩)

/-- The value `inverseTransfer g x` is attained as the sum of `g` over a chain whose greatest
element is `x`. -/
theorem exists_sum_eq_inverseTransfer (g : P → ℝ) (x : P) :
    ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧ (∀ y ∈ s, y ≤ x) ∧
      ∑ y ∈ s, g y = inverseTransfer g x :=
  mem_chainSums.1 ((nonempty_chainSums g x).csSup_mem (finite_chainSums g x))

/-- The recursion for the inverse transfer map: a chain ending at `x` is `x` together with
either nothing or a chain ending at some `y < x`. -/
theorem inverseTransfer_eq_add (g : P → ℝ) (x : P) :
    inverseTransfer g x = g x + sSup (insert 0 (inverseTransfer g '' Set.Iio x)) := by
  classical
  have hbdd : BddAbove (insert 0 (inverseTransfer g '' Set.Iio x)) :=
    (Set.toFinite _).bddAbove
  apply le_antisymm
  · obtain ⟨s, hxs, hs, hsx, hsum⟩ := exists_sum_eq_inverseTransfer g x
    rw [← hsum, ← add_sum_erase s g hxs, add_le_add_iff_left]
    rcases (s.erase x).eq_empty_or_nonempty with he | hne
    · rw [he, sum_empty]
      exact le_csSup hbdd (Set.mem_insert 0 _)
    -- The rest of the chain is a chain ending at its greatest element `y < x`.
    have hs' : IsChain (· ≤ ·) ((s.erase x : Finset P) : Set P) :=
      hs.mono (coe_subset.mpr (erase_subset x s))
    obtain ⟨y, hy, hymax⟩ := hs'.exists_isGreatest (s.erase x).finite_toSet
      (coe_nonempty.mpr hne)
    have hyx : y < x := lt_of_le_of_ne (hsx y (mem_of_mem_erase hy)) (ne_of_mem_erase hy)
    exact (sum_le_inverseTransfer hy hs' fun z hz ↦ hymax hz).trans
      (le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨y, hyx, rfl⟩))
  · rw [← le_sub_iff_add_le', csSup_le_iff hbdd (Set.insert_nonempty 0 _)]
    rintro _ (rfl | ⟨y, hyx, rfl⟩)
    · simpa using sum_le_inverseTransfer (g := g) (mem_singleton_self x) (by simp) (by simp)
    -- A chain ending at `y < x` extends by `x` to a chain ending at `x`.
    obtain ⟨s, -, hs, hsy, hsum⟩ := exists_sum_eq_inverseTransfer g y
    have hxs : x ∉ s := fun h ↦ (hsy x h).not_gt hyx
    obtain ⟨hs', hsx'⟩ := isChain_insert_of_forall_le hs fun z hz ↦ (hsy z hz).trans hyx.le
    rw [le_sub_iff_add_le, ← hsum, add_comm, ← sum_insert hxs]
    exact sum_le_inverseTransfer (mem_insert_self x s) hs' hsx'

/-- Transfer undoes inverse transfer, on all of `P → ℝ`. -/
@[simp]
theorem transfer_inverseTransfer (g : P → ℝ) : transfer (inverseTransfer g) = g := by
  funext x
  rw [transfer_apply, Set.Iio_def, inverseTransfer_eq_add g x, add_sub_cancel_right]

/-- Inverse transfer undoes transfer, on all of `P → ℝ`. -/
@[simp]
theorem inverseTransfer_transfer (f : P → ℝ) : inverseTransfer (transfer f) = f :=
  transfer_injective (transfer_inverseTransfer (transfer f))

/-- The inverse transfer map commutes with scaling by a nonnegative real number. -/
theorem inverseTransfer_smul {c : ℝ} (hc : 0 ≤ c) (g : P → ℝ) :
    inverseTransfer (c • g) = c • inverseTransfer g :=
  transfer_injective (by simp [transfer_smul hc])

/-- Stanley's transfer map as a self-equivalence of `P → ℝ`. -/
noncomputable def transferEquiv : (P → ℝ) ≃ (P → ℝ) where
  toFun := transfer
  invFun := inverseTransfer
  left_inv := inverseTransfer_transfer
  right_inv := transfer_inverseTransfer

@[simp]
theorem coe_transferEquiv : ⇑(transferEquiv : (P → ℝ) ≃ (P → ℝ)) = transfer :=
  (rfl)

@[simp]
theorem coe_transferEquiv_symm :
    ⇑(transferEquiv : (P → ℝ) ≃ (P → ℝ)).symm = inverseTransfer :=
  (rfl)

/-- A function lies in the order polytope exactly when its transfer lies in the chain polytope. -/
theorem transfer_mem_chainPolytope_iff {f : P → ℝ} :
    transfer f ∈ chainPolytope P ↔ f ∈ orderPolytope P :=
  ⟨fun h ↦ inverseTransfer_transfer f ▸ inverseTransfer_mem_orderPolytope h,
    transfer_mem_chainPolytope⟩

/-- A function lies in the chain polytope exactly when its inverse transfer lies in the order
polytope. -/
theorem inverseTransfer_mem_orderPolytope_iff {g : P → ℝ} :
    inverseTransfer g ∈ orderPolytope P ↔ g ∈ chainPolytope P :=
  ⟨fun h ↦ transfer_inverseTransfer g ▸ transfer_mem_chainPolytope h,
    inverseTransfer_mem_orderPolytope⟩

/-- Transfer maps the order polytope onto the chain polytope. -/
theorem image_transfer_orderPolytope : transfer '' orderPolytope P = chainPolytope P :=
  Set.ext fun g ↦ ⟨by rintro ⟨f, hf, rfl⟩; exact transfer_mem_chainPolytope hf,
    fun hg ↦ ⟨_, inverseTransfer_mem_orderPolytope hg, transfer_inverseTransfer g⟩⟩

/-- Inverse transfer maps the chain polytope onto the order polytope. -/
theorem image_inverseTransfer_chainPolytope :
    inverseTransfer '' chainPolytope P = orderPolytope P :=
  Set.ext fun f ↦ ⟨by rintro ⟨g, hg, rfl⟩; exact inverseTransfer_mem_orderPolytope hg,
    fun hf ↦ ⟨_, transfer_mem_chainPolytope hf, inverseTransfer_transfer f⟩⟩

/-- For every real `m`, the function `x ↦ m * g x` takes integer values if and only if
`x ↦ m * inverseTransfer g x` does. -/
theorem inverseTransfer_integral (m : ℝ) (g : P → ℝ) :
    (∀ x, ∃ z : ℤ, m * g x = z) ↔ ∀ x, ∃ z : ℤ, m * inverseTransfer g x = z := by
  conv_lhs => rw [← transfer_inverseTransfer g]
  exact (transfer_integral m (inverseTransfer g)).symm

/-- The inverse transfer map of a finite partial order is continuous. -/
@[fun_prop]
theorem continuous_inverseTransfer : Continuous (inverseTransfer : (P → ℝ) → P → ℝ) :=
  continuous_pi fun x ↦ by
    induction x using WellFoundedLT.induction with
    | _ x ih =>
    simp_rw [inverseTransfer_eq_add _ x, Set.image_eq_range, ← Option.range_elim]
    exact (continuous_apply x).add (continuous_ciSup_of_finite (Option.forall.2
      ⟨continuous_const, fun y ↦ ih y.val y.property⟩))

end Finite

/-- **On an antichain, the inverse transfer map is the identity.** The only chain whose greatest
element is `x` is `{x}`. -/
@[simp]
theorem inverseTransfer_eq_self_of_isAntichain (hP : IsAntichain (· ≤ ·) (Set.univ : Set P))
    (g : P → ℝ) : inverseTransfer g = g :=
  funext fun _ ↦ inverseTransfer_apply_of_isMin g hP.isMin

/-- **Inverse transfer at an element with a single strict predecessor.** If `x` is the only
element strictly below `y` and `0 ≤ g x`, then inverse transfer replaces the value at `y` by
`g x + g y`. -/
theorem inverseTransfer_apply_of_Iio_eq_singleton {x y : P} (h : Set.Iio y = {x}) (g : P → ℝ)
    (hx : 0 ≤ g x) : inverseTransfer g y = g x + g y := by
  classical
  have hxy : x < y := by rw [← Set.mem_Iio, h]; exact Set.mem_singleton x
  have hsums : chainSums g y = {g y, g x + g y} := by
    ext r
    constructor
    · rintro ⟨s, hys, -, hsy, rfl⟩
      have hsub : s ⊆ {x, y} := by
        intro z hz
        by_cases hzy : z = y
        · simp [hzy]
        · have hz' : z ∈ Set.Iio y := (hsy z hz).lt_of_ne hzy
          rw [h, Set.mem_singleton_iff] at hz'
          simp [hz']
      by_cases hxs : x ∈ s
      · have hs : s = {x, y} := by
          refine Finset.Subset.antisymm hsub ?_
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz
          · exact hxs
          · rw [Finset.mem_singleton.1 hz]; exact hys
        right
        rw [hs, Finset.sum_pair hxy.ne]
        exact Set.mem_singleton _
      · have hs : s = {y} := by
          refine Finset.eq_singleton_iff_unique_mem.2 ⟨hys, fun z hz ↦ ?_⟩
          rcases Finset.mem_insert.1 (hsub hz) with rfl | hz'
          · exact (hxs hz).elim
          · exact Finset.mem_singleton.1 hz'
        left
        simp [hs]
    · rintro (rfl | rfl)
      · exact ⟨{y}, Finset.mem_singleton_self y, by simp, by simp, Finset.sum_singleton g y⟩
      · refine ⟨{x, y}, by simp, ?_, ?_, Finset.sum_pair hxy.ne⟩
        · have hs := isChain_insert_of_forall_le (s := ({x} : Finset P)) (x := y)
            (by simp) (by simpa using hxy.le)
          have he : ({x, y} : Finset P) = insert y {x} := Finset.pair_comm x y
          rw [he]
          exact hs.1
        · intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz
          · exact hxy.le
          · rw [Finset.mem_singleton.1 hz]
  rw [inverseTransfer, hsums, sSup_pair, sup_eq_right.2 (by linarith : g y ≤ g x + g y)]

/-- **Inverse transfer on a two-element chain.** If `x < y` are the only elements of `P` and
`0 ≤ g x`, then inverse transfer leaves the value at `x` unchanged and replaces the value at `y`
by `g x + g y`. -/
theorem inverseTransfer_apply_of_forall_eq_or_eq {x y : P} (hxy : x < y)
    (hP : ∀ z, z = x ∨ z = y) (g : P → ℝ) (hx : 0 ≤ g x) :
    inverseTransfer g x = g x ∧ inverseTransfer g y = g x + g y := by
  exact ⟨inverseTransfer_apply_of_isMin g (isMin_of_forall_eq_or_eq hxy hP),
    inverseTransfer_apply_of_Iio_eq_singleton
      (Set.Iio_eq_singleton_of_forall_eq_or_eq hxy hP) g hx⟩

end TauCeti
