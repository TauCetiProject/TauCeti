/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Regrouping a finite sum by the fibres of a map

A sum (or product) over a finite type can be taken fibrewise along any map out of it: sum over
the values the map actually takes, and within each value over the indices sent there.

Mathlib's `Fintype.sum_fiberwise` says this with the outer sum ranging over the whole codomain,
which needs the codomain finite. The version here indexes the outer sum by the *image* instead,
so it applies to a map into an arbitrary type — the situation whenever the codomain is a
quotient or a subtype with no finiteness available.

Regrouping along the coordinate projections of a finite dependent product turns a sum whose
summand is weighted by a sum of coordinate functions into a sum of one-coordinate sums against
the fibrewise masses; this is the algebraic core of multi-marginal linear programming.

Fibres over values the map does not take are empty, so a property holding at `0` (or `1`) and
for the fibre sums over the range holds for the fibre sum over every value of the codomain.

## Main results

* `TauCeti.prod_eq_prod_image_fiber`, `TauCeti.sum_eq_sum_image_fiber`: `∏ i, F i` is the
  product, over the values `g` takes, of the products of `F` over the fibres of `g`.
* `Equiv.prod_fiber_eq`, `Equiv.sum_fiber_eq`: taking a product or sum over a fibre of an
  equivalence selects its unique term.
* `TauCeti.prod_fiberwise_apply`, `TauCeti.sum_fiberwise_apply`: multiplying (summing) `F i j`
  over each `j` and then over the fibre of `g` above `j` is multiplying (summing) `F i (g i)` over
  all `i`.
* `TauCeti.prod_pow_card_filter_eq_prod_comp`, `TauCeti.sum_card_filter_nsmul_eq_sum_comp`: for
  `g` mapping `s` into `t`, `∏ i ∈ s, f (g i)` is the product over `j ∈ t` of `f j` raised to the
  size of the fibre of `g` over `j`.
* `TauCeti.prod_comp_eq_prod_filter_odd`: `∏ i ∈ s, f (g i)` is the product of `f k` over the `k`
  that `g` takes an odd number of times on `s`, when `f (g i) ^ 2 = 1` on `s`.
* `TauCeti.sum_smul_eq_sum_smul_sum_filter`: a linear combination `∑ i ∈ s, c i • v i` is the
  sum, over the coefficients `a` in any `t` containing them, of `a` times the sum of the `v i` with
  coefficient `a`.
* `TauCeti.sum_sum_filter_mul_eq_sum_mul_comp`: for `g` mapping `s` into `t`, weighting the sums
  of `f` over the fibres of `g` by `w` and summing over `t` gives `∑ i ∈ s, f i * w (g i)`.
* `TauCeti.sum_sum_eval_mul`: summing `(∑ i, φ i (z i)) * f z` over a finite dependent product
  regroups, coordinate by coordinate, into `∑ i, ∑ a, φ i a * ∑ z with z i = a, f z`.
* `TauCeti.sum_sum_mul_apply_eq_sum_sum_sum_ite_mul`: a double sum of
  `w x y * f (T x y) (S x y)` is the double sum over `(t, s)` of the weight of the fibre of
  `(T, S)` over `(t, s)` times `f t s`.
* `TauCeti.prod_filter_eq_apply_of_injective`, `TauCeti.sum_filter_eq_apply_of_injective`: along
  an injective map the fibre product (sum) at the value of `j` is just `F j`.
* `TauCeti.lt_sum_filter_eq_apply_of_injective`: a strict lower bound for `F` bounds every fibre
  sum of an injective map.
* `TauCeti.forall_prod_filter_eq_of_forall_apply`,
  `TauCeti.forall_sum_filter_eq_of_forall_apply`: a property holding at the unit and at fibre
  products over the range holds at every fibre product; for instance a lower bound `c ≤ 0` on
  the fibre sums over the range bounds every fibre sum.
* `Finset.card_filter_apply_eq_sum_card_filter`: counting elements `e ∈ s` satisfying `P (f e) e`
  splits fiberwise along `f` over any `t` containing the relevant image values.
* `Finset.sum_sum_ite_eq_sum_card_filter_sq`: the ordered pairs of elements of `s` with the same
  image under `f` number `∑_a m_a²`, where `m_a` is the number of elements of `s` that `f` sends
  to `a` and `a` ranges over any finite set that contains the image of `s`.
* `Finset.card_sq_le_card_mul_card_filter_eq`: Cauchy–Schwarz over the fibres; if `f` maps `s`
  into `t`, then `#s ^ 2 ≤ #t * #{p ∈ s ×ˢ s | f p.1 = f p.2}`.
* `TauCeti.sum_mul_eq_zero_iff_const_on_fibers`: a function `g : σ → R` is orthogonal to every
  vector with vanishing fibre sums along `b` if and only if `g` is constant on each fibre of `b`.
* `TauCeti.sum_pow_le_mul_of_fiber_bound`: bounding `(∑ x ∈ s, w x) ^ k` by coding `k`-tuples
  into `Fin k → t` and applying a uniform bound on each fibre.
-/

public section

namespace TauCeti

open Finset

/-- Taking a product over a fibre of an equivalence selects the unique term in that fibre. -/
@[to_additive (attr := simp)
  /-- Taking a sum over a fibre of an equivalence selects the unique term in that fibre. -/]
theorem _root_.Equiv.prod_fiber_eq {ι κ M : Type*} [Fintype ι] [DecidableEq κ]
    [CommMonoid M] (e : ι ≃ κ) (b : ι → M) (j : κ) :
    ∏ i with e i = j, b i = b (e.symm j) := by
  classical
  simp only [← e.eq_symm_apply]
  rw [filter_eq' univ (e.symm j)]
  simp

/-- **A finite product is the product over the values actually taken of the products over their
fibres.** Multiplying `F` over all of `ι` is multiplying, over each `k` in the image of `g`, the
contribution of the indices `g` sends to `k`.

The outer index is `Finset.univ.image g` rather than all of `κ`, so no finiteness of `κ` is
needed; that is the difference from `Fintype.prod_fiberwise`. -/
@[to_additive /-- **A finite sum is the sum over the values actually taken of the sums over their
fibres.** Summing `F` over all of `ι` is summing, over each `k` in the image of `g`, the
contribution of the indices `g` sends to `k`.

The outer index is `Finset.univ.image g` rather than all of `κ`, so no finiteness of `κ` is
needed; that is the difference from `Fintype.sum_fiberwise`. -/]
theorem prod_eq_prod_image_fiber {ι κ M : Type*} [Fintype ι] [DecidableEq κ] [CommMonoid M]
    (g : ι → κ) (F : ι → M) :
    ∏ i, F i = ∏ k ∈ univ.image g, ∏ i : {i // g i = k}, F i := by
  rw [← prod_fiberwise_of_maps_to (g := g) fun i _ ↦ mem_image_of_mem _ (mem_univ i)]
  exact prod_congr rfl fun k _ ↦ prod_subtype _ (by simp) _

/-- **A product over the fibres of a map, with a summand depending on the fibre.** Multiplying
`F i j` over each `j` and then over the indices `i` that `g` sends to `j` is multiplying `F i (g i)`
over all indices. This extends `Fintype.prod_fiberwise` and `Fintype.prod_fiberwise'`, where the
factor depends only on `i` or only on `j`. -/
@[to_additive /-- **A sum over the fibres of a map, with a summand depending on the fibre.**
Summing `F i j` over each `j` and then over the indices `i` that `g` sends to `j` is summing
`F i (g i)` over all indices. This extends `Fintype.sum_fiberwise` and `Fintype.sum_fiberwise'`,
where the summand depends only on `i` or only on `j`. -/]
theorem prod_fiberwise_apply {ι κ M : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [CommMonoid M] (g : ι → κ) (F : ι → κ → M) :
    ∏ j, ∏ i : {i // g i = j}, F i j = ∏ i, F i (g i) := by
  rw [← Fintype.prod_fiberwise g fun i ↦ F i (g i)]
  exact prod_congr rfl fun j _ ↦ prod_congr rfl fun i _ ↦ by rw [i.property]

/-- **A product of values along a map, counted by fibres.** If `g` maps `s` into `t`, then
`∏ i ∈ s, f (g i)` is the product over `j ∈ t` of `f j` raised to the number of `i ∈ s` that `g`
sends to `j`. Unlike `Finset.prod_comp`, the outer index is any `t` containing the image. -/
@[to_additive sum_card_filter_nsmul_eq_sum_comp /-- **A sum of values along a map, counted by
fibres.** If `g` maps `s` into `t`, then `∑ i ∈ s, f (g i)` is the sum over `j ∈ t` of `f j` taken
as many times as there are `i ∈ s` that `g` sends to `j`. Unlike `Finset.sum_comp`, the outer index
is any `t` containing the image. -/]
theorem prod_pow_card_filter_eq_prod_comp {ι κ M : Type*} [DecidableEq κ] [CommMonoid M]
    {s : Finset ι} {t : Finset κ} {g : ι → κ} (h : ∀ i ∈ s, g i ∈ t) (f : κ → M) :
    ∏ j ∈ t, f j ^ #{i ∈ s | g i = j} = ∏ i ∈ s, f (g i) := by
  simp_rw [← prod_const]
  exact prod_fiberwise_of_maps_to' h f

/-- A product of involutions along a family `g` of indices is the product over the indices that
occur an odd number of times in the family, because equal factors cancel in pairs. -/
theorem prod_comp_eq_prod_filter_odd {ι κ M : Type*} [DecidableEq κ] [CommMonoid M]
    {s : Finset ι} {g : ι → κ} {f : κ → M} (hsq : ∀ i ∈ s, f (g i) ^ 2 = 1) :
    ∏ i ∈ s, f (g i) = ∏ k ∈ s.image g with Odd (#{i ∈ s | g i = k}), f k := by
  rw [prod_comp, prod_filter]
  refine prod_congr rfl fun k hk ↦ ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    simp [hm, pow_succ, pow_mul, hsq i hi]
  · obtain ⟨m, hm⟩ := (Nat.not_odd_iff_even.1 h).two_dvd
    rw [hm, pow_mul, hsq i hi, one_pow]

/-- **Grouping a linear combination by its coefficients.** If `c` maps `s` into `t`, then
`∑ i ∈ s, c i • v i` is the sum over `a ∈ t` of `a` times the sum of the `v i` with coefficient
`a`. -/
theorem sum_smul_eq_sum_smul_sum_filter {ι R M : Type*} [DecidableEq R] [Monoid R]
    [AddCommMonoid M] [DistribMulAction R M] {s : Finset ι} {t : Finset R} {c : ι → R}
    (h : ∀ i ∈ s, c i ∈ t) (v : ι → M) :
    ∑ i ∈ s, c i • v i = ∑ a ∈ t, a • ∑ i ∈ s with c i = a, v i := by
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [smul_sum]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2]

/-- **Weighting fibre sums by a function on the codomain.** If `g` maps `s` into `t`, then the
sum over `j ∈ t` of the sum of `f` over the fibre of `g` at `j`, times `w j`, is
`∑ i ∈ s, f i * w (g i)`. -/
theorem sum_sum_filter_mul_eq_sum_mul_comp {ι κ R : Type*} [DecidableEq κ]
    [NonUnitalNonAssocSemiring R] {s : Finset ι} {t : Finset κ} {g : ι → κ}
    (h : ∀ i ∈ s, g i ∈ t) (f : ι → R) (w : κ → R) :
    ∑ j ∈ t, (∑ i ∈ s with g i = j, f i) * w j = ∑ i ∈ s, f i * w (g i) := by
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2]

/-- **Regrouping a product-indexed sum by coordinates.** Summing `f` against a weight that is a
sum of one-coordinate functions is the same as summing, for each coordinate `i` and each value
`a` there, the value `φ i a` against the mass `f` puts on the fibre `{z | z i = a}`. -/
theorem sum_sum_eval_mul {ι : Type*} {X : ι → Type*} {R : Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [NonUnitalNonAssocSemiring R]
    (φ : ∀ i, X i → R) (f : (∀ i, X i) → R) :
    ∑ z : ∀ i, X i, (∑ i, φ i (z i)) * f z =
      ∑ i, ∑ a, φ i a * ∑ z with z i = a, f z := by
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_fiberwise univ (Function.eval i) fun z ↦ φ i (z i) * f z]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun z hz ↦ by rw [(mem_filter.1 hz).2]

/-- **Regrouping a weighted double sum by the values of two maps.** A double sum of
`w x y * f (T x y) (S x y)` is the double sum over `(t, s)` of the total weight `w` of the pairs
`(x, y)` with `T x y = t` and `S x y = s` times `f t s`. -/
theorem sum_sum_mul_apply_eq_sum_sum_sum_ite_mul {ι κ α β R : Type*} [Fintype ι] [Fintype κ]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [NonUnitalNonAssocSemiring R]
    (w : ι → κ → R) (T : ι → κ → α) (S : ι → κ → β) (f : α → β → R) :
    ∑ x, ∑ y, w x y * f (T x y) (S x y) =
      ∑ t, ∑ s, (∑ x, ∑ y, if T x y = t ∧ S x y = s then w x y else 0) * f t s := by
  simp only [sum_mul]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm_cycle]
  refine sum_congr rfl fun y _ ↦ ?_
  simp [ite_and]

/-- Along an injective map the fibre above the value at `j` is the singleton `{j}`, so the product
of `F` over it is `F j`. -/
@[to_additive (attr := simp) /-- Along an injective map the fibre above the value at `j` is the
singleton `{j}`, so the sum of `F` over it is `F j`. -/]
theorem prod_filter_eq_apply_of_injective {ι κ M : Type*} [Fintype ι] [DecidableEq κ]
    [CommMonoid M] {g : ι → κ} (hg : Function.Injective g) (F : ι → M) (j : ι) :
    ∏ i with g i = g j, F i = F j := by
  have hfilter : univ.filter (fun i ↦ g i = g j) = {j} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact hg.eq_iff
  rw [hfilter, prod_singleton]

/-- Along an injective map every fibre sum at a value of `g` is a value of `F`, so a strict lower
bound for `F` is a strict lower bound for all those fibre sums. -/
theorem lt_sum_filter_eq_apply_of_injective {ι κ M : Type*} [Fintype ι] [DecidableEq κ]
    [AddCommMonoid M] [Preorder M] {g : ι → κ} (hg : Function.Injective g) {F : ι → M} {c : M}
    (h : ∀ j, c < F j) (j : ι) : c < ∑ i with g i = g j, F i := by
  rw [sum_filter_eq_apply_of_injective hg F j]
  exact h j

/-- A property holding at one and at every fibre product over the range holds at every fibre
product, since fibres outside the range are empty. -/
@[to_additive /-- A property holding at zero and at every fibre sum over the range holds at every
fibre sum, since fibres outside the range are empty. -/]
theorem forall_prod_filter_eq_of_forall_apply {ι κ M : Type*} [Fintype ι] [DecidableEq κ]
    [CommMonoid M] {g : ι → κ} {F : ι → M} {p : M → Prop} (unit : p 1)
    (h : ∀ j, p (∏ i with g i = g j, F i)) (k : κ) :
    p (∏ i with g i = k, F i) := by
  by_cases hk : k ∈ Set.range g
  · obtain ⟨j, rfl⟩ := hk
    exact h j
  · rwa [prod_eq_one fun i hi ↦ (hk ⟨i, (mem_filter.mp hi).2⟩).elim]

/-- Partitioning `s` along `f : ι → κ` splits the count of elements `e ∈ s` satisfying
`P (f e) e` into a sum over any `t : Finset κ` containing `f e` on those elements. -/
theorem _root_.Finset.card_filter_apply_eq_sum_card_filter {ι κ : Type*} [DecidableEq κ]
    {f : ι → κ} {s : Finset ι} {t : Finset κ} (P : κ → ι → Prop) [∀ c e, Decidable (P c e)]
    (h : ∀ e ∈ s, P (f e) e → f e ∈ t) :
    #{e ∈ s | P (f e) e} = ∑ c ∈ t, #{e ∈ s | f e = c ∧ P c e} := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := t) fun e he ↦
    h e (mem_filter.1 he).1 (mem_filter.1 he).2]
  refine sum_congr rfl fun c _ ↦ congrArg card (ext fun e ↦ ?_)
  simp only [mem_filter]
  exact ⟨fun ⟨⟨he, hP⟩, hf⟩ ↦ ⟨he, hf, hf ▸ hP⟩, fun ⟨he, hf, hP⟩ ↦ ⟨⟨he, hf.symm ▸ hP⟩, hf⟩⟩

/-- The ordered pairs of elements of `s` with the same image under `f` number `∑_{a ∈ t} m_a²`,
where `m_a` is the number of elements of `s` that `f` sends to `a`, for any `t : Finset κ` that
contains the image of `s`. -/
theorem _root_.Finset.sum_sum_ite_eq_sum_card_filter_sq {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (f : ι → κ) {t : Finset κ} (h : ∀ x ∈ s, f x ∈ t) :
    ∑ x ∈ s, ∑ y ∈ s, (if f x = f y then 1 else 0) = ∑ a ∈ t, #{x ∈ s | f x = a} ^ 2 := by
  have hrow (x) (_ : x ∈ s) :
      ∑ y ∈ s, (if f x = f y then 1 else 0) = #{y ∈ s | f y = f x} := by
    rw [sum_boole, Nat.cast_id]
    exact congr_arg card (filter_congr fun _ _ ↦ eq_comm)
  rw [sum_congr rfl hrow]
  simpa only [nsmul_eq_mul, Nat.cast_id, sq] using
    (TauCeti.sum_card_filter_nsmul_eq_sum_comp h fun a ↦ #{y ∈ s | f y = a}).symm

/-- **Cauchy–Schwarz over the fibres.** If `f` maps `s` into `t`, then
`#s ^ 2 ≤ #t * #{p ∈ s ×ˢ s | f p.1 = f p.2}`. -/
theorem _root_.Finset.card_sq_le_card_mul_card_filter_eq {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (f : ι → κ) {t : Finset κ} (h : ∀ x ∈ s, f x ∈ t) :
    #s ^ 2 ≤ #t * #{p ∈ s ×ˢ s | f p.1 = f p.2} := by
  rw [card_filter, sum_product, sum_sum_ite_eq_sum_card_filter_sq s f h,
    card_eq_sum_card_fiberwise h]
  exact sq_sum_le_card_mul_sum_sq

/-- A function `g : σ → R` is orthogonal to every vector whose fibre sums along `b` vanish if and
only if `g` is constant on each fibre of `b`. -/
theorem sum_mul_eq_zero_iff_const_on_fibers {σ ι R : Type*} [Fintype σ] [DecidableEq ι] [Ring R]
    (b : σ → ι) (g : σ → R) :
    (∀ d : σ → R, (∀ j, ∑ k with b k = b j, d k = 0) → ∑ j, d j * g j = 0) ↔
      ∀ j k, b j = b k → g j = g k := by
  classical
  constructor
  · intro h j k hjk
    by_cases hne : j = k
    · rw [hne]
    · let d : σ → R := fun l ↦ (if l = j then (1 : R) else 0) - (if l = k then 1 else 0)
      have hd : ∀ l, ∑ m with b m = b l, d m = 0 := by
        intro l
        simp only [d, sum_sub_distrib, sum_ite_eq', mem_filter, mem_univ, true_and, hjk]
        split_ifs <;> simp
      have hsum := h d hd
      simp only [d, sub_mul, one_mul, zero_mul, ite_mul, sum_sub_distrib, sum_ite_eq', mem_univ,
        ↓reduceIte] at hsum
      exact sub_eq_zero.mp hsum
  · intro hconst d hd
    rw [← sum_fiberwise_of_maps_to (g := b) (fun j _ ↦ mem_image_of_mem b (mem_univ j))]
    refine sum_eq_zero fun c hc ↦ ?_
    obtain ⟨j₀, -, rfl⟩ := mem_image.mp hc
    calc ∑ k with b k = b j₀, d k * g k
        = ∑ k with b k = b j₀, d k * g j₀ :=
          sum_congr rfl fun k hk ↦ by rw [hconst k j₀ (mem_filter.mp hk).2]
      _ = (∑ k with b k = b j₀, d k) * g j₀ := by rw [← sum_mul]
      _ = 0 := by rw [hd j₀, zero_mul]

/-- **Tuple-fibre counting.** In an ordered commutative semiring, if every `k`-tuple `x` of
elements of `s` has weight product at most `D ^ k * W x` (with `0 ≤ D`) and is assigned a code in
`Fin k → t` whose fibres have `W`-sum at most `S`, then
`(∑ x ∈ s, w x) ^ k ≤ (t.card * D) ^ k * S`. -/
theorem sum_pow_le_mul_of_fiber_bound {X κ R : Type*} [DecidableEq κ] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {s : Finset X} {t : Finset κ} {k : ℕ}
    (w : X → R) (W : (Fin k → X) → R) (code : (Fin k → X) → (Fin k → κ)) {D S : R} (hD : 0 ≤ D)
    (hprod : ∀ x ∈ Fintype.piFinset (fun _ : Fin k ↦ s), ∏ i, w (x i) ≤ D ^ k * W x)
    (hcode : ∀ x ∈ Fintype.piFinset (fun _ : Fin k ↦ s), ∀ i, code x i ∈ t)
    (hfiber : ∀ h ∈ Fintype.piFinset (fun _ : Fin k ↦ t),
      ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ s) with code x = h, W x ≤ S) :
    (∑ x ∈ s, w x) ^ k ≤ ((t.card : R) * D) ^ k * S := by
  classical
  let P : Finset (Fin k → X) := Fintype.piFinset fun _ : Fin k ↦ s
  let H : Finset (Fin k → κ) := Fintype.piFinset fun _ : Fin k ↦ t
  have hmaps : ∀ x ∈ P, code x ∈ H :=
    fun x hx ↦ Fintype.mem_piFinset.2 fun i ↦ hcode x hx i
  have hDk : 0 ≤ D ^ k := pow_nonneg hD k
  calc (∑ x ∈ s, w x) ^ k = ∑ x ∈ P, ∏ i, w (x i) := sum_pow' s w k
    _ ≤ ∑ x ∈ P, D ^ k * W x := sum_le_sum hprod
    _ = D ^ k * ∑ h ∈ H, ∑ x ∈ P with code x = h, W x := by
        rw [← mul_sum, sum_fiberwise_of_maps_to hmaps]
    _ ≤ D ^ k * (H.card • S) :=
        mul_le_mul_of_nonneg_left (sum_le_card_nsmul H _ S hfiber) hDk
    _ = ((t.card : R) * D) ^ k * S := by
        rw [Fintype.card_piFinset_const, nsmul_eq_mul, Nat.cast_pow, mul_pow, ← mul_assoc]
        ring

end TauCeti
