/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Set.Finite.Lemmas
public import TauCeti.Algebra.BigOperators.Finprod
public import TauCeti.Combinatorics.Matroid.SymmExchange
import TauCeti.Algebra.Order.BigOperators.Sum.Indicator

/-!
# Bases of maximum weight

Let `M` be a matroid on `α` and `w : α → R` a weight with values in an ordered commutative
monoid. The weight of a finite set `X` is `∑ᶠ e ∈ X, w e`. A base of maximum weight
is a base whose weight is at least that of every other base.

For a matroid of finite rank, a base `B`, and weights in an ordered cancellative commutative
monoid, the following are equivalent:

1. `B` is a base of maximum weight;
2. *exchange*: whenever `e ∉ B`, `f ∈ B` and `insert e (B \ {f})` is a base, `w e ≤ w f`;
3. *thresholds*: for every `t`, the elements of `B` of weight at least `t` form a basis of the
   elements of `M.E` of weight at least `t`;
4. *domination*: for every base `B'` there is a bijection `φ` from `B'` onto `B` with
   `w e ≤ w (φ e)` for all `e ∈ B'`.

Conditions 2 and 3 are equivalent for every base of every matroid and every weight with values in
a preorder, and 2 implies 4 for every matroid of finite rank. Each of 2, 3 and 4 implies 1
in every ordered commutative monoid; the converse needs cancellation in `R`. With weights
in `WithTop ℕ`, two bases of weight `⊤` are both of maximum weight while only one of them may
satisfy 2.

Consequently, in a matroid of finite rank with weights in a cancellative monoid, two bases of
maximum weight have the same number of elements of each weight, and when the weight is injective
on the ground set the base of maximum weight is unique. In a matroid of finite rank the bases of
maximum weight depend only on the order that the weight induces on the ground set.

## Main declarations

* `Matroid.IsMaxWeightBase`: `B` is a base of maximum weight.
* `Matroid.exists_isMaxWeightBase`: a matroid with finite ground set has a base of maximum
  weight.
* `Matroid.IsBase.isMaxWeightBase_iff_forall_exchange`,
  `Matroid.IsBase.isMaxWeightBase_iff_forall_isBasis`,
  `Matroid.IsBase.isMaxWeightBase_iff_forall_exists_bijOn`: the three optimality criteria.
* `Matroid.IsMaxWeightBase.isBasis_inter_preimage`: a base of maximum weight meets the preimage
  of every upper set of weights in a basis of that preimage.
* `Matroid.IsMaxWeightBase.encard_inter_preimage_eq_eRk`,
  `Matroid.IsMaxWeightBase.encard_inter_preimage_singleton_add_eRk_preimage_Ioi`: the number of
  elements of a base of maximum weight with weight in an upper set is the rank of the preimage
  of that set, and the number of elements of weight `r` plus the rank of the elements of weight
  greater than `r` is the rank of the elements of weight at least `r`.
* `Matroid.IsMaxWeightBase.encard_inter_preimage_singleton_eq`: two bases of maximum weight have
  the same number of elements of each weight.
* `Matroid.IsMaxWeightBase.eq_of_injOn`: uniqueness for a weight injective on the ground set.
* `Matroid.IsMaxWeightBase.exists_symm_exchange`: equal-weight symmetric exchange between
  maximizing bases, preserving maximality in both bases.
* `Matroid.isMaxWeightBase_congr`: the bases of maximum weight depend only on the order that the
  weight induces on the ground set; in particular constant shifts preserve the maximizing family
  (`Matroid.isMaxWeightBase_add_const_iff`).
* `Matroid.isMaxWeightBase_sum_indicator_iff`: for a chain `𝓕` of subsets of the ground set and
  positive coefficients `c`, the bases of maximum weight `∑_{F ∈ 𝓕} c_F 1_F` are the bases `B`
  such that `B ∩ F` is a basis of `F` for every `F ∈ 𝓕`;
  `Matroid.isMaxWeightBase_sum_indicator_iff_isBasis'` is the form for a chain of arbitrary sets.
* `Matroid.maxBaseWeight`: the maximum weight of a base, with `Matroid.maxBaseWeight_add_const`
  saying that a constant shift by `c` changes it by `r • c` for the rank `r`, and
  `Matroid.maxBaseWeight_sum_indicator` computing it for the weight `∑_{F ∈ 𝓕} c_F 1_F` of a chain
  as `∑_{F ∈ 𝓕} r(F) c_F`.

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, 2017, Chapter 10.
* F. Ardila and C. Klivans, *The Bergman complex of a matroid and phylogenetic trees*,
  Proposition 1, for the bases of maximum weight of a chain weight.
-/

public section

open Set

namespace Matroid

variable {α R : Type*} {M : Matroid α} {w : α → R} {B B' : Set α} {e f : α}

/-- `M.IsMaxWeightBase w B` says that `B` is a base of `M` whose weight `∑ᶠ e ∈ B, w e` is at
least the weight of every base of `M`. The weight is meaningful for finite bases, so the theory
assumes `M.RankFinite` or a finite ground set. -/
structure IsMaxWeightBase [AddCommMonoid R] [LE R] (M : Matroid α) (w : α → R) (B : Set α) :
    Prop where
  /-- A base of maximum weight is a base. -/
  isBase : M.IsBase B
  /-- Every base weighs at most as much as a base of maximum weight. -/
  finsum_le : ∀ ⦃B'⦄, M.IsBase B' → ∑ᶠ e ∈ B', w e ≤ ∑ᶠ e ∈ B, w e

theorem isMaxWeightBase_iff [AddCommMonoid R] [LE R] :
    M.IsMaxWeightBase w B ↔ M.IsBase B ∧ ∀ ⦃B'⦄, M.IsBase B' → ∑ᶠ e ∈ B', w e ≤ ∑ᶠ e ∈ B, w e :=
  ⟨fun h ↦ ⟨h.isBase, h.finsum_le⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Two bases of maximum weight have the same weight. -/
theorem IsMaxWeightBase.finsum_eq [AddCommMonoid R] [PartialOrder R] (hB : M.IsMaxWeightBase w B)
    (hB' : M.IsMaxWeightBase w B') : ∑ᶠ e ∈ B, w e = ∑ᶠ e ∈ B', w e :=
  le_antisymm (hB'.finsum_le hB.isBase) (hB.finsum_le hB'.isBase)

/-- A matroid with finite ground set has a base of maximum weight, for weights in a commutative
monoid with a linear order; no compatibility between the order and the addition is needed. -/
theorem exists_isMaxWeightBase [AddCommMonoid R] [LinearOrder R] [M.Finite] (w : α → R) :
    ∃ B, M.IsMaxWeightBase w B := by
  have hfin : {B | M.IsBase B}.Finite :=
    M.ground_finite.finite_subsets.subset fun _ hB ↦ IsBase.subset_ground hB
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  obtain ⟨B, hB, hmax⟩ := Set.exists_max_image _ (fun B ↦ ∑ᶠ e ∈ B, w e) hfin ⟨B₀, hB₀⟩
  exact ⟨B, hB, hmax⟩

/-! ### Exchange and thresholds -/

/-- If no exchange `insert e (B \ {f})` that is again a base replaces `f` by a strictly heavier
element `e`, then for every upper set `U` of weights, the elements of `B` with weight in `U` form a
basis of the elements of `M.E` with weight in `U`. -/
theorem IsBase.isBasis_inter_preimage_of_forall_exchange [LE R] (hB : M.IsBase B)
    (h : ∀ ⦃e f⦄, e ∉ B → f ∈ B → M.IsBase (insert e (B \ {f})) → w e ≤ w f) {U : Set R}
    (hU : IsUpperSet U) : M.IsBasis (B ∩ w ⁻¹' U) (M.E ∩ w ⁻¹' U) := by
  refine (hB.indep.subset inter_subset_left).isBasis_of_forall_insert
    (inter_subset_inter_left _ hB.subset_ground) fun e ⟨⟨heE, heU⟩, heBU⟩ ↦ ?_
  have heB : e ∉ B := fun heB ↦ heBU ⟨heB, heU⟩
  rw [dep_iff, and_iff_left (insert_subset heE (inter_subset_left.trans hB.subset_ground))]
  intro hind
  -- The fundamental circuit of `e` in `B` is not inside the independent set `insert e (B ∩ _)`,
  -- so it contains some `f ∈ B` with weight outside `U`; exchanging `f` for `e` contradicts `h`.
  have hC := hB.fundCircuit_isCircuit heE heB
  obtain ⟨f, hfC, hfI⟩ := not_subset.1 fun hsub ↦ hC.not_indep (hind.subset hsub)
  have hfe : f ≠ e := fun hfe ↦ hfI (hfe ▸ mem_insert _ _)
  have hfB : f ∈ B := ((M.fundCircuit_subset_insert e B) hfC).resolve_left hfe
  rw [hB.mem_fundCircuit_iff_isBase_exchange heE heB hfe] at hfC
  exact hfI <| mem_insert_of_mem _ ⟨hfB, hU (h heB hfB hfC) heU⟩

section Preorder

variable [Preorder R]

/-- The exchange criterion implies the threshold criterion: if no exchange `insert e (B \ {f})`
replaces an element of `B` by a strictly heavier one, then for every `t` the elements of `B` of
weight at least `t` form a basis of the elements of `M.E` of weight at least `t`. -/
theorem IsBase.isBasis_inter_of_forall_exchange (hB : M.IsBase B)
    (h : ∀ ⦃e f⦄, e ∉ B → f ∈ B → M.IsBase (insert e (B \ {f})) → w e ≤ w f) (t : R) :
    M.IsBasis (B ∩ {e | t ≤ w e}) (M.E ∩ {e | t ≤ w e}) := by
  simpa only [preimage, mem_Ici] using
    hB.isBasis_inter_preimage_of_forall_exchange h (IsUpperSet.Ici t)

/-- The exchange criterion implies the domination criterion: for every base `B'` there is a
bijection from `B'` onto `B` that never decreases the weight. -/
theorem IsBase.exists_bijOn_of_forall_exchange [M.RankFinite] (hB : M.IsBase B)
    (h : ∀ ⦃e f⦄, e ∉ B → f ∈ B → M.IsBase (insert e (B \ {f})) → w e ≤ w f)
    (hB' : M.IsBase B') : ∃ φ : α → α, BijOn φ B' B ∧ ∀ e ∈ B', w e ≤ w (φ e) := by
  classical
  -- Induction on the number of elements of `B' \ B`.
  induction hn : (B' \ B).ncard generalizing B' with
  | zero =>
    have hsub : B' ⊆ B := sdiff_eq_empty.1 <|
      (ncard_eq_zero (hB'.finite.subset sdiff_subset)).1 hn
    obtain rfl := hB'.eq_of_subset_isBase hB hsub
    exact ⟨id, bijOn_id _, fun _ _ ↦ le_rfl⟩
  | succ n ih =>
    obtain ⟨e, heB', heB⟩ : (B' \ B).Nonempty := nonempty_of_ncard_ne_zero (by omega)
    -- Exchange `e` for some `f ∈ B \ B'` in both bases; the exchange criterion gives
    -- `w e ≤ w f`, and `insert f (B' \ {e})` has one element fewer outside `B`.
    obtain ⟨f, ⟨hfB, hfB'⟩, hB'', hBe⟩ := hB'.exists_symm_exchange hB ⟨heB', heB⟩
    have hset : insert f (B' \ {e}) \ B = (B' \ B) \ {e} := by
      ext x
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      grind
    obtain ⟨φ, hφ, hφw⟩ := ih hB'' (by
      rw [hset, ncard_sdiff_singleton_of_mem (show e ∈ B' \ B from ⟨heB', heB⟩), hn]
      omega)
    refine ⟨φ ∘ Equiv.swap e f, hφ.comp (Equiv.swap_bijOn_exchange heB' hfB'), fun x hx ↦ ?_⟩
    by_cases hxe : x = e
    · subst hxe
      simpa using (h heB hfB hBe).trans (hφw f (mem_insert _ _))
    · have hxf : x ≠ f := by rintro rfl; exact hfB' hx
      simpa [Equiv.swap_apply_of_ne_of_ne hxe hxf] using hφw x (mem_insert_of_mem _ ⟨hx, hxe⟩)

/-- The threshold criterion implies the exchange criterion. -/
private theorem le_of_forall_isBasis_inter
    (h : ∀ t, M.IsBasis (B ∩ {e | t ≤ w e}) (M.E ∩ {e | t ≤ w e})) (he : e ∉ B)
    (hB' : M.IsBase (insert e (B \ {f}))) : w e ≤ w f := by
  by_contra hlt
  have heE : e ∈ M.E := hB'.subset_ground (mem_insert _ _)
  -- The elements of `B` at least as heavy as `e` span `e` and avoid `f`.
  have hsub : B ∩ {x | w e ≤ w x} ⊆ B \ {f} :=
    fun x hx ↦ ⟨hx.1, by rintro rfl; exact hlt hx.2⟩
  have hcl : e ∈ M.closure (B \ {f}) :=
    M.closure_subset_closure hsub ((h (w e)).subset_closure ⟨heE, le_rfl⟩)
  have hind := hB'.indep
  rw [(hB'.indep.subset (subset_insert _ _)).insert_indep_iff_of_notMem
    (fun heB ↦ he heB.1)] at hind
  exact hind.2 hcl

/-- For a base, the exchange criterion and the threshold criterion are equivalent. This holds in
every matroid and for weights with values in any preorder. -/
theorem IsBase.forall_exchange_iff_forall_isBasis (hB : M.IsBase B) :
    (∀ ⦃e f⦄, e ∉ B → f ∈ B → M.IsBase (insert e (B \ {f})) → w e ≤ w f) ↔
      ∀ t, M.IsBasis (B ∩ {e | t ≤ w e}) (M.E ∩ {e | t ≤ w e}) :=
  ⟨hB.isBasis_inter_of_forall_exchange, fun h _ _ he _ ↦ le_of_forall_isBasis_inter h he⟩

end Preorder

/-! ### The optimality criteria -/

section OrderedMonoid

variable [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- The domination criterion implies maximality, without cancellation in `R`. -/
theorem IsBase.isMaxWeightBase_of_forall_exists_bijOn [M.RankFinite] (hB : M.IsBase B)
    (h : ∀ ⦃B'⦄, M.IsBase B' → ∃ φ : α → α, BijOn φ B' B ∧ ∀ e ∈ B', w e ≤ w (φ e)) :
    M.IsMaxWeightBase w B := by
  refine ⟨hB, fun B' hB' ↦ ?_⟩
  obtain ⟨φ, hφ, hφw⟩ := h hB'
  have hfin := hB'.finite
  calc ∑ᶠ e ∈ B', w e ≤ ∑ᶠ e ∈ B', w (φ e) := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin]
        exact Finset.sum_le_sum fun e he ↦ hφw e (hfin.mem_toFinset.1 he)
    _ = ∑ᶠ e ∈ B, w e := finsum_mem_eq_of_bijOn φ hφ fun _ _ ↦ rfl

/-- The exchange criterion implies maximality, without cancellation in `R`. -/
theorem IsBase.isMaxWeightBase_of_forall_exchange [M.RankFinite] (hB : M.IsBase B)
    (h : ∀ ⦃e f⦄, e ∉ B → f ∈ B → M.IsBase (insert e (B \ {f})) → w e ≤ w f) :
    M.IsMaxWeightBase w B :=
  hB.isMaxWeightBase_of_forall_exists_bijOn fun _ hB' ↦ hB.exists_bijOn_of_forall_exchange h hB'

/-- The threshold criterion implies maximality, without cancellation in `R`. -/
theorem IsBase.isMaxWeightBase_of_forall_isBasis [M.RankFinite] (hB : M.IsBase B)
    (h : ∀ t, M.IsBasis (B ∩ {e | t ≤ w e}) (M.E ∩ {e | t ≤ w e})) : M.IsMaxWeightBase w B :=
  hB.isMaxWeightBase_of_forall_exchange fun _ _ he _ ↦ le_of_forall_isBasis_inter h he

/-- For a constant weight every base is maximizing. -/
@[simp] theorem isMaxWeightBase_const_iff [M.RankFinite] (c : R) :
    M.IsMaxWeightBase (fun _ ↦ c) B ↔ M.IsBase B := by
  refine ⟨IsMaxWeightBase.isBase, fun hB ↦ ?_⟩
  exact hB.isMaxWeightBase_of_forall_exchange fun _ _ _ _ _ ↦ le_rfl

end OrderedMonoid

section OrderedCancelMonoid

variable [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R]

/-- In a base of maximum weight, no exchange `insert e (B \ {f})` that is again a base replaces
`f` by a strictly heavier element. This needs cancellation in `R`. -/
theorem IsMaxWeightBase.le_of_isBase_exchange [M.RankFinite] (hB : M.IsMaxWeightBase w B)
    (he : e ∉ B) (hf : f ∈ B) (hB' : M.IsBase (insert e (B \ {f}))) : w e ≤ w f := by
  have hle := add_le_add (hB.finsum_le hB') (le_refl (w f))
  rw [hB.isBase.finite.finsum_mem_insert_sdiff_singleton_add he hf] at hle
  exact le_of_add_le_add_left hle

/-- **Exchange criterion.** A base `B` of a matroid of finite rank is of maximum weight if and
only if no exchange `insert e (B \ {f})` that is again a base replaces `f` by a strictly heavier
element `e`. -/
theorem IsBase.isMaxWeightBase_iff_forall_exchange [M.RankFinite] (hB : M.IsBase B) :
    M.IsMaxWeightBase w B ↔
      ∀ ⦃e f⦄, e ∉ B → f ∈ B → M.IsBase (insert e (B \ {f})) → w e ≤ w f :=
  ⟨fun h _ _ ↦ h.le_of_isBase_exchange, hB.isMaxWeightBase_of_forall_exchange⟩

/-- Exchanging an element `f` of a base of maximum weight for an element `e` of the same weight
gives a base of maximum weight, as soon as the result `insert e (B \ {f})` is a base. -/
theorem IsMaxWeightBase.insert_sdiff_singleton_of_eq [M.RankFinite] (hB : M.IsMaxWeightBase w B)
    (he : e ∉ B) (hf : f ∈ B) (hB' : M.IsBase (insert e (B \ {f}))) (hw : w e = w f) :
    M.IsMaxWeightBase w (insert e (B \ {f})) := by
  have hweight : ∑ᶠ x ∈ insert e (B \ {f}), w x = ∑ᶠ x ∈ B, w x := by
    apply add_right_cancel (b := w f)
    rw [hB.isBase.finite.finsum_mem_insert_sdiff_singleton_add he hf, hw]
  exact ⟨hB', fun _ h ↦ hweight ▸ hB.finsum_le h⟩

/-- Symmetric exchange between maximizing bases can be performed with elements of equal weight,
and both exchanged bases still maximize weight. -/
theorem IsMaxWeightBase.exists_symm_exchange [M.RankFinite] (hB : M.IsMaxWeightBase w B)
    (hB' : M.IsMaxWeightBase w B') (he : e ∈ B \ B') :
    ∃ f ∈ B' \ B, w e = w f ∧
      M.IsMaxWeightBase w (insert f (B \ {e})) ∧
      M.IsMaxWeightBase w (insert e (B' \ {f})) := by
  obtain ⟨f, hf, hBf, hB'e⟩ := hB.isBase.exists_symm_exchange hB'.isBase he
  have hw : w e = w f := le_antisymm
    (hB'.le_of_isBase_exchange he.2 hf.1 hB'e)
    (hB.le_of_isBase_exchange hf.2 he.1 hBf)
  exact ⟨f, hf, hw, hB.insert_sdiff_singleton_of_eq hf.2 he.1 hBf hw.symm,
    hB'.insert_sdiff_singleton_of_eq he.2 hf.1 hB'e hw⟩

/-- The maximum-weight bases satisfy the basis exchange axiom. -/
theorem isMaxWeightBase_exchange (M : Matroid α) [M.RankFinite] (w : α → R) :
    ExchangeProperty (M.IsMaxWeightBase w) := by
  intro B B' hB hB' e he
  obtain ⟨f, hf, -, hBf, -⟩ := hB.exists_symm_exchange hB' he
  exact ⟨f, hf, hBf⟩

/-- A base of maximum weight for `w` has maximum weight for every weight `v` that is monotone with
respect to `w` on the ground set: `w e ≤ w f` implies `v e ≤ v f`. -/
theorem IsMaxWeightBase.of_forall_le_imp_le {S : Type*} [AddCommMonoid S] [PartialOrder S]
    [IsOrderedAddMonoid S] [M.RankFinite] (hB : M.IsMaxWeightBase w B) {v : α → S}
    (h : ∀ ⦃e⦄, e ∈ M.E → ∀ ⦃f⦄, f ∈ M.E → w e ≤ w f → v e ≤ v f) : M.IsMaxWeightBase v B :=
  hB.isBase.isMaxWeightBase_of_forall_exchange fun _ _ he hf hB' ↦
    h (hB'.subset_ground (mem_insert _ _)) (hB.isBase.subset_ground hf)
      (hB.le_of_isBase_exchange he hf hB')

/-- In a matroid of finite rank, the bases of maximum weight depend only on how the weight orders
the elements of the ground set. -/
theorem isMaxWeightBase_congr {S : Type*} [AddCommMonoid S] [PartialOrder S]
    [IsOrderedCancelAddMonoid S] [M.RankFinite] {v : α → S}
    (h : ∀ ⦃e⦄, e ∈ M.E → ∀ ⦃f⦄, f ∈ M.E → (w e ≤ w f ↔ v e ≤ v f)) :
    M.IsMaxWeightBase w B ↔ M.IsMaxWeightBase v B :=
  ⟨fun hB ↦ hB.of_forall_le_imp_le fun _ he _ hf ↦ (h he hf).1,
    fun hB ↦ hB.of_forall_le_imp_le fun _ he _ hf ↦ (h he hf).2⟩

/-- Adding a constant to all coordinates preserves the maximizing family. -/
@[simp] theorem isMaxWeightBase_add_const_iff [M.RankFinite] (c : R) :
    M.IsMaxWeightBase (fun e ↦ w e + c) B ↔ M.IsMaxWeightBase w B :=
  isMaxWeightBase_congr fun _ _ _ _ ↦ add_le_add_iff_right c

/-- **Domination criterion.** A base `B` of a matroid of finite rank is of maximum weight if and
only if every base `B'` maps bijectively onto `B` by a map that never decreases the weight. -/
theorem IsBase.isMaxWeightBase_iff_forall_exists_bijOn [M.RankFinite] (hB : M.IsBase B) :
    M.IsMaxWeightBase w B ↔
      ∀ ⦃B'⦄, M.IsBase B' → ∃ φ : α → α, BijOn φ B' B ∧ ∀ e ∈ B', w e ≤ w (φ e) :=
  ⟨fun h _ hB' ↦ hB.exists_bijOn_of_forall_exchange (fun _ _ ↦ h.le_of_isBase_exchange) hB',
    hB.isMaxWeightBase_of_forall_exists_bijOn⟩

/-- In a base of maximum weight of a matroid of finite rank, for every upper set `U` of weights,
the elements with weight in `U` form a basis of the elements of the ground set with weight in
`U`. -/
theorem IsMaxWeightBase.isBasis_inter_preimage [M.RankFinite] (hB : M.IsMaxWeightBase w B)
    {U : Set R} (hU : IsUpperSet U) : M.IsBasis (B ∩ w ⁻¹' U) (M.E ∩ w ⁻¹' U) :=
  hB.isBase.isBasis_inter_preimage_of_forall_exchange (fun _ _ ↦ hB.le_of_isBase_exchange) hU

/-- **Threshold criterion.** A base `B` of a matroid of finite rank is of maximum weight if and
only if, for every `t`, the elements of `B` of weight at least `t` form a basis of the elements of
the ground set of weight at least `t`. -/
theorem IsBase.isMaxWeightBase_iff_forall_isBasis [M.RankFinite] (hB : M.IsBase B) :
    M.IsMaxWeightBase w B ↔ ∀ t, M.IsBasis (B ∩ {e | t ≤ w e}) (M.E ∩ {e | t ≤ w e}) := by
  rw [hB.isMaxWeightBase_iff_forall_exchange, hB.forall_exchange_iff_forall_isBasis]

/-- In a matroid of finite rank, for a base `B` of maximum weight and an upper set `U` of weights,
the number of elements of `B` with weight in `U` is the rank of the set of elements with weight
in `U`. -/
theorem IsMaxWeightBase.encard_inter_preimage_eq_eRk [M.RankFinite] (hB : M.IsMaxWeightBase w B)
    {U : Set R} (hU : IsUpperSet U) : (B ∩ w ⁻¹' U).encard = M.eRk (w ⁻¹' U) := by
  rw [(hB.isBasis_inter_preimage hU).encard_eq_eRk, eRk_ground_inter]

/-- In a matroid of finite rank, for a base `B` of maximum weight and a weight `r`, the number of
elements of `B` of weight `r`, plus the rank of the elements of weight greater than `r`, is the
rank of the elements of weight at least `r`. -/
theorem IsMaxWeightBase.encard_inter_preimage_singleton_add_eRk_preimage_Ioi [M.RankFinite]
    (hB : M.IsMaxWeightBase w B) (r : R) :
    (B ∩ w ⁻¹' {r}).encard + M.eRk (w ⁻¹' Ioi r) = M.eRk (w ⁻¹' Ici r) := by
  have hdisj : Disjoint (B ∩ w ⁻¹' Ioi r) (B ∩ w ⁻¹' {r}) :=
    disjoint_left.2 fun _ hx hx' ↦ hx.2.ne' hx'.2
  rw [← hB.encard_inter_preimage_eq_eRk (IsUpperSet.Ioi r),
    ← hB.encard_inter_preimage_eq_eRk (IsUpperSet.Ici r), ← Ioi_union_left, preimage_union,
    inter_union_distrib_left, encard_union_eq hdisj, add_comm]

/-- Two bases of maximum weight of a matroid of finite rank have, for every weight `r`, the same
number of elements of weight `r`. -/
theorem IsMaxWeightBase.encard_inter_preimage_singleton_eq [M.RankFinite]
    (hB : M.IsMaxWeightBase w B) (hB' : M.IsMaxWeightBase w B') (r : R) :
    (B ∩ w ⁻¹' {r}).encard = (B' ∩ w ⁻¹' {r}).encard :=
  (WithTop.add_right_inj (eRk_lt_top_iff.2 (RankFinite.isRkFinite _)).ne).1 <|
    (hB.encard_inter_preimage_singleton_add_eRk_preimage_Ioi r).trans
      (hB'.encard_inter_preimage_singleton_add_eRk_preimage_Ioi r).symm

/-- If the weight is injective on the ground set, a matroid of finite rank has at most one base
of maximum weight. -/
theorem IsMaxWeightBase.eq_of_injOn [M.RankFinite] (hB : M.IsMaxWeightBase w B)
    (hB' : M.IsMaxWeightBase w B') (hw : InjOn w M.E) : B = B' := by
  by_contra hne
  obtain ⟨e, heB, heB'⟩ : (B \ B').Nonempty :=
    nonempty_of_not_subset fun hsub ↦ hne (hB.isBase.eq_of_subset_isBase hB'.isBase hsub)
  obtain ⟨f, ⟨hfB', hfB⟩, hBf, hB'e⟩ := hB.isBase.exists_symm_exchange hB'.isBase ⟨heB, heB'⟩
  have hfe := hB.le_of_isBase_exchange hfB heB hBf
  have hef := hB'.le_of_isBase_exchange heB' hfB' hB'e
  exact hfB (hw (hB'.isBase.subset_ground hfB') (hB.isBase.subset_ground heB)
    (le_antisymm hfe hef) ▸ heB)

end OrderedCancelMonoid

section ChainWeight

variable [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R] {𝓕 : Finset (Set α)}
  {c : Set α → R}

/-- **Maximum-weight bases of a chain weight.** Let `M` have finite rank. For a chain `𝓕` of sets
and positive coefficients `c`, the bases of maximum weight `∑_{F ∈ 𝓕} c_F 1_F` are the bases `B` of
`M` such that `B ∩ F` is a maximal independent subset of `F` for every `F ∈ 𝓕`. The members of `𝓕`
need not lie in the ground set. -/
theorem isMaxWeightBase_sum_indicator_iff_isBasis' [M.RankFinite]
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hc : ∀ F ∈ 𝓕, 0 < c F) :
    M.IsMaxWeightBase (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) B ↔
      M.IsBase B ∧ ∀ F ∈ 𝓕, M.IsBasis' (B ∩ F) F := by
  set w := ∑ F ∈ 𝓕, F.indicator fun _ ↦ c F
  have hw {e f : α} : w e ≤ w f ↔ ∀ F ∈ 𝓕, e ∈ F → f ∈ F := h𝓕.sum_indicator_apply_le_iff hc
  refine ⟨fun hB ↦ ⟨hB.isBase, fun F hF ↦ ?_⟩, fun ⟨hB, hBF⟩ ↦ ?_⟩
  · -- `F` is the preimage of the upper set of weights generated by the weights of its elements.
    have hU : IsUpperSet {t | ∃ e ∈ F, w e ≤ t} := fun _ _ h ⟨e, he, het⟩ ↦ ⟨e, he, het.trans h⟩
    have hF' : w ⁻¹' {t | ∃ e ∈ F, w e ≤ t} = F :=
      Subset.antisymm (fun _ ⟨_, he, hef⟩ ↦ hw.1 hef F hF he) fun e he ↦ ⟨e, he, le_rfl⟩
    have h := hB.isBasis_inter_preimage hU
    rwa [hF', inter_comm M.E, ← isBasis'_iff_isBasis_inter_ground] at h
  · refine (hB.isMaxWeightBase_iff_forall_exchange).2 fun e f he _ hB' ↦ hw.2 fun G hG heG ↦ ?_
    -- If `f ∉ G`, then `insert e (B ∩ G)` is an independent subset of `insert e (B \ {f})`.
    by_contra hfG
    refine (hBF G hG).insert_not_indep ⟨heG, fun h ↦ he h.1⟩ (hB'.indep.subset ?_)
    exact insert_subset_insert fun x hx ↦ ⟨hx.1, fun h ↦ hfG (h ▸ hx.2)⟩

/-- **Maximum-weight bases of a flag weight.** Let `M` have finite rank. For a chain `𝓕` of subsets
of the ground set and positive coefficients `c`, the bases of maximum weight `∑_{F ∈ 𝓕} c_F 1_F` are
the bases `B` of `M` such that `B ∩ F` is a basis of `F` for every `F ∈ 𝓕`. -/
theorem isMaxWeightBase_sum_indicator_iff [M.RankFinite] (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hE : ∀ F ∈ 𝓕, F ⊆ M.E) (hc : ∀ F ∈ 𝓕, 0 < c F) :
    M.IsMaxWeightBase (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) B ↔
      M.IsBase B ∧ ∀ F ∈ 𝓕, M.IsBasis (B ∩ F) F := by
  rw [isMaxWeightBase_sum_indicator_iff_isBasis' h𝓕 hc]
  exact and_congr_right fun _ ↦ forall₂_congr fun F hF ↦ isBasis'_iff_isBasis (hE F hF)

end ChainWeight

section MaxBaseWeight

variable [AddCommMonoid R] [LinearOrder R] [M.Finite]

/-- The maximum weight `max_B ∑_{e ∈ B} w e` of a base of a matroid with finite ground set: the
common weight of its bases of maximum weight (`Matroid.IsMaxWeightBase.finsum_eq_maxBaseWeight`). -/
noncomputable def maxBaseWeight (M : Matroid α) [M.Finite] (w : α → R) : R :=
  ∑ᶠ e ∈ (M.exists_isMaxWeightBase w).choose, w e

/-- A base of maximum weight has weight `M.maxBaseWeight w`. -/
theorem IsMaxWeightBase.finsum_eq_maxBaseWeight (hB : M.IsMaxWeightBase w B) :
    ∑ᶠ e ∈ B, w e = M.maxBaseWeight w :=
  hB.finsum_eq (M.exists_isMaxWeightBase w).choose_spec

/-- Every base weighs at most `M.maxBaseWeight w`. -/
theorem IsBase.finsum_le_maxBaseWeight (hB : M.IsBase B) : ∑ᶠ e ∈ B, w e ≤ M.maxBaseWeight w :=
  (M.exists_isMaxWeightBase w).choose_spec.finsum_le hB

/-- The bases of maximum weight are the bases of weight `M.maxBaseWeight w`. -/
theorem isMaxWeightBase_iff_finsum_eq_maxBaseWeight :
    M.IsMaxWeightBase w B ↔ M.IsBase B ∧ ∑ᶠ e ∈ B, w e = M.maxBaseWeight w :=
  ⟨fun hB ↦ ⟨hB.isBase, hB.finsum_eq_maxBaseWeight⟩, fun ⟨hB, h⟩ ↦
    ⟨hB, fun _ hB' ↦ h ▸ hB'.finsum_le_maxBaseWeight⟩⟩

/-- The zero weight gives every base weight zero. -/
@[simp] theorem maxBaseWeight_zero (M : Matroid α) [M.Finite] :
    M.maxBaseWeight (0 : α → R) = 0 := by
  simp [maxBaseWeight]

/-- The maximum weight of a base depends only on the values of the weight on the ground set. -/
theorem maxBaseWeight_congr {v : α → R} (h : EqOn w v M.E) :
    M.maxBaseWeight w = M.maxBaseWeight v := by
  have hsum {B : Set α} (hB : M.IsBase B) : ∑ᶠ e ∈ B, w e = ∑ᶠ e ∈ B, v e :=
    finsum_mem_congr rfl fun _ he ↦ h (hB.subset_ground he)
  obtain ⟨B, hB⟩ := M.exists_isMaxWeightBase w
  have hBv : M.IsMaxWeightBase v B :=
    ⟨hB.isBase, fun _ hB' ↦ hsum hB' ▸ hsum hB.isBase ▸ hB.finsum_le hB'⟩
  rw [← hB.finsum_eq_maxBaseWeight, ← hBv.finsum_eq_maxBaseWeight, hsum hB.isBase]

/-- Adding a constant `c` to every weight adds `r • c` to the maximum weight of a base, where
`r` is the rank of `M`. -/
@[simp] theorem maxBaseWeight_add_const [IsOrderedAddMonoid R] (M : Matroid α) [M.Finite]
    (w : α → R) (c : R) :
    M.maxBaseWeight (fun e ↦ w e + c) = M.maxBaseWeight w + M.eRank.toNat • c := by
  -- Every base has `r` elements, so the shift adds `r • c` to the weight of every base.
  have hsum {B : Set α} (hB : M.IsBase B) :
      ∑ᶠ e ∈ B, (w e + c) = ∑ᶠ e ∈ B, w e + M.eRank.toNat • c := by
    have hcard : B.ncard = M.eRank.toNat := by rw [Set.ncard_def, hB.encard_eq_eRank]
    rw [finsum_mem_add_distrib hB.finite, finsum_mem_eq_finite_toFinset_sum (fun _ ↦ c) hB.finite,
      Finset.sum_const, ← Set.ncard_eq_toFinset_card B hB.finite, hcard]
  obtain ⟨B, hB⟩ := M.exists_isMaxWeightBase w
  have hBc : M.IsMaxWeightBase (fun e ↦ w e + c) B :=
    ⟨hB.isBase, fun _ hB' ↦ by
      rw [hsum hB', hsum hB.isBase]
      exact add_le_add_left (hB.finsum_le hB') _⟩
  rw [← hB.finsum_eq_maxBaseWeight, ← hBc.finsum_eq_maxBaseWeight, hsum hB.isBase]

/-- **The maximum weight of a base for a chain weight.** For a chain `𝓕` of sets and nonnegative
coefficients `c`, the maximum of `∑_{F ∈ 𝓕} c_F 1_F` over the bases is `∑_{F ∈ 𝓕} r(F) c_F`, where
`r` is the rank function. -/
theorem maxBaseWeight_sum_indicator [IsOrderedAddMonoid R] {𝓕 : Finset (Set α)} {c : Set α → R}
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hc : ∀ F ∈ 𝓕, 0 ≤ c F) :
    M.maxBaseWeight (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) =
      ∑ F ∈ 𝓕, (M.eRk F).toNat • c F := by
  classical
  -- A base `B` has weight `∑_{F ∈ 𝓕} |B ∩ F| c_F`.
  have hsum {B : Set α} (hB : M.IsBase B) :
      ∑ᶠ e ∈ B, (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) e = ∑ F ∈ 𝓕, (B ∩ F).ncard • c F := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hB.finite]
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    simp only [indicator_apply]
    rw [← Finset.sum_filter, Finset.sum_const, ← ncard_coe_finset]
    congr 2
    ext
    simp
  -- A base adapted to the chain attains the bound `|B ∩ F| ≤ r(F)` at every member.
  obtain ⟨B, hB⟩ := M.exists_isMaxWeightBase (∑ F ∈ 𝓕, F.indicator fun _ ↦ 1 : α → ℕ)
  obtain ⟨hBbase, hBF⟩ :=
    (isMaxWeightBase_sum_indicator_iff_isBasis' h𝓕 fun _ _ ↦ Nat.one_pos).1 hB
  have hmax : M.IsMaxWeightBase (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) B := by
    refine ⟨hBbase, fun B' hB' ↦ ?_⟩
    rw [hsum hB', hsum hBbase]
    refine Finset.sum_le_sum fun F hF ↦ nsmul_le_nsmul_left (hc F hF) ?_
    rw [ncard_def, ncard_def, (hBF F hF).encard_eq_eRk]
    exact ENat.toNat_le_toNat ((hB'.indep.inter_right F).encard_le_eRk_of_subset inter_subset_right)
      (M.isRkFinite_set F).eRk_lt_top.ne
  rw [← hmax.finsum_eq_maxBaseWeight, hsum hBbase]
  exact Finset.sum_congr rfl fun F hF ↦ by rw [ncard_def, (hBF F hF).encard_eq_eRk]

end MaxBaseWeight

end Matroid
