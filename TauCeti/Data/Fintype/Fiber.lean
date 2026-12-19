/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Ring.Int.Units

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Multiset.Fintype

/-! # Occurrence counts in finite families

`occCount f y` counts the indices at which a family `f` takes the value `y`.
For an infinite fiber its value is zero, following the convention of `Nat.card`.
Occurrence counts regroup sums over a finite family by fibers: each value in a finite set
covering the range is weighted by its occurrence count.

## Main results

* `Function.occCount_pos`: for a finite fiber, the count is positive exactly when it is nonempty.
* `Function.card_occCount_pos_le`: a finite family has at most as many values of positive count
  as indices.
* `Function.occCount_of_subsingleton`: into a subsingleton, every count is the number of indices.
* `Function.occCount_of_injective`: an injective function has count one on its range
  and zero outside.
* `Function.occCount_le_of_comp`, `Function.occCount_lt_of_comp`: comparison along embeddings.
* `Function.occCount_eq_card_preimage`: the count as the cardinality of a singleton preimage.
* `Function.prod_occCount_pow` and its additive form `Function.sum_occCount_nsmul`:
  regroup a product or sum by counting the occurrences of each value.
* `Function.occCount_castSucc`, `Function.occCount_succ`: split off the last or first position.
* `Function.sum_occCount_eq_card`: the total occurrence count is the cardinality of the index type.
* `Function.exists_equiv_of_occCount_eq`, `Function.exists_perm_of_occCount_eq`: equal counts on
  finite families give a bijection of their index types.
* `Function.exists_perm_of_card_filter_eq_neg_one`: two `ℤˣ`-valued families with the same number
  of `-1` entries differ by a permutation of the index type.
* `Function.occCount_subtype_ne`, `Function.exists_equiv_subtype_ne_of_occCount_eq`: deleting the
  indices with value `z` keeps the other counts, so equal counts away from `z` match the
  remaining indices.
* `Finset.prod_filter_subtype_ne`: a product over one fiber ignores the deletion of another.
* `Finset.prod_filter_subtype_ne_equiv`: a product over one fiber is preserved by a value-preserving
  matching of the indices away from another fiber.
* `Function.occCount_eq_count_map_univ`: occurrence counts as multiset multiplicities.
* `Function.exists_equiv_of_map_univ_eq`, `Function.exists_perm_of_map_univ_eq`: equal multisets
  of values give a bijection of the index types.
* `Multiset.exists_map_univ_eq`: enumeration of a multiset by any type of matching size.
* `Multiset.finite_subtype_map_univ_eq`: there are finitely many such enumerations.
* `Nat.card_subtype_perm_of_map_univ_eq`, `Nat.card_subtype_equiv_of_map_univ_eq`: the number of
  permutations or equivalences intertwining families with multiset of values `σ` is
  `∏ y ∈ σ.toFinset, (σ.count y)!`.
* `Nat.card_subtype_map_univ_eq_mul_prod_factorial`: the families on `X` with multiset of values
  `σ` number `(card X)! / ∏ y ∈ σ.toFinset, (σ.count y)!`.
* `Function.occCount_sigma_snd`, `Setoid.exists_equiv_of_sigma_equiv`: occurrence counts on a
  constant sigma type `Σ _ : ι, X` and cancelling a finite nonempty factor from a
  `Setoid`-preserving bijection of sigma types.

-/

public section

open Finset

namespace Function

variable {X S : Type*}

/-- The cardinality of a fiber, counting occurrences of a value in a family. -/
noncomputable def occCount (f : X → S) (y : S) : ℕ := Nat.card {x // f x = y}

/-- Occurrence counts are natural cardinalities of fibers. -/
theorem occCount_def (f : X → S) (y : S) :
    occCount f y = Nat.card {x // f x = y} := (rfl)

/-- The occurrence count is the `Finset.card` of the indices taking the given value. -/
theorem occCount_eq_card_filter [Fintype X] [DecidableEq S] (f : X → S) (y : S) :
    occCount f y = (Finset.univ.filter (fun x => f x = y)).card := by
  rw [occCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The occurrence count as a sum of indicators over the positions. -/
theorem occCount_eq_sum [Fintype X] [DecidableEq S] (w : X → S) (a : S) :
    occCount w a = ∑ i : X, if w i = a then 1 else 0 := by
  rw [occCount_eq_card_filter, card_filter]

/-- When the target fiber is finite, occurrence counts grow along an embedding
preserving the values. -/
theorem occCount_le_of_comp {Y : Type*} {u : X → S} {v : Y → S}
    (e : X ↪ Y) (he : ∀ i, v (e i) = u i) (a : S) [Finite {y // v y = a}] :
    occCount u a ≤ occCount v a := by
  let f : {x // u x = a} ↪ {y // v y = a} :=
    e.subtypeMap (fun {x} hx => (he x).trans hx)
  exact Nat.card_le_card_of_injective f f.injective

/-- When the target fiber is finite, an embedding that misses an occurrence gives a
strictly smaller occurrence count. -/
theorem occCount_lt_of_comp {Y : Type*} {u : X → S} {v : Y → S} {a : S}
    [Finite {y // v y = a}] {j : Y} (e : X ↪ Y) (he : ∀ i, v (e i) = u i)
    (hj : v j = a) (hmiss : ∀ i, e i ≠ j) : occCount u a < occCount v a := by
  let f : {x // u x = a} ↪ {y // v y = a} :=
    e.subtypeMap (fun {x} hx => (he x).trans hx)
  have : Finite {x // u x = a} := Finite.of_injective f f.injective
  let _ := Fintype.ofFinite {x // u x = a}
  let _ := Fintype.ofFinite {y // v y = a}
  rw [occCount_def, occCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem f f.injective (b := ⟨j, hj⟩)
    fun ⟨x, hx⟩ => hmiss x (congrArg Subtype.val hx)

/-- For a finite fiber, positive occurrence count is equivalent to the value being attained. -/
@[simp, grind =]
theorem occCount_pos (f : X → S) (y : S) [Finite {x // f x = y}] :
    0 < occCount f y ↔ ∃ x, f x = y := by
  simp only [occCount_def, Nat.card_pos_iff, nonempty_subtype,
    and_iff_left (inferInstance : Finite {x // f x = y})]

/-- Occurrence counts are the cardinalities of singleton preimages. -/
theorem occCount_eq_card_preimage (f : X → S) (y : S) :
    occCount f y = Nat.card (f ⁻¹' {y}) := by
  rw [occCount_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff])

/-- A value outside the range has occurrence count zero. -/
@[simp]
theorem occCount_of_notMem_range (f : X → S) (y : S) (h : y ∉ Set.range f) :
    occCount f y = 0 := by
  rw [occCount_eq_card_preimage, Set.preimage_singleton_eq_empty.mpr h]
  exact Nat.card_of_isEmpty

/-- A family on a finite index type has at most as many values of positive occurrence count
as there are indices. -/
theorem card_occCount_pos_le [Finite X] (f : X → S) :
    Nat.card {y // 0 < occCount f y} ≤ Nat.card X :=
  -- The values of positive count are exactly the range of `f`.
  (Nat.card_congr (Equiv.subtypeEquivRight fun y =>
    (occCount_pos f y).trans Set.mem_range.symm)).trans_le (Finite.card_range_le f)

/-- Into a type with at most one element, the single value occurs at every index. -/
@[simp]
theorem occCount_of_subsingleton [Subsingleton S] (f : X → S) (y : S) :
    occCount f y = Nat.card X := by
  rw [occCount_def, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)]

/-- An injective function gives occurrence count one precisely on its range. -/
theorem occCount_of_injective (f : X → S) (hinj : Function.Injective f) (y : S)
    [Decidable (∃ x, f x = y)] :
    occCount f y = if ∃ x, f x = y then 1 else 0 := by
  split_ifs with h
  · rw [occCount_eq_card_preimage]
    simpa only [Nat.card_unique] using
      Nat.card_preimage_of_injective hinj (Set.singleton_subset_iff.mpr h)
  · exact occCount_of_notMem_range f y h

/-- Every value of an injective function occurs exactly once. -/
@[simp]
theorem occCount_apply_of_injective (f : X → S) (hinj : Function.Injective f) (x : X) :
    occCount f (f x) = 1 := by
  classical
  rw [occCount_of_injective f hinj, ite_eq_left ⟨x, rfl⟩]

/-- Raising each weight to its occurrence count gives the product over all indices. -/
@[to_additive
  /-- Weighting each value by its occurrence count gives the sum over all indices. -/]
theorem prod_occCount_pow [Fintype X] {K : Type*} [CommMonoid K]
    (f : X → S) {T : Finset S} (hT : ∀ x, f x ∈ T) (weight : S → K) :
    ∏ y ∈ T, weight y ^ occCount f y = ∏ x, weight (f x) := by
  classical
  simpa only [Finset.prod_const, occCount_eq_card_filter] using
    Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := T) (g := f)
      (fun x _ => hT x) weight

/-- Occurrence counts over a finite set containing the range sum to the size of
the original family. -/
theorem sum_occCount_eq_card [Finite X] (f : X → S) {T : Finset S}
    (hT : ∀ x, f x ∈ T) : ∑ y ∈ T, occCount f y = Nat.card X := by
  classical
  let _ := Fintype.ofFinite X
  simpa [Nat.card_eq_fintype_card] using sum_occCount_nsmul f hT (fun _ => (1 : ℕ))

/-- Splitting off the last position: the occurrences of `a` in a word are those in its initial
segment together with a possible occurrence at the last position. -/
theorem occCount_castSucc [DecidableEq S] {n : ℕ} (w : Fin (n + 1) → S) (a : S) :
    occCount (w ∘ Fin.castSucc) a + (if w (Fin.last n) = a then 1 else 0) = occCount w a := by
  rw [occCount_eq_sum, occCount_eq_sum, Fin.sum_univ_castSucc, Function.comp_def]

/-- Splitting off the first position: the occurrences of `a` in a word are those in its final
segment together with a possible occurrence at the first position. -/
theorem occCount_succ [DecidableEq S] {n : ℕ} (w : Fin (n + 1) → S) (a : S) :
    occCount (w ∘ Fin.succ) a + (if w 0 = a then 1 else 0) = occCount w a := by
  rw [occCount_eq_sum, occCount_eq_sum, Fin.sum_univ_succ, Nat.add_comm, Function.comp_def]

/-- Two finite families with equal occurrence counts are related by a bijection of their
index types. -/
theorem exists_equiv_of_occCount_eq {Y : Type*} [Finite X] [Finite Y] {u : X → S} {v : Y → S}
    (h : ∀ a, occCount u a = occCount v a) :
    ∃ σ : X ≃ Y, v ∘ σ = u := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  refine ⟨Equiv.ofFiberEquiv (f := u) (g := v) fun c =>
    Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact (occCount_def u c).symm.trans ((h c).trans (occCount_def v c))), ?_⟩
  funext i
  exact Equiv.ofFiberEquiv_map _ i

/-- Two families on a finite index type with equal occurrence counts differ by a permutation. -/
theorem exists_perm_of_occCount_eq [Finite X] {u v : X → S}
    (h : ∀ a, occCount u a = occCount v a) :
    ∃ σ : Equiv.Perm X, v ∘ σ = u :=
  exists_equiv_of_occCount_eq h

/-- Deleting the indices at which a family takes the value `z` does not change the occurrence
counts of the other values. -/
@[simp]
theorem occCount_subtype_ne (f : X → S) {z a : S} (ha : a ≠ z) :
    occCount (fun x : {x // f x ≠ z} => f x) a = occCount f a := by
  rw [occCount_def, occCount_def]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype (p := fun x => f x ≠ z)
    (q := fun x => f x = a) fun hx => hx ▸ ha)

/-- After deleting the indices at which a family takes the value `z`, the value `z` no longer
occurs. -/
theorem occCount_subtype_ne_self (f : X → S) (z : S) :
    occCount (fun x : {x // f x ≠ z} => f x) z = 0 :=
  occCount_of_notMem_range _ _ fun ⟨x, hx⟩ => x.property hx

/-- Two finite families with the same occurrence counts away from a value `z` are related by a
bijection between the indices at which they do not take the value `z`. -/
theorem exists_equiv_subtype_ne_of_occCount_eq {Y : Type*} [Finite X] [Finite Y] {u : X → S}
    {v : Y → S} {z : S} (h : ∀ a, a ≠ z → occCount u a = occCount v a) :
    ∃ σ : {x // u x ≠ z} ≃ {y // v y ≠ z}, ∀ x, v (σ x) = u x := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_occCount_eq (u := fun x : {x // u x ≠ z} => u x)
    (v := fun y : {y // v y ≠ z} => v y) fun a => by
      obtain rfl | ha := eq_or_ne a z
      · rw [occCount_subtype_ne_self, occCount_subtype_ne_self]
      · rw [occCount_subtype_ne u ha, occCount_subtype_ne v ha, h a ha]
  exact ⟨σ, congrFun hσ⟩

/-- Occurrence counts are the multiplicities in the multiset of values of a finite family. -/
theorem occCount_eq_count_map_univ [Fintype X] [DecidableEq S] (f : X → S) (y : S) :
    occCount f y = (Finset.univ.val.map f).count y := by
  rw [occCount_eq_card_filter, Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  congr 1
  exact Finset.filter_congr fun _ _ => eq_comm

/-- Finite families with the same multiset of values are related by a bijection of their index
types. -/
theorem exists_equiv_of_map_univ_eq {Y : Type*} [Fintype X] [Fintype Y] {u : X → S} {v : Y → S}
    (h : Finset.univ.val.map u = Finset.univ.val.map v) :
    ∃ σ : X ≃ Y, v ∘ σ = u := by
  classical
  apply exists_equiv_of_occCount_eq
  intro a
  rw [occCount_eq_count_map_univ, occCount_eq_count_map_univ, h]

/-- Finite families with the same multiset of values differ by a permutation of their indices. -/
theorem exists_perm_of_map_univ_eq [Fintype X] {u v : X → S}
    (h : Finset.univ.val.map u = Finset.univ.val.map v) :
    ∃ σ : Equiv.Perm X, v ∘ σ = u :=
  exists_equiv_of_map_univ_eq h

/-- The occurrence count of a value along the second projection of a constant sigma type
`Σ _ : ι, X` is `Nat.card ι` times its occurrence count on `X`. -/
theorem occCount_sigma_snd {ι : Type*} (f : X → S) (y : S) :
    occCount (fun p : Σ _ : ι, X ↦ f p.snd) y = Nat.card ι * occCount f y := by
  rw [occCount_def, occCount_def, ← Nat.card_prod]
  exact Nat.card_congr <|
    ((Equiv.subtypeEquiv (Equiv.sigmaEquivProd ι X) fun _ ↦ Iff.rfl).trans
      (Equiv.subtypeProdEquivSigmaSubtype fun (_ : ι) (x : X) ↦ f x = y)).trans
      (Equiv.sigmaEquivProd ι {x : X // f x = y})

end Function

namespace Setoid

/-- If a bijection `(Σ _ : ι, s) ≃ (Σ _ : ι, t)` with finite nonempty `ι` matches each
`s`-coordinate with a `Setoid`-equivalent `t`-coordinate, then there is already a matching
bijection `s ≃ t`. -/
theorem exists_equiv_of_sigma_equiv {ι s t : Type*} [Finite ι] [Nonempty ι] [Finite s] [Finite t]
    (r : Setoid (s ⊕ t)) (eMatch : (Σ _ : ι, s) ≃ (Σ _ : ι, t))
    (heMatch : ∀ p : Σ _ : ι, s, r (.inl p.snd) (.inr (eMatch p).snd)) :
    ∃ e : s ≃ t, ∀ i : s, r (.inl i) (.inr (e i)) := by
  let clsL : s → Quotient r := fun i ↦ Quotient.mk r (.inl i)
  let clsR : t → Quotient r := fun j ↦ Quotient.mk r (.inr j)
  have hocc (c : Quotient r) : Function.occCount clsL c = Function.occCount clsR c := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ι)) ?_
    rw [← Function.occCount_sigma_snd clsL c, ← Function.occCount_sigma_snd clsR c,
      Function.occCount_def, Function.occCount_def]
    exact Nat.card_congr (Equiv.subtypeEquiv eMatch fun p ↦ by
      have hcls : clsL p.snd = clsR (eMatch p).snd := by
        simpa only [clsL, clsR] using Quotient.sound (heMatch p)
      rw [hcls])
  obtain ⟨e, he⟩ := Function.exists_equiv_of_occCount_eq hocc
  exact ⟨e, fun i ↦ Quotient.exact (congrFun he i).symm⟩

end Setoid

namespace Finset

variable {X S : Type*}

/-- A product over the indices at which a family takes a value `a` is unchanged by first deleting
the indices at which it takes another value `z`. -/
@[to_additive /-- A sum over the indices at which a family takes a value `a` is unchanged by first
deleting the indices at which it takes another value `z`. -/]
theorem prod_filter_subtype_ne [Fintype X] [DecidableEq S] {M : Type*} [CommMonoid M]
    (f : X → S) (g : X → M) {z a : S} (ha : a ≠ z) :
    ∏ x ∈ ({x | f x = a} : Finset {x // f x ≠ z}), g x = ∏ x with f x = a, g x := by
  rw [← prod_subtype_of_mem g fun x hx => (mem_filter.1 hx).2 ▸ ha]
  congr 1
  ext
  simp

/-- Matching the indices at which two families do not take a value `z` along a bijection that
preserves the values does not change a product over the indices at which they take another value
`a`. -/
@[to_additive /-- Matching the indices at which two families do not take a value `z` along a
bijection that preserves the values does not change a sum over the indices at which they take
another value `a`. -/]
theorem prod_filter_subtype_ne_equiv {Y : Type*} [Fintype X] [Fintype Y] [DecidableEq S]
    {M : Type*} [CommMonoid M] (u : X → S) (v : Y → S) (g : Y → M) {z a : S}
    (σ : {x // u x ≠ z} ≃ {y // v y ≠ z}) (hσ : ∀ x, v (σ x) = u x) (ha : a ≠ z) :
    ∏ x ∈ ({x | u x = a} : Finset {x // u x ≠ z}), g (σ x) = ∏ y with v y = a, g y := by
  rw [← prod_filter_subtype_ne v g ha, prod_filter, prod_filter]
  exact Fintype.prod_equiv σ _ _ fun x => by simp only [hσ x]

end Finset

namespace Multiset

variable {X S : Type*}

/-- Any multiset with as many entries as a finite type can be enumerated by that type. -/
theorem exists_map_univ_eq [Fintype X] (s : Multiset S) (h : s.card = Fintype.card X) :
    ∃ f : X → S, Finset.univ.val.map f = s := by
  classical
  let e : X ≃ s := Fintype.equivOfCardEq (by simp [h])
  refine ⟨(fun x : s => (x : S)) ∘ e, ?_⟩
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_univ_coe]

/-- There are finitely many families on a finite type with a given multiset of values. -/
instance finite_subtype_map_univ_eq [Fintype X] (s : Multiset S) :
    Finite {f : X → S // Finset.univ.val.map f = s} := by
  classical
  refine Finite.of_injective (β := X → s.toFinset)
    (fun f x ↦ ⟨f.val x, by
      obtain ⟨f, rfl⟩ := f
      simp⟩)
    fun f g h ↦ Subtype.ext <| funext fun x ↦ by simpa using congrFun h x

end Multiset

/-- The permutations of a finite type preserving a function whose multiset of values is `σ` have
cardinality `∏ y ∈ σ.toFinset, (σ.count y)!`. -/
theorem Nat.card_subtype_perm_of_map_univ_eq {X S : Type*} [Fintype X] [DecidableEq S]
    {u : X → S} {σ : Multiset S} (hu : Finset.univ.val.map u = σ) :
    Nat.card {e : Equiv.Perm X // ∀ x, u (e x) = u x} =
      ∏ y ∈ σ.toFinset, Nat.factorial (σ.count y) := by
  classical
  have himg : Finset.univ.image u = σ.toFinset := by
    ext y
    simp [← hu]
  let E : {e : Equiv.Perm X // ∀ x, u (e x) = u x} ≃ {e : Equiv.Perm X // u ∘ e = u} :=
    Equiv.subtypeEquivRight fun e ↦ by simp [funext_iff]
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card', himg]
  refine Finset.prod_congr rfl fun y _ ↦ congrArg Nat.factorial ?_
  rw [← Nat.card_eq_fintype_card, ← Function.occCount_def,
    Function.occCount_eq_count_map_univ, hu]

/-- Between two finite types carrying functions `u` and `v` with the same multiset of values `σ`,
the equivalences intertwining `u` and `v` have cardinality `∏ y ∈ σ.toFinset, (σ.count y)!`. -/
theorem Nat.card_subtype_equiv_of_map_univ_eq {X Y S : Type*} [Fintype X] [Fintype Y]
    [DecidableEq S] {u : X → S} {v : Y → S} {σ : Multiset S}
    (hu : Finset.univ.val.map u = σ) (hv : Finset.univ.val.map v = σ) :
    Nat.card {e : X ≃ Y // ∀ x, v (e x) = u x} =
      ∏ y ∈ σ.toFinset, Nat.factorial (σ.count y) := by
  obtain ⟨e₀, he₀⟩ := Function.exists_equiv_of_occCount_eq (u := u) (v := v) fun y ↦ by
    rw [Function.occCount_eq_count_map_univ, Function.occCount_eq_count_map_univ, hu, hv]
  have he₀' : ∀ x, v (e₀ x) = u x := congrFun he₀
  let E : {g : Equiv.Perm X // ∀ x, u (g x) = u x} ≃ {e : X ≃ Y // ∀ x, v (e x) = u x} :=
    (Equiv.equivCongr (Equiv.refl X) e₀).subtypeEquiv fun g ↦
      forall_congr' fun x ↦ by simp [he₀']
  rw [← Nat.card_congr E, Nat.card_subtype_perm_of_map_univ_eq hu]

/-- The families on a finite type `X` whose multiset of values is `σ`, the arrangements of `σ`
along `X`, number `(card X)! / ∏ y ∈ σ.toFinset, (σ.count y)!`. -/
theorem Nat.card_subtype_map_univ_eq_mul_prod_factorial {X S : Type*} [Fintype X]
    [DecidableEq S] {σ : Multiset S} (hσ : Multiset.card σ = Fintype.card X) :
    Nat.card {u : X → S // Finset.univ.val.map u = σ} *
      ∏ y ∈ σ.toFinset, Nat.factorial (σ.count y) = Nat.factorial (Fintype.card X) := by
  classical
  obtain ⟨u₀, hu₀⟩ := Multiset.exists_map_univ_eq σ hσ
  have hsmul (g : (Equiv.Perm X)ᵈᵐᵃ) : g • u₀ = u₀ ∘ (DomMulAct.mk.symm g : Equiv.Perm X) :=
    funext fun x ↦ by rw [DomMulAct.smul_apply, Equiv.Perm.smul_def, Function.comp_apply]
  -- By orbit–stabilizer for the action of `(Perm X)ᵈᵐᵃ` on `X → S`: the orbit of `u₀` consists of
  -- the arrangements of `σ`, and its stabilizer of the permutations preserving `u₀`.
  let O : MulAction.orbit (Equiv.Perm X)ᵈᵐᵃ u₀ ≃ {u : X → S // Finset.univ.val.map u = σ} :=
    Equiv.subtypeEquivRight fun u ↦ by
      rw [MulAction.mem_orbit_iff]
      refine ⟨?_, fun hu ↦ ?_⟩
      · rintro ⟨g, rfl⟩
        rw [hsmul, ← Multiset.map_map, Multiset.map_univ_val_equiv, hu₀]
      · obtain ⟨e, he⟩ := Function.exists_perm_of_map_univ_eq (hu.trans hu₀.symm)
        exact ⟨DomMulAct.mk e, by rw [hsmul, Equiv.symm_apply_apply, he]⟩
  let T : MulAction.stabilizer (Equiv.Perm X)ᵈᵐᵃ u₀ ≃
      {e : Equiv.Perm X // ∀ x, u₀ (e x) = u₀ x} :=
    DomMulAct.mk.symm.subtypeEquiv fun g ↦ by
      simp only [DomMulAct.mem_stabilizer_iff, funext_iff, Function.comp_apply]
  rw [← Nat.card_subtype_perm_of_map_univ_eq hu₀, ← Nat.card_congr O, ← Nat.card_congr T,
    ← Nat.card_prod, Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup _ u₀),
    ← Nat.card_congr DomMulAct.mk, Nat.card_eq_fintype_card, Fintype.card_perm]

/-- Two `ℤˣ`-valued functions on a finite type with the same number of `-1` entries differ by a
permutation of the domain. -/
theorem Function.exists_perm_of_card_filter_eq_neg_one {ι : Type*} [Fintype ι] {u v : ι → ℤˣ}
    (h : (Finset.univ.filter fun i ↦ u i = -1).card =
      (Finset.univ.filter fun i ↦ v i = -1).card) :
    ∃ e : Equiv.Perm ι, v ∘ e = u := by
  have hocc_sum (f : ι → ℤˣ) :
      Function.occCount f 1 + Function.occCount f (-1) = Nat.card ι := by
    simpa [Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)] using
      Function.sum_occCount_eq_card f (T := ({1, -1} : Finset ℤˣ)) fun i ↦ by
        rcases Int.units_eq_one_or (f i) with h | h <;> simp [h]
  refine Function.exists_perm_of_occCount_eq fun s ↦ ?_
  have hneg : Function.occCount u (-1) = Function.occCount v (-1) := by
    rw [Function.occCount_eq_card_filter, Function.occCount_eq_card_filter, h]
  rcases Int.units_eq_one_or s with rfl | rfl
  · have := hocc_sum u; have := hocc_sum v; omega
  · exact hneg
