/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.RootedForest.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Algebra.BigOperators.Finset.Powerset

/-!
# The forest polynomial

Let `V` be a vertex type with `n` elements and `x : V → S` a family of weights in a commutative
semiring. Give a rooted forest `p : V → Option V` the weight `∏ v, x v ^ numChildren p v`, in which
every vertex that is not a root contributes the variable of its parent. The total weight of the
rooted forests with a prescribed root set `R ≠ V` is

`(∑ v ∈ R, x v) * (∑ v, x v) ^ (n - #R - 1)`,

the forest volume formula. For `n ≥ 1`, summed over the root sets of a given size `k ≥ 1` it becomes
`(n - 1).choose (k - 1) * (∑ v, x v) ^ (n - k)`, and summed over all rooted forests, with a further
factor `u` for each root, `u * (u + ∑ v, x v) ^ (n - 1)`. At `x = 1` and `u = 1` this counts the
rooted forests on `n` vertices: there are `(n + 1) ^ (n - 1)`. This count also holds for `n = 0`,
where the only rooted forest is the empty one, of weight `1`.

## Main results

* `TauCeti.sum_prod_pow_numChildren_of_rootSet_eq_sum_subtype`: deleting the roots expresses the
  polynomial of the rooted forests on `V` with root set `R` by the rooted forests on the other
  vertices, with a factor `∑ v ∈ R, x v` for each of their roots.
* `TauCeti.sum_prod_pow_numChildren_of_rootSet_eq`: the forest polynomial for a root set `R ≠ V`;
  `TauCeti.sum_prod_pow_numChildren_of_rootSet_eq_univ` is the case `R = V`, where it is `1`.
* `TauCeti.sum_prod_pow_numChildren_of_card_rootSet_eq`: the forest polynomial for `k ≥ 1` roots on
  `n ≥ 1` vertices.
* `TauCeti.sum_pow_card_rootSet_mul_prod_pow_numChildren`: all rooted forests on `n ≥ 1` vertices,
  by number of roots and numbers of children.
* `TauCeti.card_isRootedForest_card_rootSet_eq`: the number of rooted forests on `n ≥ 1` vertices
  with `k ≥ 1` roots.
* `TauCeti.card_isRootedForest`: the number of rooted forests on `n` vertices.

## Implementation notes

Deleting the root set `R` of a rooted forest leaves a rooted forest on the vertices off `R`, whose
roots are the vertices with parent in `R`. A rooted forest `q` off `R` arises from as many forests
as there are choices of a parent in `R` for each root of `q`, and the weights of these choices sum
to `(∑ v ∈ R, x v) ^ #(rootSet q)`. The formula follows by induction on the number of vertices, the
sum over the root sets of `q` being evaluated by the binomial theorem. All of this takes place in
the given semiring, without subtraction.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999, §5.3,
  pp. 29–30: the polynomials `F(V, S)` and Theorem 5.3.4, equation (5.47), and p. 25,
  Proposition 5.3.2, for the number of all rooted forests.
* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer,
  2006, equations (10.1) and (10.3), the forest volume formula, p. 209 of the author's online
  version.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0),
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, files
  `EnumerativeCombinatorics/Tree/PlantedForestDegree.lean`,
  `EnumerativeCombinatorics/Tree/DegreeSequence.lean` and
  `EnumerativeCombinatorics/Tree/PlantedForestCount.lean` (there `numPlantedForests_eq_choose_pred`
  is the number of forests with `k` roots). The statements and the proof by deleting
  the roots are adapted from there, from polynomials over `ℤ` to weights in a commutative semiring.
-/

public section

open Finset

namespace TauCeti

universe u

variable {V : Type u} [DecidableEq V] {S : Type*} [CommSemiring S]

/-! ### Deleting the roots -/

section DeleteRoots

variable (R : Finset V)

/-- The parent function on the vertices off `R` obtained from `p` by deleting `R`: a vertex whose
parent lies in `R` becomes a root. -/
private def deleteRoots (p : V → Option V) (u : {v // v ∉ R}) : Option {v // v ∉ R} :=
  (p u).bind fun w ↦ if h : w ∉ R then some ⟨w, h⟩ else none

private theorem deleteRoots_eq_some_iff {p : V → Option V} {u w : {v // v ∉ R}} :
    deleteRoots R p u = some w ↔ p u = some ↑w := by
  cases h : p u with
  | none => simp [deleteRoots, h]
  | some v =>
    by_cases hv : v ∈ R
    · have : v ≠ w := fun hvw ↦ w.property (hvw ▸ hv)
      simp [deleteRoots, h, hv, this]
    · simp [deleteRoots, h, hv, Subtype.ext_iff]

private theorem deleteRoots_eq_none_iff {p : V → Option V} {u : {v // v ∉ R}} :
    deleteRoots R p u = none ↔ ∀ w, p u = some w → w ∈ R := by
  cases h : p u with
  | none => simp [deleteRoots, h]
  | some v => simp [deleteRoots, h]

/-- The possible parents of `v` in a forest with root set `R` from which deleting `R` leaves `q`:
none for `v ∈ R`, the parent under `q` if there is one, and any vertex of `R` for a root of `q`. -/
private def parentChoices (q : {v // v ∉ R} → Option {v // v ∉ R}) (v : V) : Finset (Option V) :=
  if h : v ∈ R then {none} else (q ⟨v, h⟩).elim (R.map .some) fun w ↦ {some ↑w}

private theorem parentChoices_of_mem (q : {v // v ∉ R} → Option {v // v ∉ R}) {v : V}
    (h : v ∈ R) : parentChoices R q v = {none} := by
  simp [parentChoices, h]

private theorem parentChoices_coe (q : {v // v ∉ R} → Option {v // v ∉ R}) (u : {v // v ∉ R}) :
    parentChoices R q u = (q u).elim (R.map .some) fun w ↦ {some ↑w} := by
  simp [parentChoices, u.property]

variable {R} [Fintype V]

/-- The parent functions with root set `R` from which deleting `R` leaves `q` are those choosing
the parent of every vertex among `parentChoices R q`. -/
private theorem mem_piFinset_parentChoices_iff {p : V → Option V}
    {q : {v // v ∉ R} → Option {v // v ∉ R}} :
    p ∈ Fintype.piFinset (parentChoices R q) ↔ rootSet p = R ∧ deleteRoots R p = q := by
  have hoff (u : {v // v ∉ R}) :
      p u ∈ parentChoices R q u ↔ p u ≠ none ∧ deleteRoots R p u = q u := by
    rw [parentChoices_coe]
    cases hq : q u with
    | none => cases hp : p u <;> simp [deleteRoots_eq_none_iff, hp]
    | some w => simp +contextual [deleteRoots_eq_some_iff]
  have hsplit : p ∈ Fintype.piFinset (parentChoices R q) ↔
      (∀ v ∈ R, p v = none) ∧ ∀ u : {v // v ∉ R}, p u ≠ none ∧ deleteRoots R p u = q u := by
    simp only [Fintype.mem_piFinset, ← hoff]
    refine ⟨fun h ↦ ⟨fun v hv ↦ ?_, fun u ↦ h u⟩, fun h v ↦ ?_⟩
    · simpa [parentChoices_of_mem R q hv] using h v
    · by_cases hv : v ∈ R
      · simpa [parentChoices_of_mem R q hv] using h.1 v hv
      · exact h.2 ⟨v, hv⟩
  rw [hsplit, forall_and, ← and_assoc, ← funext_iff]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, ?_⟩
  · ext v
    exact ⟨fun hv ↦ by_contra fun hvR ↦ h.2 ⟨v, hvR⟩ (mem_rootSet.1 hv),
      fun hv ↦ mem_rootSet.2 (h.1 v hv)⟩
  · rintro rfl
    exact ⟨fun v ↦ mem_rootSet.1, fun u hu ↦ u.property (mem_rootSet.2 hu)⟩

/-- Deleting the roots of a parent function neither creates nor destroys cycles. -/
private theorem isRootedForest_deleteRoots_iff {p : V → Option V} (hR : rootSet p = R) :
    IsRootedForest (deleteRoots R p) ↔ IsRootedForest p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_forall_apply_eq_some (↑) fun _ _ ↦
    (deleteRoots_eq_some_iff R).1⟩
  rw [isRootedForest_iff_wellFounded] at h ⊢
  -- The roots have no parents, and the other vertices are handled by induction off `R`.
  have hroot {v : V} (hv : v ∈ R) : Acc (fun u v ↦ p v = some u) v := by
    rw [← hR, mem_rootSet] at hv
    exact ⟨v, fun u hu ↦ by simp [hv] at hu⟩
  have hoff (u : {v // v ∉ R}) : Acc (fun u v ↦ p v = some u) (u : V) := by
    induction u using h.induction with
    | _ u ih =>
      refine Acc.intro _ fun w hw ↦ ?_
      by_cases hwR : w ∈ R
      · exact hroot hwR
      · exact ih ⟨w, hwR⟩ ((deleteRoots_eq_some_iff R).2 hw)
  exact ⟨fun v ↦ if hv : v ∈ R then hroot hv else hoff ⟨v, hv⟩⟩

/-- **Deleting the roots.** The total weight of the rooted forests with root set `R` is a sum over
all rooted forests `q` on the vertices off `R`: each root of `q` has its parent in `R` and
contributes the factor `∑ v ∈ R, x v`, and the other vertices keep their parents. -/
theorem sum_prod_pow_numChildren_of_rootSet_eq_sum_subtype (x : V → S) (R : Finset V) :
    ∑ p : V → Option V with IsRootedForest p ∧ rootSet p = R, ∏ v, x v ^ numChildren p v =
      ∑ q : {v // v ∉ R} → Option {v // v ∉ R} with IsRootedForest q,
        (∑ v ∈ R, x v) ^ #(rootSet q) * ∏ u : {v // v ∉ R}, x u ^ numChildren q u := by
  have hmaps : ∀ p ∈ ({p | IsRootedForest p ∧ rootSet p = R} : Finset (V → Option V)),
      deleteRoots R p ∈ ({q | IsRootedForest q} : Finset ({v // v ∉ R} → Option {v // v ∉ R})) := by
    intro p hp
    rw [mem_filter_univ] at hp ⊢
    exact (isRootedForest_deleteRoots_iff hp.2).2 hp.1
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [mem_filter_univ] at hq
  have hfiber : ({p ∈ {p : V → Option V | IsRootedForest p ∧ rootSet p = R} |
      deleteRoots R p = q} : Finset (V → Option V)) = Fintype.piFinset (parentChoices R q) := by
    ext p
    rw [mem_filter, mem_filter_univ, mem_piFinset_parentChoices_iff, and_assoc,
      and_iff_right_iff_imp]
    rintro ⟨hR, rfl⟩
    exact (isRootedForest_deleteRoots_iff hR).1 hq
  have hmonomial (p : V → Option V) : ∏ v, x v ^ numChildren p v = ∏ v, (p v).elim 1 x := by
    simp [prod_elim_eq_pow_card_rootSet_mul_prod_pow_numChildren]
  have hon : ∏ v ∈ R, ∑ o ∈ parentChoices R q v, o.elim 1 x = 1 :=
    prod_eq_one fun v hv ↦ by simp [parentChoices_of_mem R q hv]
  have hoff (u : {v // v ∉ R}) :
      ∑ o ∈ parentChoices R q u, o.elim 1 x = (q u).elim (∑ v ∈ R, x v) fun w ↦ x w := by
    rw [parentChoices_coe]
    cases q u <;> simp
  simp only [hfiber, hmonomial]
  rw [← prod_univ_sum (parentChoices R q) fun _ o ↦ o.elim 1 x,
    ← prod_mul_prod_compl R, hon, one_mul, prod_subtype Rᶜ fun _ ↦ mem_compl,
    ← prod_elim_eq_pow_card_rootSet_mul_prod_pow_numChildren]
  exact prod_congr rfl fun u _ ↦ hoff u

end DeleteRoots

/-! ### The forest polynomial -/

variable [Fintype V]

/-- **The forest polynomial at `R = V`.** The only rooted forest in which every vertex is a root has
no parents, and its weight is `1`. -/
theorem sum_prod_pow_numChildren_of_rootSet_eq_univ (x : V → S) :
    ∑ p : V → Option V with IsRootedForest p ∧ rootSet p = univ, ∏ v, x v ^ numChildren p v =
      1 := by
  have h : ({p | IsRootedForest p ∧ rootSet p = univ} : Finset (V → Option V)) =
      {fun _ ↦ none} := by
    ext p
    simp +contextual [and_iff_right_of_imp]
  rw [h, sum_singleton]
  simp

/-- The forest polynomial for `k` roots, deduced from the forest polynomials for given root
sets. -/
private theorem sum_card_rootSet_eq_of_forall (x : V → S)
    (h : ∀ R : Finset V, R ≠ univ →
      ∑ p : V → Option V with IsRootedForest p ∧ rootSet p = R, ∏ v, x v ^ numChildren p v =
        (∑ v ∈ R, x v) * (∑ v, x v) ^ (Fintype.card V - #R - 1))
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    ∑ p : V → Option V with IsRootedForest p ∧ #(rootSet p) = k, ∏ v, x v ^ numChildren p v =
      ((Fintype.card V - 1).choose (k - 1) : S) * (∑ v, x v) ^ (Fintype.card V - k) := by
  have hmaps : ∀ p ∈ ({p | IsRootedForest p ∧ #(rootSet p) = k} : Finset (V → Option V)),
      rootSet p ∈ powersetCard k univ := by simp
  have hfiber : ∀ R ∈ powersetCard k (univ : Finset V),
      ∑ p ∈ ({p | IsRootedForest p ∧ #(rootSet p) = k} : Finset (V → Option V)) with rootSet p = R,
          ∏ v, x v ^ numChildren p v =
        ∑ p : V → Option V with IsRootedForest p ∧ rootSet p = R, ∏ v, x v ^ numChildren p v := by
    intro R hR
    rw [filter_filter]
    refine sum_congr (filter_congr fun p _ ↦ ?_) fun _ _ ↦ rfl
    rw [and_assoc, and_congr_right_iff, and_iff_right_iff_imp]
    rintro - rfl
    exact (mem_powersetCard.1 hR).2
  rw [← sum_fiberwise_of_maps_to hmaps, sum_congr rfl hfiber]
  obtain rfl | hlt := hkn.eq_or_lt
  · rw [← card_univ, powersetCard_self, sum_singleton, sum_prod_pow_numChildren_of_rootSet_eq_univ]
    simp
  · have hR : ∀ R ∈ powersetCard k (univ : Finset V),
        ∑ p : V → Option V with IsRootedForest p ∧ rootSet p = R, ∏ v, x v ^ numChildren p v =
          (∑ v ∈ R, x v) * (∑ v, x v) ^ (Fintype.card V - k - 1) := by
      intro R hR
      obtain rfl := (mem_powersetCard.1 hR).2
      exact h R fun hu ↦ hlt.ne ((card_eq_iff_eq_univ R).2 hu)
    rw [sum_congr rfl hR, ← sum_mul, sum_powersetCard_sum hk, card_univ, nsmul_eq_mul, mul_assoc,
      ← pow_succ', Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)]

/-- The weighted sum over all rooted forests, deduced from the forest polynomials for given root
sets. -/
private theorem sum_isRootedForest_of_forall [Nonempty V] (u : S) (x : V → S)
    (h : ∀ R : Finset V, R ≠ univ →
      ∑ p : V → Option V with IsRootedForest p ∧ rootSet p = R, ∏ v, x v ^ numChildren p v =
        (∑ v ∈ R, x v) * (∑ v, x v) ^ (Fintype.card V - #R - 1)) :
    ∑ p : V → Option V with IsRootedForest p, u ^ #(rootSet p) * ∏ v, x v ^ numChildren p v =
      u * (u + ∑ v, x v) ^ (Fintype.card V - 1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := V))
  -- Group the forests by the number `k + 1` of roots, with `k ≤ m = n - 1`.
  have hmaps : ∀ p ∈ ({p | IsRootedForest p} : Finset (V → Option V)),
      #(rootSet p) - 1 ∈ range (m + 1) := by
    intro p _
    have := card_le_univ (rootSet p)
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to hmaps, hm, Nat.add_sub_cancel, add_pow, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k + 1 ≤ Fintype.card V := by
    rw [mem_range] at hk
    omega
  have hfiber : ({p ∈ {p : V → Option V | IsRootedForest p} | #(rootSet p) - 1 = k} :
      Finset (V → Option V)) = ({p | IsRootedForest p ∧ #(rootSet p) = k + 1} : Finset _) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, and_congr_right_iff]
    intro hp
    have := hp.rootSet_nonempty.card_pos
    omega
  have hpow : ∀ p ∈ ({p | IsRootedForest p ∧ #(rootSet p) = k + 1} : Finset (V → Option V)),
      u ^ #(rootSet p) * ∏ v, x v ^ numChildren p v =
        u ^ (k + 1) * ∏ v, x v ^ numChildren p v := by
    intro p hp
    rw [((mem_filter_univ p).1 hp).2]
  rw [hfiber, sum_congr rfl hpow, ← mul_sum,
    sum_card_rootSet_eq_of_forall x h (Nat.le_add_left 1 k) hkm, hm, Nat.add_sub_cancel,
    Nat.add_sub_cancel, Nat.add_sub_add_right]
  ring

/-- **The forest polynomial.** For a root set `R ≠ V` on `n` vertices, the rooted forests with root
set `R`, weighted by `x v` for each child of `v`, have total weight
`(∑ v ∈ R, x v) * (∑ v, x v) ^ (n - #R - 1)`. For `R = V` the total weight is `1`, see
`TauCeti.sum_prod_pow_numChildren_of_rootSet_eq_univ`. -/
theorem sum_prod_pow_numChildren_of_rootSet_eq (x : V → S) {R : Finset V} (hR : R ≠ univ) :
    ∑ p : V → Option V with IsRootedForest p ∧ rootSet p = R, ∏ v, x v ^ numChildren p v =
      (∑ v ∈ R, x v) * (∑ v, x v) ^ (Fintype.card V - #R - 1) := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    subst hn
    obtain ⟨w, hw⟩ : ∃ w, w ∉ R := by simpa [eq_univ_iff_forall] using hR
    obtain rfl | hne := R.eq_empty_or_nonempty
    · -- A rooted forest on a nonempty vertex type has a root.
      have : Nonempty V := ⟨w⟩
      rw [sum_empty, zero_mul, filter_eq_empty_iff.2, sum_empty]
      exact fun p _ hp ↦ hp.1.rootSet_nonempty.ne_empty hp.2
    · have : Nonempty {v // v ∉ R} := ⟨⟨w, hw⟩⟩
      have hcard : Fintype.card {v // v ∉ R} = Fintype.card V - #R := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      have hlt : Fintype.card {v // v ∉ R} < Fintype.card V := by
        have := hne.card_pos
        have := card_le_univ R
        omega
      have hsum : ∑ v ∈ R, x v + ∑ v : {v // v ∉ R}, x v = ∑ v, x v := by
        rw [← sum_add_sum_compl R, sum_subtype Rᶜ fun _ ↦ mem_compl]
      rw [sum_prod_pow_numChildren_of_rootSet_eq_sum_subtype,
        sum_isRootedForest_of_forall _ (fun u : {v // v ∉ R} ↦ x u)
          fun R' hR' ↦ ih _ hlt _ hR' rfl, hsum, hcard]

/-- **The forest polynomial for `k` roots.** For `n ≥ 1` and `k ≥ 1`, the rooted forests on `n`
vertices with `k` roots, weighted by `x v` for each child of `v`, have total weight
`(n - 1).choose (k - 1) * (∑ v, x v) ^ (n - k)`. For `k > n` there are none, and the binomial
coefficient is `0`. -/
theorem sum_prod_pow_numChildren_of_card_rootSet_eq [Nonempty V] (x : V → S) {k : ℕ}
    (hk : k ≠ 0) :
    ∑ p : V → Option V with IsRootedForest p ∧ #(rootSet p) = k, ∏ v, x v ^ numChildren p v =
      ((Fintype.card V - 1).choose (k - 1) : S) * (∑ v, x v) ^ (Fintype.card V - k) := by
  obtain hkn | hkn := le_or_gt k (Fintype.card V)
  · exact sum_card_rootSet_eq_of_forall x (fun _ ↦ sum_prod_pow_numChildren_of_rootSet_eq x)
      (Nat.one_le_iff_ne_zero.2 hk) hkn
  · have := Fintype.card_pos (α := V)
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, filter_eq_empty_iff.2,
      sum_empty]
    exact fun p _ hp ↦ (hp.2 ▸ card_le_univ (rootSet p)).not_gt hkn

/-- **The polynomial of all rooted forests.** On `n ≥ 1` vertices, the rooted forests weighted by
`u` for each root and `x v` for each child of `v` have total weight
`u * (u + ∑ v, x v) ^ (n - 1)`. -/
theorem sum_pow_card_rootSet_mul_prod_pow_numChildren [Nonempty V] (u : S) (x : V → S) :
    ∑ p : V → Option V with IsRootedForest p, u ^ #(rootSet p) * ∏ v, x v ^ numChildren p v =
      u * (u + ∑ v, x v) ^ (Fintype.card V - 1) :=
  sum_isRootedForest_of_forall u x fun _ ↦ sum_prod_pow_numChildren_of_rootSet_eq x

variable (V) in
/-- **The number of rooted forests with `k` roots.** On `n ≥ 1` vertices and for `k ≥ 1` there are
`(n - 1).choose (k - 1) * n ^ (n - k)` of them. -/
theorem card_isRootedForest_card_rootSet_eq [Nonempty V] {k : ℕ} (hk : k ≠ 0) :
    #{p : V → Option V | IsRootedForest p ∧ #(rootSet p) = k} =
      (Fintype.card V - 1).choose (k - 1) * Fintype.card V ^ (Fintype.card V - k) := by
  simpa using sum_prod_pow_numChildren_of_card_rootSet_eq (1 : V → ℕ) hk

variable (V) in
/-- **The number of rooted forests.** There are `(n + 1) ^ (n - 1)` rooted forests on `n` vertices.
For `n = 0` the subtraction is truncated and the only rooted forest is the empty one. -/
theorem card_isRootedForest :
    #{p : V → Option V | IsRootedForest p} = (Fintype.card V + 1) ^ (Fintype.card V - 1) := by
  obtain _ | _ := isEmpty_or_nonempty V
  · have h (p : V → Option V) : IsRootedForest p :=
      isRootedForest_iff_exists_iterate.2 fun v ↦ isEmptyElim v
    simp [h]
  · simpa [add_comm] using sum_pow_card_rootSet_mul_prod_pow_numChildren (V := V) (1 : ℕ) 1

end TauCeti
