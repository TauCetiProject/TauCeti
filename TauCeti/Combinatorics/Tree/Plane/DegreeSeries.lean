/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import TauCeti.RingTheory.PowerSeries.Lagrange.Solution

import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Basic
import TauCeti.Combinatorics.Enumerative.StarsAndBars
import TauCeti.Combinatorics.Tree.Plane.Enumeration
import TauCeti.Combinatorics.Tree.Plane.Leaf.Count
import TauCeti.Data.List.Finite
import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Plane trees with prescribed numbers of children

Let `D` be a set of natural numbers. This module counts the plane trees in which every vertex,
leaves included, has its number of children in `D`. There are none unless `0 ∈ D`, since a finite
tree has a leaf.

With `φ = ∑_{j ∈ D} Xʲ`, the generating function `T` of these trees by their number of vertices is
the only power series with `T = X φ(T)`: a tree is a root, whose number of children is some
`j ∈ D`, with a forest of `j` trees above it. The powers `Tᵏ` are the generating functions of
forests of `k` trees. The coefficients of `φⁿ` count the words of length `n` with letters in `D`
by their sum, and the cycle lemma counts forests by such words: `n` times the number of forests of
`k` trees with `n` vertices is `k` times the number of words of length `n` with letters in `D` whose
sum plus `k` is `n`. For `k ≤ n` these words are counted by the coefficient of `Xⁿ⁻ᵏ` in `φⁿ`; for
`k > n` there are none.

Trees are unlabelled, that is, labelled by `Unit`.

## Main definitions

* `TauCeti.degreeTrees D n`: the plane trees with `n` vertices and all numbers of children in `D`.
* `TauCeti.degreeForests D k n`: the plane forests of `k` trees with `n` vertices and all numbers
  of children in `D`.
* `TauCeti.degreeSeries R D`: the series `∑_{j ∈ D} Xʲ`.
* `TauCeti.degreeTreeSeries R D`: the generating function of `degreeTrees D n`.

## Main results

* `TauCeti.degreeTreeSeries_eq`, `TauCeti.eq_degreeTreeSeries`: the series `T` satisfies
  `T = X φ(T)`, and it is the only series that does.
* `TauCeti.coeff_pow_degreeTreeSeries`: the coefficient of `Xⁿ` in `Tᵏ` is the number of forests of
  `k` trees with `n` vertices.
* `TauCeti.coeff_subst_degreeSeries`: if the coefficients of `Xⁿ` in the powers `fʲ` count types
  `F j`, the coefficient of `Xⁿ` in `φ(f)` counts their disjoint union over `j ∈ D`.
* `TauCeti.coeff_pow_degreeSeries`: the count of words by the coefficients of `φⁿ`.
* `TauCeti.mul_card_degreeForests`, `TauCeti.mul_card_degreeTrees`: the counts of forests and trees
  by words.
* `TauCeti.natCast_mul_card_degreeForests`: for `k ≤ n`, the count of forests by the coefficients
  of `φⁿ`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Proposition I.5, p. 66, and Note I.38, p. 68.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999, §5.4.
* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), 212–249, §4.4.
-/

public section

open PowerSeries

namespace TauCeti

variable {D : Set ℕ} {k n : ℕ}

/-! ### Trees and forests -/

/-- The plane trees with `n` vertices in which every vertex, leaves included, has its number of
children in `D`. -/
def degreeTrees (D : Set ℕ) (n : ℕ) : Set (PlaneTree Unit) :=
  {t | t.size = n ∧ ∀ d ∈ t.degrees, d ∈ D}

/-- The plane forests of `k` trees with `n` vertices in which every vertex, leaves included, has
its number of children in `D`. -/
def degreeForests (D : Set ℕ) (k n : ℕ) : Set (PlaneForest Unit) :=
  {f | f.length = k ∧ f.size = n ∧ ∀ d ∈ f.degrees, d ∈ D}

@[simp] theorem mem_degreeTrees {t : PlaneTree Unit} :
    t ∈ degreeTrees D n ↔ t.size = n ∧ ∀ d ∈ t.degrees, d ∈ D := by
  rw [degreeTrees, Set.mem_ofPred_eq]

@[simp] theorem mem_degreeForests {f : PlaneForest Unit} :
    f ∈ degreeForests D k n ↔ f.length = k ∧ f.size = n ∧ ∀ d ∈ f.degrees, d ∈ D := by
  rw [degreeForests, Set.mem_ofPred_eq]

/-- A tree with root `a` and subtrees `f` has `n + 1` vertices and its numbers of children in `D`
exactly when the number of trees of `f` is in `D` and `f` has `n` vertices and its numbers of
children in `D`. -/
theorem node_mem_degreeTrees_succ_iff {a : Unit} {f : PlaneForest Unit} :
    PlaneTree.node a f ∈ degreeTrees D (n + 1) ↔
      f.length ∈ D ∧ f ∈ degreeForests D f.length n := by
  simp only [mem_degreeTrees, mem_degreeForests, PlaneTree.size_node, PlaneTree.degrees_node,
    List.forall_mem_cons, ← PlaneForest.size_def, Nat.add_comm 1, Nat.add_right_cancel_iff]
  tauto

/-- The empty forest is a forest of `k` trees with `n` vertices exactly when `k` and `n` are `0`;
it has no vertex, so there is no condition on `D`. -/
theorem nil_mem_degreeForests_iff :
    ([] : PlaneForest Unit) ∈ degreeForests D k n ↔ k = 0 ∧ n = 0 := by
  simp [eq_comm]

/-- A tree `t` followed by a forest `f` has its numbers of children in `D` exactly when `t` and `f`
have, and its number of vertices is the sum of theirs. -/
theorem cons_mem_degreeForests_succ_iff {t : PlaneTree Unit} {f : PlaneForest Unit} :
    t :: f ∈ degreeForests D (k + 1) n ↔
      t.size + f.size = n ∧ t ∈ degreeTrees D t.size ∧ f ∈ degreeForests D k f.size := by
  simp only [mem_degreeTrees, mem_degreeForests, List.length_cons, Nat.add_right_cancel_iff,
    PlaneForest.size_cons, PlaneForest.degrees_cons, List.forall_mem_append, true_and]
  tauto

/-- There are finitely many plane trees with `n` vertices and all numbers of children in `D`. -/
instance finite_degreeTrees (D : Set ℕ) (n : ℕ) : Finite (degreeTrees D n) :=
  .of_injective (β := {t : PlaneTree Unit // t.size = n})
    (fun t ↦ ⟨t, (mem_degreeTrees.1 t.property).1⟩) fun _ _ h ↦ Subtype.ext (by simpa using h)

/-- There are finitely many plane forests of `k` trees with `n` vertices and all numbers of children
in `D`: adding a root gives a tree with `n + 1` vertices. -/
instance finite_degreeForests (D : Set ℕ) (k n : ℕ) : Finite (degreeForests D k n) :=
  .of_injective (β := {t : PlaneTree Unit // t.size = n + 1})
    (fun f ↦ ⟨.node () f, by
      rw [PlaneTree.size_node, ← PlaneForest.size_def, (mem_degreeForests.1 f.property).2.1,
        add_comm]⟩)
    fun _ _ h ↦ Subtype.ext (by simpa using congrArg (PlaneTree.children ∘ Subtype.val) h)

/-- There is no tree without vertices. -/
@[simp] theorem degreeTrees_zero (D : Set ℕ) : degreeTrees D 0 = ∅ := by
  ext t
  simp [t.size_pos.ne']

/-- If no vertex may be a leaf, that is, if `0 ∉ D`, there are no trees. -/
theorem degreeTrees_eq_empty_of_zero_notMem (h : 0 ∉ D) (n : ℕ) : degreeTrees D n = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun t ht ↦ ?_
  refine h ((mem_degreeTrees.1 ht).2 0 ?_)
  rw [← List.count_pos_iff, ← PlaneTree.leafCount_def]
  exact t.leafCount_pos

/-- The only forest of `0` trees is the empty one. -/
theorem degreeForests_zero_left (D : Set ℕ) (n : ℕ) :
    degreeForests D 0 n = {f | f = [] ∧ n = 0} := by
  ext f
  simp only [mem_degreeForests, List.length_eq_zero_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨rfl, h, -⟩
    simpa using h.symm
  · rintro ⟨rfl, rfl⟩
    simp

/-- A forest has at most as many trees as vertices, so for `k > n` there is no forest of `k` trees
with `n` vertices. -/
theorem degreeForests_eq_empty_of_lt (D : Set ℕ) (h : n < k) : degreeForests D k n = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun f hf ↦ ?_
  obtain ⟨rfl, rfl, -⟩ := mem_degreeForests.1 hf
  exact h.not_ge (f.sum_degrees_add_length ▸ Nat.le_add_left _ _)

/-- A tree with `n + 1` vertices is a root with a forest of `j ∈ D` trees and `n` vertices. -/
private def degreeTreesSuccEquiv (D : Set ℕ) (n : ℕ) :
    degreeTrees D (n + 1) ≃ Σ j : D, degreeForests D j n where
  toFun
    | ⟨.node _ f, h⟩ => ⟨⟨f.length, (node_mem_degreeTrees_succ_iff.1 h).1⟩,
        ⟨f, (node_mem_degreeTrees_succ_iff.1 h).2⟩⟩
  invFun x := ⟨.node () x.2, node_mem_degreeTrees_succ_iff.2 <| by
    rw [(mem_degreeForests.1 x.2.property).1]
    exact ⟨x.1.property, x.2.property⟩⟩
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by
    rintro ⟨⟨j, hj⟩, ⟨f, hf⟩⟩
    obtain rfl := (mem_degreeForests.1 hf).1
    rfl

/-! ### The generating functions -/

section Series

variable (R : Type*) [Semiring R]

/-- The series `∑_{j ∈ D} Xʲ`. -/
noncomputable def degreeSeries (D : Set ℕ) : R⟦X⟧ :=
  mk (D.indicator 1)

/-- The generating function, by the number of vertices, of the plane trees in which every vertex,
leaves included, has its number of children in `D`. -/
noncomputable def degreeTreeSeries (D : Set ℕ) : R⟦X⟧ :=
  mk fun n ↦ (Nat.card (degreeTrees D n) : R)

@[simp] theorem coeff_degreeSeries (D : Set ℕ) (n : ℕ) :
    coeff n (degreeSeries R D) = D.indicator 1 n := by
  rw [degreeSeries, coeff_mk]

/-- The constant term of `degreeSeries R D` is `1` if `0 ∈ D` and `0` otherwise. -/
@[simp] theorem constantCoeff_degreeSeries (D : Set ℕ) :
    constantCoeff (degreeSeries R D) = D.indicator 1 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_degreeSeries]

@[simp] theorem coeff_degreeTreeSeries (D : Set ℕ) (n : ℕ) :
    coeff n (degreeTreeSeries R D) = Nat.card (degreeTrees D n) := by
  rw [degreeTreeSeries, coeff_mk]

@[simp] theorem constantCoeff_degreeTreeSeries (D : Set ℕ) :
    constantCoeff (degreeTreeSeries R D) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp

variable {R} in
@[simp] theorem map_degreeSeries {S : Type*} [Semiring S] (g : R →+* S) (D : Set ℕ) :
    map g (degreeSeries R D) = degreeSeries S D := by
  ext n
  by_cases h : n ∈ D <;> simp [h]

variable {R} in
@[simp] theorem map_degreeTreeSeries {S : Type*} [Semiring S] (g : R →+* S) (D : Set ℕ) :
    map g (degreeTreeSeries R D) = degreeTreeSeries S D := by
  ext n
  simp

/-- The coefficient of `Xᵐ` in `(∑_{j ∈ D} Xʲ)ⁿ` is the number of words of length `n` with letters
in `D` and sum `m`. -/
theorem coeff_pow_degreeSeries (D : Set ℕ) (n m : ℕ) :
    coeff m (degreeSeries R D ^ n) =
      Nat.card {w : Fin n → ℕ // (∀ i, w i ∈ D) ∧ ∑ i, w i = m} := by
  have hprod (v : List ℕ) : (v.map fun d ↦ coeff d (degreeSeries R D)).prod =
      {v : List ℕ | ∀ d ∈ v, d ∈ D}.indicator 1 v := by
    induction v with
    | nil => simp
    | cons d v ih =>
      rw [List.map_cons, List.prod_cons, ih, coeff_degreeSeries]
      classical by_cases hd : d ∈ D <;> simp [Set.indicator_apply, hd]
  have hfin : {v : List ℕ | v.length = n ∧ v.sum = m ∧ ∀ d ∈ v, d ∈ D}.Finite :=
    (finite_setOf_length_eq_and_sum_le n m).subset fun v hv ↦ ⟨hv.1, hv.2.1.le⟩
  rw [← List.card_length_sum_mem_eq_card_fin_sum D (· = m) n,
    coeff_pow_eq_finsum_prod_map]
  simp only [hprod, finsum_mem_def, Set.indicator_indicator, ← Set.ofPred_and, and_assoc]
  rw [← finsum_mem_def, finsum_mem_eq_finite_toFinset_sum _ hfin]
  simp only [Pi.one_apply, Finset.sum_const, nsmul_one]
  rw [← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq, Set.coe_ofPred]

/-- The coefficient of `Xⁿ` in the `k`-th power of the generating function of trees is the number
of forests of `k` trees with `n` vertices. -/
theorem coeff_pow_degreeTreeSeries (D : Set ℕ) (k n : ℕ) :
    coeff n (degreeTreeSeries R D ^ k) = Nat.card (degreeForests D k n) := by
  -- A forest is a list of trees, and its size is the sum of theirs.
  have hT : degreeTreeSeries R D =
      mk fun i ↦ (Nat.card {t : PlaneTree Unit // (∀ d ∈ t.degrees, d ∈ D) ∧ t.size = i} : R) := by
    ext i
    rw [coeff_degreeTreeSeries, coeff_mk,
      Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_degreeTrees.trans and_comm)]
  rw [hT, (CombinatorialClass.finite_and_coeff_pow_powerSeriesMk_natCard _ PlaneTree.size
    (fun i ↦ .of_equiv (degreeTrees D i)
      (Equiv.subtypeEquivRight fun _ ↦ mem_degreeTrees.trans and_comm)) R k n).2]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ ?_))
  simp only [mem_degreeForests, PlaneForest.size_def, PlaneForest.degrees_eq_flatMap,
    List.mem_flatMap, forall_exists_index, and_imp]
  tauto

end Series

/-- Forests of one tree are counted by trees. -/
theorem card_degreeForests_one (D : Set ℕ) (n : ℕ) :
    Nat.card (degreeForests D 1 n) = Nat.card (degreeTrees D n) := by
  simpa only [pow_one, coeff_degreeTreeSeries, Nat.cast_id] using
    (coeff_pow_degreeTreeSeries ℕ D 1 n).symm

/-! ### The functional equation -/

section Equation

variable (R : Type*) [CommRing R]

variable {R} in
/-- If the coefficient of `Xⁿ` in `fʲ` counts a type `F j` for each `j ∈ D`, and these types have
finitely many elements altogether, then the coefficient of `Xⁿ` in `∑_{j ∈ D} fʲ` counts their
disjoint union. -/
theorem coeff_subst_degreeSeries {f : R⟦X⟧} (hf : HasSubst f) {F : D → Type*}
    [Finite (Σ j, F j)] (hF : ∀ j : D, coeff n (f ^ (j : ℕ)) = Nat.card (F j)) :
    coeff n ((degreeSeries R D).subst f) = Nat.card (Σ j, F j) := by
  have hfib (j : D) : Finite (F j) := .of_injective (Sigma.mk j) sigma_mk_injective
  have hsupp : (Function.support fun j ↦ Nat.card (F j)).Finite :=
    (Set.finite_range (Sigma.fst : (Σ j, F j) → D)).subset fun j hj ↦
      have ⟨x⟩ := (Nat.card_ne_zero.1 hj).1
      ⟨⟨j, x⟩, rfl⟩
  calc coeff n ((degreeSeries R D).subst f)
      = ∑ᶠ j ∈ D, coeff n (f ^ j) := by
        rw [coeff_subst' hf, finsum_mem_def]
        refine finsum_congr fun j ↦ ?_
        by_cases hj : j ∈ D <;> simp [hj]
    _ = ∑ᶠ j : D, (Nat.card (F j) : R) := by
        rw [← finsum_set_coe_eq_finsum_mem]
        exact finsum_congr hF
    _ = Nat.card (Σ j, F j) := by
        rw [Nat.card_sigma_eq_finsum]
        exact ((Nat.castAddMonoidHom R).map_finsum hsupp).symm

/-- The generating function `T` of plane trees with all numbers of children in `D` satisfies
`T = X ∑_{j ∈ D} Tʲ`. -/
theorem degreeTreeSeries_eq (D : Set ℕ) :
    degreeTreeSeries R D = X * (degreeSeries R D).subst (degreeTreeSeries R D) := by
  have hT : HasSubst (degreeTreeSeries R D) := .of_constantCoeff_zero' (by simp)
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have e := degreeTreesSuccEquiv D n
    have := Finite.of_equiv _ e
    rw [coeff_succ_X_mul, coeff_degreeTreeSeries, Nat.card_congr e,
      coeff_subst_degreeSeries hT fun j ↦ coeff_pow_degreeTreeSeries R D j n]

/-- The generating function of plane trees with all numbers of children in `D` is the solution of
`f = X φ(f)` for `φ = ∑_{j ∈ D} Xʲ`. -/
theorem degreeTreeSeries_eq_lagrangeSolution (D : Set ℕ) :
    degreeTreeSeries R D = lagrangeSolution (degreeSeries R D) :=
  eq_lagrangeSolution (degreeTreeSeries_eq R D)

variable {R} in
/-- The generating function of plane trees with all numbers of children in `D` is the only power
series `f` with `f = X ∑_{j ∈ D} fʲ`. Such an `f` has constant term `0`, being a multiple of
`X`, so this need not be assumed. -/
theorem eq_degreeTreeSeries {f : R⟦X⟧} (h : f = X * (degreeSeries R D).subst f) :
    f = degreeTreeSeries R D :=
  (eq_lagrangeSolution h).trans (degreeTreeSeries_eq_lagrangeSolution R D).symm

end Equation

/-! ### The count of forests by words -/

/-- **The number of plane forests with prescribed numbers of children**: `n` times the number of
forests of `k` trees with `n` vertices and all numbers of children in `D` is `k` times the number
of words of length `n` with letters in `D` whose sum plus `k` is `n`. For `k > n` there are no such
forests and no such words. -/
theorem mul_card_degreeForests (D : Set ℕ) (k n : ℕ) :
    n * Nat.card (degreeForests D k n) =
      k * Nat.card {w : Fin n → ℕ // (∀ i, w i ∈ D) ∧ ∑ i, w i + k = n} := by
  have h := PlaneForest.mul_card_planeForest_size_eq_mul_card_length_sum_of_forall_rotate k n
    (fun w ↦ ∀ d ∈ w, d ∈ D) fun w i hw d hd ↦ hw d (List.mem_rotate.1 hd)
  rw [← List.card_length_sum_mem_eq_card_fin_sum D (· + k = n) n, ← h]
  exact congrArg (n * ·) (Nat.card_congr (.subtypeEquivRight fun _ ↦ mem_degreeForests))

/-- **The number of plane trees with prescribed numbers of children**: `n` times the number of trees
with `n` vertices and all numbers of children in `D` is the number of words of length `n` with
letters in `D` whose sum plus one is `n`. -/
theorem mul_card_degreeTrees (D : Set ℕ) (n : ℕ) :
    n * Nat.card (degreeTrees D n) =
      Nat.card {w : Fin n → ℕ // (∀ i, w i ∈ D) ∧ ∑ i, w i + 1 = n} := by
  rw [← card_degreeForests_one, mul_card_degreeForests, one_mul]

/-- **Lagrange inversion for plane forests with prescribed numbers of children**: for `k ≤ n`, `n`
times the number of forests of `k` trees with `n` vertices and all numbers of children in `D` is
`k` times the coefficient of `Xⁿ⁻ᵏ` in `(∑_{j ∈ D} Xʲ)ⁿ`. -/
theorem natCast_mul_card_degreeForests (R : Type*) [Semiring R] (D : Set ℕ) (hkn : k ≤ n) :
    (n : R) * Nat.card (degreeForests D k n) = k * coeff (n - k) (degreeSeries R D ^ n) := by
  rw [coeff_pow_degreeSeries, ← Nat.cast_mul, mul_card_degreeForests, Nat.cast_mul]
  simp only [eq_tsub_iff_add_eq_of_le hkn]

end TauCeti
