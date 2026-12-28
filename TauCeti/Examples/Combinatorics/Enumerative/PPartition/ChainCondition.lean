/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.Tactic.DeriveFintype
public import TauCeti.Combinatorics.Enumerative.PPartition.ChainCondition
public import TauCeti.Order.Grade.HeightShift

import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.Enumerative.PPartition.Chain
import TauCeti.Order.Grade
import TauCeti.Order.Grade.Height
import TauCeti.Order.KrullDimension
import TauCeti.Order.Sum.Cover

/-!
# Worked checks for the chain conditions on a poset

These examples evaluate the comajor index polynomial and the order polynomial on small posets, and
show that the conditions in the criteria are different from each other.

* A chain is uniformly graded. Its comajor index polynomial is `1`, and its order polynomial is
  `C(m + p - 1, p)`, with zeros at `-1, …, -(p - 1)` and the value `(-1)^p` at `-p`.
* On the antichain with two elements the comajor index polynomial of a natural labelling is `1 + q`.
  For a constant labelling it is `2`, so the labelling has to be injective in the criterion for the
  δ-chain condition.
* `{a < b} ⊔ {c}` satisfies the δ-chain condition, but not the λ-chain condition.
* `{a < b < c, d < e < f, d < c}` satisfies the λ-chain condition, but it is not uniformly graded.
-/

public section

namespace TauCeti.ChainConditionExamples

open _root_.Order Polynomial Finset

/-- The length of an order that has a strictly monotone map to a chain of `n + 1` elements and
contains such a chain. -/
private theorem krullDim_eq_of_strictMono {P : Type*} [Preorder P] {n : ℕ} {g : P → Fin (n + 1)}
    (hg : StrictMono g) {s : Fin (n + 1) → P} (hs : StrictMono s) : krullDim P = n := by
  have h : krullDim (Fin (n + 1)) = n := krullDim_eq_natCast_iff_natCard_eq.mpr (by simp)
  exact ((krullDim_le_of_strictMono g hg).trans_eq h).antisymm
    (h.symm.trans_le (krullDim_le_of_strictMono s hs))

/-! ### Chains -/

/-- A chain with `n + 1` elements has length `n`. -/
theorem krullDim_chain (n : ℕ) : krullDim (Fin (n + 1)) = n :=
  krullDim_eq_of_strictMono strictMono_id strictMono_id

/-- A chain is uniformly graded, since its only maximal chain is the whole order. -/
theorem isUniformlyGraded_chain (n : ℕ) : IsUniformlyGraded (Fin n) := by
  have key {C : Set (Fin n)} (hC : IsMaxChain (· ≤ ·) C) : C = Set.univ :=
    hC.2 (fun a _ b _ _ => le_total a b) (Set.subset_univ C)
  exact isUniformlyGraded_def.mpr fun C D hC hD => by rw [key hC, key hD]

/-- The comajor index polynomial of a naturally labelled chain is `1`. -/
example (n : ℕ) : pPartitionComajPolynomial (id : Fin n → Fin n) = 1 := by
  refine (monotone_id.monic_pPartitionComajPolynomial Function.injective_id).natDegree_eq_zero.mp ?_
  rw [monotone_id.natDegree_pPartitionComajPolynomial Function.injective_id]
  have h (i : Fin n) : (height i).toNat = i := by
    rw [← grade_eq_height, Fin.grade_eq_val, ENat.toNat_natCast]
  simp only [h, Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id, Fintype.card_fin,
    Nat.choose_two_right, Nat.sub_self]

/-- The order polynomial of a chain with `n + 1` elements has the value `C(m + n, n + 1)` at `m`. -/
example (n m : ℕ) :
    (orderPolynomial (id : Fin (n + 1) → Fin (n + 1))).eval (m : ℚ) = (m + n).choose (n + 1) := by
  rw [eval_natCast_orderPolynomial, natCard_isPPartition_eq_choose,
    descentSet_eq_empty_iff.mpr monotone_id]
  simp

/-- The order polynomial of a chain with `n + 1` elements vanishes at `-1, …, -n`. -/
example {n m : ℕ} (hm : m ≤ n) :
    (orderPolynomial (id : Fin (n + 1) → Fin (n + 1))).eval (-(m : ℚ)) = 0 :=
  monotone_id.eval_neg_natCast_orderPolynomial_eq_zero <| by
    rw [krullDim_chain]
    exact_mod_cast hm

/-- The order polynomial of a chain with `n + 1` elements has the value `(-1)^(n + 1)` at
`-(n + 1)`. -/
example (n : ℕ) :
    (orderPolynomial (id : Fin (n + 1) → Fin (n + 1))).eval (-(n : ℚ) - 1) = (-1) ^ (n + 1) := by
  simpa using (monotone_id.lambdaChainCondition_iff_eval_orderPolynomial (krullDim_chain n)).mp
    (isUniformlyGraded_iff.mp (isUniformlyGraded_chain _)).2

/-! ### The antichain with two elements -/

private theorem isMin_antichain (t : Fin 1 ⊕ Fin 1) : IsMin t := by
  rcases t with t | t
  · exact Sum.isMin_inl_iff.mpr fun _ _ => (Subsingleton.elim _ _).le
  · exact Sum.isMin_inr_iff.mpr fun _ _ => (Subsingleton.elim _ _).le

/-- An antichain satisfies the δ-chain condition. -/
theorem deltaChainCondition_antichain : DeltaChainCondition (Fin 1 ⊕ Fin 1) :=
  deltaChainCondition_iff_height_eq_add_one.mpr fun _ t h => absurd h.lt (isMin_antichain t).not_lt

/-- The comajor index polynomial of a naturally labelled antichain with two elements is `1 + q`. It
is monic of degree `C(2, 2) - 0 = 1` and palindromic. -/
example {γ : Fin 1 ⊕ Fin 1 → ℕ} (hγ : Monotone γ) (hγi : Function.Injective γ) :
    pPartitionComajPolynomial γ = X + 1 := by
  have hh : ∑ t : Fin 1 ⊕ Fin 1, (height t).toNat = 0 :=
    sum_eq_zero fun t _ => by rw [height_eq_zero.mpr (isMin_antichain t), ENat.toNat_zero]
  have hdeg := hγ.natDegree_pPartitionComajPolynomial hγi
  have hmonic := hγ.monic_pPartitionComajPolynomial hγi
  have hrefl := (hγ.deltaChainCondition_iff_reflect_pPartitionComajPolynomial hγi).mp
    deltaChainCondition_antichain
  rw [hh] at hdeg hrefl
  norm_num at hdeg hrefl
  have h₁ : (pPartitionComajPolynomial γ).coeff 1 = 1 := by
    simpa [hdeg] using hmonic.coeff_natDegree
  have h₀ : (pPartitionComajPolynomial γ).coeff 0 = 1 := by
    rw [← hrefl, coeff_reflect, revAt_zero, h₁]
  rw [eq_X_add_C_of_natDegree_le_one hdeg.le, h₀, h₁]
  simp

/-- For a constant labelling every linear extension has comajor index `0`. -/
private theorem pPartitionComajPolynomial_const_eq_natCard {P : Type*} [PartialOrder P]
    [Fintype P] : pPartitionComajPolynomial (fun _ : P => 0) =
      (Nat.card (LinExt P (Fintype.card P)) : ℤ[X]) := by
  classical
  have hw (w : LinExt P (Fintype.card P)) : descentSet ((fun _ : P => 0) ∘ w.val) = ∅ :=
    descentSet_eq_empty_iff.mpr monotone_const
  simp [pPartitionComajPolynomial_def, hw, comaj_def]

/-- For a constant labelling of the antichain with two elements the comajor index polynomial is
`2`: both linear extensions have comajor index `0`. -/
theorem pPartitionComajPolynomial_const :
    pPartitionComajPolynomial (fun _ : Fin 1 ⊕ Fin 1 => 0) = 2 := by
  have h (w : Fin (Fintype.card (Fin 1 ⊕ Fin 1)) ≃ Fin 1 ⊕ Fin 1) : StrictMono w.symm :=
    fun _ b h => absurd h (isMin_antichain b).not_lt
  have hcard : Nat.card (LinExt (Fin 1 ⊕ Fin 1) (Fintype.card (Fin 1 ⊕ Fin 1))) = 2 := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv h), Nat.card_eq_fintype_card,
      Fintype.card_equiv (Fintype.equivFin _).symm]
    rfl
  rw [pPartitionComajPolynomial_const_eq_natCard, hcard, Nat.cast_ofNat]

/-- The comajor index polynomial of the constant labelling is not monic, and it does not have degree
`C(2, 2) - 0 = 1`. -/
example : ¬ (pPartitionComajPolynomial (fun _ : Fin 1 ⊕ Fin 1 => 0)).Monic ∧
    (pPartitionComajPolynomial (fun _ : Fin 1 ⊕ Fin 1 => 0)).natDegree = 0 := by
  have h : (2 : ℤ[X]) = C 2 := rfl
  rw [pPartitionComajPolynomial_const, h, Monic, leadingCoeff_C, natDegree_C]
  norm_num

/-- The criterion for the δ-chain condition fails for the constant labelling, which is monotone but
not injective: the polynomial `2` is not its own reflection `2 q`. -/
example : DeltaChainCondition (Fin 1 ⊕ Fin 1) ∧
    (pPartitionComajPolynomial (fun _ : Fin 1 ⊕ Fin 1 => 0)).reflect 1 ≠
      pPartitionComajPolynomial (fun _ : Fin 1 ⊕ Fin 1 => 0) := by
  refine ⟨deltaChainCondition_antichain, fun h => ?_⟩
  have := congrArg (fun p : ℤ[X] => p.coeff 0) h
  simp [pPartitionComajPolynomial_const] at this

/-! ### A chain with two elements next to a point -/

/-- The order of a disjoint sum of finite chains is decidable. -/
private instance {m n : ℕ} : DecidableLE (Fin m ⊕ Fin n) :=
  inferInstanceAs (DecidableRel (Sum.LiftRel (· ≤ ·) (· ≤ ·)))

private instance {m n : ℕ} : DecidableLT (Fin m ⊕ Fin n) :=
  inferInstanceAs (DecidableRel (Sum.LiftRel (· < ·) (· < ·)))

/-- `{a < b} ⊔ {c}` satisfies the δ-chain condition. -/
example : DeltaChainCondition (Fin 2 ⊕ Fin 1) :=
  deltaChainCondition_iff_nonempty_gradeMinOrder.mpr
    ⟨.ofCovBy (Sum.elim (fun i => (i : ℕ)) fun _ => 0) (by unfold IsMin; decide)
      (by unfold CovBy; decide)⟩

/-- `{a < b} ⊔ {c}` has length `1`. -/
theorem krullDim_chain_sum_point : krullDim (Fin 2 ⊕ Fin 1) = (1 : ℕ) :=
  krullDim_eq_of_strictMono (g := Sum.elim id fun _ => 0) (by unfold StrictMono; decide)
    Sum.inl_strictMono

/-- The order polynomial of `{a < b} ⊔ {c}` has the value `m C(m + 1, 2)` at `m`. -/
example (m : ℕ) :
    (orderPolynomial (fun _ : Fin 2 ⊕ Fin 1 => 0)).eval (m : ℚ) = m * (m + 1).choose 2 := by
  have h (n : ℕ) : descentSet (fun _ : Fin n => 0) = ∅ :=
    descentSet_eq_empty_iff.mpr monotone_const
  have hs : (fun _ : Fin 2 ⊕ Fin 1 => 0) = Sum.elim (fun _ => 0) fun _ => 0 := by
    ext (_ | _) <;> rfl
  have key : Nat.card {f : Fin 2 ⊕ Fin 1 → Fin m // IsPPartition (fun _ => 0) f} =
      (m + 1).choose 2 * m := by
    rw [hs, Nat.card_congr (((Equiv.sumArrowEquivProdArrow _ _ _).subtypeEquiv
      fun f => isPPartition_sumElim_iff).trans Equiv.subtypeProdEquivProd), Nat.card_prod]
    refine (congrArg₂ (· * ·) (natCard_isPPartition_eq_choose (Fin m) _)
      (natCard_isPPartition_eq_choose (Fin m) _)).trans ?_
    simp [h]
  rw [eval_natCast_orderPolynomial, key, Nat.cast_mul, mul_comm]

/-- The order polynomial of `{a < b} ⊔ {c}` has the value `-2` at `-2`. -/
theorem eval_orderPolynomial_chain_sum_point :
    (orderPolynomial (fun _ : Fin 2 ⊕ Fin 1 => 0)).eval (-((1 : ℕ) : ℚ) - 1) = -2 := by
  have hcard : Nat.card {f : Fin 2 ⊕ Fin 1 → Fin 2 // StrictMono f} = 2 := by
    unfold StrictMono
    rw [Nat.card_eq_fintype_card]
    decide
  have h := (monotone_const (c := 0)).eval_neg_natCast_orderPolynomial (P := Fin 2 ⊕ Fin 1) 2
  rw [hcard] at h
  norm_num at h ⊢
  exact h

/-- `{a < b} ⊔ {c}` does not satisfy the λ-chain condition: the order polynomial has the value `-2`
at `-2`, not `(-1)^3`. -/
example : ¬ LambdaChainCondition (Fin 2 ⊕ Fin 1) := by
  rw [(monotone_const (c := 0)).lambdaChainCondition_iff_eval_orderPolynomial
    krullDim_chain_sum_point, eval_orderPolynomial_chain_sum_point]
  norm_num

/-! ### Two linked chains with three elements -/

/-- The elements of the poset `{a < b < c, d < e < f, d < c}`. -/
inductive Linked
  | a | b | c | d | e | f
  deriving DecidableEq, Fintype

namespace Linked

instance : PartialOrder Linked where
  le x y := x = y ∨ (x, y) ∈ [(a, b), (b, c), (a, c), (d, e), (e, f), (d, f), (d, c)]
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

private instance : DecidableLE Linked := fun x y =>
  inferInstanceAs (Decidable (x = y ∨ (x, y) ∈ _))

private instance : DecidableLT Linked := fun x y =>
  decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

private theorem strictMono_abc : StrictMono ![a, b, c] := by unfold StrictMono; decide

private theorem strictMono_def : StrictMono ![d, e, f] := by unfold StrictMono; decide

/-- The poset `{a < b < c, d < e < f, d < c}` has length `2`. -/
theorem krullDim_eq : krullDim Linked = (2 : ℕ) :=
  krullDim_eq_of_strictMono
    (g := fun | a => 0 | b => 1 | c => 2 | d => 0 | e => 1 | f => 2)
    (by unfold StrictMono; decide) strictMono_abc

/-- Every element of `{a < b < c, d < e < f, d < c}` lies on a chain with three elements. -/
theorem lambdaChainCondition : LambdaChainCondition Linked := by
  refine lambdaChainCondition_def.mpr fun t => ?_
  have h : t ∈ Set.range ![a, b, c] ∨ t ∈ Set.range ![d, e, f] := by
    revert t
    simp only [Set.mem_range]
    decide
  rcases h with h | h
  · exact ⟨.mk 2 _ strictMono_abc, h, krullDim_eq.symm⟩
  · exact ⟨.mk 2 _ strictMono_def, h, krullDim_eq.symm⟩

/-- The covering pair `d < c` raises the height by two, so `{a < b < c, d < e < f, d < c}` does not
satisfy the δ-chain condition. -/
theorem not_deltaChainCondition : ¬ DeltaChainCondition Linked := fun h => by
  have hdc := deltaChainCondition_iff_height_eq_add_one.mp h
    (show d ⋖ c by unfold CovBy; decide)
  rw [height_eq_zero.mpr (show IsMin d by unfold IsMin; decide), zero_add] at hdc
  have hc : (2 : ℕ∞) ≤ height c :=
    length_le_height_last (p := LTSeries.mk 2 _ strictMono_abc)
  rw [hdc] at hc
  exact absurd hc (by decide)

/-- `{a < b < c, d < e < f, d < c}` is not uniformly graded: it has the maximal chain `d < c`. -/
example : ¬ IsUniformlyGraded Linked :=
  fun h => not_deltaChainCondition (isUniformlyGraded_iff.mp h).1

/-- For `{a < b < c, d < e < f, d < c}`, shifting by the height the monotone maps to a chain of `i`
elements gives all strictly monotone maps to a chain of `2 + i` elements for `i = 1`, but not for
`i = 2`. -/
example : Function.Surjective (addHeightFin krullDim_eq 1) ∧
    ¬ Function.Surjective (addHeightFin krullDim_eq 2) := by
  have h₁ := (surjective_addHeightFin_one_iff krullDim_eq).mpr lambdaChainCondition
  exact ⟨h₁, fun h₂ => not_deltaChainCondition
    (isUniformlyGraded_iff.mp ((isUniformlyGraded_iff_surjective_addHeightFin _).mpr ⟨h₁, h₂⟩)).1⟩

end Linked

end TauCeti.ChainConditionExamples
