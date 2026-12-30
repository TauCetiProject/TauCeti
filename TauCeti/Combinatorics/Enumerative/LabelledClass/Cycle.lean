/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.Combinatorics.Enumerative.LabelledClass.Set
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.GroupTheory.Perm.PrescribedCycles
import TauCeti.Order.Partition.Finpartition
import TauCeti.RingTheory.PowerSeries.Log.Basic

/-!
# Labelled cycles

A labelled cycle is a nonempty set of components on disjoint blocks of labels, with a
cyclic order on the blocks. A permutation with a single orbit gives the cyclic order,
including the identity on a singleton. We require a block explicitly because
`Equiv.Perm.IsCycleOn` also holds on the empty set.

For `k > 0`, each labelled set of `k` components admits `(k - 1)!` cyclic orders by
`TauCeti.natCard_perm_forall_sameCycle`. Thus when the input class has finite sizes and
no object on zero labels, `TauCeti.LabelledClass.egf_cycCard` gives the exponential
generating function `A(x)ᵏ / k`. Summing these contributions gives `-log(1 - A(x))`
in `TauCeti.LabelledClass.egf_cyc`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press,
  2009, Theorem II.1, pp. 103–104.
* B. Braams, [lean-COMB](https://github.com/bjbraams/lean-COMB),
  `COMB/GeneratingFunctions/Labelled.lean`, for the corresponding cycle rule over `ℚ`.
-/

public section

open Equiv Finset PowerSeries
open scoped Nat

universe u

namespace TauCeti.LabelledClass

variable (A : LabelledClass.{u})

/-- The labelled cycle construction `CYC(A)`. Each block carries an `A`-object on its labels
relabelled in increasing order, and the blocks form a nonempty cycle. -/
def cyc : LabelledClass.{u} :=
  ⟨fun n ↦ Σ P : Finpartition (univ : Finset (Fin n)),
    {σ : Perm P.parts // σ.IsCycleOn Set.univ ∧ P.parts.Nonempty} ×
      ((B : P.parts) → A.obj #B.val)⟩

/-- Labelled cycles of exactly `k` components. There are no cycles of zero components. -/
def cycCard (k : ℕ) : LabelledClass.{u} :=
  ⟨fun n ↦ Σ P : {P : Finpartition (univ : Finset (Fin n)) // #P.parts = k},
    {σ : Perm P.val.parts // σ.IsCycleOn Set.univ ∧ P.val.parts.Nonempty} ×
      ((B : P.val.parts) → A.obj #B.val)⟩

/-- Objects of `CYC(A)` on `n` labels are cyclically ordered decorated partitions. -/
@[simp]
theorem cyc_obj (n : ℕ) :
    A.cyc.obj n = (Σ P : Finpartition (univ : Finset (Fin n)),
      {σ : Perm P.parts // σ.IsCycleOn Set.univ ∧ P.parts.Nonempty} ×
        ((B : P.parts) → A.obj #B.val)) :=
  (rfl)

/-- Objects of `CYCₖ(A)` use exactly `k` blocks of labels. -/
@[simp]
theorem cycCard_obj (k n : ℕ) :
    (A.cycCard k).obj n = (Σ P : {P : Finpartition (univ : Finset (Fin n)) // #P.parts = k},
      {σ : Perm P.val.parts // σ.IsCycleOn Set.univ ∧ P.val.parts.Nonempty} ×
        ((B : P.val.parts) → A.obj #B.val)) :=
  (rfl)

variable {A}

/-- The cycle construction preserves finiteness at each size. -/
theorem FiniteSizes.cyc (hA : A.FiniteSizes) : A.cyc.FiniteSizes :=
  (finiteSizes_iff _).2 fun n ↦ by
    have : ∀ m, Finite (A.obj m) := (finiteSizes_iff _).1 hA
    rw [cyc_obj]
    infer_instance

/-- Cycles with a prescribed number of components have finite sizes if `A` does. -/
theorem FiniteSizes.cycCard (hA : A.FiniteSizes) (k : ℕ) : (A.cycCard k).FiniteSizes :=
  (finiteSizes_iff _).2 fun n ↦ by
    have : ∀ m, Finite (A.obj m) := (finiteSizes_iff _).1 hA
    rw [cycCard_obj]
    infer_instance

/-- Each set of `k > 0` components gives `(k - 1)!` cycles, and the empty set gives none. -/
@[simp]
theorem count_cycCard (A : LabelledClass.{u}) (k n : ℕ) :
    (A.cycCard k).count n = (if k = 0 then 0 else (k - 1)!) * (A.setCard k).count n := by
  -- Factor out the cyclic order before counting, so the decorations need not be finite.
  rw [count_def, cycCard_obj, count_def, setCard_obj, mul_comm,
    ← Nat.card_fin (if k = 0 then 0 else (k - 1)!), ← Nat.card_prod]
  refine Nat.card_congr ((Equiv.sigmaCongrRight fun P ↦ ?_).trans
    (Equiv.sigmaProdDistrib _ _).symm)
  refine (Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) (Finite.equivFinOfCardEq ?_))
  by_cases hk : k = 0
  · have hempty := card_eq_zero.mp (P.property.trans hk)
    simp [hempty, hk]
  · have hne := card_pos.mp (P.property.symm ▸ Nat.pos_of_ne_zero hk : 0 < #P.val.parts)
    have hc := natCard_perm_forall_sameCycle P.val.parts
    rw [Nat.card_eq_finsetCard, P.property] at hc
    rw [ite_eq_right hk, ← hc]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
    simp [Perm.IsCycleOn, σ.bijective.bijOn_univ, hne]

/-- Count all labelled cycles on `n` labels by their number of components. -/
@[simp]
theorem count_cyc (hA : A.FiniteSizes) (n : ℕ) :
    A.cyc.count n = ∑ k ∈ range (n + 1), (A.cycCard k).count n := by
  have : ∀ m, Finite (A.obj m) := (finiteSizes_iff _).1 hA
  rw [count_def, cyc_obj, Nat.card_sigma, sum_finpartition_eq_sum_range_card_parts,
    card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [count_def, cycCard_obj, Nat.card_sigma, ← sum_subtype_eq_sum_filter, subtype_univ]

/-- The exponential generating function of labelled cycles of `k` components is `A(x)ᵏ / k`
for `k > 0`. At `k = 0` the inverse scalar is zero, giving the zero series. -/
@[simp]
theorem egf_cycCard (R : Type*) [Semiring R] [Algebra ℚ R] (hA : A.FiniteSizes)
    (h0 : A.count 0 = 0) (k : ℕ) :
    (A.cycCard k).egf R = (k : ℚ)⁻¹ • (A.egf R ^ k) := by
  rw [← factorial_mul_egf_setCard R hA h0, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul]
  by_cases hk : k = 0
  · ext n
    simp [hk]
  · rw [← Nat.mul_factorial_pred hk, Nat.cast_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hk),
      Nat.cast_smul_eq_nsmul]
    -- Match natural scalar multiplication with the pointwise action on power series.
    erw [egf_def, egf_def, ← TauCeti.egf_smul, TauCeti.egf_inj]
    funext n
    simp only [Pi.smul_apply, count_cycCard, ite_eq_right hk, Nat.cast_mul, nsmul_eq_mul]

/-- **The labelled cycle construction** (Flajolet–Sedgewick, Theorem II.1). For a class
with finite sizes and no object on the empty label set, the exponential generating function
of its cycles is `-log(1 - A(x))`. -/
@[simp]
theorem egf_cyc (R : Type*) [CommRing R] [Algebra ℚ R] (hA : A.FiniteSizes)
    (h0 : A.count 0 = 0) : A.cyc.egf R = -logOf (1 - A.egf R) := by
  have hE : constantCoeff (A.egf R) = 0 := by simp [h0]
  have hs := HasSubst.of_constantCoeff_zero' hE
  have hsub : (1 - X : R⟦X⟧).subst (A.egf R) = 1 - A.egf R := by
    rw [subst_sub hs, subst_one, subst_X hs]
  have hlog := logOf_one_sub_C_mul_X (1 : R)
  rw [map_one, one_mul] at hlog
  rw [← hsub, logOf_subst (by simp) hs, hlog]
  ext n
  rw [map_neg, coeff_subst_eq_sum_range _ hE, ← sum_neg_distrib, coeff_egf, count_cyc hA,
    Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← coeff_egf, egf_cycCard R hA h0, coeff_smul, coeff_mk]
  simp [smul_eq_mul]

end TauCeti.LabelledClass
