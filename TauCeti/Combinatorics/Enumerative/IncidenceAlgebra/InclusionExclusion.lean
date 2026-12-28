/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MoebiusAlgebra
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Algebra.Ring.Idempotent.Basic

/-!
# Inclusion–exclusion sums in the Möbius algebra

The inclusion–exclusion sum of a set functional `φ` over a finite family `(C i)_{i ∈ s}` is
`∑_{∅ ≠ t ⊆ s} (-1)^(#t + 1) φ (⋂_{i ∈ t} C i)`. Its identities come from the Möbius algebra
`TauCeti.MoebiusAlgebra K L` of a meet-semilattice `L` with a top element, here `(Set α, ∩)`. In
this algebra every `a : L` is an idempotent `[a]`, and a finite family `(a i)_{i ∈ s}` has the
*formal supremum* `1 - ∏_{i ∈ s} (1 - [a i])`, which expands to
`∑_{∅ ≠ t ⊆ s} (-1)^(#t + 1) [⨅_{i ∈ t} a i]`. The inclusion–exclusion sum is the image of the
formal supremum under the linear map `[A] ↦ φ A`, so the identities relating the sums of a union
and of an intersection of two families become ring identities among commuting idempotents.

## Main definitions

* `TauCeti.MoebiusAlgebra.liftLinear K φ`: the linear map `[a] ↦ φ a` on the Möbius algebra.
* `TauCeti.MoebiusAlgebra.formalSup K s a`: the element `1 - ∏_{i ∈ s} (1 - [a i])`.
* `TauCeti.inclusionExclusion φ s C`: the inclusion–exclusion sum
  `∑_{∅ ≠ t ⊆ s} (-1)^(#t + 1) φ (⋂_{i ∈ t} C i)` of a set functional over a finite family.

## Main results

* `TauCeti.MoebiusAlgebra.formalSup_eq_sum`: the expansion of the formal supremum.
* `TauCeti.MoebiusAlgebra.formalSup_disjSum`, `TauCeti.MoebiusAlgebra.formalSup_product`: the
  formal suprema `x` and `y` of two families give the formal supremum `x + y - x * y` of the
  combined family, and the formal supremum `x * y` of the pairwise meets.
* `TauCeti.MoebiusAlgebra.liftLinear_formalSup`: the inclusion–exclusion sum is the image of
  the formal supremum.
* `TauCeti.inclusionExclusion_insert`, `TauCeti.inclusionExclusion_image`: the recursion of the
  inclusion–exclusion sum, and its independence of repetitions in the family.

## References

* G.-C. Rota, *On the foundations of combinatorial theory I: Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368, for the Möbius algebra of a semilattice.
* D. A. Klain and G.-C. Rota, *Introduction to Geometric Probability*, Cambridge University Press,
  1997, Chapter 2, for inclusion–exclusion for valuations on lattices of sets.
-/

public section

noncomputable section

open scoped Finset

namespace TauCeti

open MeetMonoid MonoidAlgebra

variable {ι κ : Type*}

namespace MoebiusAlgebra

section LiftLinear

variable (K : Type*) {L M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]

/-- The linear map on the Möbius algebra that sends the basis element `[a]` to `φ a`. -/
def liftLinear (φ : L → M) : MoebiusAlgebra K L →ₗ[K] M :=
  Finsupp.linearCombination K (φ ∘ ofMeet) ∘ₗ (coeffLinearEquiv K).toLinearMap

variable {K}

@[simp]
theorem liftLinear_single (φ : L → M) (a : MeetMonoid L) (r : K) :
    liftLinear K φ (single a r) = r • φ (ofMeet a) := by
  simp [liftLinear]

end LiftLinear

section FormalSup

variable (K : Type*) {L : Type*} [CommRing K] [SemilatticeInf L] [OrderTop L]

/-- The **formal supremum** `1 - ∏_{i ∈ s} (1 - [a i])` of a finite family in the Möbius algebra.
It expands to the inclusion–exclusion sum `∑_{∅ ≠ t ⊆ s} (-1)^(#t + 1) [⨅_{i ∈ t} a i]`
(`TauCeti.MoebiusAlgebra.formalSup_eq_sum`). -/
def formalSup (s : Finset ι) (a : ι → L) : MoebiusAlgebra K L :=
  1 - ∏ i ∈ s, (1 - single (toMeet (a i)) 1)

theorem formalSup_def (s : Finset ι) (a : ι → L) :
    formalSup K s a = 1 - ∏ i ∈ s, (1 - single (toMeet (a i)) 1) :=
  (rfl)

@[simp]
theorem formalSup_empty (a : ι → L) : formalSup K ∅ a = 0 := by
  rw [formalSup, Finset.prod_empty, sub_self]

@[simp]
theorem formalSup_singleton (i : ι) (a : ι → L) :
    formalSup K {i} a = single (toMeet (a i)) 1 := by
  rw [formalSup, Finset.prod_singleton, sub_sub_cancel]

/-- The formal supremum is the inclusion–exclusion sum of the basis elements of the finite
meets. -/
theorem formalSup_eq_sum (s : Finset ι) (a : ι → L) :
    formalSup K s a =
      ∑ t ∈ s.powerset with t.Nonempty, (-1 : K) ^ (#t + 1) • single (toMeet (t.inf a)) 1 := by
  have hprod : ∏ i ∈ s, (1 - single (toMeet (a i)) (1 : K)) =
      ∑ t ∈ s.powerset, (-1 : K) ^ #t • single (toMeet (t.inf a)) 1 := by
    classical
    simp_rw [Finset.prod_sub (fun _ ↦ (1 : MoebiusAlgebra K L)), Finset.prod_const_one,
      mul_one, ← single_toMeet_finset_inf, Algebra.smul_def, map_pow, map_neg, map_one]
  have hempty : {t ∈ s.powerset | ¬t.Nonempty} = {∅} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    exact and_iff_right_of_imp fun h ↦ h ▸ s.empty_subset
  rw [formalSup, hprod, ← Finset.sum_filter_add_sum_filter_not s.powerset (·.Nonempty), hempty,
    Finset.sum_singleton, Finset.card_empty, pow_zero, one_smul, Finset.inf_empty,
    single_toMeet_top]
  simp [pow_succ]

/-- The formal supremum of a finite family is idempotent. -/
theorem isIdempotentElem_formalSup (s : Finset ι) (a : ι → L) :
    IsIdempotentElem (formalSup K s a) := by
  refine IsIdempotentElem.one_sub ?_
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsIdempotentElem.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (isIdempotentElem_single_toMeet _).one_sub.mul ih

/-- Meeting every member of a family with `b` multiplies its formal supremum by `[b]`. -/
theorem formalSup_inf_right (s : Finset ι) (a : ι → L) (b : L) :
    formalSup K s (fun i ↦ a i ⊓ b) = single (toMeet b) 1 * formalSup K s a := by
  simp_rw [formalSup, single_toMeet_inf, mul_comm (single (toMeet (a _)) (1 : K)),
    (isIdempotentElem_single_toMeet (K := K) b).prod_one_sub_mul]
  ring

/-- Inserting an index multiplies `∏_{i ∈ s} (1 - [a i])` by `1 - [a j]`, also when `j ∈ s`,
since `1 - [a j]` is idempotent. -/
private theorem prod_insert_one_sub_single [DecidableEq ι] (s : Finset ι) (j : ι) (a : ι → L) :
    ∏ i ∈ insert j s, (1 - single (toMeet (a i)) (1 : K)) =
      (1 - single (toMeet (a j)) 1) * ∏ i ∈ s, (1 - single (toMeet (a i)) 1) := by
  by_cases hj : j ∈ s
  · rw [Finset.insert_eq_of_mem hj, ← Finset.mul_prod_erase _ _ hj, ← mul_assoc,
      (isIdempotentElem_single_toMeet (a j)).one_sub.eq]
  · rw [Finset.prod_insert hj]

/-- Adding a member `a j` to a family adds `[a j]` to the formal supremum and subtracts the formal
supremum of the meets with `a j`. This holds also when `j ∈ s`. -/
theorem formalSup_insert [DecidableEq ι] (s : Finset ι) (j : ι) (a : ι → L) :
    formalSup K (insert j s) a =
      formalSup K s a + single (toMeet (a j)) 1 - formalSup K s (fun i ↦ a i ⊓ a j) := by
  rw [formalSup_inf_right, formalSup, formalSup, prod_insert_one_sub_single]
  ring

/-- The formal supremum of a family depends only on the finite set of its members. -/
theorem formalSup_image [DecidableEq L] (s : Finset ι) (a : ι → L) :
    formalSup K (s.image a) id = formalSup K s a := by
  classical
  rw [formalSup, formalSup, sub_right_inj]
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.image_insert, Finset.prod_insert hi, ← ih]
    exact prod_insert_one_sub_single K (s.image a) (a i) id

/-- The formal supremum of two families taken together. -/
theorem formalSup_disjSum (s : Finset ι) (u : Finset κ) (a : ι → L) (b : κ → L) :
    formalSup K (s.disjSum u) (Sum.elim a b) =
      formalSup K s a + formalSup K u b - formalSup K s a * formalSup K u b := by
  simp only [formalSup, Finset.prod_disjSum, Sum.elim_inl, Sum.elim_inr]
  ring

/-- The formal supremum of the pairwise meets of two families is the product of their formal
suprema. -/
theorem formalSup_product (s : Finset ι) (u : Finset κ) (a : ι → L) (b : κ → L) :
    formalSup K (s ×ˢ u) (fun p ↦ a p.1 ⊓ b p.2) = formalSup K s a * formalSup K u b := by
  have h (i : ι) : ∏ j ∈ u, (1 - single (toMeet (a i ⊓ b j)) (1 : K)) =
      1 - formalSup K u b * single (toMeet (a i)) 1 := by
    simp_rw [single_toMeet_inf,
      (isIdempotentElem_single_toMeet (K := K) (a i)).prod_one_sub_mul, formalSup, mul_comm]
  rw [formalSup, Finset.prod_product, Finset.prod_congr rfl fun i _ ↦ h i,
    (isIdempotentElem_formalSup K u b).prod_one_sub_mul, sub_sub_cancel, mul_comm, ← formalSup]

end FormalSup

end MoebiusAlgebra

/-! ### The inclusion–exclusion sum of a set functional -/

variable {α : Type*}

/-- The **inclusion–exclusion sum** of a set functional `φ` over the finite family `(C i)_{i ∈ s}`:
`∑_{∅ ≠ t ⊆ s} (-1)^(#t + 1) φ (⋂_{i ∈ t} C i)`. For `μ.real`, with `μ` a measure and the `C i`
measurable sets of finite measure, it is `μ.real (⋃_{i ∈ s} C i)`
(`MeasureTheory.measureReal_biUnion_eq_sum_powerset`). -/
def inclusionExclusion (φ : Set α → ℝ) (s : Finset ι) (C : ι → Set α) : ℝ :=
  ∑ t ∈ s.powerset with t.Nonempty, (-1) ^ (#t + 1) * φ (⋂ i ∈ t, C i)

theorem inclusionExclusion_def (φ : Set α → ℝ) (s : Finset ι) (C : ι → Set α) :
    inclusionExclusion φ s C =
      ∑ t ∈ s.powerset with t.Nonempty, (-1) ^ (#t + 1) * φ (⋂ i ∈ t, C i) :=
  (rfl)

/-- The inclusion–exclusion sum of `φ` over a family is the image of the formal supremum of the
family under the linear map `[A] ↦ φ A`. -/
theorem MoebiusAlgebra.liftLinear_formalSup (φ : Set α → ℝ) (s : Finset ι)
    (C : ι → Set α) :
    liftLinear ℝ φ (formalSup ℝ s C) = inclusionExclusion φ s C := by
  simp [formalSup_eq_sum, inclusionExclusion, Finset.inf_set_eq_iInter]

open MoebiusAlgebra

@[simp]
theorem inclusionExclusion_empty (φ : Set α → ℝ) (C : ι → Set α) :
    inclusionExclusion φ ∅ C = 0 := by
  rw [← liftLinear_formalSup, formalSup_empty, map_zero]

@[simp]
theorem inclusionExclusion_singleton (φ : Set α → ℝ) (C : ι → Set α) (a : ι) :
    inclusionExclusion φ {a} C = φ (C a) := by
  simp [← liftLinear_formalSup]

/-- The **recursion of the inclusion–exclusion sum**: adding a set `C a` to a family adds
`φ (C a)` and subtracts the inclusion–exclusion sum of the family intersected with `C a`. This
holds also when `a ∈ s`. -/
theorem inclusionExclusion_insert [DecidableEq ι] (s : Finset ι) (a : ι) (φ : Set α → ℝ)
    (C : ι → Set α) :
    inclusionExclusion φ (insert a s) C =
      inclusionExclusion φ s C + φ (C a) - inclusionExclusion φ s (fun i ↦ C i ∩ C a) := by
  simp [← liftLinear_formalSup, formalSup_insert]

/-- The inclusion–exclusion sum of a family depends only on the finite set of its members:
repeating a member does not change it. -/
theorem inclusionExclusion_image [DecidableEq (Set α)] (φ : Set α → ℝ) (s : Finset ι)
    (C : ι → Set α) : inclusionExclusion φ (s.image C) id = inclusionExclusion φ s C := by
  rw [← liftLinear_formalSup, formalSup_image, liftLinear_formalSup]

end TauCeti
