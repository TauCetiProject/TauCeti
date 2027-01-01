/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Data.Fintype.Fiber.Basic
public import TauCeti.GroupTheory.Perm.FiberSubgroup
public import TauCeti.GroupTheory.Perm.LevelMatrix

/-!
# Double cosets of subgroups of permutations preserving colourings

For two labellings of a finite type, double cosets of their preserving subgroups are classified
by level matrices with the corresponding level-set sizes as margins. For subsets, use Boolean
membership indicators.

## Main results

* `TauCeti.mem_doubleCoset_fiberSubgroup_iff_occCount_eq` and
  `TauCeti.mem_doubleCoset_fiberSubgroup_iff_levelMatrix_eq` give the double-coset criteria.
* `TauCeti.doubleCosetQuotientEquivLevelMatrices` identifies the double-coset space with
  the matrices having prescribed margins.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, 2014,
  Proposition 4.3.7 and §4.5.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*}

/-- For every pair `b`, its count in the family `x ↦ (c' x, c (σ x))` is unchanged when
`σ` is multiplied on the left by a permutation preserving `c` and on the right by one
preserving `c'`. -/
theorem occCount_pair_mul_mul {κ κ' : Type*} {c : ι → κ} {c' : ι → κ'}
    {h k : Equiv.Perm ι} (hh : h ∈ fiberSubgroup c) (hk : k ∈ fiberSubgroup c')
    (σ : Equiv.Perm ι) (b : κ' × κ) :
    Function.occCount (fun x ↦ (c' x, c ((h * σ * k) x))) b =
      Function.occCount (fun x ↦ (c' x, c (σ x))) b := by
  rw [Function.occCount_def, Function.occCount_def]
  exact Nat.card_congr (k.subtypeEquiv fun x ↦ by
    simp only [Equiv.Perm.mul_apply, mem_fiberSubgroup.mp hh, mem_fiberSubgroup.mp hk])

/-- On a finite type, `σ` and `τ` lie in the same double coset for the left subgroup
preserving `c` and the right subgroup preserving `c'` exactly when every pair `b` has the
same count in the families `x ↦ (c' x, c (σ x))` and `x ↦ (c' x, c (τ x))`. -/
theorem mem_doubleCoset_fiberSubgroup_iff_occCount_eq [Finite ι] {κ κ' : Type*}
    (c : ι → κ) (c' : ι → κ') (σ τ : Equiv.Perm ι) :
    τ ∈ DoubleCoset.doubleCoset σ (fiberSubgroup c : Set (Equiv.Perm ι))
        (fiberSubgroup c' : Set (Equiv.Perm ι)) ↔
      ∀ b : κ' × κ, Function.occCount (fun x ↦ (c' x, c (σ x))) b =
        Function.occCount (fun x ↦ (c' x, c (τ x))) b := by
  rw [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩ b
    exact (occCount_pair_mul_mul hh hk σ b).symm
  · intro hfib
    obtain ⟨ρ, hρ⟩ := Function.exists_perm_of_occCount_eq
      (u := fun x ↦ (c' x, c (σ x))) (v := fun x ↦ (c' x, c (τ x)))
      hfib
    have hρ' (x : ι) : (c' (ρ x), c (τ (ρ x))) = (c' x, c (σ x)) := congrFun hρ x
    let μ : Equiv.Perm ι := τ * ρ * σ⁻¹
    have hμ : μ ∈ fiberSubgroup c := by
      rw [mem_fiberSubgroup]
      intro y
      obtain ⟨x, rfl⟩ := σ.surjective y
      simpa [μ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using congrArg Prod.snd (hρ' x)
    have hk : ρ⁻¹ ∈ fiberSubgroup c' := by
      rw [Subgroup.inv_mem_iff, mem_fiberSubgroup]
      intro x
      exact congrArg Prod.fst (hρ' x)
    refine ⟨μ, hμ, ρ⁻¹, hk, ?_⟩
    simp [μ, mul_assoc]

section LevelMatrix

variable {κ κ' : Type*} [Fintype ι] [DecidableEq κ] [DecidableEq κ']

/-- For row labelling `c'` and column labelling `c` on a finite type, with decidable equality
on both label types, the entry at `(a, b)` counts occurrences in `(c', c ∘ σ)`. -/
theorem levelMatrix_apply_eq_occCount (c : ι → κ) (c' : ι → κ') (σ : Equiv.Perm ι)
    (a : κ') (b : κ) :
    levelMatrix c' c σ a b = Function.occCount (fun x ↦ (c' x, c (σ x))) (a, b) := by
  simp only [levelMatrix_apply, Function.occCount_eq_card_filter, Prod.mk.injEq]

/-- Two permutations of a finite type lie in the same double coset of the subgroups preserving
the labellings if and only if their level matrices agree. Both label types have decidable
equality. -/
theorem mem_doubleCoset_fiberSubgroup_iff_levelMatrix_eq (c : ι → κ) (c' : ι → κ')
    (σ τ : Equiv.Perm ι) :
    τ ∈ DoubleCoset.doubleCoset σ (fiberSubgroup c : Set (Equiv.Perm ι))
        (fiberSubgroup c' : Set (Equiv.Perm ι)) ↔ levelMatrix c' c σ = levelMatrix c' c τ := by
  rw [mem_doubleCoset_fiberSubgroup_iff_occCount_eq]
  constructor
  · intro h
    ext i j
    rw [levelMatrix_apply_eq_occCount, levelMatrix_apply_eq_occCount]
    exact h (i, j)
  · rintro h ⟨i, j⟩
    rw [← levelMatrix_apply_eq_occCount, ← levelMatrix_apply_eq_occCount, h]

variable [Fintype κ] [Fintype κ']

/-- For labellings of a finite type by finite types with decidable equality, the double cosets
of the preserving subgroups are classified by matrices over ℕ whose row and column sums
are the sizes of the corresponding level sets. -/
noncomputable def doubleCosetQuotientEquivLevelMatrices (c : ι → κ) (c' : ι → κ') :
    DoubleCoset.Quotient (fiberSubgroup c : Set (Equiv.Perm ι)) (fiberSubgroup c') ≃
      {A : Matrix κ' κ ℕ // A.HasMarginals (fun i ↦ #{x | c' x = i}) (fun j ↦ #{x | c x = j})} :=
  let f := fun σ : Equiv.Perm ι ↦
    (⟨levelMatrix c' c σ, by simp⟩ :
      {A : Matrix κ' κ ℕ // A.HasMarginals (fun i ↦ #{x | c' x = i}) (fun j ↦ #{x | c x = j})})
  (Quotient.congrRight fun a b ↦ DoubleCoset.rel_iff.trans
    ((DoubleCoset.mem_doubleCoset.symm.trans
      (mem_doubleCoset_fiberSubgroup_iff_levelMatrix_eq c c' a b)).trans
        (Subtype.ext_iff (a1 := f a) (a2 := f b)).symm)).trans
    (Setoid.quotientKerEquivOfSurjective (f := f) fun ⟨A, hA⟩ ↦ by
      obtain ⟨σ, hσ⟩ := exists_levelMatrix_eq_of_hasMarginals c' c hA
      exact ⟨σ, Subtype.ext hσ⟩)

/-- A representative on a finite type maps to its level matrix with its prescribed margins.
The label types are finite and have decidable equality. -/
@[simp]
theorem doubleCosetQuotientEquivLevelMatrices_apply_mk (c : ι → κ) (c' : ι → κ')
    (σ : Equiv.Perm ι) :
    doubleCosetQuotientEquivLevelMatrices c c' (DoubleCoset.mk _ _ σ) =
      ⟨levelMatrix c' c σ, by simp⟩ := by
  apply Subtype.ext
  -- On `DoubleCoset.mk`, `Quotient.congrRight` keeps the representative.
  -- `Setoid.quotientKerEquivOfSurjective` then computes its lift on that representative.
  rfl

/-- The inverse sends a representative's level matrix back to its double coset for a finite
domain and finite label types with decidable equality. -/
@[simp]
theorem doubleCosetQuotientEquivLevelMatrices_symm_apply_levelMatrix (c : ι → κ) (c' : ι → κ')
    (σ : Equiv.Perm ι) :
    (doubleCosetQuotientEquivLevelMatrices c c').symm ⟨levelMatrix c' c σ, by simp⟩ =
      DoubleCoset.mk _ _ σ := by
  apply (Equiv.symm_apply_eq _).2
  exact (doubleCosetQuotientEquivLevelMatrices_apply_mk c c' σ).symm

end LevelMatrix

end TauCeti
