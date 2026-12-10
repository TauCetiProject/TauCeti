/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.NumberTheory.Height.ScalarSum
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

/-!
# Homogenizing small-height unit equations

Adjoining the term `(-1) · 1` identifies the nondegenerate affine solutions with the
normalized homogeneous solutions at the same scalar-sum height cutoff. This transfers
bounds for the normalized homogeneous locus to the affine solution count.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]

/-- The nondegenerate solutions of `∑ i, a i * x i = 1` below a scalar-sum height cutoff
are equinumerous with the nondegenerate homogeneous solutions obtained by adjoining the
term `(-1) · 1`. Removing the coordinate at `none` preserves the height. -/
theorem encard_isNondegenerateSolution_eq_homogeneous_option (a : ι → K) (H : ℝ) :
    {x : ι → K | IsNondegenerateSolution a x ∧ scalarSumHeight x < H}.encard =
      {y : Option ι → Kˣ | y none = 1 ∧
        IsNondegenerateHomogeneousSolution (Option.elim · (-1) a) (fun i ↦ (y i : K)) ∧
        scalarSumHeight (fun i ↦ (y i : K)) < H}.encard := by
  have hheight (y : Option ι → Kˣ) (hy : (y none : K) = 1) :
      scalarSumHeight (fun i ↦ (y i : K)) = scalarSumHeight (fun i ↦ (y (some i) : K)) := by
    simp only [scalarSumHeight_option, hy, NumberField.absLogHeight₁_one, zero_add,
      Function.comp_def]
  symm
  apply Set.encard_congr
  refine Set.BijOn.equiv (f := fun (y : Option ι → Kˣ) i ↦ (y (some i) : K)) ⟨?_, ?_, ?_⟩
  · intro y hy
    have hy₀ : (y none : K) = 1 := by rw [hy.1, Units.val_one]
    have hnd := (isNondegenerateHomogeneousSolution_option_iff
      (α := (Option.elim · (-1) a)) (x := fun i ↦ (y i : K)) rfl hy₀).mp hy.2.1
    refine ⟨hnd, ?_⟩
    rw [← hheight y hy₀]
    exact hy.2.2
  · intro y hy z hz heq
    apply (Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ Kˣ)).injective
    simp only [Equiv.piOptionEquivProd_apply]
    exact Prod.ext (hy.1.trans hz.1.symm) (funext fun i ↦ Units.ext (congrFun heq i))
  · intro x hx
    let y : Option ι → Kˣ := Equiv.piOptionEquivProd.symm
      (1, fun i ↦ Units.mk0 (x i) (right_ne_zero_of_mul (hx.1.ne_zero i)))
    have hy₁ : y none = 1 := by simp only [y, Equiv.piOptionEquivProd_symm_apply]
    have hy₀ : (y none : K) = 1 := by rw [hy₁, Units.val_one]
    have hy : (fun i ↦ (y (some i) : K)) = x := by
      funext i
      simp only [y, Equiv.piOptionEquivProd_symm_apply, Units.val_mk0]
    refine ⟨y, ⟨hy₁, ?_, ?_⟩, hy⟩
    · apply (isNondegenerateHomogeneousSolution_option_iff rfl hy₀).mpr
      simpa only [Function.comp_def, Option.elim_some, hy] using hx.1
    · rw [hheight y hy₀, hy]
      exact hx.2

end TauCeti
