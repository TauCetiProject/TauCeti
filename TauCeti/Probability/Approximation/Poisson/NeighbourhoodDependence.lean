/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Partition
import TauCeti.Probability.Approximation.Poisson.ChenStein

/-!
# The dependence of an indicator on those outside its neighbourhood

Let `ξ` be the joint law of a finite family of indicators, `pᵢ` the probability that the `i`-th is
`true`, and `N` a neighbourhood of `i`. In the Poisson approximation of Arratia, Goldstein and
Gordon the dependence of the `i`-th indicator on the indicators outside `N` enters through

`E|E[xᵢ | xⱼ, j ∉ N] - pᵢ|`,

and the sum of these numbers over `i` is the term `b₃` of
`TauCeti.Probability.abs_integral_stein_le_of_neighbourhoods`. This file writes each of them as a
finite sum of probabilities, so that `b₃` can be computed from the joint law.

## Main statements

* `TauCeti.Probability.integral_abs_condExp_sub_eq_sum`: the dependence of the `i`-th indicator on
  those outside `N` is `∑ y, |P(xᵢ = true, x = y outside N) - pᵢ P(x = y outside N)|`.
* `TauCeti.Probability.integral_abs_condExp_sub_eq_of_compl_eq_singleton`: if `j` is the only index
  outside `N`, it is `2 |P(xᵢ = xⱼ = true) - pᵢ pⱼ|`, twice the absolute value of a covariance.

## References

* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9-25, for `b₃`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mean distance between the conditional probability of the `i`-th indicator given the
indicators outside `N` and its probability is the sum, over the configurations `y` outside `N`, of
`|P(xᵢ = true, x = y outside N) - P(xᵢ = true) P(x = y outside N)|`. -/
theorem integral_abs_condExp_sub_eq_sum (ξ : Measure (ι → Bool)) [IsFiniteMeasure ξ]
    (N : Finset ι) (i : ι) :
    ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) |
        MeasurableSpace.comap (fun (x : ι → Bool) (j : {j // j ∉ N}) ↦ x j) inferInstance] x -
          ξ.real {x | x i = true}| ∂ξ =
      ∑ y : {j // j ∉ N} → Bool, |ξ.real {x | x i = true ∧ ∀ j : {j // j ∉ N}, x j = y j} -
        ξ.real {x | x i = true} * ξ.real {x | ∀ j : {j // j ∉ N}, x j = y j}| := by
  have h := integral_norm_condExp_comap_sub (μ := ξ)
    (Y := fun (x : ι → Bool) (j : {j // j ∉ N}) ↦ x j) (by fun_prop)
    (f := fun x ↦ ((x i).toNat : ℝ)) .of_finite (ξ.real {x | x i = true})
  simp only [Real.norm_eq_abs, smul_eq_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hset : (fun (x : ι → Bool) (j : {j // j ∉ N}) ↦ x j) ⁻¹' {y} =
      {x | ∀ j : {j // j ∉ N}, x j = y j} := by
    ext x
    simp [funext_iff]
  have hind : (fun x : ι → Bool ↦ ((x i).toNat : ℝ)) = {x | x i = true}.indicator 1 := by
    funext x
    cases hx : x i <;> simp [hx]
  rw [hset, hind, integral_indicator_one .of_discrete, measureReal_restrict_apply .of_discrete,
    mul_comm (ξ.real {x | x i = true}), ← Set.ofPred_and]

/-- If `j` is the only index outside `N`, the mean distance between the conditional probability of
the `i`-th indicator given the `j`-th and its probability is
`2 |P(xᵢ = xⱼ = true) - P(xᵢ = true) P(xⱼ = true)|`. -/
theorem integral_abs_condExp_sub_eq_of_compl_eq_singleton (ξ : Measure (ι → Bool))
    [IsProbabilityMeasure ξ] {N : Finset ι} (i : ι) {j : ι} (hN : Nᶜ = {j}) :
    ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) |
        MeasurableSpace.comap (fun (x : ι → Bool) (j : {j // j ∉ N}) ↦ x j) inferInstance] x -
          ξ.real {x | x i = true}| ∂ξ =
      2 * |ξ.real {x | x i = true ∧ x j = true} -
        ξ.real {x | x i = true} * ξ.real {x | x j = true}| := by
  have hmem (k : ι) : k ∉ N ↔ k = j := by
    rw [← Finset.mem_compl, hN, Finset.mem_singleton]
  let _ : Unique {j // j ∉ N} :=
    ⟨⟨⟨j, (hmem j).2 rfl⟩⟩, fun k ↦ Subtype.ext ((hmem k).1 k.property)⟩
  have hall (b : Bool) (x : ι → Bool) : (∀ k : {j // j ∉ N}, x k = b) ↔ x j = b :=
    ⟨fun h ↦ h ⟨j, (hmem j).2 rfl⟩, fun h k ↦ (hmem k).1 k.property ▸ h⟩
  rw [integral_abs_condExp_sub_eq_sum,
    ← (Equiv.funUnique {j // j ∉ N} Bool).symm.sum_comp, Fintype.sum_bool]
  simp only [Equiv.funUnique_symm_apply, uniqueElim_const, hall]
  -- The summand for `xⱼ = false` is the negative of the one for `xⱼ = true`.
  have hfalse : ξ.real {x | x j = false} = 1 - ξ.real {x | x j = true} := by
    rw [← probReal_compl_eq_one_sub .of_discrete]
    congr 1
    ext x
    simp
  have hfalse' : ξ.real {x | x i = true ∧ x j = false} =
      ξ.real {x | x i = true} - ξ.real {x | x i = true ∧ x j = true} := by
    rw [eq_sub_iff_add_eq', ← measureReal_inter_add_sdiff (s := {x | x i = true})
      (t := {x : ι → Bool | x j = true}) .of_discrete]
    congr 2
    ext x
    simp
  rw [hfalse, hfalse', two_mul, ← abs_neg (ξ.real {x | x i = true} - _ - _)]
  congr 2
  ring

end TauCeti.Probability
