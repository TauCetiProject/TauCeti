/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.C0DirectSum
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Sum

/-!
# `K₀` of `c₀` direct sums

For a family of C⋆-algebras `A i` over an arbitrary index type, this file proves the two facts
behind the additivity of `K₀` on the `c₀` direct sum `lp.c0Sum A`: every class of
`K₀(lp.c0Sum A)` is a finite sum of classes coming from the factors through the inclusions
`single_i` (`TauCeti.UnitizationKZero.exists_finset_sum_map_c0SumSingle_eq`), and a class is
determined by its images under the coordinate projections `eval_i`
(`TauCeti.UnitizationKZero.eq_zero_of_forall_map_c0SumEval_eq_zero`), with
`(eval_j)_* ∘ (single_i)_*` the identity for `i = j` and zero otherwise.

The truncations `P_s`, `s` a finite set of indices, keep the coordinates in `s`. They are
orthogonal sums of the star homomorphisms `a ↦ aᵢ`, placed back in the factor `A i`, so
`(P_s)_* = ∑ i ∈ s, (single_i ∘ eval_i)_*` (`TauCeti.UnitizationKZero.map_eq_add_of_orthogonal`),
and they converge pointwise to the identity, so for every class `x`, eventually `(P_s)_* x = x`
(`TauCeti.UnitizationKZero.eventually_map_apply_eq_of_tendsto`). Hence every class is the sum of
finitely many classes coming from the factors, and it is determined by its coordinates.

## Main declarations

* `TauCeti.UnitizationKZero.exists_finset_sum_map_c0SumSingle_eq`: every class of
  `K₀(lp.c0Sum A)` is `∑ i ∈ s, (single_i)_* ((eval_i)_* x)` for a finite `s`.
* `TauCeti.UnitizationKZero.eq_zero_of_forall_map_c0SumEval_eq_zero`: a class with zero
  coordinates is zero.
* `TauCeti.UnitizationKZero.map_c0SumEval_map_c0SumSingle`,
  `map_c0SumEval_map_c0SumSingle_of_ne`: the coordinates of a class coming from a factor.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), 5.2.4.
-/

public section

noncomputable section

open Filter

namespace TauCeti

namespace UnitizationKZero

variable {ι : Type*} {A : ι → Type*} [∀ i, NonUnitalCStarAlgebra (A i)] [DecidableEq ι]

/-- On `K₀`, the truncation to `s` is the sum of the maps induced by the coordinate projections
in `s` followed by the inclusions of the factors. -/
theorem map_c0SumTrunc_apply (s : Finset ι) (x : UnitizationKZero ℂ (lp.c0Sum A)) :
    map (lp.c0SumTrunc A s) x =
      ∑ i ∈ s, map (lp.c0SumSingle A i) (map (lp.c0SumEval A i) x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [map_apply_eq_add_of_orthogonal (φ := (lp.c0SumSingle A j).comp (lp.c0SumEval A j))
      (ψ := lp.c0SumTrunc A s) (lp.c0SumTrunc_insert_apply hj)
      (fun a b ↦ lp.c0SumSingle_mul_c0SumTrunc hj _ b), ih, Finset.sum_insert hj, map_comp,
      AddMonoidHom.comp_apply]

/-- **Every class of `K₀` of a `c₀` direct sum comes from finitely many factors**: it is the sum
over a finite set `s` of the images of its coordinates. -/
theorem exists_finset_sum_map_c0SumSingle_eq (x : UnitizationKZero ℂ (lp.c0Sum A)) :
    ∃ s : Finset ι, ∑ i ∈ s, map (lp.c0SumSingle A i) (map (lp.c0SumEval A i) x) = x := by
  obtain ⟨s, hs⟩ := (eventually_map_apply_eq_of_tendsto (l := atTop)
    (ψ := NonUnitalStarAlgHom.id ℂ (lp.c0Sum A)) (fun a ↦ lp.tendsto_c0SumTrunc a) x).exists
  rw [map_id, AddMonoidHom.id_apply, map_c0SumTrunc_apply] at hs
  exact ⟨s, hs⟩

omit [DecidableEq ι] in
/-- **A class of `K₀` of a `c₀` direct sum is determined by its coordinates**: it is zero once all
its images under the coordinate projections are. -/
theorem eq_zero_of_forall_map_c0SumEval_eq_zero {x : UnitizationKZero ℂ (lp.c0Sum A)}
    (h : ∀ i, map (lp.c0SumEval A i) x = 0) : x = 0 := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_sum_map_c0SumSingle_eq x
  rw [← hs]
  simp [h]

/-- On `K₀`, the coordinate projection onto `A i` undoes the inclusion of `A i`:
`(eval_i)_* ∘ (single_i)_* = id`. -/
@[simp] theorem map_c0SumEval_map_c0SumSingle (i : ι) (y : UnitizationKZero ℂ (A i)) :
    map (lp.c0SumEval A i) (map (lp.c0SumSingle A i) y) = y := by
  rw [← AddMonoidHom.comp_apply, ← map_comp, lp.c0SumEval_comp_c0SumSingle, map_id,
    AddMonoidHom.id_apply]

/-- On `K₀`, for `i ≠ j`, a class coming from the factor `A i` has zero coordinate in `A j`. -/
@[simp] theorem map_c0SumEval_map_c0SumSingle_of_ne {i j : ι} (h : i ≠ j)
    (y : UnitizationKZero ℂ (A i)) : map (lp.c0SumEval A j) (map (lp.c0SumSingle A i) y) = 0 := by
  rw [← AddMonoidHom.comp_apply, ← map_comp, lp.c0SumEval_comp_c0SumSingle_of_ne h,
    map_zero, AddMonoidHom.zero_apply]

end UnitizationKZero

end TauCeti
