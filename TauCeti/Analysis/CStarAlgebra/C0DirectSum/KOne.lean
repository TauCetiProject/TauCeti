/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.C0DirectSum
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Sum

/-!
# `K₁` of `c₀` direct sums

For a family of C⋆-algebras `A i` over an arbitrary index type, `K₁` of the `c₀` direct sum
`lp.c0Sum A` is the direct sum of the groups `K₁(A i)`: every class is a finite product of
classes coming from the factors through the inclusions `single_i`
(`TauCeti.UnitizationKOne.exists_finset_prod_map_c0SumSingle_eq`), and a class is determined by
its images under the coordinate projections `eval_i`
(`TauCeti.UnitizationKOne.eq_one_of_forall_map_c0SumEval_eq_one`), with
`(eval_j)_* ∘ (single_i)_*` the identity for `i = j` and trivial otherwise.

The truncations `P_s`, `s` a finite set of indices, keep the coordinates in `s`. They are
orthogonal sums of the star homomorphisms `a ↦ aᵢ`, placed back in the factor `A i`, so
`(P_s)_* = ∏ i ∈ s, (single_i ∘ eval_i)_*` (`TauCeti.UnitizationKOne.map_eq_mul_of_orthogonal`),
and they converge pointwise to the identity, so for every class `x`, eventually `(P_s)_* x = x`
(`TauCeti.UnitizationKOne.eventually_map_apply_eq_of_tendsto`). Hence every class is the product
of finitely many classes coming from the factors, and it is determined by its coordinates.

## Main declarations

* `lp.c0SumEval`: the coordinate projections of the `c₀` direct sum, as star homomorphisms.
* `lp.c0SumTrunc`: the truncation to a finite set of coordinates, with `tendsto_c0SumTrunc`.
* `TauCeti.UnitizationKOne.exists_finset_prod_map_c0SumSingle_eq`: every class of
  `K₁(lp.c0Sum A)` is `∏ i ∈ s, (single_i)_* ((eval_i)_* x)` for a finite `s`.
* `TauCeti.UnitizationKOne.eq_one_of_forall_map_c0SumEval_eq_one`: a class with trivial
  coordinates is trivial.
* `TauCeti.UnitizationKOne.map_c0SumEval_map_c0SumSingle`,
  `map_c0SumEval_map_c0SumSingle_of_ne`: the coordinates of a class coming from a factor.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), 8.1.5.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace lp

variable {ι : Type*} {A : ι → Type*} [∀ i, NonUnitalCStarAlgebra (A i)]

section Eval

variable (A) in
/-- The coordinate projection of the `c₀` direct sum onto its factor `A i`. -/
def c0SumEval (i : ι) : c0Sum A →⋆ₙₐ[ℂ] A i :=
  (evalNonUnitalStarAlgHom A i).comp (NonUnitalStarSubalgebraClass.subtype (c0Sum A))

@[simp] theorem c0SumEval_apply (i : ι) (a : c0Sum A) : c0SumEval A i a = (a : lp A ∞) i := by
  simp [c0SumEval]

variable [DecidableEq ι]

theorem c0SumEval_c0SumSingle (i : ι) (a : A i) :
    c0SumEval A i (c0SumSingle A i a) = a := by
  simp

theorem c0SumEval_c0SumSingle_of_ne {i j : ι} (h : i ≠ j) (a : A i) :
    c0SumEval A j (c0SumSingle A i a) = 0 := by
  simp [Pi.single_eq_of_ne h.symm]

/-- The coordinate projection onto `A i` is a left inverse of the inclusion of `A i`. -/
@[simp] theorem c0SumEval_comp_c0SumSingle (i : ι) :
    (c0SumEval A i).comp (c0SumSingle A i) = .id ℂ (A i) := by
  ext; simp

/-- The coordinate projection onto `A j` vanishes on the factor `A i` for `i ≠ j`. -/
theorem c0SumEval_comp_c0SumSingle_of_ne {i j : ι} (h : i ≠ j) :
    (c0SumEval A j).comp (c0SumSingle A i) = 0 := by
  ext; simp [c0SumEval_c0SumSingle_of_ne h]

end Eval

section Trunc

variable [DecidableEq ι]

variable (A) in
/-- The truncation `a ↦ (i ↦ if i ∈ s then aᵢ else 0)` of the `c₀` direct sum to the coordinates
in a finite set `s`. -/
def c0SumTrunc (s : Finset ι) : c0Sum A →⋆ₙₐ[ℂ] c0Sum A :=
  liftToC0Sum (fun i ↦ if i ∈ s then c0SumEval A i else 0) fun b ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [s.finite_toSet.eventually_cofinite_notMem] with i hi
    have hi' : i ∉ s := hi
    simp [hi']

@[simp] theorem c0SumTrunc_apply_apply (s : Finset ι) (a : c0Sum A) (i : ι) :
    (c0SumTrunc A s a : lp A ∞) i = if i ∈ s then (a : lp A ∞) i else 0 := by
  by_cases hi : i ∈ s <;> simp [c0SumTrunc, hi]

@[simp] theorem c0SumTrunc_empty : c0SumTrunc A (∅ : Finset ι) = 0 :=
  NonUnitalStarAlgHom.ext fun a ↦ Subtype.ext <| lp.ext <| funext fun i ↦ by
    rw [c0SumTrunc_apply_apply]
    simp

/-- Truncating to `insert j s` adds the coordinate `j` to the truncation to `s`. -/
theorem c0SumTrunc_insert_apply {j : ι} {s : Finset ι} (hj : j ∉ s) (a : c0Sum A) :
    c0SumTrunc A (insert j s) a = c0SumSingle A j (c0SumEval A j a) + c0SumTrunc A s a := by
  refine Subtype.ext <| lp.ext <| funext fun k ↦ ?_
  by_cases hk : k = j
  · subst hk
    simp [hj]
  · simp [hk]

/-- The truncation to `s` is orthogonal to the factor `A j` for `j ∉ s`. -/
theorem c0SumSingle_mul_c0SumTrunc {j : ι} {s : Finset ι} (hj : j ∉ s) (a : A j)
    (b : c0Sum A) : c0SumSingle A j a * c0SumTrunc A s b = 0 := by
  refine Subtype.ext <| lp.ext <| funext fun k ↦ ?_
  by_cases hk : k = j
  · subst hk
    simp [lp.infty_coeFn_mul, hj]
  · simp [lp.infty_coeFn_mul, Pi.single_eq_of_ne hk]

/-- The truncation to `s` is the sum of the coordinates in `s`, placed in their factors. -/
theorem c0SumTrunc_apply (s : Finset ι) (a : c0Sum A) :
    c0SumTrunc A s a = ∑ i ∈ s, c0SumSingle A i (c0SumEval A i a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [c0SumTrunc_insert_apply hj, Finset.sum_insert hj, ih]

/-- The truncations converge pointwise to the identity. -/
theorem tendsto_c0SumTrunc (a : c0Sum A) :
    Tendsto (fun s : Finset ι ↦ c0SumTrunc A s a) atTop (𝓝 a) := by
  have h := hasSum_c0SumSingle a
  rw [HasSum, SummationFilter.unconditional_filter] at h
  simpa [c0SumTrunc_apply] using h

end Trunc

end lp

namespace TauCeti

namespace UnitizationKOne

variable {ι : Type*} {A : ι → Type*} [∀ i, NonUnitalCStarAlgebra (A i)] [DecidableEq ι]

/-- On `K₁`, the truncation to `s` is the product of the maps induced by the coordinate
projections in `s` followed by the inclusions of the factors. -/
theorem map_c0SumTrunc_apply (s : Finset ι) (x : UnitizationKOne ℂ (lp.c0Sum A)) :
    map (lp.c0SumTrunc A s) x =
      ∏ i ∈ s, map (lp.c0SumSingle A i) (map (lp.c0SumEval A i) x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [map_apply_eq_mul_of_orthogonal (φ := (lp.c0SumSingle A j).comp (lp.c0SumEval A j))
      (ψ := lp.c0SumTrunc A s) (lp.c0SumTrunc_insert_apply hj)
      (fun a b ↦ lp.c0SumSingle_mul_c0SumTrunc hj _ b), ih, Finset.prod_insert hj, map_comp,
      MonoidHom.comp_apply]

/-- **Every class of `K₁` of a `c₀` direct sum comes from finitely many factors**: it is the
product over a finite set `s` of the images of its coordinates. -/
theorem exists_finset_prod_map_c0SumSingle_eq (x : UnitizationKOne ℂ (lp.c0Sum A)) :
    ∃ s : Finset ι, ∏ i ∈ s, map (lp.c0SumSingle A i) (map (lp.c0SumEval A i) x) = x := by
  obtain ⟨s, hs⟩ := (eventually_map_apply_eq_of_tendsto (l := atTop)
    (ψ := NonUnitalStarAlgHom.id ℂ (lp.c0Sum A)) (fun a ↦ lp.tendsto_c0SumTrunc a) x).exists
  rw [map_id, MonoidHom.id_apply, map_c0SumTrunc_apply] at hs
  exact ⟨s, hs⟩

omit [DecidableEq ι] in
/-- **A class of `K₁` of a `c₀` direct sum is determined by its coordinates**: it is trivial once
all its images under the coordinate projections are. -/
theorem eq_one_of_forall_map_c0SumEval_eq_one {x : UnitizationKOne ℂ (lp.c0Sum A)}
    (h : ∀ i, map (lp.c0SumEval A i) x = 1) : x = 1 := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_prod_map_c0SumSingle_eq x
  rw [← hs]
  simp [h]

@[simp] theorem map_c0SumEval_map_c0SumSingle (i : ι) (y : UnitizationKOne ℂ (A i)) :
    map (lp.c0SumEval A i) (map (lp.c0SumSingle A i) y) = y := by
  rw [← MonoidHom.comp_apply, ← map_comp, lp.c0SumEval_comp_c0SumSingle, map_id,
    MonoidHom.id_apply]

theorem map_c0SumEval_map_c0SumSingle_of_ne {i j : ι} (h : i ≠ j)
    (y : UnitizationKOne ℂ (A i)) : map (lp.c0SumEval A j) (map (lp.c0SumSingle A i) y) = 1 := by
  rw [← MonoidHom.comp_apply, ← map_comp, lp.c0SumEval_comp_c0SumSingle_of_ne h,
    map_zero_eq_one, MonoidHom.one_apply]

end UnitizationKOne

end TauCeti
