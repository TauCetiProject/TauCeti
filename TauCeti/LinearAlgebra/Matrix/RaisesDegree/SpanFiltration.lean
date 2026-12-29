/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree

/-!
# Matrices raising a degree and the filtration by spans of coordinate vectors

Let `w : ι → K` be a weight function with values in a linearly ordered abelian group. It filters
`ι → R` by the spans of the coordinate vectors of weight at least `a`. A square matrix `X` maps the
step at `a` into the step at `a + t`, for every `a`, exactly when `X i j = 0` whenever
`w i - w j < t`. For integer weights this says that `X` raises the degree by at least `t`
(`Matrix.RaisesDegree`).

## Main results

* `Matrix.forall_mulVec_mem_spanSubset_iff`: a matrix maps the span of the coordinate vectors
  in one set into the span of those in another set exactly when it vanishes at the entries from
  the first set to the complement of the second.
* `Matrix.forall_mulVec_mem_spanSubset_add_le_iff`: the weight shift `t` of the span filtration
  is the vanishing of the entries `X i j` with `w i - w j < t`.
* `Matrix.forall_mulVec_mem_spanSubset_add_lt_iff`: the strict shift is the vanishing of the
  entries `X i j` with `w i - w j ≤ t`.
* `Matrix.raisesDegree_iff_forall_mulVec_mem_spanSubset`: a matrix raises an integer degree by at
  least `d` exactly when it shifts the span filtration by `d`.
-/

public section

namespace Matrix

variable {I J R K : Type*} [Semiring R] [Fintype J]

/-- A matrix maps the span of the coordinate vectors `Pi.single j 1` with `p j` into the span of
the coordinate vectors `Pi.single i 1` with `q i` exactly when its entry `X i j` vanishes
whenever `p j` holds and `q i` fails. -/
theorem forall_mulVec_mem_spanSubset_iff [Finite I] {p : J → Prop} {q : I → Prop}
    (X : Matrix I J R) :
    (∀ v ∈ Pi.spanSubset R {j | p j}, X *ᵥ v ∈ Pi.spanSubset R {i | q i}) ↔
    ∀ i j, p j → ¬ q i → X i j = 0 := by
  classical
  simp only [Pi.mem_spanSubset_iff]
  constructor
  · intro h i j hp hq
    have h1 := h (Pi.single j 1)
      (fun k hk => Pi.single_eq_of_ne (by rintro rfl; exact hk hp) _) i hq
    rwa [mulVec_single_one, col_apply] at h1
  · intro h v hv i hq
    rw [mulVec_apply_eq_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hp : p j
    · rw [h i j hp hq, zero_mul]
    · rw [hv j hp, mul_zero]

variable [Fintype I] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- **Weight shift of the span filtration.** A square matrix `X` maps the span of the coordinate
vectors of weight at least `a` into the span of those of weight at least `a + t`, for every `a`,
exactly when `X i j = 0` whenever `w i - w j < t`. -/
theorem forall_mulVec_mem_spanSubset_add_le_iff (w : I → K) (t : K) (X : Matrix I I R) :
    (∀ a : K, ∀ v ∈ Pi.spanSubset R {j | a ≤ w j}, X *ᵥ v ∈ Pi.spanSubset R {i | a + t ≤ w i}) ↔
    ∀ i j, w i - w j < t → X i j = 0 := by
  constructor
  · intro h i j hij
    refine (forall_mulVec_mem_spanSubset_iff (p := fun k => w j ≤ w k)
      (q := fun k => w j + t ≤ w k) X).1 (h (w j)) i j le_rfl fun hc =>
        hij.not_ge (le_sub_iff_add_le'.2 hc)
  · intro h a
    refine (forall_mulVec_mem_spanSubset_iff (p := fun k => a ≤ w k)
      (q := fun k => a + t ≤ w k) X).2 fun i j hp hq => h i j <|
        sub_lt_iff_lt_add'.2 ((not_le.1 hq).trans_le (add_le_add hp le_rfl))

/-- **Strict weight shift of the span filtration.** A square matrix `X` maps the span of the
coordinate vectors of weight at least `a` into the span of those of weight greater than `a + t`,
for every `a`, exactly when `X i j = 0` whenever `w i - w j ≤ t`. -/
theorem forall_mulVec_mem_spanSubset_add_lt_iff (w : I → K) (t : K) (X : Matrix I I R) :
    (∀ a : K, ∀ v ∈ Pi.spanSubset R {j | a ≤ w j}, X *ᵥ v ∈ Pi.spanSubset R {i | a + t < w i}) ↔
    ∀ i j, w i - w j ≤ t → X i j = 0 := by
  constructor
  · intro h i j hij
    refine (forall_mulVec_mem_spanSubset_iff (p := fun k => w j ≤ w k)
      (q := fun k => w j + t < w k) X).1 (h (w j)) i j le_rfl fun hc =>
        hij.not_gt (lt_sub_iff_add_lt'.2 hc)
  · intro h a
    refine (forall_mulVec_mem_spanSubset_iff (p := fun k => a ≤ w k)
      (q := fun k => a + t < w k) X).2 fun i j hp hq => h i j <|
        sub_le_iff_le_add'.2 ((not_lt.1 hq).trans (add_le_add hp le_rfl))

/-- **Raising the degree on the span filtration.** For an integer degree, a matrix raises the degree
by at least `d` exactly when it maps the span of the coordinate vectors of degree at least `a` into
the span of those of degree at least `a + d`, for every `a`. -/
theorem raisesDegree_iff_forall_mulVec_mem_spanSubset (deg : I → ℤ) (d : ℤ) (X : Matrix I I R) :
    RaisesDegree deg d X ↔
      ∀ a : ℤ, ∀ v ∈ Pi.spanSubset R {j | a ≤ deg j},
        X *ᵥ v ∈ Pi.spanSubset R {i | a + d ≤ deg i} := by
  rw [forall_mulVec_mem_spanSubset_add_le_iff, raisesDegree_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [← not_imp_not, not_not, not_le, sub_lt_iff_lt_add']

end Matrix
