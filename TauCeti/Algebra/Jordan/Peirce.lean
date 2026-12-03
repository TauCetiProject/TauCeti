/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import TauCeti.Algebra.Jordan.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.Module.GradedModule.Internal

import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Peirce decomposition at an idempotent

The Jordan identity implies `2L³ - 3L² + L = 0` for multiplication by an idempotent.
Its Lagrange projections give a unique decomposition into the `1`, `⅟2` and `0` spaces,
packaged as the internal grading `TauCeti.Jordan.peirceGrading` by `Fin 3`. The projections are
its homogeneous components, so their idempotence and orthogonality are those of
`TauCeti.homogeneousComponent`.
The product rules show that the extreme spaces annihilate one another, their multiplication
operators commute, and products of half-space elements have no half-component. Multiplication
by an extreme-space element preserves every Peirce space. Together these laws reduce Jordan
algebra calculations to components at an idempotent, including diagonal frames in Albert algebras.
The four-variable identity used here is shared with the theory of inner derivations.
The base ring need only have `2` invertible; no unit in the algebra, inner product or
finite dimension is required.

The projection proofs are adapted from Bryan Ehrlich's euclidean-jordan,
`EuclideanJordan/Peirce.lean`, `PeirceMul.lean` and `Orthogonal.lean` at a83407e4.
The linearization already in Mathlib replaces the source's polarization argument.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Proposition IV.1.1.
* McCrimmon, *A Taste of Jordan Algebras*, §II.8.
-/

public section

noncomputable section

namespace TauCeti.Jordan

variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  [SMulCommClass R J J]

variable (R) in
/-- The Peirce space of eigenvalue `μ` for multiplication by `c`. -/
def peirceSpace (c : J) (μ : R) : Submodule R J := Module.End.eigenspace (LinearMap.mulLeft R c) μ

/-- The Peirce submodule is the eigenspace of left multiplication. -/
theorem peirceSpace_def (c : J) (μ : R) :
    peirceSpace R c μ = Module.End.eigenspace (LinearMap.mulLeft R c) μ := (rfl)

@[simp]
theorem mem_peirceSpace {c y : J} {μ : R} : y ∈ peirceSpace R c μ ↔ c * y = μ • y :=
  Module.End.mem_eigenspace_iff

open Polynomial in
variable (R) in
/-- The projection polynomial `2L² - L` onto the `1`-space. -/
def peirceOne (c : J) : Module.End R J :=
  aeval (LinearMap.mulLeft R c) (C 2 * X ^ 2 - X : R[X])

open Polynomial in
variable (R) in
/-- The projection polynomial `4L - 4L²` onto the half-space. -/
def peirceHalf (c : J) : Module.End R J :=
  aeval (LinearMap.mulLeft R c) (C 4 * X - C 4 * X ^ 2 : R[X])

open Polynomial in
variable (R) in
/-- The projection polynomial `1 - 3L + 2L²` onto the `0`-space. -/
def peirceZero (c : J) : Module.End R J :=
  aeval (LinearMap.mulLeft R c) (1 - C 3 * X + C 2 * X ^ 2 : R[X])

theorem peirceOne_apply (c y : J) : peirceOne R c y = (2 : R) • (c * (c * y)) - c * y := by
  simp [peirceOne, pow_two, Module.algebraMap_end_apply]

theorem peirceHalf_apply (c y : J) :
    peirceHalf R c y = (4 : R) • (c * y) - (4 : R) • (c * (c * y)) := by
  simp [peirceHalf, pow_two, Module.algebraMap_end_apply]

theorem peirceZero_apply (c y : J) :
    peirceZero R c y = y - (3 : R) • (c * y) + (2 : R) • (c * (c * y)) := by
  simp [peirceZero, pow_two, Module.algebraMap_end_apply]

/-- The three projection polynomials resolve the identity, even without idempotence. -/
@[simp]
theorem peirceOne_add_peirceHalf_add_peirceZero (c y : J) :
    peirceOne R c y + peirceHalf R c y + peirceZero R c y = y := by
  simp only [peirceOne_apply, peirceHalf_apply, peirceZero_apply]
  module

/-- The `one` projection fixes the `1`-Peirce space. -/
@[simp]
theorem peirceOne_of_mem_peirceSpace_one {c x : J}
    (hx : x ∈ peirceSpace R c 1) : peirceOne R c x = x := by
  rw [peirceOne, Module.End.aeval_apply_of_mem_apply_eq_smul (mem_peirceSpace.mp hx)]
  norm_num

/-- The `half` projection vanishes on the `1`-Peirce space. -/
@[simp]
theorem peirceHalf_of_mem_peirceSpace_one {c x : J}
    (hx : x ∈ peirceSpace R c 1) : peirceHalf R c x = 0 := by
  rw [peirceHalf, Module.End.aeval_apply_of_mem_apply_eq_smul (mem_peirceSpace.mp hx)]
  norm_num

/-- The `zero` projection vanishes on the `1`-Peirce space. -/
@[simp]
theorem peirceZero_of_mem_peirceSpace_one {c x : J}
    (hx : x ∈ peirceSpace R c 1) : peirceZero R c x = 0 := by
  rw [peirceZero, Module.End.aeval_apply_of_mem_apply_eq_smul (mem_peirceSpace.mp hx)]
  norm_num

/-- The `one` projection vanishes on the `0`-Peirce space. -/
@[simp]
theorem peirceOne_of_mem_peirceSpace_zero {c x : J}
    (hx : x ∈ peirceSpace R c 0) : peirceOne R c x = 0 := by
  rw [peirceOne, Module.End.aeval_apply_of_mem_apply_eq_smul (mem_peirceSpace.mp hx)]
  norm_num

/-- The `half` projection vanishes on the `0`-Peirce space. -/
@[simp]
theorem peirceHalf_of_mem_peirceSpace_zero {c x : J}
    (hx : x ∈ peirceSpace R c 0) : peirceHalf R c x = 0 := by
  rw [peirceHalf, Module.End.aeval_apply_of_mem_apply_eq_smul (mem_peirceSpace.mp hx)]
  norm_num

/-- The `zero` projection fixes the `0`-Peirce space. -/
@[simp]
theorem peirceZero_of_mem_peirceSpace_zero {c x : J}
    (hx : x ∈ peirceSpace R c 0) : peirceZero R c x = x := by
  rw [peirceZero, Module.End.aeval_apply_of_mem_apply_eq_smul (mem_peirceSpace.mp hx)]
  norm_num

variable [Invertible (2 : R)]

/-- The `one` projection vanishes on the `⅟(2 : R)`-Peirce space. -/
@[simp]
theorem peirceOne_of_mem_peirceSpace_invOf_two {c x : J}
    (hx : x ∈ peirceSpace R c ⅟(2 : R)) : peirceOne R c x = 0 := by
  rw [peirceOne, Module.End.aeval_apply_of_mem_apply_eq_smul (mem_peirceSpace.mp hx)]
  have ht : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self _
  have hp : (2 * ⅟(2 : R) ^ 2 - ⅟(2 : R)) = 0 := by
    linear_combination ⅟(2 : R) * ht
  simp only [Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    hp, zero_smul]

/-- The `half` projection fixes the `⅟(2 : R)`-Peirce space. -/
@[simp]
theorem peirceHalf_of_mem_peirceSpace_invOf_two {c x : J}
    (hx : x ∈ peirceSpace R c ⅟(2 : R)) : peirceHalf R c x = x := by
  rw [peirceHalf, Module.End.aeval_apply_of_mem_apply_eq_smul (mem_peirceSpace.mp hx)]
  have ht : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self _
  have hp : (4 * ⅟(2 : R) - 4 * ⅟(2 : R) ^ 2) = 1 := by
    linear_combination (1 - 2 * ⅟(2 : R)) * ht
  simp only [Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    hp, one_smul]

/-- The `zero` projection vanishes on the `⅟(2 : R)`-Peirce space. -/
@[simp]
theorem peirceZero_of_mem_peirceSpace_invOf_two {c x : J}
    (hx : x ∈ peirceSpace R c ⅟(2 : R)) : peirceZero R c x = 0 := by
  rw [peirceZero, Module.End.aeval_apply_of_mem_apply_eq_smul (mem_peirceSpace.mp hx)]
  have ht : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self _
  have hp : (1 - 3 * ⅟(2 : R) + 2 * ⅟(2 : R) ^ 2) = 0 := by
    linear_combination (⅟(2 : R) - 1) * ht
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
    hp, zero_smul]

/-- Applying the projections recovers the three components of any Peirce decomposition. -/
theorem eq_projections_of_add_add_eq {c w x y z : J}
    (hx : x ∈ peirceSpace R c 1) (hy : y ∈ peirceSpace R c ⅟(2 : R))
    (hz : z ∈ peirceSpace R c 0) (h : x + y + z = w) :
    x = peirceOne R c w ∧ y = peirceHalf R c w ∧ z = peirceZero R c w := by
  subst w
  simp [map_add, hx, hy, hz]

/-- Peirce components are independent: a zero sum has all three components zero. -/
theorem eq_zero_of_mem_peirceSpace_of_add_add_eq_zero {c x y z : J}
    (hx : x ∈ peirceSpace R c 1) (hy : y ∈ peirceSpace R c ⅟(2 : R))
    (hz : z ∈ peirceSpace R c 0) (h : x + y + z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  simpa using eq_projections_of_add_add_eq hx hy hz h

variable (R) in
/-- The three Peirce spaces at `c`, indexed by `Fin 3`: the pieces `0`, `1` and `2` are the
spaces of eigenvalue `1`, `⅟2` and `0`. -/
def peirceSpaces (c : J) : Fin 3 → Submodule R J :=
  ![peirceSpace R c 1, peirceSpace R c ⅟(2 : R), peirceSpace R c 0]

/-- The Peirce piece of index `0` is the `1`-space. -/
@[simp]
theorem peirceSpaces_zero (c : J) : peirceSpaces R c 0 = peirceSpace R c 1 := (rfl)

/-- The Peirce piece of index `1` is the half-space. -/
@[simp]
theorem peirceSpaces_one (c : J) : peirceSpaces R c 1 = peirceSpace R c ⅟(2 : R) := (rfl)

/-- The Peirce piece of index `2` is the `0`-space. -/
@[simp]
theorem peirceSpaces_two (c : J) : peirceSpaces R c 2 = peirceSpace R c 0 := (rfl)

/-- The three Peirce spaces form an independent family of submodules, even without idempotence. -/
theorem peirceSpaces_iSupIndep (c : J) : iSupIndep (peirceSpaces R c) := by
  simp only [peirceSpaces, iSupIndep_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Submodule.disjoint_def]
  refine ⟨?_, ?_, ?_⟩ <;> rintro _ hx hx' <;>
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
  · simpa [hy, hz] using (peirceOne_of_mem_peirceSpace_one hx).symm
  · simpa [hy, hz] using (peirceHalf_of_mem_peirceSpace_invOf_two hx).symm
  · simpa [hy, hz] using (peirceZero_of_mem_peirceSpace_zero hx).symm

variable [IsCommJordan J]

omit [SMulCommClass R J J] in
/-- The Peirce polynomial `2L³ - 3L² + L = 0`, evaluated at `y`. -/
theorem two_smul_mul_mul_mul_add_mul {c : J} (hc : c * c = c) (y : J) :
    (2 : R) • (c * (c * (c * y))) + c * y = (3 : R) • (c * (c * y)) := by
  have h := mul_mul_mul_sub_add_add_eq_zero (isSMulRegular_two R J) c c y c
  simp only [hc, mul_comm y c, mul_comm (c * y) c] at h
  rw [← sub_eq_zero]
  convert h using 1; module

omit [SMulCommClass R J J] in
/-- The Peirce cubic identity solved for twice the third iterate of left multiplication. -/
theorem two_smul_mul_mul_mul {c : J} (hc : c * c = c) (y : J) :
    (2 : R) • (c * (c * (c * y))) = (3 : R) • (c * (c * y)) - c * y :=
  eq_sub_of_add_eq (two_smul_mul_mul_mul_add_mul hc y)

/-- The first projection takes values in the `1`-space. -/
theorem peirceOne_mem_peirceSpace {c : J} (hc : c * c = c) (y : J) :
    peirceOne R c y ∈ peirceSpace R c 1 := by
  rw [mem_peirceSpace, one_smul]
  simp only [peirceOne_apply, mul_sub, mul_smul_comm, two_smul_mul_mul_mul hc]
  module

/-- The half projection takes values in the half-space. -/
theorem peirceHalf_mem_peirceSpace {c : J} (hc : c * c = c) (y : J) :
    peirceHalf R c y ∈ peirceSpace R c ⅟(2 : R) := by
  rw [mem_peirceSpace]
  apply (smul_eq_iff_eq_invOf_smul (c := (2 : R))).mp
  simp only [peirceHalf_apply, mul_sub, mul_smul_comm]
  simp only [smul_sub, smul_smul]
  -- Reorder the scalar factors to apply the twice-cube identity.
  simp only [show (2 : R) * 4 = 4 * 2 by ring, mul_smul, two_smul_mul_mul_mul hc]
  module

/-- The last projection takes values in the `0`-space. -/
theorem peirceZero_mem_peirceSpace {c : J} (hc : c * c = c) (y : J) :
    peirceZero R c y ∈ peirceSpace R c 0 := by
  rw [mem_peirceSpace, zero_smul]
  simp only [peirceZero_apply, mul_add, mul_sub, mul_smul_comm, two_smul_mul_mul_mul hc]
  module

omit [Invertible (2 : R)] [IsCommJordan J] in
/-- The sum of the projection endomorphisms is the identity. -/
@[simp]
theorem peirceOne_add_peirceHalf_add_peirceZero_eq_id (c : J) :
    peirceOne R c + peirceHalf R c + peirceZero R c = LinearMap.id := by
  ext y
  exact peirceOne_add_peirceHalf_add_peirceZero c y

/-- The range of the `one` projection is its Peirce space. -/
@[simp]
theorem range_peirceOne {c : J} (hc : c * c = c) :
    LinearMap.range (peirceOne R c) = peirceSpace R c 1 := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact peirceOne_mem_peirceSpace hc y
  · intro hx
    exact ⟨x, peirceOne_of_mem_peirceSpace_one hx⟩

/-- The range of the `half` projection is its Peirce space. -/
@[simp]
theorem range_peirceHalf {c : J} (hc : c * c = c) :
    LinearMap.range (peirceHalf R c) = peirceSpace R c ⅟(2 : R) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact peirceHalf_mem_peirceSpace hc y
  · intro hx
    exact ⟨x, peirceHalf_of_mem_peirceSpace_invOf_two hx⟩

/-- The range of the `zero` projection is its Peirce space. -/
@[simp]
theorem range_peirceZero {c : J} (hc : c * c = c) :
    LinearMap.range (peirceZero R c) = peirceSpace R c 0 := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact peirceZero_mem_peirceSpace hc y
  · intro hx
    exact ⟨x, peirceZero_of_mem_peirceSpace_zero hx⟩

/-- At an idempotent the three Peirce spaces form an internal direct sum. -/
theorem isInternal_peirceSpaces {c : J} (hc : c * c = c) :
    DirectSum.IsInternal (peirceSpaces R c) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (peirceSpaces_iSupIndep c) ?_
  refine top_unique fun y _ ↦ ?_
  rw [← peirceOne_add_peirceHalf_add_peirceZero (R := R) c y]
  refine add_mem (add_mem ?_ ?_) ?_
  · refine Submodule.mem_iSup_of_mem 0 ?_
    rw [peirceSpaces_zero]
    exact peirceOne_mem_peirceSpace hc y
  · refine Submodule.mem_iSup_of_mem 1 ?_
    rw [peirceSpaces_one]
    exact peirceHalf_mem_peirceSpace hc y
  · refine Submodule.mem_iSup_of_mem 2 ?_
    rw [peirceSpaces_two]
    exact peirceZero_mem_peirceSpace hc y

/-- The Peirce decomposition at an idempotent `c`, as an internal grading by `Fin 3`. -/
noncomputable def peirceGrading {c : J} (hc : c * c = c) : InternalGrading R J (Fin 3) :=
  ⟨peirceSpaces R c, isInternal_peirceSpaces hc⟩

/-- The pieces of the Peirce grading are the Peirce spaces. -/
@[simp]
theorem peirceGrading_piece {c : J} (hc : c * c = c) :
    (peirceGrading (R := R) hc).piece = peirceSpaces R c := (rfl)

/-- The homogeneous components of the Peirce grading are the three projection polynomials. -/
@[simp]
theorem coe_decompose_peirceGrading {c : J} (hc : c * c = c) (y : J) (i : Fin 3) :
    (DirectSum.decompose (peirceGrading (R := R) hc).piece y i : J) =
      ![peirceOne R c y, peirceHalf R c y, peirceZero R c y] i := by
  have h0 : peirceOne R c y ∈ (peirceGrading (R := R) hc).piece 0 := by
    rw [peirceGrading_piece, peirceSpaces_zero]; exact peirceOne_mem_peirceSpace hc y
  have h1 : peirceHalf R c y ∈ (peirceGrading (R := R) hc).piece 1 := by
    rw [peirceGrading_piece, peirceSpaces_one]; exact peirceHalf_mem_peirceSpace hc y
  have h2 : peirceZero R c y ∈ (peirceGrading (R := R) hc).piece 2 := by
    rw [peirceGrading_piece, peirceSpaces_two]; exact peirceZero_mem_peirceSpace hc y
  conv_lhs => rw [← peirceOne_add_peirceHalf_add_peirceZero (R := R) c y]
  simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
  fin_cases i <;>
    simp [DirectSum.decompose_of_mem_same _ h0, DirectSum.decompose_of_mem_same _ h1,
      DirectSum.decompose_of_mem_same _ h2, DirectSum.decompose_of_mem_ne _ h0,
      DirectSum.decompose_of_mem_ne _ h1, DirectSum.decompose_of_mem_ne _ h2]

/-- The `1`-space component of the Peirce grading is the `one` projection. -/
theorem homogeneousComponent_peirceGrading_zero {c : J} (hc : c * c = c) :
    homogeneousComponent (peirceGrading (R := R) hc).piece 0 = peirceOne R c := by
  ext y
  simp

/-- The half-space component of the Peirce grading is the `half` projection. -/
theorem homogeneousComponent_peirceGrading_one {c : J} (hc : c * c = c) :
    homogeneousComponent (peirceGrading (R := R) hc).piece 1 = peirceHalf R c := by
  ext y
  simp

/-- The `0`-space component of the Peirce grading is the `zero` projection. -/
theorem homogeneousComponent_peirceGrading_two {c : J} (hc : c * c = c) :
    homogeneousComponent (peirceGrading (R := R) hc).piece 2 = peirceZero R c := by
  ext y
  simp

/-- Multiplication by an element of either extreme Peirce space commutes with `L_c`. -/
theorem mul_left_comm_of_mem_peirceSpace_one_or_zero {c x : J} (hc : c * c = c)
    (hx : x ∈ peirceSpace R c 1 ∨ x ∈ peirceSpace R c 0) (w : J) : c * (x * w) = x * (c * w) := by
  apply mul_left_comm_of_mul_eq_self_or_zero (isSMulRegular_two R J) hc
  simpa only [mem_peirceSpace, one_smul, zero_smul] using hx

/-- Multiplication by a `1`- or `0`-Peirce element preserves every `μ`-Peirce space. -/
theorem mul_mem_peirceSpace_of_mem_one_or_zero {c x y : J} {μ : R} (hc : c * c = c)
    (hx : x ∈ peirceSpace R c 1 ∨ x ∈ peirceSpace R c 0) (hy : y ∈ peirceSpace R c μ) :
    x * y ∈ peirceSpace R c μ := by
  rw [mem_peirceSpace] at hy ⊢
  rw [mul_left_comm_of_mem_peirceSpace_one_or_zero (R := R) hc hx, hy, mul_smul_comm]

/-- Multiplication by a `1`-Peirce element preserves every `μ`-Peirce space. -/
theorem mul_mem_peirceSpace_of_mem_one {c x y : J} {μ : R} (hc : c * c = c)
    (hx : x ∈ peirceSpace R c 1) (hy : y ∈ peirceSpace R c μ) :
    x * y ∈ peirceSpace R c μ :=
  mul_mem_peirceSpace_of_mem_one_or_zero hc (Or.inl hx) hy

/-- Multiplication by a `0`-Peirce element preserves every `μ`-Peirce space. -/
theorem mul_mem_peirceSpace_of_mem_zero {c x y : J} {μ : R} (hc : c * c = c)
    (hx : x ∈ peirceSpace R c 0) (hy : y ∈ peirceSpace R c μ) :
    x * y ∈ peirceSpace R c μ :=
  mul_mem_peirceSpace_of_mem_one_or_zero hc (Or.inr hx) hy

/-- The `1`-space annihilates the `0`-space. -/
theorem mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero {c x y : J}
    (hc : c * c = c) (hx : x ∈ peirceSpace R c 1)
    (hy : y ∈ peirceSpace R c 0) : x * y = 0 := by
  exact mul_eq_zero_of_mul_eq_self_of_mul_eq_zero (isSMulRegular_two R J) hc
    ((mem_peirceSpace.mp hx).trans (one_smul R x))
    ((mem_peirceSpace.mp hy).trans (zero_smul R y))

/-- A product of half-space elements has zero half-component. -/
theorem peirceHalf_mul_eq_zero_of_mem_peirceSpace_invOf_two {c x y : J} (hc : c * c = c)
    (hx : x ∈ peirceSpace R c ⅟(2 : R)) (hy : y ∈ peirceSpace R c ⅟(2 : R)) :
    peirceHalf R c (x * y) = 0 := by
  have h := mul_mul_mul_sub_add_add_eq_zero (isSMulRegular_two R J) c y x c
  rw [mem_peirceSpace] at hx hy
  simp only [hc, mul_comm _ c, hx, hy, mul_smul_comm] at h
  have he : c * (c * (x * y)) = c * (x * y) := by
    apply sub_eq_zero.mp
    convert h using 1; simp only [mul_comm, mul_smul_comm]; module
  simp only [peirceHalf_apply, he, sub_self]

/-- A product of half-Peirce elements lies in the sum of the extreme Peirce spaces. -/
theorem mul_mem_peirceSpace_one_sup_zero_of_mem_invOf_two {c x y : J} (hc : c * c = c)
    (hx : x ∈ peirceSpace R c ⅟(2 : R)) (hy : y ∈ peirceSpace R c ⅟(2 : R)) :
    x * y ∈ peirceSpace R c 1 ⊔ peirceSpace R c 0 := by
  have h := peirceOne_add_peirceHalf_add_peirceZero (R := R) c (x * y)
  rw [peirceHalf_mul_eq_zero_of_mem_peirceSpace_invOf_two hc hx hy, add_zero] at h
  rw [← h]
  exact Submodule.add_mem_sup (peirceOne_mem_peirceSpace hc _) (peirceZero_mem_peirceSpace hc _)

/-- The `1`- and `0`-space multiplication operators commute. -/
theorem mul_left_comm_of_mem_peirceSpace_one_of_mem_peirceSpace_zero {c x y : J}
    (hc : c * c = c) (hx : x ∈ peirceSpace R c 1)
    (hy : y ∈ peirceSpace R c 0) (w : J) : x * (y * w) = y * (x * w) := by
  exact mul_left_comm_of_mul_eq_self_of_mul_eq_zero (isSMulRegular_two R J) hc
    ((mem_peirceSpace.mp hx).trans (one_smul R x))
    ((mem_peirceSpace.mp hy).trans (zero_smul R y)) w

end TauCeti.Jordan
