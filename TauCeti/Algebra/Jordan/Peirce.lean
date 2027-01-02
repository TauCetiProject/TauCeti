/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import TauCeti.Algebra.Jordan.Basic
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.RingTheory.NonUnitalSubring.Defs

import Mathlib.Tactic.Module
import TauCeti.Algebra.DirectSum.Internal
import Mathlib.Tactic.LinearCombination

/-!
# Peirce decomposition at an idempotent

The Jordan identity implies `2L³ - 3L² + L = 0` for multiplication by an idempotent.
Its Lagrange projections give a unique decomposition into the `1`, `⅟2` and `0` spaces,
packaged as the internal grading `TauCeti.Jordan.peirceGrading` by `Fin 3`. The projections are
its homogeneous components, so their idempotence and orthogonality are those of
`TauCeti.homogeneousComponent`.
Passing from `c` to `1 - c` exchanges the first and the last projection polynomial and keeps the
middle one (`TauCeti.Jordan.peirceOne_one_sub`, `TauCeti.Jordan.peirceHalf_one_sub`).
When two is invertible, `mulLeft_eq_peirceOne_add_invOf_two_smul_peirceHalf` writes left
multiplication as a weighted sum of the first two projection polynomials. For an
idempotent, `isProj_peirceProjections` identifies the submodules they project onto.
These identities give the trace formula `TauCeti.Jordan.mulTrace_eq_finrank_peirceSpace`
in `TauCeti.Algebra.Jordan.TraceForm`.
The product rules show that the extreme spaces annihilate one another, their multiplication
operators commute, and products of half-space elements have no half-component. Multiplication
by an extreme-space element preserves every Peirce space. Together these laws reduce Jordan
algebra calculations to components at an idempotent, including diagonal frames in Albert algebras.
The four-variable identity used here is shared with the theory of inner derivations.

The base ring need only have `2` invertible; no unit in the algebra, inner product or
finite dimension is required.

The `1`-space of an idempotent `c` is closed under multiplication, and `c` is a unit for it:
`TauCeti.Jordan.peirceOneSubalgebra` is this subalgebra, with its own (non-associative)
commutative ring structure, with unit `c`, even when the ambient algebra has no unit. It inherits
the Jordan identity, formal reality and finite generation. In a unital algebra the `0`-space of `c`
is the `1`-space of `1 - c` (`TauCeti.Jordan.peirceSpace_one_sub`), so it is the Peirce subalgebra
of `1 - c`.

The `1`-space of an idempotent `d` lies in that of `c` exactly when `c * d = d`
(`IsIdempotentElem.peirceSpace_one_le_iff_mul_eq`). In a finite-dimensional unital algebra the
space of eigenvalue `μ` is proper unless `c = μ • 1` (`TauCeti.Jordan.finrank_peirceSpace_lt`),
which bounds the dimension of the `1`-space, the `0`-space and the Peirce subalgebra.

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

/-- The Peirce spaces of `1 - c` are those of `c` at the complementary eigenvalues. -/
@[simp]
theorem peirceSpace_one_sub {R J : Type*} [CommRing R] [NonAssocCommRing J] [Module R J]
    [SMulCommClass R J J] (c : J) (μ : R) :
    peirceSpace R (1 - c) μ = peirceSpace R c (1 - μ) := by
  ext y
  simp only [mem_peirceSpace, sub_mul, one_mul, sub_smul, one_smul]
  exact ⟨fun h ↦ by rw [← h, sub_sub_cancel], fun h ↦ by rw [h, sub_sub_cancel]⟩

/-- In a unital commutative algebra the `1`-Peirce space of the unit is the whole algebra. -/
@[simp]
theorem peirceSpace_one_one (R : Type*) [CommRing R] {J : Type*} [NonAssocCommRing J] [Module R J]
    [SMulCommClass R J J] : peirceSpace R (1 : J) 1 = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_peirceSpace.mpr (by rw [one_mul, one_smul])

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

section OneSub

variable (R : Type*) [CommRing R] {J : Type*} [NonAssocCommRing J] [Module R J]
  [SMulCommClass R J J] (c : J)

/-- The `one` projection polynomial at `1 - c` is the `zero` projection polynomial at `c`, even
without idempotence. -/
@[simp]
theorem peirceOne_one_sub : peirceOne R (1 - c) = peirceZero R c := by
  ext y
  simp only [peirceOne_apply, peirceZero_apply, sub_mul, mul_sub, one_mul]
  module

/-- The `half` projection polynomials at `1 - c` and at `c` agree, even without idempotence. -/
@[simp]
theorem peirceHalf_one_sub : peirceHalf R (1 - c) = peirceHalf R c := by
  ext y
  simp only [peirceHalf_apply, sub_mul, mul_sub, one_mul]
  module

/-- The `zero` projection polynomial at `1 - c` is the `one` projection polynomial at `c`, even
without idempotence. -/
@[simp]
theorem peirceZero_one_sub : peirceZero R (1 - c) = peirceOne R c := by
  rw [← peirceOne_one_sub, sub_sub_cancel]

/-- The half-spaces of `1 - c` and of `c` agree. -/
theorem peirceSpace_one_sub_invOf_two [Invertible (2 : R)] :
    peirceSpace R (1 - c) ⅟(2 : R) = peirceSpace R c ⅟(2 : R) := by
  rw [peirceSpace_one_sub, ← invOf_two_add_invOf_two (R := R), add_sub_cancel_right]

end OneSub

/-- The three projection polynomials resolve the identity, even without idempotence. -/
@[simp]
theorem peirceOne_add_peirceHalf_add_peirceZero (c y : J) :
    peirceOne R c y + peirceHalf R c y + peirceZero R c y = y := by
  simp only [peirceOne_apply, peirceHalf_apply, peirceZero_apply]
  module

variable (R) in
/-- The three Peirce projections, indexed by `Fin 3` like `peirceSpaces`. -/
def peirceProjections (c : J) : Fin 3 → Module.End R J :=
  ![peirceOne R c, peirceHalf R c, peirceZero R c]

/-- The Peirce projection of index `0` is the `one` projection. -/
@[simp]
theorem peirceProjections_zero (c : J) : peirceProjections R c 0 = peirceOne R c := (rfl)

/-- The Peirce projection of index `1` is the `half` projection. -/
@[simp]
theorem peirceProjections_one (c : J) : peirceProjections R c 1 = peirceHalf R c := (rfl)

/-- The Peirce projection of index `2` is the `zero` projection. -/
@[simp]
theorem peirceProjections_two (c : J) : peirceProjections R c 2 = peirceZero R c := (rfl)

/-- The Peirce projections sum to the identity, even without idempotence. -/
theorem sum_apply_peirceProjections (c y : J) : ∑ i, peirceProjections R c i y = y := by
  simp [Fin.sum_univ_three]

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

/-- Left multiplication is the sum of the one-projection polynomial and half the
half-projection polynomial, even without idempotence. -/
theorem mulLeft_eq_peirceOne_add_invOf_two_smul_peirceHalf (c : J) :
    LinearMap.mulLeft R c = peirceOne R c + ⅟(2 : R) • peirceHalf R c := by
  ext y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
    peirceOne_apply, peirceHalf_apply]
  -- Clear the inverse of two before normalizing the scalar coefficients with module.
  rw [← sub_eq_iff_eq_add', ← smul_eq_iff_eq_invOf_smul]
  module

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
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum
  -- Extend `v` by zero to all of `Fin 3` and apply the three-term uniqueness.
  let w : Fin 3 → J := fun i ↦ if i ∈ s then v i else 0
  have hw (i : Fin 3) : w i ∈ peirceSpaces R c i := by
    by_cases hi : i ∈ s
    · simpa [w, hi] using hv i hi
    · simp [w, hi]
  have hw0 : w 0 + w 1 + w 2 = 0 := by
    rw [← Fin.sum_univ_three, ← hsum]
    simp [w, Finset.sum_ite_mem]
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  rw [peirceSpaces_zero] at h0
  rw [peirceSpaces_one] at h1
  rw [peirceSpaces_two] at h2
  obtain ⟨h0, h1, h2⟩ := eq_zero_of_mem_peirceSpace_of_add_add_eq_zero h0 h1 h2 hw0
  have hw' (i : Fin 3) : w i = 0 := by fin_cases i <;> assumption
  intro i hi
  simpa [w, hi] using hw' i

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

/-- Each Peirce projection takes values in its Peirce space. -/
theorem apply_mem_peirceSpaces {c : J} (hc : c * c = c) (y : J) (i : Fin 3) :
    peirceProjections R c i y ∈ peirceSpaces R c i := by
  fin_cases i
  · simpa [-mem_peirceSpace] using peirceOne_mem_peirceSpace (R := R) hc y
  · simpa [-mem_peirceSpace] using peirceHalf_mem_peirceSpace (R := R) hc y
  · simpa [-mem_peirceSpace] using peirceZero_mem_peirceSpace (R := R) hc y

/-- At an idempotent the three Peirce spaces form an internal direct sum. -/
theorem isInternal_peirceSpaces {c : J} (hc : c * c = c) :
    DirectSum.IsInternal (peirceSpaces R c) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (peirceSpaces_iSupIndep c) ?_
  refine top_unique fun y _ ↦ ?_
  rw [← sum_apply_peirceProjections (R := R) c y]
  exact Submodule.sum_mem_iSup (apply_mem_peirceSpaces hc y)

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
      peirceProjections R c i y := by
  have hmem (j : Fin 3) :
      peirceProjections R c j y ∈ (peirceGrading (R := R) hc).piece j :=
    (peirceGrading_piece (R := R) hc).symm ▸ apply_mem_peirceSpaces hc y j
  conv_lhs => rw [← sum_apply_peirceProjections (R := R) c y]
  rw [DirectSum.coe_decompose_sum,
    Finset.sum_eq_single i (fun j _ hj ↦ DirectSum.decompose_of_mem_ne _ (hmem j) hj) (by simp),
    DirectSum.decompose_of_mem_same _ (hmem i)]

/-- The homogeneous components of the Peirce grading are the Peirce projections. -/
theorem homogeneousComponent_peirceGrading {c : J} (hc : c * c = c) (i : Fin 3) :
    homogeneousComponent (peirceGrading (R := R) hc).piece i =
      peirceProjections R c i := by
  ext y
  simp

/-- Each Peirce projection of an idempotent projects onto its corresponding Peirce space. -/
theorem isProj_peirceProjections {c : J} (hc : c * c = c) (i : Fin 3) :
    LinearMap.IsProj (peirceSpaces R c i) (peirceProjections R c i) := by
  refine ⟨fun y ↦ apply_mem_peirceSpaces hc y i, fun y hy ↦ ?_⟩
  rw [← homogeneousComponent_peirceGrading hc i]
  exact homogeneousComponent_apply_of_mem _ (by rwa [peirceGrading_piece])

/-- The range of the `one` projection is its Peirce space. -/
@[simp]
theorem range_peirceOne {c : J} (hc : c * c = c) :
    LinearMap.range (peirceOne R c) = peirceSpace R c 1 := by
  simpa only [peirceProjections_zero, peirceSpaces_zero] using
    (isProj_peirceProjections (R := R) hc 0).range

/-- The range of the `half` projection is its Peirce space. -/
@[simp]
theorem range_peirceHalf {c : J} (hc : c * c = c) :
    LinearMap.range (peirceHalf R c) = peirceSpace R c ⅟(2 : R) := by
  simpa only [peirceProjections_one, peirceSpaces_one] using
    (isProj_peirceProjections (R := R) hc 1).range

/-- The range of the `zero` projection is its Peirce space. -/
@[simp]
theorem range_peirceZero {c : J} (hc : c * c = c) :
    LinearMap.range (peirceZero R c) = peirceSpace R c 0 := by
  simpa only [peirceProjections_two, peirceSpaces_two] using
    (isProj_peirceProjections (R := R) hc 2).range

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

section Subalgebra

variable {c : J} (hc : IsIdempotentElem c)

variable (R) in
/-- The Peirce `1`-space of an idempotent `c` as a subalgebra. It has `c` as its unit, and
contains the unit of the ambient algebra, if there is one, only when `c` is that unit. -/
def peirceOneSubalgebra : NonUnitalSubalgebra R J :=
  (peirceSpace R c 1).toNonUnitalSubalgebra fun _ _ hx hy ↦
    mul_mem_peirceSpace_of_mem_one hc.eq hx hy

/-- The underlying submodule of the Peirce subalgebra is the Peirce `1`-space. -/
@[simp]
theorem toSubmodule_peirceOneSubalgebra :
    (peirceOneSubalgebra R hc).toSubmodule = peirceSpace R c 1 := (rfl)

/-- An element lies in the Peirce subalgebra of `c` exactly when `c` fixes it. -/
@[simp]
theorem mem_peirceOneSubalgebra {y : J} : y ∈ peirceOneSubalgebra R hc ↔ c * y = y := by
  rw [← NonUnitalSubalgebra.mem_toSubmodule, toSubmodule_peirceOneSubalgebra, mem_peirceSpace,
    one_smul]

/-- An idempotent lies in its own Peirce subalgebra. -/
theorem self_mem_peirceOneSubalgebra : c ∈ peirceOneSubalgebra R hc :=
  (mem_peirceOneSubalgebra hc).mpr hc.eq

/-- The Peirce subalgebra of `c` is a non-associative commutative ring with unit `c`. -/
instance : NonAssocCommRing (peirceOneSubalgebra R hc) :=
  NonUnitalSubringClass.nonAssocCommRingOfUnit (peirceOneSubalgebra R hc)
    (self_mem_peirceOneSubalgebra hc) fun _ hx ↦ (mem_peirceOneSubalgebra hc).mp hx

/-- The unit of the Peirce subalgebra of `c` is `c`. -/
theorem coe_one_peirceOneSubalgebra : ((1 : peirceOneSubalgebra R hc) : J) = c := (rfl)

/-- The Peirce subalgebra of an idempotent in a finitely generated module is finitely generated:
its underlying submodule is the range of the projection `peirceOne`. -/
instance [Module.Finite R J] : Module.Finite R (peirceOneSubalgebra R hc) :=
  have : Module.Finite R (peirceOneSubalgebra R hc).toSubmodule := by
    rw [toSubmodule_peirceOneSubalgebra, ← range_peirceOne hc.eq]
    exact Module.Finite.range (peirceOne R c)
  Module.Finite.equiv (peirceOneSubalgebra R hc).toSubmoduleEquiv

end Subalgebra

/-! ## Commutation of operators and projections for orthogonal idempotents -/

/-- In a commutative Jordan algebra over a commutative ring `R` without `2`-torsion in the
algebra, an idempotent `d` satisfies `peirceSpace R d 1 ≤ peirceSpace R c 1` iff `c * d = d`. -/
theorem _root_.IsIdempotentElem.peirceSpace_one_le_iff_mul_eq {R J : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing J] [Module R J] [SMulCommClass R J J]
    [IsCommJordan J] {c d : J} (hd : IsIdempotentElem d)
    (h2 : IsSMulRegular J (2 : ℕ)) :
    peirceSpace R d 1 ≤ peirceSpace R c 1 ↔ c * d = d := by
  refine ⟨fun h ↦ ?_, fun hcd _ hx ↦ ?_⟩
  · simpa only [mem_peirceSpace, one_smul] using
      h (mem_peirceSpace.mpr (by rw [one_smul, hd.eq]))
  · rw [mem_peirceSpace, one_smul] at hx ⊢
    exact hd.mul_eq_self_of_mul_eq_self h2 hcd hx

section Finrank

variable {K J : Type*} [Field K] [NonAssocCommRing J] [Module K J] [SMulCommClass K J J]
  [Module.Finite K J] {c : J}

/-- In a finite-dimensional unital commutative algebra over a field, `peirceSpace K c μ` has smaller
dimension than `J` unless `c = μ • 1`: it contains `1` only in that case. -/
theorem finrank_peirceSpace_lt {μ : K} (hne : c ≠ μ • (1 : J)) :
    Module.finrank K (peirceSpace K c μ) < Module.finrank K J := by
  refine Submodule.finrank_lt fun htop ↦ hne ?_
  have h1 : (1 : J) ∈ peirceSpace K c μ := htop.symm ▸ Submodule.mem_top
  simpa only [mul_one] using mem_peirceSpace.mp h1

/-- In a finite-dimensional unital commutative algebra over a field `K`, if `c ≠ 1`, then
`peirceSpace K c 1` has smaller dimension than `J`. -/
theorem finrank_peirceSpace_one_lt (hne : c ≠ 1) :
    Module.finrank K (peirceSpace K c 1) < Module.finrank K J :=
  finrank_peirceSpace_lt (by rwa [one_smul])

/-- In a finite-dimensional unital commutative Jordan algebra over a field with `2` invertible,
the Peirce subalgebra of an idempotent `c ≠ 1` has smaller dimension than `J`. -/
theorem _root_.IsIdempotentElem.finrank_peirceOneSubalgebra_lt [Invertible (2 : K)] [IsCommJordan J]
    (hc : IsIdempotentElem c) (hne : c ≠ 1) :
    Module.finrank K (peirceOneSubalgebra K hc) < Module.finrank K J := by
  rw [← (peirceOneSubalgebra K hc).toSubmoduleEquiv.finrank_eq, toSubmodule_peirceOneSubalgebra]
  exact finrank_peirceSpace_one_lt hne

end Finrank

section CommuteProj

omit [Invertible (2 : R)] [IsCommJordan J] in
/-- If `L_q` commutes with `L_p`, it commutes with the `1`-Peirce projection of `p`. -/
theorem mul_peirceOne_comm {p q : J} (h : Commute (LinearMap.mulLeft R q) (LinearMap.mulLeft R p))
    (x : J) : q * peirceOne R p x = peirceOne R p (q * x) := by
  have hc (w : J) : q * (p * w) = p * (q * w) := LinearMap.congr_fun h w
  simp only [peirceOne_apply, mul_sub, mul_smul_comm, hc]

omit [Invertible (2 : R)] [IsCommJordan J] in
/-- If `L_q` commutes with `L_p`, it commutes with the half-Peirce projection of `p`. -/
theorem mul_peirceHalf_comm {p q : J} (h : Commute (LinearMap.mulLeft R q) (LinearMap.mulLeft R p))
    (x : J) : q * peirceHalf R p x = peirceHalf R p (q * x) := by
  have hc (w : J) : q * (p * w) = p * (q * w) := LinearMap.congr_fun h w
  simp only [peirceHalf_apply, mul_sub, mul_smul_comm, hc]

omit [Invertible (2 : R)] [IsCommJordan J] in
/-- If `L_q` commutes with `L_p`, then `peirceOne R q` commutes with `peirceHalf R p`. -/
theorem peirceOne_peirceHalf_comm {p q : J}
    (h : Commute (LinearMap.mulLeft R q) (LinearMap.mulLeft R p)) (x : J) :
    peirceOne R q (peirceHalf R p x) = peirceHalf R p (peirceOne R q x) := by
  simp only [peirceOne_apply, map_sub, map_smul, mul_peirceHalf_comm h]

omit [Invertible (2 : R)] [IsCommJordan J] in
/-- If `L_q` commutes with `L_p`, then `peirceHalf R q` commutes with `peirceHalf R p`. -/
theorem peirceHalf_peirceHalf_comm {p q : J}
    (h : Commute (LinearMap.mulLeft R q) (LinearMap.mulLeft R p)) (x : J) :
    peirceHalf R q (peirceHalf R p x) = peirceHalf R p (peirceHalf R q x) := by
  rw [peirceHalf_apply q, mul_peirceHalf_comm h, mul_peirceHalf_comm h,
    ← map_smul, ← map_smul, ← map_sub, ← peirceHalf_apply q]

end CommuteProj

section Orthogonal

/-- Left multiplication operators of orthogonal idempotents commute. -/
theorem commute_mulLeft_of_orthogonal {p q : J} (hp : IsIdempotentElem p) (hpq : p * q = 0) :
    Commute (LinearMap.mulLeft R p) (LinearMap.mulLeft R q) := by
  ext w
  exact mul_left_comm_of_mem_peirceSpace_one_or_zero (R := R) hp.eq
    (Or.inr (mem_peirceSpace.mpr (by simpa using hpq))) w

/-- For orthogonal idempotents `p` and `q`, `peirceHalf R q` and `peirceHalf R p` commute. -/
theorem peirceHalf_peirceHalf_comm_of_orthogonal {p q : J} (hq : IsIdempotentElem q)
    (hpq : p * q = 0) (x : J) :
    peirceHalf R q (peirceHalf R p x) = peirceHalf R p (peirceHalf R q x) :=
  peirceHalf_peirceHalf_comm (commute_mulLeft_of_orthogonal hq (mul_comm p q ▸ hpq)) x

/-- For orthogonal elements with `p` idempotent, `peirceOne R p` annihilates `peirceHalf R q`. -/
theorem peirceOne_peirceHalf_of_orthogonal {p q : J} (hp : IsIdempotentElem p)
    (hpq : p * q = 0) (x : J) : peirceOne R p (peirceHalf R q x) = 0 := by
  rw [peirceOne_peirceHalf_comm (commute_mulLeft_of_orthogonal hp hpq) x]
  refine peirceHalf_of_mem_peirceSpace_zero (mem_peirceSpace.mpr ?_)
  rw [zero_smul, mul_comm]
  exact mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero hp.eq
    (peirceOne_mem_peirceSpace hp.eq x) (mem_peirceSpace.mpr (by simpa using hpq))

/-- For orthogonal idempotents `p` and `q`, the joint half-projection
`peirceHalf R p ∘ peirceHalf R q` equals `4 • (L_p ∘ L_q)`. -/
theorem peirceHalf_comp_peirceHalf_eq_four_smul {p q : J} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hpq : p * q = 0) :
    peirceHalf R p ∘ₗ peirceHalf R q =
      (4 : R) • (LinearMap.mulLeft R p ∘ₗ LinearMap.mulLeft R q) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply]
  have hqx : q * x = peirceOne R q x + ⅟(2 : R) • peirceHalf R q x :=
    LinearMap.congr_fun (mulLeft_eq_peirceOne_add_invOf_two_smul_peirceHalf (R := R) q) x
  have hpq1 : p * peirceOne R q x = 0 := by
    rw [mul_comm]
    exact mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero (R := R) hq.eq
      (peirceOne_mem_peirceSpace (R := R) hq.eq x)
      (mem_peirceSpace.mpr (by simpa [mul_comm] using hpq))
  have hpy : p * peirceHalf R q x = ⅟(2 : R) • peirceHalf R p (peirceHalf R q x) := by
    have h : p * peirceHalf R q x =
        peirceOne R p (peirceHalf R q x) + ⅟(2 : R) • peirceHalf R p (peirceHalf R q x) :=
      LinearMap.congr_fun
        (mulLeft_eq_peirceOne_add_invOf_two_smul_peirceHalf (R := R) p) (peirceHalf R q x)
    rw [peirceOne_peirceHalf_of_orthogonal hp hpq x, zero_add] at h
    exact h
  have h4 : (4 : R) * ⅟(2 : R) * ⅟(2 : R) = 1 := by
    have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
    calc (4 : R) * ⅟(2 : R) * ⅟(2 : R)
        = (2 * ⅟(2 : R)) * (2 * ⅟(2 : R)) := by ring
      _ = 1 := by rw [h2, mul_one]
  rw [hqx, mul_add, hpq1, zero_add, mul_smul_comm, hpy, smul_smul, smul_smul, h4, one_smul]

end Orthogonal

end TauCeti.Jordan
