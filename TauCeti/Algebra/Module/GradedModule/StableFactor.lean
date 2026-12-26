/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Basis
public import TauCeti.Algebra.Module.GradedModule.TensorPower

/-!
# The graded stabilization factor `W`

Several Floer-type invariants are only defined up to tensoring with copies of the free module
`W = R × R` of rank two, graded with one generator in degree `0` and one in degree `-1`: the hat
complex of a Heegaard diagram changes by `⊗ W` when a basepoint is added, and the fully blocked
grid complex by `⊗ W` under a stabilization. This file grades `W` and its tensor powers.

The degrees may lie in any additive group with a one. For `ℤ` the generators of `W` have degrees
`0` and `-1`; for the bidegrees `ℤ × ℤ` of grid homology, with `1 = (1, 1)`, they have bidegrees
`(0, 0)` and `(-1, -1)`, the convention of Ozsváth, Stipsicz and Szabó.

## Main definitions

* `TauCeti.stableFactorBaseGrading`: the grading of `W = R × R` with `(1, 0)` in degree `0` and
  `(0, 1)` in degree `-1`.
* `TauCeti.stableFactorGrading`: the total-degree grading of the tensor power `W^{⊗ k}`.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definitions 1.1 and 6.13.
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical
  Surveys and Monographs 208, 2015, Section 4.6.
-/

public section

open scoped TensorProduct TensorPower

namespace TauCeti

section Ring

variable {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι] [AddCommGroupWithOne ι]

variable (R ι) in
/-- The grading of the factor `W = R × R` in which its basis vectors `(1, 0)` and `(0, 1)` have
degrees `0` and `-1`. -/
noncomputable def stableFactorBaseGrading : InternalGrading R (R × R) ι :=
  InternalGrading.ofBasis (Module.Basis.finTwoProd R) fun j : Fin 2 => -(j : ι)

theorem stableFactorBaseGrading_def :
    stableFactorBaseGrading R ι =
      InternalGrading.ofBasis (Module.Basis.finTwoProd R) fun j : Fin 2 => -(j : ι) :=
  (rfl)

/-- An element `x` of `W = R × R` has degree `p` exactly when its first coordinate vanishes unless
`p = 0`, and its second coordinate vanishes unless `p = -1`. -/
@[simp]
theorem mem_stableFactorBaseGrading_piece_iff {p : ι} {x : R × R} :
    x ∈ (stableFactorBaseGrading R ι).piece p ↔ (x.1 ≠ 0 → p = 0) ∧ (x.2 ≠ 0 → p = -1) := by
  simp [stableFactorBaseGrading_def, Fin.forall_fin_two, eq_comm]

variable (R ι) in
/-- The basis vector `(1, 0)` of `W` has degree `0`. -/
theorem one_zero_mem_stableFactorBaseGrading_piece :
    ((1 : R), (0 : R)) ∈ (stableFactorBaseGrading R ι).piece 0 := by
  simp

variable (R ι) in
/-- The basis vector `(0, 1)` of `W` has degree `-1`. -/
theorem zero_one_mem_stableFactorBaseGrading_piece :
    ((0 : R), (1 : R)) ∈ (stableFactorBaseGrading R ι).piece (-1) := by
  simp

end Ring

section CommRing

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] [AddCommGroupWithOne ι]

variable (R ι) in
/-- The grading of `W^{⊗ k} = ⨂[R]^k (R × R)` by total degree, with the basis vectors `(1, 0)` and
`(0, 1)` of each factor `W` in degrees `0` and `-1` (`TauCeti.stableFactorBaseGrading`): a pure
tensor of these basis vectors has degree minus the number of its factors `(0, 1)`. -/
noncomputable def stableFactorGrading (k : ℕ) : InternalGrading R (⨂[R]^k (R × R)) ι :=
  (stableFactorBaseGrading R ι).tensorPower k

theorem stableFactorGrading_def (k : ℕ) :
    stableFactorGrading R ι k = (stableFactorBaseGrading R ι).tensorPower k :=
  (rfl)

/-- The pieces of the grading of `W^{⊗ k}` are the total-degree pieces for the grading of `W`. -/
@[simp]
theorem stableFactorGrading_piece (k : ℕ) :
    (stableFactorGrading R ι k).piece =
      PiTensorProduct.totalDegreePiece (Fin k) fun _ ↦ (stableFactorBaseGrading R ι).piece :=
  InternalGrading.tensorPower_piece _ k

end CommRing

end TauCeti
