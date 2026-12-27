/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Module.Dual.Basic
public import TauCeti.Algebra.HopfAlgebra.Module.LeftDual
public import TauCeti.Algebra.Module.GradedModule.Dual.Basic

/-!
# The dual grading of the dual of a module over a Hopf algebra

Let `H` be a Hopf algebra over a commutative semiring `R`, and let `M` be an `H`-module with a
grading `G` by `R`-submodules, such that only finitely many pieces of the graded dual are nonzero.
The dual grading `G.dual` of the native dual, transported along `BialgebraModule.dualEquiv`, is a
grading of the `R`-module `BialgebraModule.Dual R H M`. This file describes its pieces, and finds
the action of an element of `H` on them from the action of its antipode on `M`. The action of `H`
need not be compatible with the grading. The pieces have the same description on the dual
`BialgebraModule.LeftDual R H M hS`, on which `H` acts through the inverse of the antipode.

## Main results

* `TauCeti.BialgebraModule.mem_map_dual_piece_iff`: the piece of degree `n` consists of the
  functionals vanishing on `M_p` for every `p ≠ -n`.
* `TauCeti.BialgebraModule.finrank_map_dual_piece`: over a field, the piece of degree `n` has the
  dimension of `M_(-n)`.
* `TauCeti.BialgebraModule.smul_eq_smul_of_mem_map_dual_piece`: if `S(a)` acts on `M_(-n)` by the
  scalar `c` and maps every other `M_p` into itself, then `a` acts by `c` on the piece of degree
  `n`.
* `TauCeti.BialgebraModule.smul_mem_map_dual_piece`: if `S(a)` shifts the degrees of `M` by `d`,
  then `a` shifts those of the dual by `d`.
* `TauCeti.BialgebraModule.mem_map_leftDual_piece_iff`,
  `TauCeti.BialgebraModule.finrank_map_leftDual_piece`: the pieces of the dual grading of
  `BialgebraModule.LeftDual R H M hS` and their dimensions.
-/

public section

namespace TauCeti.BialgebraModule

variable {R H M ι : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]
  [DecidableEq ι] [AddCommGroup ι] {G : InternalGrading R M ι}
  {hG : {p | G.dualPiece p ≠ ⊥}.Finite}

/-- A functional has degree `n` in the dual grading if and only if it vanishes on `M_p` for every
`p ≠ -n`. -/
theorem mem_map_dual_piece_iff {n : ι} {φ : Dual R H M} :
    φ ∈ ((G.dual hG).map (dualEquiv R H M).symm).piece n ↔
      ∀ p, ∀ m ∈ G.piece p, p ≠ -n → dualEquiv R H M φ m = 0 := by
  rw [InternalGrading.mem_map_piece_iff, LinearEquiv.symm_symm, InternalGrading.dual_piece,
    InternalGrading.mem_dualPiece_iff]

/-- Over a field, the piece of degree `n` of the dual grading has the dimension of `M_(-n)`. -/
theorem finrank_map_dual_piece {K V : Type*} [Field K] [HopfAlgebra K H] [AddCommGroup V]
    [Module K V] [Module H V] [IsScalarTower K H V] (G : InternalGrading K V ι)
    (hG : {p | G.dualPiece p ≠ ⊥}.Finite) (n : ι) :
    Module.finrank K (((G.dual hG).map (dualEquiv K H V).symm).piece n) =
      Module.finrank K (G.piece (-n)) := by
  rw [InternalGrading.map_piece, InternalGrading.dual_piece, ← G.finrank_dualPiece]
  exact LinearEquiv.finrank_map_eq (dualEquiv K H V).symm _

/-- If the antipode of `a` acts by the scalar `c` on `M_(-n)` and maps every other piece `M_p` into
itself, then `a` acts by `c` on the piece of degree `n` of the dual grading. -/
theorem smul_eq_smul_of_mem_map_dual_piece {n : ι} {a : H} {c : R}
    (hc : ∀ m ∈ G.piece (-n), HopfAlgebra.antipode R a • m = c • m)
    (ha : ∀ p, p ≠ -n → ∀ m ∈ G.piece p, HopfAlgebra.antipode R a • m ∈ G.piece p)
    {φ : Dual R H M} (hφ : φ ∈ ((G.dual hG).map (dualEquiv R H M).symm).piece n) :
    a • φ = c • φ := by
  rw [mem_map_dual_piece_iff] at hφ
  refine (dualEquiv R H M).injective (G.linearMap_ext fun p m hm => ?_)
  rw [dualEquiv_smul_apply, map_smul (dualEquiv R H M), LinearMap.smul_apply]
  by_cases hp : p = -n
  · subst hp
    rw [hc m hm, map_smul]
  · rw [hφ p _ (ha p hp m hm) hp, hφ p m hm hp, smul_zero]

/-- If the antipode of `a` shifts the degrees of `M` by `d`, then `a` shifts the degrees of the dual
grading by `d`. -/
theorem smul_mem_map_dual_piece {n d : ι} {a : H}
    (ha : ∀ p, ∀ m ∈ G.piece p, HopfAlgebra.antipode R a • m ∈ G.piece (p + d))
    {φ : Dual R H M} (hφ : φ ∈ ((G.dual hG).map (dualEquiv R H M).symm).piece n) :
    a • φ ∈ ((G.dual hG).map (dualEquiv R H M).symm).piece (n + d) := by
  rw [mem_map_dual_piece_iff] at hφ ⊢
  intro p m hm hp
  rw [dualEquiv_smul_apply]
  exact hφ (p + d) _ (ha p m hm) fun h => hp (by rw [neg_add, ← h]; abel)

/-! ### The dual with the action through the inverse of the antipode -/

/-- A functional in `LeftDual R H M hS` has degree `n` in the dual grading if and only if it
vanishes on `M_p` for every `p ≠ -n`. -/
theorem mem_map_leftDual_piece_iff
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)} {n : ι}
    {φ : LeftDual R H M hS} :
    φ ∈ ((G.dual hG).map (leftDualEquiv R H M hS).symm).piece n ↔
      ∀ p, ∀ m ∈ G.piece p, p ≠ -n → leftDualEquiv R H M hS φ m = 0 := by
  rw [InternalGrading.mem_map_piece_iff, LinearEquiv.symm_symm, InternalGrading.dual_piece,
    InternalGrading.mem_dualPiece_iff]

/-- Over a field, the piece of degree `n` of the dual grading of `LeftDual K H V hS` has the
dimension of `V_(-n)`. -/
theorem finrank_map_leftDual_piece {K V : Type*} [Field K] [HopfAlgebra K H] [AddCommGroup V]
    [Module K V] [Module H V] [IsScalarTower K H V]
    (hS : Function.Bijective (HopfAlgebra.antipode K : H →ₗ[K] H)) (G : InternalGrading K V ι)
    (hG : {p | G.dualPiece p ≠ ⊥}.Finite) (n : ι) :
    Module.finrank K (((G.dual hG).map (leftDualEquiv K H V hS).symm).piece n) =
      Module.finrank K (G.piece (-n)) := by
  rw [InternalGrading.map_piece, InternalGrading.dual_piece, ← G.finrank_dualPiece]
  exact LinearEquiv.finrank_map_eq (leftDualEquiv K H V hS).symm _

end TauCeti.BialgebraModule
