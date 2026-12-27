/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Module.Dual.Basic
public import TauCeti.Algebra.Module.GradedModule.Dual.Basic

import TauCeti.LinearAlgebra.Submodule.Vanishing

/-!
# The dual grading of the dual of a module over a Hopf algebra

Let `H` be a Hopf algebra over a commutative semiring `R`, and let `M` be an `H`-module with a
grading `G` by `R`-submodules, such that only finitely many pieces of the graded dual are nonzero.
The dual grading `G.dual` of the native dual, transported along `BialgebraModule.dualEquiv`, is a
grading of the `R`-module `BialgebraModule.Dual R H M`. This file describes its pieces, and finds
the action of an element of `H` on them from the action of its antipode on `M`. The action of `H`
need not be compatible with the grading.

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
  have h := Submodule.comp_eq_smul_of_iSup_eq_top
    (T := Algebra.lsmul R R M (HopfAlgebra.antipode R a)) G.isInternal.submodule_iSup_eq_top
    (fun p hp m hm => hφ p m hm hp) hc ha
  refine (dualEquiv R H M).injective (LinearMap.ext fun m => ?_)
  rw [dualEquiv_smul_apply, map_smul (dualEquiv R H M)]
  exact LinearMap.congr_fun h m

/-- If the antipode of `a` shifts the degrees of `M` by `d`, then `a` shifts the degrees of the dual
grading by `d`. -/
theorem smul_mem_map_dual_piece {n d : ι} {a : H}
    (ha : ∀ p, ∀ m ∈ G.piece p, HopfAlgebra.antipode R a • m ∈ G.piece (p + d))
    {φ : Dual R H M} (hφ : φ ∈ ((G.dual hG).map (dualEquiv R H M).symm).piece n) :
    a • φ ∈ ((G.dual hG).map (dualEquiv R H M).symm).piece (n + d) := by
  rw [mem_map_dual_piece_iff] at hφ ⊢
  intro p m hm hp
  rw [dualEquiv_smul_apply]
  exact Submodule.apply_map_eq_zero_of_map_mem_add (φ := dualEquiv R H M φ)
    (T := (HopfAlgebra.antipode R a • ·)) (fun p hp m hm => hφ p m hm hp) ha (neg_add' n d ▸ hp) hm

end TauCeti.BialgebraModule
