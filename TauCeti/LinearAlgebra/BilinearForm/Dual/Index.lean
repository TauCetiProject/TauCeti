/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# The index of an integral lattice in its dual

Let `B` be a nondegenerate bilinear form on a rational vector space `V` and `N` a full
`ℤ`-lattice in `V` on which `B` is integral, so that `N` lies in its dual
`N^# = {x : B x N ⊆ ℤ}`. The index `[N^# : N]` is the absolute value of the Gram determinant
`det B(bᵢ, bⱼ)` of `B` in any `ℤ`-basis `b` of `N`
(`LinearMap.BilinForm.relIndex_dualSubmodule_eq_natAbs_det`). The Gram matrix is that of any
integer-valued form `B'` on `N` whose values cast to those of `B`, such as the integral form of an
integral lattice. No symmetry of `B` is assumed, so
this applies to alternating forms as well as to symmetric ones.

The pairing identifies `N^#` with the integer linear dual of `N`
(`LinearMap.BilinForm.dualSubmoduleEquivDual`), so the basis dual to `b` becomes a basis of `N^#`.
The coordinates of `bⱼ` in that basis are the integers `B(bⱼ, bᵢ)`, and Mathlib's
`Submodule.natAbs_det_basis_change` computes the index as the determinant of this change of basis.
-/

public section

open Module

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V)
  (hB : B.Nondegenerate) (N : Submodule ℤ V) [N.IsFullLattice ℚ]

include hB in
/-- **The index of an integral lattice in its dual is its Gram determinant.** Let `B` be
nondegenerate, and let `B'` be an integer-valued form on a full lattice `N` that agrees with `B`
on `N` (so `B` is integral on `N`). Then for every `ℤ`-basis `b` of `N` the index `[N^# : N]` is
the absolute value of the determinant of the integral Gram matrix `B'(bᵢ, bⱼ)`. -/
theorem relIndex_dualSubmodule_eq_natAbs_det (B' : LinearMap.BilinForm ℤ N)
    (hB' : ∀ x y : N, (B' x y : ℚ) = B x y) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ N) :
    N.toAddSubgroup.relIndex (B.dualSubmodule N).toAddSubgroup = (toMatrix b B').det.natAbs := by
  have hN : N ≤ B.dualSubmodule N := fun x hx y hy ↦
    Submodule.mem_one.mpr ⟨B' ⟨x, hx⟩ ⟨y, hy⟩, hB' ⟨x, hx⟩ ⟨y, hy⟩⟩
  -- The basis of the dual lattice dual to `b`, and the basis `b` of `N` seen inside it.
  let bD : Basis ι ℤ (B.dualSubmodule N) := b.dualBasis.map (B.dualSubmoduleEquivDual hB N).symm
  let bN : Basis ι ℤ (N.submoduleOf (B.dualSubmodule N)) :=
    b.map (Submodule.submoduleOfEquivOfLe hN).symm
  have := Module.Free.of_basis bD
  have := Module.Finite.of_basis bD
  -- The coordinates of `bⱼ` in the dual basis are the pairings `B(bⱼ, bᵢ) = B'(bⱼ, bᵢ)`.
  have hmat : bD.toMatrix ((↑) ∘ bN) = (toMatrix b B').transpose := by
    ext i j
    apply Int.cast_injective (α := ℚ)
    simpa [bD, bN, Basis.toMatrix_apply, toMatrix_apply, Basis.map_repr,
      Submodule.submoduleOfEquivOfLe, hB'] using
      B.dualSubmodulePairing_spec (R := ℤ) ⟨b j, hN (b j).property⟩ (b i)
  rw [← Submodule.natCard_quotient_submoduleOf]
  refine (Submodule.natAbs_det_basis_change bD _ bN).symm.trans ?_
  rw [Basis.det_apply, hmat, Matrix.det_transpose]

end LinearMap.BilinForm
