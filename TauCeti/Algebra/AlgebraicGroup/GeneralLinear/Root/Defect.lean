/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Defect
import TauCeti.LinearAlgebra.FixedSubmodule.Permutation

/-!
# The defect of an element of the Iwahori–Weyl group of `GL_n`

The defect of an element `v` of the Iwahori–Weyl group of a root datum is the rank of the
cocharacter lattice minus the rank of the cocharacters fixed by the linear part of `v`
(`RootPairing.defect`). It occurs in the virtual dimension of affine Deligne–Lusztig varieties.

For `GL_n` the Iwahori–Weyl group is `ℤ ^ n ⋊ S_n`, and the linear part of `(a, τ)` permutes the
coordinates of `ℤ ^ n` by `τ`. The vectors fixed by `τ` are constant on the orbits of `τ`, so the
defect is `n` minus the number of orbits.

## Main results

* `TauCeti.GeneralLinear.defect_diagonalExtendedAffineWeylGroupMulEquiv`: the defect of `(a, τ)` is
  `n` minus the number of orbits of `τ`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §10.1.
-/

public section

open Equiv Module RootPairing

namespace TauCeti.GeneralLinear

universe u

/-- **The defect of `v`** in the Iwahori–Weyl group `ℤ ^ n ⋊ S_n` of `GL_n` is `n` minus the number
of orbits of its permutation, where fixed points count as orbits. -/
theorem defect_diagonalExtendedAffineWeylGroupMulEquiv {n : ℕ}
    (v : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    (diagonalRootDatum.{u} n).defect 1 (diagonalExtendedAffineWeylGroupMulEquiv n v) =
      n - orbitCount v.right := by
  let P := diagonalRootDatum.{u} n
  let u := P.extendedAffineWeylGroupToWeylGroup (diagonalExtendedAffineWeylGroupMulEquiv n v)
  let τ : Perm (ULift.{u} (Fin n)) := Equiv.ulift.symm.permCongr v.right
  have hu : (u : P.Aut).coweightMap = (LinearEquiv.funCongrLeft ℤ ℤ τ).toLinearMap := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    have h : (u : P.Aut).coweightEquiv.symm ((u : P.Aut).coweightEquiv x) (.up (v.right i.down)) =
        (u : P.Aut).coweightEquiv x (.up i.down) := by
      rw [coweightEquiv_symm_extendedAffineWeylGroupToWeylGroup,
        diagonalExtendedAffineWeylGroupMulEquiv_linear_apply, symm_apply_apply]
    rw [LinearEquiv.symm_apply_apply, RootPairing.Equiv.coweightEquiv_apply] at h
    simpa [τ, LinearEquiv.funCongrLeft_apply] using h.symm
  have hone : LinearMap.fixedSubmodule (1 : P.Aut).coweightMap = ⊤ :=
    eq_top_iff.2 fun x _ ↦ LinearMap.mem_fixedSubmodule_iff.2 <| by simp
  rw [defect_def, mul_one, hu, Perm.finrank_fixedSubmodule_funCongrLeft, orbitCount_permCongr, hone,
    finrank_top]
  simp

end TauCeti.GeneralLinear
