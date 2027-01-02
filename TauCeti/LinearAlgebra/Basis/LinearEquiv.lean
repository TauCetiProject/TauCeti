/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.StdBasis

/-!
# Linear equivalences and bases

A linear equivalence from a module `V` with a basis `b` indexed by `ι` is determined by the image of
`b`, which can be any basis indexed by `ι` of the target. So `b` identifies the linear equivalences
`V ≃ₗ[k] V'` with the bases of `V'` indexed by `ι`. For `ι` finite, the coordinate equivalence
`b.equivFun : V ≃ₗ[k] ι → k` corresponds to the standard basis of `ι → k`.

## Main definitions

* `Module.Basis.linearEquivEquiv`: the bijection `(V ≃ₗ[k] V') ≃ Module.Basis ι k V'` sending `e` to
  the image `b.map e` of the given basis `b` of `V`.

## Main results

* `Module.Basis.map_equivFun_self`: the coordinate equivalence `b.equivFun` carries `b` to the
  standard basis `Pi.basisFun k ι`.
-/

public section

namespace Module.Basis

variable {k V V' ι : Type*} [Semiring k] [AddCommMonoid V] [Module k V] [AddCommMonoid V']
  [Module k V']

/-- Given a basis `b` of `V` indexed by `ι`, every basis of `V'` indexed by `ι` is the image of `b`
under exactly one linear equivalence from `V` to `V'`. -/
noncomputable def linearEquivEquiv (b : Basis ι k V) : (V ≃ₗ[k] V') ≃ Basis ι k V' where
  toFun e := b.map e
  invFun b' := b.equiv b' (Equiv.refl ι)
  left_inv e := b.ext' fun i ↦ by simp
  right_inv b' := by ext i; simp

@[simp]
theorem linearEquivEquiv_apply (b : Basis ι k V) (e : V ≃ₗ[k] V') :
    b.linearEquivEquiv e = b.map e := (rfl)

@[simp]
theorem linearEquivEquiv_symm_apply (b : Basis ι k V) (b' : Basis ι k V') :
    b.linearEquivEquiv.symm b' = b.equiv b' (Equiv.refl ι) := (rfl)

/-- A basis, read in its own coordinates, is the standard basis of the coordinate space. -/
@[simp]
theorem map_equivFun_self [Finite ι] (b : Basis ι k V) : b.map b.equivFun = Pi.basisFun k ι := by
  classical
  ext i j
  simp [Pi.single_apply, eq_comm]

end Module.Basis
