/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear maps close to a bijection

A linear map `L : X → Y` between finite-dimensional spaces is a bijection when it is closer to a
linear bijection `A` than the size of `A`, `‖L v - A v‖ < ‖A v‖` for every `v ≠ 0`
(`TauCeti.bijective_of_forall_norm_sub_lt`). Only `Y` carries a norm, which need not be related to
the scalars. The condition is pointwise, so it does not refer to an operator norm.
-/

public section

namespace TauCeti

/-- **Linear maps closer to a bijection than its size are bijective.** Let `A : X → Y` be a linear
bijection onto a finite-dimensional space with a norm. A linear map `L : X → Y` with
`‖L v - A v‖ < ‖A v‖` for every `v ≠ 0` is a bijection. -/
theorem bijective_of_forall_norm_sub_lt {K X Y : Type*} [DivisionRing K] [AddCommGroup X]
    [Module K X] [SeminormedAddCommGroup Y] [Module K Y] [FiniteDimensional K Y] {A L : X →ₗ[K] Y}
    (hA : Function.Bijective A) (hL : ∀ v, v ≠ 0 → ‖L v - A v‖ < ‖A v‖) :
    Function.Bijective L := by
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv ↦
    by_contra fun hv0 ↦ by simpa [hv] using hL v hv0
  let e := LinearEquiv.ofBijective A hA
  have : FiniteDimensional K X := e.symm.finiteDimensional
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq).1 hinj⟩

end TauCeti
