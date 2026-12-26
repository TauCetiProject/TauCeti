/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Logarithm
import TauCeti.Algebra.AlgebraicGroup.Tangent.OneParameter

/-!
# The polynomial curve through the powers of a unipotent point

Let `u` be a unipotent point of an affine group `Spec H` over a field `k`. The right translation by
`u` is locally unipotent on the coordinate algebra `H`, in every characteristic. If `k` has
characteristic zero, then there is a point of `Spec H` with values in `k[X]` whose value at each
natural number `n` is `u ^ n`. The construction uses the curve `t ↦ exp (t * log u)`.

## Main results

* `TauCeti.HopfAlgebra.IsUnipotentPoint.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero`:
  the right translation by a unipotent point is locally unipotent.
* `TauCeti.HopfAlgebra.IsUnipotentPoint.exists_mapValue_aeval_natCast_eq_pow`: the curve exists in
  characteristic zero.
-/

public section

open Polynomial WithConv
open scoped TensorProduct

universe u

namespace TauCeti.HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H]

/-- The right translation by a unipotent point is locally unipotent on the coordinate algebra. -/
theorem IsUnipotentPoint.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero
    {u : WithConv (H →ₐ[k] k)} (hu : IsUnipotentPoint u) (x : H) :
    ∃ n : ℕ, (((rightTranslationAlgHom u).toLinearMap - 1) ^ n) x = 0 := by
  let T := (rightTranslationAlgHom u).toLinearMap
  let E := Comodule.endOfPoint H u.ofConv
  let e := TensorProduct.lid k H
  have h : Function.Semiconj e E T := fun z ↦ by
    obtain ⟨y, rfl⟩ := e.symm.surjective z
    rw [e.apply_symm_apply]
    exact Comodule.lid_endOfPoint_regular u y
  obtain ⟨n, hn⟩ := hu.exists_pow_endOfPoint_sub_one_apply_eq_zero H (e.symm x)
  refine ⟨n, ?_⟩
  rw [← e.apply_symm_apply x, ← Module.End.map_pow_sub_one_apply e h, hn, map_zero]

variable [CharZero k]

/-- For a unipotent point `u`, there is a point of `Spec H` over `k[X]` whose value at each natural
number `n` is `u ^ n`. -/
theorem IsUnipotentPoint.exists_mapValue_aeval_natCast_eq_pow {u : WithConv (H →ₐ[k] k)}
    (hu : IsUnipotentPoint u) :
    ∃ v : WithConv (H →ₐ[k] k[X]), ∀ n : ℕ, AlgHom.mapValue (aeval (n : k)) v = u ^ n := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  let : Algebra ℚ H := Algebra.compHom H (algebraMap ℚ k)
  have hT := hu.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero
  let d := logPoint u hT
  have hd := exists_iterate_leftInvariantDerivation_logPoint_eq_zero u hT
  have h1 : Bialgebra.expPointAt d hd (1 : k) = u := by
    rw [Bialgebra.expPointAt_one, expPoint_logPoint, toConv_ofConv]
  refine ⟨Bialgebra.expPointAt d hd X, fun n ↦ ?_⟩
  rw [Bialgebra.mapValue_expPointAt, aeval_X, ← nsmul_one, Bialgebra.expPointAt_nsmul, h1]

end TauCeti.HopfAlgebra
