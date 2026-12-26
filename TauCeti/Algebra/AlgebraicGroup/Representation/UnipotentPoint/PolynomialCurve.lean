/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Basic
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Unipotent

/-!
# The polynomial curve through the powers of a unipotent point

Let `u` be a unipotent point of an affine group `Spec H` over a field `k` of characteristic zero.
Then there is a point of `Spec H` with values in `k[X]` whose value at each natural number `n` is
`u ^ n`. It is the value of the one-parameter subgroup through `u` at the point `X` of `𝔾ₐ`.

## Main results

* `TauCeti.HopfAlgebra.IsUnipotentPoint.exists_mapValue_aeval_natCast_eq_pow`: the curve exists in
  characteristic zero.
-/

public section

open Polynomial TauCeti.AdditiveGroup

namespace TauCeti.HopfAlgebra

variable {k H : Type*} [Field k] [CharZero k] [CommRing H] [_root_.HopfAlgebra k H]

/-- For a unipotent point `u`, there is a point of `Spec H` over `k[X]` whose value at each natural
number `n` is `u ^ n`. -/
theorem IsUnipotentPoint.exists_mapValue_aeval_natCast_eq_pow {u : WithConv (H →ₐ[k] k)}
    (hu : IsUnipotentPoint u) :
    ∃ v : WithConv (H →ₐ[k] k[X]), ∀ n : ℕ, AlgHom.mapValue (aeval (n : k)) v = u ^ n := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  obtain ⟨φ, hφ⟩ := hu.existsUnique_mapDomain_gaPointsMulEquiv_symm_one_eq.exists
  refine ⟨BialgHom.mapDomain φ ((gaPointsMulEquiv (R := k)).symm (.ofAdd (X : k[X]))), fun n ↦ ?_⟩
  rw [← BialgHom.mapDomain_mapValue_apply, mapValue_gaPointsMulEquiv_symm_apply, toAdd_ofAdd,
    aeval_X, BialgHom.mapDomain_gaPointsMulEquiv_symm_natCast, hφ]

end TauCeti.HopfAlgebra
