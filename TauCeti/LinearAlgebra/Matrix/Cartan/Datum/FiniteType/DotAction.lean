/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.DotAction
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Weyl
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# The dot action of a Cartan datum of finite type and of its root pairing

For a Cartan datum `D` of finite type, the Weyl group of the datum is isomorphic to the Weyl group
of its root pairing (`TauCeti.CartanDatum.IsFiniteType.weylGroupEquiv`). This file compares the
signs and the dot actions of the two groups.

The dot action of the datum is defined on the weight lattice `X` by `sᵢ ∘ μ = sᵢ μ - αᵢ`. For the
root pairing, `w ∘ μ` is written without `ρ` as `w μ - ∑ β`, the sum over the positive roots `β`
with `w⁻¹ β < 0`; formulas for the coefficients of `RootPairing.weylCharacter` have this form. The
two agree, because both are `w (μ + ρ) - ρ` after doubling. With the equality of signs, this turns
an alternating sum over the Weyl group of the datum, such as the character formula of a quantized
enveloping algebra, into the sum over the Weyl group of the root pairing for the classical Weyl
character.

## Main results

* `TauCeti.CartanDatum.IsFiniteType.weylSign_weylGroupEquiv`: the sign of `w` is `(-1) ^ ℓ(w)`, for
  the length in the simple reflections of the datum.
* `TauCeti.CartanDatum.IsFiniteType.smul_sub_sum_inversionsFinset_eq_dotAction`: the two dot actions
  agree.
-/

public section

open Module

namespace TauCeti.CartanDatum.IsFiniteType

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [AddCommGroup Y]
  {D : CartanDatum ι X Y} (hD : D.IsFiniteType)

/-- The sign character of the root pairing is `(-1) ^ ℓ(w)`, with `ℓ` the length for the simple
reflections of the datum. -/
theorem weylSign_weylGroupEquiv (w : D.weylGroup) :
    weylSign hD.toRootPairing hD.base (hD.weylGroupEquiv w) =
      (-1) ^ D.weylCoxeterSystem.length w := by
  rw [weylSign_apply, hD.length_eq_ncard_inversions]

/-- `2 (w ∘ 0) = w (2ρ) - 2ρ`. -/
private theorem two_smul_dotAction_zero (w : D.weylGroup) :
    (2 : ℤ) • D.dotAction w 0 = D.weightAction w (twoWeylVector hD.toRootPairing hD.base) -
      twoWeylVector hD.toRootPairing hD.base := by
  induction w using D.weylCoxeterSystem.simple_induction with
  | simple i =>
    have h := reflection_twoWeylVector hD.toRootPairing hD.base (hD.baseIdx_mem_support i)
    rw [toRootPairing_reflection_baseIdx] at h
    rw [dotAction_weylCoxeterSystem_simple, weightAction_weylCoxeterSystem_simple, h,
      dotReflection_apply_eq_reflection_sub]
    simp
  | one => simp
  | mul u v hu hv =>
    have h := D.dotAction_sub_dotAction u (D.dotAction v 0) 0
    rw [sub_zero] at h
    rw [map_mul, Equiv.Perm.mul_apply, sub_eq_iff_eq_add.mp h, smul_add, hu, ← map_smul, hv,
      map_mul, map_sub, mul_apply_eq_comp]
    abel

/-- **The two dot actions agree**: the dot action of `w` in the Weyl group of the datum is
`μ ↦ w μ - ∑ β`, the sum over the positive roots `β` of the root pairing with `w⁻¹ β < 0`. -/
theorem smul_sub_sum_inversionsFinset_eq_dotAction (w : D.weylGroup) (μ : X) :
    hD.weylGroupEquiv w • μ - ∑ j ∈ inversionsFinset hD.toRootPairing hD.base
      (hD.weylGroupEquiv w)⁻¹, hD.toRootPairing.root j = D.dotAction w μ := by
  have hinj {x y : X} (h : (2 : ℤ) • x = (2 : ℤ) • y) : x = y :=
    (LinearMap.IsPerfPair.bijective_left D.pairing).injective <| LinearMap.ext fun z ↦ by
      simpa using congr(D.pairing $h z)
  have h0 := D.dotAction_sub_dotAction w μ 0
  rw [sub_zero] at h0
  rw [sub_eq_iff_eq_add.mp h0, weylGroupEquiv_smul, sub_eq_add_neg]
  congr 1
  refine hinj ?_
  rw [two_smul_dotAction_zero hD, ← weylGroupEquiv_smul hD, smul_twoWeylVector_sub_twoWeylVector,
    smul_neg, neg_smul]

end TauCeti.CartanDatum.IsFiniteType
