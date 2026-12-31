/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Dot.Action
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Weyl
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction.Lattice

/-!
# The dot action of a Cartan datum of finite type and of its root pairing

For a Cartan datum `D` of finite type, the Weyl group of the datum is isomorphic to the Weyl group
of its root pairing (`TauCeti.CartanDatum.IsFiniteType.weylGroupEquiv`). This file compares the
signs and the dot actions of the two groups.

The dot action of the datum is defined on the weight lattice `X` by `sᵢ ∘ μ = sᵢ μ - αᵢ`. For the
root pairing it is `RootPairing.latticeDotAction`, `w ∘ μ = w μ - ∑ β` with the sum over the
positive roots `β` with `w⁻¹ β < 0`. Neither uses `ρ`, which need not lie in `X`. With the equality
of signs, this turns an alternating sum over the Weyl group of the datum, such as the character
formula of a quantized enveloping algebra, into the sum over the Weyl group of the root pairing for
the classical Weyl character.

## Main results

* `TauCeti.CartanDatum.IsFiniteType.weylSign_weylGroupEquiv`: the sign of `w` is `(-1) ^ ℓ(w)`, for
  the length in the simple reflections of the datum.
* `TauCeti.CartanDatum.IsFiniteType.latticeDotAction_weylGroupEquiv`: the two dot actions agree.
* `TauCeti.CartanDatum.IsFiniteType.finsum_neg_one_pow_length_smul_dotAction`: the alternating sums
  over a dot orbit agree.
-/

public section

namespace TauCeti.CartanDatum.IsFiniteType

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [AddCommGroup Y]
  {D : CartanDatum ι X Y} (hD : D.IsFiniteType)

/-- The sign character of the root pairing is `(-1) ^ ℓ(w)`, with `ℓ` the length for the simple
reflections of the datum. -/
theorem weylSign_weylGroupEquiv (w : D.weylGroup) :
    weylSign hD.toRootPairing hD.base (hD.weylGroupEquiv w) =
      (-1) ^ D.weylCoxeterSystem.length w := by
  rw [weylSign_apply, hD.length_eq_ncard_inversions]

/-- **The two dot actions agree**: the isomorphism of the Weyl groups carries the dot action of the
datum to that of the root pairing, `μ ↦ w μ - ∑ β` over the positive roots `β` with `w⁻¹ β < 0`. -/
@[simp]
theorem latticeDotAction_weylGroupEquiv (w : D.weylGroup) (μ : X) :
    RootPairing.latticeDotAction hD.toRootPairing hD.base (hD.weylGroupEquiv w) μ =
      D.dotAction w μ := by
  induction w using D.weylCoxeterSystem.simple_induction generalizing μ with
  | simple i =>
    rw [weylGroupEquiv_simple, RootPairing.latticeDotAction_ofIdx _ _ (hD.baseIdx_mem_support i),
      toRootPairing_reflection_baseIdx, dotAction_weylCoxeterSystem_simple,
      dotReflection_apply_eq_reflection_sub]
    simp
  | one => simp
  | mul u v hu hv =>
    rw [map_mul, RootPairing.latticeDotAction_mul, hv, hu, map_mul, Equiv.Perm.mul_apply]

/-- **Alternating sums over a dot orbit agree**: the sum over the Weyl group of the datum, with the
signs `(-1) ^ ℓ(w)`, is the sum over the Weyl group of the root pairing, with the sign character. -/
theorem finsum_neg_one_pow_length_smul_dotAction [Fintype hD.toRootPairing.weylGroup] {M : Type*}
    [AddCommGroup M] (g : X → M) (μ : X) :
    ∑ᶠ w : D.weylGroup, (-1 : ℤ) ^ D.weylCoxeterSystem.length w • g (D.dotAction w μ) =
      ∑ w : hD.toRootPairing.weylGroup, (weylSign hD.toRootPairing hD.base w : ℤ) •
        g (RootPairing.latticeDotAction hD.toRootPairing hD.base w μ) := by
  rw [← finsum_eq_sum_of_fintype, ← finsum_comp_equiv hD.weylGroupEquiv.toEquiv]
  refine finsum_congr fun w => ?_
  rw [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, hD.weylSign_weylGroupEquiv,
    hD.latticeDotAction_weylGroupEquiv, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

end TauCeti.CartanDatum.IsFiniteType
