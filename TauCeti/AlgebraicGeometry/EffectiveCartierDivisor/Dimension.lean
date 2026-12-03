/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.Topology.KrullDimension.Basic

/-!
# The dimension of an effective Cartier divisor

On any scheme, the closed subscheme `D = V(I)` of an effective Cartier divisor has dimension at
least one less than the ambient scheme: if `dim X ≤ d + 1` then `dim D ≤ d`. At a point of `D`,
the local ring of `D` is the quotient of the ambient local ring by a nonzerodivisor, which lowers
the Krull dimension by at least one (Mathlib's `ringKrullDim_quotient_succ_le_of_nonZeroDivisor`,
which needs no Noetherian hypothesis), and the dimension of a scheme is the supremum of the
dimensions of its local rings. For instance, an effective Cartier divisor
on a surface is a curve or empty, and one on a curve is zero-dimensional.

## References

* [The Stacks Project, Tag 00KW](https://stacks.math.columbia.edu/tag/00KW):
  in the Noetherian case the dimension of a local ring drops by exactly one modulo a
  nonzerodivisor; only the inequality is used here.
* [The Stacks Project, Tag 02IZ](https://stacks.math.columbia.edu/tag/02IZ):
  the dimension of a local ring of a scheme is the codimension of its point.
* Adapted from QPainleve (Apache-2.0),
  [`EffectiveCartierDivisor/Dimension.lean`](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/EffectiveCartierDivisor/Dimension.lean),
  the dimension bounds for effective Cartier divisors.
-/

public section

open AlgebraicGeometry Order

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} {I : X.IdealSheafData}

/-- At each point of an effective Cartier divisor `V(I)`, the local ring of the divisor has
dimension at least one less than the ambient local ring. -/
theorem IsEffectiveCartier.ringKrullDim_stalk_subscheme_add_one_le (hI : I.IsEffectiveCartier)
    (z : I.subscheme) :
    ringKrullDim (I.subscheme.presheaf.stalk z) + 1 ≤
      ringKrullDim (X.presheaf.stalk (I.subschemeι z)) := by
  -- The local ring of the divisor is the ambient local ring modulo the stalk ideal.
  let e : X.presheaf.stalk (I.subschemeι z) ⧸ I.stalkIdeal (I.subschemeι z) ≃+*
      I.subscheme.presheaf.stalk z :=
    (Ideal.quotEquivOfEq (by rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion,
      ker_subschemeι])).trans
      (RingHom.quotientKerEquivOfSurjective (I.subschemeι.stalkMap_surjective z))
  obtain ⟨a, ha, hIa⟩ := hI.exists_stalkIdeal_eq_span_singleton (I.subschemeι z)
  rw [← ringKrullDim_eq_of_ringEquiv e, hIa]
  exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (isLeftRegular_iff_isRegular.mp ha.isLeftRegular).mem_nonZeroDivisors

/-- **An effective Cartier divisor has smaller dimension.** On a scheme of dimension at most
`d + 1`, the closed subscheme of an effective Cartier divisor has dimension at most `d`. This
includes the empty divisor. -/
theorem IsEffectiveCartier.topologicalKrullDim_subscheme_le (hI : I.IsEffectiveCartier) {d : ℕ}
    (hX : topologicalKrullDim X ≤ (d + 1 : ℕ)) : topologicalKrullDim I.subscheme ≤ d := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  refine iSup_le fun z ↦ ?_
  have h := hI.ringKrullDim_stalk_subscheme_add_one_le z
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h
  refine (ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp ?_
  rw [Nat.cast_one]
  exact h.trans ((TauCeti.coheight_le_topologicalKrullDim _).trans (by simpa using hX))

end AlgebraicGeometry.Scheme.IdealSheafData
