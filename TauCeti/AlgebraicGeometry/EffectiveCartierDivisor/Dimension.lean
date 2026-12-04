/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Regular
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.Topology.KrullDimension.Basic

/-!
# The dimension of an effective Cartier divisor

On any scheme, the closed subscheme `D = V(I)` of an effective Cartier divisor has dimension at
least one less than the ambient scheme: if `dim X ≤ d + 1` then `dim D ≤ d`. At a point of `D`,
the local ring of `D` is the quotient of the ambient local ring by a nonzerodivisor, which lowers
the Krull dimension by at least one (Mathlib's `ringKrullDim_quotient_succ_le_of_nonZeroDivisor`,
which needs no Noetherian hypothesis), and the dimension of a scheme is the supremum of the
dimensions of its local rings. On a locally Noetherian scheme the drop in local dimension
is exactly one. For instance, an effective Cartier divisor
on a surface is a curve or empty, and one on a curve is zero-dimensional.

## References

* [The Stacks Project, Tag 00KW](https://stacks.math.columbia.edu/tag/00KW):
  in the Noetherian case the dimension of a local ring drops by exactly one modulo a
  nonzerodivisor.
* [The Stacks Project, Tag 02IZ](https://stacks.math.columbia.edu/tag/02IZ):
  the dimension of a local ring of a scheme is the codimension of its point.
* Adapted from QPainleve (Apache-2.0),
  [`EffectiveCartierDivisor/Dimension.lean`](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/EffectiveCartierDivisor/Dimension.lean),
  the dimension comparison for effective Cartier divisors.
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
  obtain ⟨a, ha, hIa⟩ := hI.exists_stalkIdeal_eq_span_singleton (I.subschemeι z)
  rw [← ringKrullDim_eq_of_ringEquiv (I.stalkQuotientStalkIdealEquiv z), hIa]
  exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (isLeftRegular_iff_isRegular.mp ha.isLeftRegular).mem_nonZeroDivisors

/-- At a point of an effective Cartier divisor on a locally Noetherian scheme, the local
ring of the divisor has dimension exactly one less than the ambient local ring. -/
theorem IsEffectiveCartier.ringKrullDim_stalk_subscheme_add_one [IsLocallyNoetherian X]
    (hI : I.IsEffectiveCartier) (z : I.subscheme) :
    ringKrullDim (I.subscheme.presheaf.stalk z) + 1 =
      ringKrullDim (X.presheaf.stalk (I.subschemeι z)) := by
  have hz : I.subschemeι z ∈ I.support := by
    rw [← SetLike.mem_coe, ← I.range_subschemeι]
    exact Set.mem_range_self z
  obtain ⟨a, ha, hIa⟩ := hI.exists_stalkIdeal_eq_span_singleton (I.subschemeι z)
  have hmax := IsLocalRing.le_maximalIdeal ((I.mem_support_iff_stalkIdeal_ne_top _).mp hz)
  rw [← ringKrullDim_eq_of_ringEquiv (I.stalkQuotientStalkIdealEquiv z), hIa]
  exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (isLeftRegular_iff_isRegular.mp ha.isLeftRegular).mem_nonZeroDivisors
    (hmax (hIa ▸ Ideal.mem_span_singleton_self a))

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
