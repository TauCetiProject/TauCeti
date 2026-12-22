/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Analysis.Calculus.Deriv.Slope

/-!
# Initial velocities in a closed linear subgroup

A curve in a closed linear subgroup through the identity has velocity
in `Subgroup.linearLieAlgebra`. Use a local inverse of the exponential and take
powers at times `r / n`. This proof needs a derivative only at zero.

## References

The application to the expanding factor is part of the argument for opposite leaves
in G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent
groups over local fields on homogeneous spaces*, Invent. Math. 116 (1994),
Proposition 8.3 and Corollary 8.4, pp. 378–380. The proof below works in a real
Banach algebra. It adapts the power limit in `tendsto_pow_div_of_hasDerivAt_mulInvariantLog`.
Instead of a manifold chart in finite dimension, it uses a local inverse of the algebra
exponential and `HasDerivAt.tendsto_nsmul_sub_add_div` for the rescaled increments.
-/

public section

open Set Filter NormedSpace
open scoped Topology

namespace Subgroup

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- If a curve passes through the identity and lies locally in a closed subgroup of units,
its velocity at zero belongs to the linear Lie algebra of the subgroup. -/
theorem mem_linearLieAlgebra_of_hasDerivAt {E : Type*}
    [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E] {H : Subgroup Eˣ}
    (hc : IsClosed (H : Set Eˣ)) {x : E} {f : ℝ → E}
    (hf : HasDerivAt f x 0) (h0 : f 0 = 1)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ u ∈ H, (u : E) = f t) : x ∈ H.linearLieAlgebra := by
  have he : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 :=
    hasStrictFDerivAt_exp_zero
  let L := he.localInverse exp (ContinuousLinearEquiv.refl ℝ E) 0
  have hl : HasFDerivAt L (1 : E →L[ℝ] E) (f 0) := by
    rw [h0, ← exp_zero (𝔸 := E)]
    exact he.to_localInverse.hasFDerivAt
  have hz : (L ∘ f) 0 = 0 := by
    rw [Function.comp_apply, h0, ← exp_zero]
    exact he.localInverse_apply_image
  have hi : ∀ᶠ t in 𝓝 (0 : ℝ), exp ((L ∘ f) t) = f t := by
    have hh : Tendsto f (𝓝 0) (𝓝 (exp 0)) := by
      rw [exp_zero, ← h0]
      exact hf.continuousAt
    exact hh.eventually he.eventually_right_inverse
  rw [Subgroup.mem_linearLieAlgebra_iff]
  intro r
  have hd : HasDerivAt (L ∘ f) x 0 := hl.comp_hasDerivAt 0 hf
  have ht := hd.tendsto_nsmul_sub_add_div r
  simp only [zero_add, hz, sub_zero] at ht
  refine hc.mem_of_tendsto (TauCeti.continuous_expUnit.continuousAt.tendsto.comp ht) ?_
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat r).eventually (hm.and hi)]
    with n hn
  obtain ⟨⟨u, hu, heq⟩, hinv⟩ := hn
  have heq' : TauCeti.expUnit (n • (L ∘ f) (r / n)) = u ^ n := by
    apply Units.ext
    rw [TauCeti.expUnit_coe, exp_nsmul, Units.val_pow_eq_pow_val, hinv, heq]
  rw [Function.comp_apply, heq']
  exact H.pow_mem hu n

end Subgroup
