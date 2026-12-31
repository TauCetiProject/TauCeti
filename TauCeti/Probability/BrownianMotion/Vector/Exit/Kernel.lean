/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
public import TauCeti.Probability.Process.Exit.Kernel

import TauCeti.Probability.BrownianMotion.NowhereDifferentiable
import TauCeti.Probability.BrownianMotion.Vector.Law
import TauCeti.Probability.Process.Version

/-!
# Exit kernels of Brownian motion

The exit kernel of an open set `D` in a real inner product space `E` sends a starting point `x` to
the law of the position of `x + W` at its exit time from `D`, restricted to the event that this time
is finite; here `W` is a Brownian motion in `E`. If `E` is not zero and `D` is bounded, the path
leaves `D` almost surely, so the exit laws are probability measures. In finite dimension the exit
kernels of open sets `U ⊆ D` compose, `κ_D(x, A) = ∫ κ_D(y, A) κ_U(x, dy)`, which is the strong
Markov property at the exit time from `U`.

## Main results

* `TauCeti.Probability.IsPreBrownian.ae_hittingAfter_compl_ne_top_of_bddAbove_inner`: a
  pre-Brownian motion almost surely leaves every set that is bounded above in a direction `e ≠ 0`.
* `TauCeti.Probability.IsPreBrownian.ae_hittingAfter_compl_ne_top`: a pre-Brownian motion in a
  nonzero space leaves every bounded set almost surely.
* `TauCeti.Probability.IsBrownian.isMarkovKernel_exitKernel`: in a nonzero separable space the exit
  kernel of a bounded open set is a Markov kernel.
* `TauCeti.Probability.IsBrownian.exitKernel_comp_exitKernel`: in finite dimension, for open sets
  `U ⊆ D`, leaving `U` and then `D` has the same law as leaving `D`.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, §2.2 and §3.1.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] {W : ℝ≥0 → Ω → E} {U D : Set E}

/-- A pre-Brownian motion leaves every set that is bounded above in some direction `e ≠ 0`, such as
a half-space or a slab, almost surely and from every starting point. -/
theorem IsPreBrownian.ae_hittingAfter_compl_ne_top_of_bddAbove_inner [OpensMeasurableSpace E]
    (hW : IsPreBrownian W P) {e : E} (he : e ≠ 0) (hD : BddAbove ((⟪e, ·⟫) '' D)) (x : E) :
    ∀ᵐ ω ∂P, Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0 ≠ ⊤ := by
  obtain ⟨C, hC⟩ := hD
  filter_upwards [(hW.isPreBrownianReal_norm_inv_mul_inner he).ae_frequently_gt_atTop] with ω hω
  obtain ⟨t, ht⟩ := (hω (‖e‖⁻¹ * (C - ⟪e, x⟫))).exists
  refine fun h ↦ Function.hittingAfter_eq_top_iff.1 h t zero_le fun hmem ↦ ?_
  have h1 : ⟪e, x + W t ω⟫ ≤ C := hC ⟨_, hmem, rfl⟩
  have h2 := lt_of_mul_lt_mul_left ht (by positivity)
  rw [inner_add_right] at h1
  linarith

/-- A pre-Brownian motion in a nonzero space leaves every bounded set almost surely, from every
starting point. -/
theorem IsPreBrownian.ae_hittingAfter_compl_ne_top [OpensMeasurableSpace E] [Nontrivial E]
    (hW : IsPreBrownian W P) (hD : Bornology.IsBounded D) (x : E) :
    ∀ᵐ ω ∂P, Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0 ≠ ⊤ := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  exact hW.ae_hittingAfter_compl_ne_top_of_bddAbove_inner he
    (hD.image (innerSL ℝ e)).bddAbove x

variable [BorelSpace E]

/-- The exit kernel of a bounded open set for a Brownian motion in a nonzero separable space is a
Markov kernel. -/
theorem IsBrownian.isMarkovKernel_exitKernel [SecondCountableTopology E] [Nontrivial E]
    (hW : IsBrownian W P) (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    haveI := hW.isProbabilityMeasure
    IsMarkovKernel (exitKernel (fun t ↦ (hW.aemeasurable t).aestronglyMeasurable)
      hW.ae_continuous hD) :=
  haveI := hW.isProbabilityMeasure
  TauCeti.Probability.isMarkovKernel_exitKernel _ _ hD (hW.ae_hittingAfter_compl_ne_top hDb)

/-- **Exit laws of Brownian motion from nested domains.** Let `W` be a Brownian motion in a
finite-dimensional space and `U ⊆ D` open sets. To leave `D` from `x`, the path first leaves `U` and
then leaves `D` from the point reached: `κ_D(x, A) = ∫ κ_D(y, A) κ_U(x, dy)`. The path need not
leave `U` or `D` almost surely. -/
theorem IsBrownian.exitKernel_comp_exitKernel [FiniteDimensional ℝ E] (hW : IsBrownian W P)
    (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D) :
    haveI := hW.isProbabilityMeasure
    exitKernel (fun t ↦ (hW.aemeasurable t).aestronglyMeasurable) hW.ae_continuous hD ∘ₖ
        exitKernel (fun t ↦ (hW.aemeasurable t).aestronglyMeasurable) hW.ae_continuous hU =
      exitKernel (fun t ↦ (hW.aemeasurable t).aestronglyMeasurable) hW.ae_continuous hD := by
  have := hW.isProbabilityMeasure
  have hm {V : ℝ≥0 → Ω → E} (hV : IsBrownian V P) : AEMeasurable (fun ω t ↦ V t ω) P :=
    aemeasurable_pi_of_ae_continuous (fun t ↦ (hV.aemeasurable t).aestronglyMeasurable)
      hV.ae_continuous
  exact TauCeti.Probability.exitKernel_comp_exitKernel _ _
    (fun s ↦ (hW.shift s).toIsPreBrownian.map_eq_map hW.toIsPreBrownian id (hm (hW.shift s))
      (hm hW)) hW.indepFun_shift hU hD hUD

end TauCeti.Probability
