/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Restriction.Lp
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.RieszPotential
import TauCeti.Analysis.Sobolev.Local.FirstOrder.RieszPotential

/-!
# Functions whose derivative is dominated by a Besov function at the endpoint are continuous

Let `n` be the dimension of `E`, let `1 ≤ p < n` and `n / p ≤ s + 1`. If a function `u` on an open
set `Ω` has a weak derivative with `‖Du‖ ≤ C ‖a‖` almost everywhere for some `a ∈ B^s_{p,1}(Ω)`,
then `u` has a continuous representative. At the critical smoothness `s = n / p - 1` the embedding
`W^{s + 1, p} ⊆ L^∞` fails, and the summability exponent `1` is what gives continuity.

The bound concerns only the sizes, and `Du` itself need not lie in a Besov space. This is what is
needed for a gauge transformation `O`, where the Besov function is `dO O⁻¹`.

The proof uses an arbitrary extension `U ∈ B^s_{p,1}(E)` of `a`. The Riesz potentials of order `1`
of `U` over balls of radius `r` tend to `0` uniformly with `r`, and they bound the
oscillation of `u`.

## Main declarations

* `TauCeti.BesovSpaceOn.continuousOn_preciseRepresentative_of_ae_norm_le`: the precise
  representative of `u` is continuous on `Ω`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3 (Lemma 3.17).
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal Topology

namespace TauCeti.BesovSpaceOn

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {Ω : Opens E} {u : E → G} {Du : E → E →L[ℝ] G}

/-- **Continuity at the Besov endpoint.** Let `1 < n / p ≤ s + 1`, where `n` is the dimension of
`E`, and let `u` have weak derivative `Du` on `Ω`. If `‖Du‖ ≤ C ‖a‖` almost everywhere on `Ω` for an
element `a` of `B^s_{p,1}(Ω)`, then the precise representative of `u` is continuous on `Ω`. -/
theorem continuousOn_preciseRepresentative_of_ae_norm_le (hs : 0 < s)
    (hp : 1 < finrank ℝ E * p.toReal⁻¹) (hsp : finrank ℝ E * p.toReal⁻¹ ≤ s + 1)
    (h : HasWeakFDerivOn volume Ω u Du) (a : BesovSpaceOn F φ s p 1 Ω) {C : ℝ}
    (hC : ∀ᵐ x ∂volume.restrict Ω, ‖Du x‖ ≤ C * ‖toLpCLM F φ p 1 Ω hs a x‖) :
    ContinuousOn (preciseRepresentative volume u) Ω := by
  obtain ⟨U, rfl⟩ := restrict_surjective a
  have hU : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ‖Du x‖ₑ ≤ ‖(C.toNNReal : ℝ≥0∞) • ‖BesovSpace.toLpCLM F φ p 1 hs U x‖ₑ‖ₑ := by
    filter_upwards [hC, toLpCLM_restrict_ae_eq hs U] with x hx hxU
    rw [hxU] at hx
    rw [eNorm_eq_self, smul_eq_mul, ← ENNReal.ofReal, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul' (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hx
  refine h.continuousOn_preciseRepresentative_of_rieszPotential fun x hx ↦ ?_
  have h2 : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun r hr ↦ by
      simpa using hr⟩
    simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := ENNReal.Tendsto.const_mul (a := (C.toNNReal : ℝ≥0∞))
    ((BesovSpace.tendsto_iSup_rieszPotential_restrict_ball one_pos hp hsp hs U).comp h2)
    (.inr ENNReal.coe_ne_top)
  rw [mul_zero] at hlim
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  refine iSup₂_le fun w hw ↦ ?_
  have hball : ball x r ⊆ ball w (2 * r) := ball_subset_ball' (by
    rw [mem_ball'] at hw; linarith)
  calc rieszPotential (volume.restrict (ball x r)) 1 Du w
      ≤ rieszPotential (volume.restrict (ball x r)) 1
          (fun y ↦ (C.toNNReal : ℝ≥0∞) • ‖BesovSpace.toLpCLM F φ p 1 hs U y‖ₑ) w :=
        rieszPotential_mono_ae (ae_restrict_of_ae_restrict_of_subset
          ((ball_subset_ball hr.2.le).trans hsub) hU)
    _ = C.toNNReal * rieszPotential (volume.restrict (ball x r)) 1
          (BesovSpace.toLpCLM F φ p 1 hs U) w := by
        simp only [rieszPotential_def, eNorm_eq_self, smul_eq_mul]
        rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        exact lintegral_congr fun y ↦ mul_left_comm _ _ _
    _ ≤ C.toNNReal * rieszPotential (volume.restrict (ball w (2 * r))) 1
          (BesovSpace.toLpCLM F φ p 1 hs U) w := by
        simp only [rieszPotential_def]
        gcongr
    _ ≤ _ := by
        gcongr
        exact le_iSup (fun w ↦ rieszPotential (volume.restrict (ball w (2 * r))) 1
          (BesovSpace.toLpCLM F φ p 1 hs U) w) w

end TauCeti.BesovSpaceOn
