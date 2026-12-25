/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.Martingale.Quasimartingale
import TauCeti.Probability.Martingale.TotallyBounded

/-!
# One-sided limits of the paths of a Banach-valued martingale

Let `X` be a martingale with values in a Banach space `E`, and let `T` be a countable set of times.
Almost surely, the path of `X` along `T` has a limit from the right and a limit from the left at all
times simultaneously. The space `E` is arbitrary: it need not be separable, nor have the
Radon–Nikodym property. This is not in contradiction with the failure of martingale convergence in
spaces without that property: the limits are taken at times `t` of the time set, and so concern the
martingale before some fixed time, where it is closed by an integrable random variable.

For real submartingales these limits come from Doob's upcrossing inequality, which has no analogue
in a Banach space. They are transferred to `E` with
`MeasureTheory.Martingale.exists_countable_ae_exists_tendsto_iff_forall_norm_sub`: since the paths
of `X` along `T` are almost surely relatively compact up to every time, their convergence can be
tested on the real submartingales `‖X - e‖`, for `e` in a countable subset of `E`.

## Main statements

* `MeasureTheory.Martingale.ae_forall_exists_tendsto_nhdsGT`,
  `MeasureTheory.Martingale.ae_forall_exists_tendsto_nhdsLT`: right and left limits at all times
  along a countable set of times.

## References

* C. Dellacherie, P.-A. Meyer, *Probabilities and potential B*, North-Holland, 1982, Chapter VI,
  for real martingales.
* G. Pisier, *Martingales in Banach spaces*, Cambridge University Press, 2016, Chapter 1, for the
  approximation of a Banach-valued martingale by martingales closed by simple functions, on which
  the relative compactness of the paths relies.

## Provenance

The reduction to the relative compactness of the paths and to the real submartingales `‖X - e‖`,
for `e` in a countable set, follows Rémy Degenne's
`BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModificationBanach.lean` in
[brownian-motion](https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5` (Apache 2.0, © 2026 Rémy Degenne), declarations
`right_limit_of_mem_vectorRegularitySet` and `left_limit_of_mem_vectorRegularitySet`. Its proofs are
not copied: the limits are deduced here from Tau Ceti's transfer theorem and its one-sided limits of
real submartingales, without the regularity events of that file, and the set of times need not have
a least element.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory.Martingale

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [LinearOrder ι] [TopologicalSpace ι] [OrderClosedTopology ι]
  {ℱ : Filtration ι mΩ} {X : ι → Ω → E} {T : Set ι}

/-- **Right limits of Banach-valued martingales.** Along any countable set of times, almost every
path of a martingale with values in a Banach space has a limit from the right at all times
simultaneously. -/
theorem ae_forall_exists_tendsto_nhdsGT (hX : Martingale X ℱ μ) (hT : T.Countable) :
    ∀ᵐ ω ∂μ, ∀ t, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 y) := by
  obtain ⟨D, hD, hlim⟩ := hX.exists_countable_ae_exists_tendsto_iff_forall_norm_sub hT
  have hnorm := (ae_ball_iff hD).2 fun e _ ↦
    (hX.sub (martingale_const ℱ μ e)).submartingale_norm.ae_forall_exists_tendsto_nhdsGT hT
  filter_upwards [hlim, hnorm] with ω hω hnω t
  obtain h | ⟨d, -, htd⟩ := (T ∩ Ioi t).eq_empty_or_nonempty
  · simp [h]
  · refine (hω d _ ?_).2 fun e he ↦ hnω e he t
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htd)]
      with s hs hsd using ⟨hs.1, hsd.le⟩

/-- **Left limits of Banach-valued martingales.** Along any countable set of times, almost every
path of a martingale with values in a Banach space has a limit from the left at all times
simultaneously. -/
theorem ae_forall_exists_tendsto_nhdsLT (hX : Martingale X ℱ μ) (hT : T.Countable) :
    ∀ᵐ ω ∂μ, ∀ t, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Iio t] t) (𝓝 y) := by
  obtain ⟨D, hD, hlim⟩ := hX.exists_countable_ae_exists_tendsto_iff_forall_norm_sub hT
  have hnorm := (ae_ball_iff hD).2 fun e _ ↦
    (hX.sub (martingale_const ℱ μ e)).submartingale_norm.ae_forall_exists_tendsto_nhdsLT hT
  filter_upwards [hlim, hnorm] with ω hω hnω t
  refine (hω t _ ?_).2 fun e he ↦ hnω e he t
  exact mem_of_superset self_mem_nhdsWithin (inter_subset_inter_right T Iio_subset_Iic_self)

end MeasureTheory.Martingale
