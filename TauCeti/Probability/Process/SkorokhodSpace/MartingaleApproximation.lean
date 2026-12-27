/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Probability.Process.MartingaleApproximation
public import TauCeti.Probability.Process.SkorokhodSpace.Map.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Tight
import TauCeti.Probability.Process.SkorokhodSpace.Aldous

/-!
# Tightness through martingale approximations

Let `X i` be random càdlàg paths in a topological space `E`, on probability spaces which may depend
on `i` and adapted to filtrations `F i`, and let `f : E → ℝ` be bounded and continuous. If `f` and
`f ^ 2` are uniform limits of bounded continuous functions `g` for which the real processes
`g (X i)` are martingale approximable along the cofinite filter
(`TauCeti.IsMartingaleApproximable`), then the laws of the real paths `f (X i)` are tight for the J1
topology (`TauCeti.Cadlag.isTightMeasureSet_map_of_isMartingaleApproximable`). In particular this
holds for every `f` in an algebra of bounded continuous functions all of which are such uniform
limits, which is the real-valued case of the theorem of Ethier and Kurtz. They also prove joint
tightness of the paths `(f_1, …, f_k) (X i)`, for `1 ≤ k ≤ ∞` and `f_1, f_2, …` in the algebra,
which is not covered here. The conclusion concerns each process `f (X i)`, not the paths `X i`
themselves, which may fail to be tight.

For a sequence, the cofinite filter is `atTop`, and the approximation and the bound on the drifts
are conditions on upper limits (`TauCeti.isMartingaleApproximable_iff_limsup`). They follow from the
conditions with suprema over the family, which are martingale approximability along `⊤`
(`TauCeti.IsMartingaleApproximable.mono`). For a finite family the cofinite filter is `⊥`, and the
hypotheses always hold.

The proof verifies Aldous's criterion, whose condition on the increments is
`TauCeti.IsMartingaleApproximable.exists_eventually_measure_le_dist_le`. Neither the filtrations nor
the approximating processes need any regularity in time.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Theorem 9.4 and Remark 9.5(b).
* D. Aldous, *Stopping times and tightness*, Ann. Probab. 6 (1978), 335–340.
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal

namespace TauCeti.Cadlag

variable {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {F : ∀ i, Filtration ℝ≥0 (m i)}
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω i → Cadlag E}

/-- **Tightness through martingale approximations** (the real-valued case of Ethier and Kurtz,
Chapter 3, Theorem 9.4, with Remark 9.5(b)). Let `X i` be random càdlàg paths in `E`, on probability
spaces which may depend on `i` and adapted to filtrations `F i`. If a bounded continuous function
`f` and its square are both uniform limits of bounded continuous functions `g` for which the family
of processes `g (X i)` is martingale approximable along the cofinite filter, then the laws of the
paths `f (X i)` form a tight set for the J1 topology. -/
theorem isTightMeasureSet_map_of_isMartingaleApproximable
    (hX : ∀ i, Adapted (F i) fun t ω ↦ X i ω t) {f : E →ᵇ ℝ}
    (hf : f ∈ closure {g : E →ᵇ ℝ |
      IsMartingaleApproximable F μ (fun i t ω ↦ g (X i ω t)) cofinite})
    (hf2 : f ^ 2 ∈ closure {g : E →ᵇ ℝ |
      IsMartingaleApproximable F μ (fun i t ω ↦ g (X i ω t)) cofinite}) :
    IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ map f (X i ω)) := by
  have happrox {f : E →ᵇ ℝ}
      (hf : f ∈ closure {g : E →ᵇ ℝ |
        IsMartingaleApproximable F μ (fun i t ω ↦ g (X i ω t)) cofinite}) :
      IsMartingaleApproximable F μ (fun i t ω ↦ f (X i ω t)) cofinite :=
    .of_forall_exists_dist_le fun ε hε ↦ by
      obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf ε hε
      exact ⟨_, hg, .of_forall fun i t ω ↦
        (BoundedContinuousFunction.dist_coe_le_dist _).trans hfg.le⟩
  have hfX (i : ι) (ω : Ω i) (t : ℝ≥0) : map f (X i ω) t = f (X i ω t) :=
    map_apply _ f.continuous t
  have hXf (i : ι) : Adapted (F i) fun t ω ↦ f (X i ω t) := fun t ↦
    f.continuous.measurable.comp (hX i t)
  have h2 : IsMartingaleApproximable F μ (fun i t ω ↦ f (X i ω t) ^ 2) cofinite := by
    simpa only [FunLike.coe_pow, Pi.pow_apply] using happrox hf2
  have hinc := (happrox hf).exists_eventually_measure_le_dist_le h2
    (fun i ↦ (hXf i).stronglyAdapted)
    (fun i ω ↦ (X i ω).isCadlag.isRightContinuous.continuous_comp f.continuous)
    (K := ‖f‖₊) fun i t ω ↦ f.norm_coe_le_norm _
  refine isTightMeasureSet_of_forall_exists_eventually_measure_le_dist_le (F := F)
    (X := fun i ω ↦ map f (X i ω)) (by simpa only [hfX] using hXf) dense_univ (fun t _ ↦ ?_)
    (by simpa only [hfX] using fun N _ hε _ ↦ hinc N hε)
  -- The values at time `t` are bounded by `‖f‖`.
  have hlt (x : E) : ¬‖f‖ + 1 < ‖f x‖ :=
    ((f.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)).not_gt
  simp only [hfX]
  refine IsBoundedInProbabilityAlong.isTightMeasureSet_range_map <|
    isBoundedInProbabilityAlong_iff.2 fun η hη ↦ ⟨‖f‖ + 1, by positivity, .of_forall fun i ↦ ?_⟩
  simp only [hlt, ofPred_false, measureReal_empty, hη.le]

end TauCeti.Cadlag
