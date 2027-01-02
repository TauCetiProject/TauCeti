/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
public import TauCeti.Probability.Semimartingale.Basic
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Probability.Process.SimpleProcess.BoundedInProbability
import TauCeti.Probability.Process.SimpleProcess.Stieltjes

/-!
# Elementary integrals against semimartingales are bounded in probability

Let `X` be a semimartingale with values in a Hilbert space and `B` a continuous bilinear map into an
inner product space. For a finite measure, this file proves that, at every time `t`, the elementary
integrals `(V ●[B] X) t` of the simple processes `V` with `‖V‖ ≤ c` are bounded in probability,
uniformly in `V`: `X` is a good integrator in the sense of the Bichteler–Dellacherie theorem.

The local martingale part is handled by
`ProbabilityTheory.IsLocalMartingale.isBoundedInProbabilityAlong_integral`. For the part of finite
variation, the integrals are bounded path by path by `‖B‖ c` times its variation
(`TauCeti.SimpleProcess.norm_integral_apply_le_mul_variationProcess`). No usual conditions on the
filtration are needed.

## Main statements

* `TauCeti.IsSemimartingaleDecomposition.isBoundedInProbabilityAlong_integral`: the bound for a
  process with a semimartingale decomposition.
* `TauCeti.IsSemimartingale.isBoundedInProbabilityAlong_integral`: semimartingales are good
  integrators.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.
* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal NNReal Topology TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {X M A : ι → Ω → F}

namespace TauCeti

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] {𝓕 : Filtration ι mΩ}

/-- If `X = X ⊥ + M + A` is a semimartingale decomposition with values in a Hilbert space and `P` is
finite, then at every time `t` the elementary integrals `(V ●[B] X) t` of the simple processes `V`
bounded by `c` are bounded in probability, uniformly in `V`. -/
theorem IsSemimartingaleDecomposition.isBoundedInProbabilityAlong_integral [IsFiniteMeasure P]
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (B : E →L[ℝ] F →L[ℝ] G) (c : ℝ) (t : ι) :
    IsBoundedInProbabilityAlong (fun _ : {V : SimpleProcess E 𝓕 // ∀ s ω, ‖V s ω‖ ≤ c} ↦ P)
      (fun V ↦ (V.val ●[B] X) t) ⊤ := by
  have hA : IsBoundedInProbabilityAlong
      (fun _ : {V : SimpleProcess E 𝓕 // ∀ s ω, ‖V s ω‖ ≤ c} ↦ P) (fun V ↦ (V.val ●[B] A) t) ⊤ :=
    isBoundedInProbabilityAlong_of_ae_exists_forall_norm_le
      (fun V ↦ (V.val.aestronglyMeasurable_integral
        (fun s ↦ ((h.stronglyAdapted s).mono (𝓕.le s)).aestronglyMeasurable) t).norm.aemeasurable)
      (ae_of_all _ fun ω ↦ ⟨‖B‖ * c * variationProcess A ⊥ t ω, fun V ↦
        V.val.norm_integral_apply_le_mul_variationProcess B
          ((h.hasFiniteVariation.locallyBoundedVariationOn ω ⊥ t (Set.mem_univ _)
            (Set.mem_univ _)).mono (Set.subset_inter (Set.subset_univ _) subset_rfl))
          fun s _ ↦ V.property s ω⟩)
  have hXMA (V : SimpleProcess E 𝓕) : (V ●[B] X) = (V ●[B] M) + (V ●[B] A) := by
    rw [← V.integral_add_right, ← V.integral_sub_const_right X (X ⊥)]
    congr 1
    funext s ω
    rw [h.eq_add s ω, Pi.add_apply, Pi.add_apply]
    abel
  simp only [hXMA]
  exact (h.isLocalMartingale.isBoundedInProbabilityAlong_integral B c t).add hA

/-- **Semimartingales are good integrators.** Let `X` be a semimartingale with values in a Hilbert
space and let `P` be finite. For every continuous bilinear map `B` into an inner product space and
every time `t`, the elementary integrals `(V ●[B] X) t` of the simple processes `V` bounded by `c`
are bounded in probability, uniformly in `V`. -/
theorem IsSemimartingale.isBoundedInProbabilityAlong_integral [IsFiniteMeasure P]
    (hX : IsSemimartingale X 𝓕 P) (B : E →L[ℝ] F →L[ℝ] G) (c : ℝ) (t : ι) :
    IsBoundedInProbabilityAlong (fun _ : {V : SimpleProcess E 𝓕 // ∀ s ω, ‖V s ω‖ ≤ c} ↦ P)
      (fun V ↦ (V.val ●[B] X) t) ⊤ :=
  let ⟨_, _, h⟩ := hX.exists_isSemimartingaleDecomposition
  h.isBoundedInProbabilityAlong_integral B c t

end TauCeti
