/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Metric
import TauCeti.Dynamics.Circle.RotationNumber.UniformConvergence

/-!
# Continuity of the relabelling of phases

The invertible monotone lifts `f` of degree one circle maps act on the slicings of a pretriangulated
category by relabelling phases: the slice of `f • s` of phase `f φ` is the slice of `s` of phase
`φ`. For Bridgeland's generalised metric on slicings (`TauCeti.Slicing.instEMetricSpace`), `f • s`
depends continuously on `f` and `s` together. On the side of the lifts, convergence at every phase
is enough.

## Main result

* `TauCeti.Slicing.tendsto_smul`: if slicings `s i` converge to `t`, and invertible lifts `f i`
  converge to `g` at every phase, then `f i • s i` converges to `g • t`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  §6 and Lemma 8.2.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2` (MIT licence), folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Symmetry/`. For a fixed lift `f`,
  `exists_slicingDist_relabel_control` in `GLTilde/Action/Continuous.lean` is the uniform continuity
  of `s ↦ f • s`; `slicingDist_smul_le_of_displacement` in `GLTilde/Action/JointContinuous.lean`
  bounds the distance from `s` to `f • t` for `f` near `1`.
-/

public section

namespace TauCeti.Slicing

open CategoryTheory Limits Filter Topology

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Relabelling phases is continuous** in the lift and the slicing together: if the slicings
`s i` converge to `t`, and the invertible lifts `f i` converge to `g` at every phase, then the
slicings `f i • s i` converge to `g • t`. -/
theorem tendsto_smul {ι : Type*} {l : Filter ι} {f : ι → CircleDeg1Liftˣ} {g : CircleDeg1Liftˣ}
    {s : ι → Slicing C} {t : Slicing C} (hf : ∀ φ, Tendsto (fun i ↦ f i φ) l (𝓝 (g φ)))
    (hs : Tendsto s l (𝓝 t)) : Tendsto (fun i ↦ f i • s i) l (𝓝 (g • t)) := by
  have hg : Continuous g := by
    simpa only [CircleDeg1Lift.coe_toOrderIso] using (CircleDeg1Lift.toOrderIso g).continuous
  refine Metric.nhds_basis_closedEBall.tendsto_right_iff.2 fun ε hε ↦ ?_
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ, hδ, hgδ⟩ :=
    EMetric.uniformContinuous_iff.1 (CircleDeg1Lift.uniformContinuous_of_continuous hg) _ hε₂
  filter_upwards [hs (Metric.eball_mem_nhds t hδ), (EMetric.tendstoUniformly_iff.1
    (CircleDeg1Lift.tendstoUniformly_of_forall_tendsto hg hf)) _ hε₂] with i hsi hfi
  refine Metric.mem_closedEBall.2 (edist_smul_smul_le fun a b hab ↦ ?_)
  calc edist (f i a) (g b) ≤ edist (f i a) (g a) + edist (g a) (g b) := edist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 :=
      add_le_add (by rw [edist_comm]; exact (hfi a).le) (hgδ (hab.trans_lt hsi)).le
    _ = ε := ENNReal.add_halves ε

end TauCeti.Slicing
