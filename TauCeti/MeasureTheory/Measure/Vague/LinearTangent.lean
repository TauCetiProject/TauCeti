/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent.Basic
public import TauCeti.MeasureTheory.Measure.Vague.Symmetries

/-!
# Tangent directions from symmetries of measures

Let measures on a locally compact space have a regular vague limit.
A family of functions can detect tangent directions of the connected stabilizer
of the limit by giving translations that frequently preserve the measures.
The approximating functions need only converge pointwise to a continuous linear map
and take eventually tangent values at each point.
-/

public section

open Set Filter Topology TauCeti Subgroup

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace MeasureTheory.HasVagueLimit

variable {G R X ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] {ρ : G →* Rˣ}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X]
  {μ : ι → Measure X} {l : Filter ι} {ν : Measure X} [ν.Regular]

/-- Suppose the representation induces the topology of the group. Let functions with
eventually tangent values converge pointwise to a continuous linear map `B`.
If the corresponding translations frequently preserve the measures, each `B z` is
tangent to the connected stabilizer of the vague limit. -/
theorem mem_linearTangent {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ι → E → R} {B : E →L[ℝ] R} (hv : HasVagueLimit μ l ν) (hρ : IsInducing ρ)
    (ht : ∀ w, Tendsto (fun i ↦ F i w) l (𝓝 (B w)))
    (hm : ∀ z, ∀ᶠ i in l, F i z ∈ linearTangent ρ ⊤)
    (hp : ∀ z, ∃ᶠ i in l, MeasurePreserving (linearExp ρ (F i z) • ·) (μ i) (μ i))
    (z : E) : B z ∈ linearTangent ρ (ν.connectedSMulStabilizer G) := by
  have := (hp 0).neBot
  have hb (w) : B w ∈ linearTangent ρ ⊤ :=
    (linearTangent ρ ⊤).isClosed_of_finiteDimensional.mem_of_tendsto
      (ht w) (hm w)
  let f (w) := linearExp ρ (B w)
  have hf : Continuous f := hρ.continuous_linearExp B.continuous hb
  have hfH (w) : f w ∈ ν.smulStabilizer G :=
    Measure.mem_smulStabilizer.mpr
      (hv.measurePreserving_smul (hρ.tendsto_linearExp (ht w) (hm w)) (hp w))
  -- The lift at zero can be a nontrivial element of the kernel.
  let u (w : E) := f w * (f 0)⁻¹
  have hu : Continuous u := hf.mul continuous_const
  have huH (w) : u w ∈ ν.smulStabilizer G :=
    (ν.smulStabilizer G).mul_mem (hfH w) ((ν.smulStabilizer G).inv_mem (hfH 0))
  apply mem_linearTangent_iff.mpr
  intro t
  rw [← map_smul, Measure.connectedSMulStabilizer_def]
  refine ⟨u (t • z), Subgroup.mem_ambientConnectedComponentOfOne_of_continuous hu huH
    (x₀ := 0) (mul_inv_cancel _) (t • z), ?_⟩
  dsimp only [u, f]
  rw [map_mul, map_inv, map_linearExp (hb (t • z)), map_linearExp (hb 0),
    map_zero, TauCeti.expUnit_zero, inv_one, mul_one]

end MeasureTheory.HasVagueLimit
