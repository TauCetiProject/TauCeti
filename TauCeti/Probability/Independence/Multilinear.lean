/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Integral.Bochner.Multilinear

/-!
# Expectations of multilinear maps of independent random vectors

A continuous multilinear map applied to a finite independent family of integrable random
vectors is integrable. In Banach spaces its expectation is the map applied to the individual
expectations. This extends the bilinear expectation identity to arbitrary finite families,
including families whose coordinates take values in different spaces.

The proofs adapt Mathlib's `ProbabilityTheory.IndepFun.integrable_bilin`,
`ProbabilityTheory.IndepFun.integral_bilin` and
`ProbabilityTheory.IndepFun.integral_bilin_comp_comp`, replacing the bilinear
product-measure argument by its finite multilinear counterpart.

The statements allow almost everywhere strongly measurable random vectors in nonseparable
spaces. They use the joint product law and the multilinear Fubini formula
`ContinuousMultilinearMap.integral_pi`. Independence supplies probability normalization,
including for an empty family.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 2–8.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.iIndepFun

variable {Ω ι 𝕜 F : Type*} [MeasurableSpace Ω] [Finite ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
  [NormedAddCommGroup F] {P : Measure Ω} {X : ∀ i, Ω → E i}

/-- A continuous multilinear map of independent integrable random vectors is integrable.
Neither the coordinate spaces nor the target need to be complete or separable. -/
theorem integrable_multilinear [NontriviallyNormedField 𝕜]
    [∀ i, NormedSpace 𝕜 (E i)] [NormedSpace 𝕜 F]
    (hind : iIndepFun X P) (hX : ∀ i, Integrable (X i) P)
    (L : ContinuousMultilinearMap 𝕜 E F) :
    Integrable (fun ω ↦ L (fun i ↦ X i ω)) P := by
  let := Fintype.ofFinite ι
  have := hind.isProbabilityMeasure
  have hm (i : ι) := (hX i).aemeasurable
  have hi (i : ι) : Integrable id (P.map (X i)) :=
    (integrable_map_measure (hX i).aestronglyMeasurable.aestronglyMeasurable_id_map
      (hm i)).2 (hX i)
  have hL := L.integrable_pi hi
  rw [← hind.map_fun_eq_pi_map hm] at hL
  exact hL.comp_aemeasurable (.of_eval hm)

/-- The expectation of a continuous multilinear map of independent integrable random
vectors is the map applied to their expectations. -/
theorem integral_multilinear [RCLike 𝕜]
    [∀ i, NormedSpace 𝕜 (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [CompleteSpace F]
    (hind : iIndepFun X P) (hX : ∀ i, Integrable (X i) P)
    (L : ContinuousMultilinearMap 𝕜 E F) :
    ∫ ω, L (fun i ↦ X i ω) ∂P = L (fun i ↦ ∫ ω, X i ω ∂P) := by
  let := Fintype.ofFinite ι
  have := hind.isProbabilityMeasure
  have hm (i : ι) := (hX i).aemeasurable
  have hi (i : ι) : Integrable id (P.map (X i)) :=
    (integrable_map_measure (hX i).aestronglyMeasurable.aestronglyMeasurable_id_map
      (hm i)).2 (hX i)
  have hL := L.integrable_pi hi
  calc
    _ = ∫ x, L x ∂Measure.pi (fun i ↦ P.map (X i)) := by
      rw [← hind.map_fun_eq_pi_map hm] at hL ⊢
      exact (integral_map (.of_eval hm) hL.aestronglyMeasurable).symm
    _ = L (fun i ↦ ∫ x, id x ∂P.map (X i)) := L.integral_pi hi
    _ = _ := congrArg L (funext fun i ↦
      integral_map (hm i) (hi i).aestronglyMeasurable)

end ProbabilityTheory.iIndepFun
