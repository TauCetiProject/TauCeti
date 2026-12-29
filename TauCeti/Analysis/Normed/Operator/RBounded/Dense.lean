/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import TauCeti.Probability.RandomSums.Bochner
import TauCeti.Probability.RandomSums.Norm.Semicontinuity

/-!
# Testing family bounds on dense sets

The finite tests for the bound `TauCeti.RBounded.familyBound ν p q S` of an operator family need
only be carried out for input vectors in a dense set
(`MeasureTheory.MemLp.familyBound_le_of_dense`). Here the coefficient law `ν` is a probability law
with a finite scalar moment of order `q ≥ 1`, and the output moment `p` is arbitrary.

For operators with values in a Bochner space `Lˢ(μ; Y)`, `1 ≤ s ≤ ∞`, this gives a criterion
that uses only almost everywhere convergence
(`MeasureTheory.MemLp.familyBound_Lp_le_of_ae_tendsto`): suppose that for every operator `G` of a
family `T` and every `x` in a dense set there are operators `F n ∈ S`, which may depend on `x`, with
`F n x → G x` almost everywhere. Then `T` has bound at most that of `S`. The moments `p` and `q` of
the random sums are unrelated to the exponent `s`, no scalar moment of order `p` is needed, and
neither norm convergence nor weak convergence of `F n x` is assumed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.b and the proof of 8.3.4, pp. 180–183 and 194–195.
-/

public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal

namespace TauCeti.RBounded

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {p q : ℝ≥0∞}

/-- A constant that passes every finite test with input vectors in a dense set bounds
`familyBound`, for a probability law with a finite scalar moment of order `q ≥ 1`. The output
moment is arbitrary. -/
theorem _root_.MeasureTheory.MemLp.familyBound_le_of_dense (hν : MemLp id q ν) (hq : 1 ≤ q)
    {S : Set (X →L[𝕜] Y)} {D : Set X} (hD : Dense D) {C : ℝ≥0∞}
    (h : ∀ (k : ℕ) (T : Fin k → X →L[𝕜] Y), (∀ i, T i ∈ S) → ∀ x : Fin k → X, (∀ i, x i ∈ D) →
      lawNorm ν p (fun i ↦ T i (x i)) ≤ C * lawNorm ν q x) :
    familyBound ν p q S ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  refine familyBound_le_of_forall fun k T hT x ↦ ?_
  -- The inputs passing the test form a closed set, by semicontinuity of the output norm.
  have hcl : IsClosed {x : Fin k → X |
      lawNorm ν p (fun i ↦ T i (x i)) ≤ C * lawNorm ν q x} :=
    (lowerSemicontinuous_lawNorm ν p).isClosed_epigraph.preimage
      ((by fun_prop : Continuous fun x : Fin k → X ↦ fun i ↦ T i (x i)).prodMk
        ((ENNReal.continuous_const_mul hC).comp (hν.continuous_lawNorm hq)))
  have hDk : Dense (univ.pi fun _ : Fin k ↦ D) := dense_pi univ fun _ _ ↦ hD
  exact hcl.closure_subset_iff.2
    (fun x (hx : x ∈ univ.pi fun _ ↦ D) ↦ h k T hT x fun i ↦ hx i (mem_univ i)) (hDk x)

/-- Let `S` and `T` be families of operators from `X` to `Lˢ(μ; Y)`, `1 ≤ s ≤ ∞`, and let `D` be
dense in `X`. If for every `G ∈ T` and every `x ∈ D` there are operators `F n ∈ S`, which may depend
on `x`, with `F n x → G x` almost everywhere, then the bound of `T` is at most that of `S`, for a
probability law with a finite scalar moment of order `q ≥ 1` and every output moment `p`. -/
theorem _root_.MeasureTheory.MemLp.familyBound_Lp_le_of_ae_tendsto {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {s : ℝ≥0∞} [Fact (1 ≤ s)] (hν : MemLp id q ν) (hq : 1 ≤ q)
    {S T : Set (X →L[𝕜] Lp Y s μ)} {D : Set X} (hD : Dense D)
    (h : ∀ G ∈ T, ∀ x ∈ D, ∃ F : ℕ → X →L[𝕜] Lp Y s μ, (∀ n, F n ∈ S) ∧
      ∀ᵐ t ∂μ, Tendsto (fun n ↦ F n x t) atTop (𝓝 (G x t))) :
    familyBound ν p q T ≤ familyBound ν p q S := by
  rcases eq_or_ne (familyBound ν p q S) ∞ with hS | hS
  · exact hS ▸ le_top
  refine hν.familyBound_le_of_dense hq hD fun k G hG x hx ↦ ?_
  choose F hF hlim using fun i ↦ h (G i) (hG i) (x i) (hx i)
  have hfatou : lawNorm ν p (fun i ↦ G i (x i)) ≤
      liminf (fun n ↦ lawNorm ν p fun i ↦ F i n (x i)) atTop := by
    simp only [lawNorm_def]
    exact eLpNorm_sum_smul_Lp_le_liminf_of_ae_tendsto (fun i ↦
      hν.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_eval (fun _ : Fin k ↦ ν) i)) hlim
  exact hfatou.trans (liminf_le_of_frequently_le' (.of_forall fun n ↦
    lawNorm_le_familyBound_mul hS (fun i ↦ hF i n) (hν.lawNorm_ne_top x)))

end TauCeti.RBounded
