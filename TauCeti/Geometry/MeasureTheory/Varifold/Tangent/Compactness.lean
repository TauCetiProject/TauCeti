/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Tangent.Basic
public import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Topology
import TauCeti.MeasureTheory.Integral.CompactlySupported
import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Compactness

/-!
# Compactness of the set of varifold tangents

Let `V` be a `k`-varifold on an open set `W` of a finite-dimensional real inner product space `E`,
and let `x` be a point at which the upper density `Θ^{*k}(‖V‖, x)` is finite. The set of varifold
tangents of `V` at `x` is nonempty and compact for varifold convergence, that is, in the vague
topology of measures on `E × G(E, k)` that are finite on compact sets.

## Main results

* `Euclidean.isVarifoldTangent_of_varifoldTendsto`: varifold limits of varifold tangents of `V` at
  `x` are varifold tangents of `V` at `x`.
* `Euclidean.exists_subseq_varifoldTendsto_isVarifoldTangent`: every sequence of varifold tangents
  has a subsequence converging to a varifold tangent.
* `Euclidean.nonempty_setOf_isVarifoldTangent`, `Euclidean.isCompact_setOf_isVarifoldTangent`: the
  set of varifold tangents is nonempty and compact in the vague topology.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §42.
-/

public section

open MeasureTheory Set TopologicalSpace Filter Topology Metric TauCeti
open scoped ENNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W : Opens E} {x : E}
  {V : Measure (W × grassmannian ℝ E k)}
  {C : ℕ → Measure ((⊤ : Opens E) × grassmannian ℝ E k)}
  {C₀ : Measure ((⊤ : Opens E) × grassmannian ℝ E k)}

/-- **Varifold limits of varifold tangents are varifold tangents**, at a point of finite upper
density. -/
theorem isVarifoldTangent_of_varifoldTendsto (hfin : (weight V).upperDensity k x ≠ ∞)
    (hC : ∀ j, IsVarifoldTangent V x (C j)) (h : VarifoldTendsto C C₀)
    [IsFiniteMeasureOnCompacts C₀] : IsVarifoldTangent V x C₀ := by
  obtain ⟨g, hg⟩ := exists_seq_compactlySupported_forall_integral_eq_imp_eq
    ((⊤ : Opens E) × grassmannian ℝ E k)
  -- Read varifolds through their integrals of the test functions `g`. A tangent is a cluster point
  -- of the dilations as the radius tends to `0`, and the set of cluster points is closed.
  let I (B : Measure ((⊤ : Opens E) × grassmannian ℝ E k)) (i : ℕ) : ℝ := ∫ q, g i q ∂B
  have hI {B : ℕ → Measure ((⊤ : Opens E) × grassmannian ℝ E k)}
      {B₀ : Measure ((⊤ : Opens E) × grassmannian ℝ E k)} (hB : VarifoldTendsto B B₀) :
      Tendsto (I ∘ B) atTop (𝓝 (I B₀)) :=
    tendsto_pi_nhds.2 fun i ↦ hB.tendsto_integral (g i)
  have hcluster (j : ℕ) : MapClusterPt (I (C j)) (𝓝[>] 0) fun s ↦ I (blowUp V x s) := by
    obtain ⟨-, r, hr, hlim⟩ := isVarifoldTangent_iff.1 (hC j)
    exact .of_comp hr (hI hlim).mapClusterPt
  have hcluster₀ : MapClusterPt (I C₀) (𝓝[>] 0) fun s ↦ I (blowUp V x s) :=
    isClosed_setOfPred_clusterPt.mem_of_tendsto (hI h) (.of_forall hcluster)
  -- Some dilations therefore converge to `C₀` on the test functions `g`. Along a subsequence they
  -- converge to a varifold tangent, which must be `C₀`.
  obtain ⟨s, hsC, hs⟩ := hcluster₀.exists_seq_tendsto
  obtain ⟨C', φ, hφ, hlim, hC'⟩ := exists_isVarifoldTangent hfin hs
  have := hC'.isFiniteMeasureOnCompacts
  have hC'₀ : I C' = I C₀ := tendsto_nhds_unique (hI hlim) (hsC.comp hφ.tendsto_atTop)
  exact hg (congrFun hC'₀) ▸ hC'

/-- **Compactness of varifold tangents along sequences.** At a point of finite upper density, every
sequence of varifold tangents of `V` has a subsequence that converges to a varifold tangent of
`V`. -/
theorem exists_subseq_varifoldTendsto_isVarifoldTangent
    (hfin : (weight V).upperDensity k x ≠ ∞) (hC : ∀ j, IsVarifoldTangent V x (C j)) :
    ∃ (C₀ : Measure ((⊤ : Opens E) × grassmannian ℝ E k)) (φ : ℕ → ℕ), StrictMono φ ∧
      VarifoldTendsto (C ∘ φ) C₀ ∧ IsVarifoldTangent V x C₀ := by
  obtain ⟨C₀, φ, hC₀, hφ, hφC, hlim⟩ := exists_subseq_varifoldTendsto C
    (S := {C | IsVarifoldTangent V x C})
    -- The masses of balls are bounded by the upper density of `V`.
    (fun K hK ↦ iSup_measure_ne_top_of_weight_ball_le
      (fun R ↦ ENNReal.mul_ne_top hfin (unitBallVolume_mul_ofReal_pow_ne_top k R))
      (fun C (hC : IsVarifoldTangent V x C) ↦ hC.weight_ball_le) hK)
    (Eventually.of_forall hC).frequently
  exact ⟨C₀, φ, hφ, hlim, isVarifoldTangent_of_varifoldTendsto hfin hφC hlim⟩

/-- **The set of varifold tangents is nonempty** at a point of finite upper density. -/
theorem nonempty_setOf_isVarifoldTangent (hfin : (weight V).upperDensity k x ≠ ∞) :
    {C : LocallyFiniteMeasure ((⊤ : Opens E) × grassmannian ℝ E k) |
      IsVarifoldTangent V x (C : Measure _)}.Nonempty := by
  obtain ⟨r, hr⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨C, -, -, -, hC⟩ := exists_isVarifoldTangent hfin hr
  have := hC.isFiniteMeasureOnCompacts
  exact ⟨.mk C, by simpa using hC⟩

/-- **The set of varifold tangents is compact** in the vague topology, at a point of finite upper
density. -/
theorem isCompact_setOf_isVarifoldTangent (hfin : (weight V).upperDensity k x ≠ ∞) :
    IsCompact {C : LocallyFiniteMeasure ((⊤ : Opens E) × grassmannian ℝ E k) |
      IsVarifoldTangent V x (C : Measure _)} := by
  refine LocallyFiniteMeasure.isCompact_of_isSeqCompact fun C hC ↦ ?_
  obtain ⟨C₀, φ, hφ, hlim, hC₀⟩ := exists_subseq_varifoldTendsto_isVarifoldTangent hfin hC
  have := hC₀.isFiniteMeasureOnCompacts
  exact ⟨.mk C₀, by simpa using hC₀, φ, hφ,
    LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ by
      simpa using hlim.tendsto_integral f⟩

end Euclidean
