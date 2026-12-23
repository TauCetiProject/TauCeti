/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Tangent.Basic
public import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Topology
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
  -- Choose a dilation close to `C j` on the first `j + 1` test functions of the sequence `g`.
  have hex (j : ℕ) : ∃ s ∈ Ioo (0 : ℝ) (1 / (j + 1)), ∀ i ∈ Finset.range (j + 1),
      dist (∫ q, g i q ∂blowUp V x s) (∫ q, g i q ∂C j) < 1 / (j + 1) := by
    obtain ⟨-, r, hr, hlim⟩ := isVarifoldTangent_iff.1 (hC j)
    have hj : (0 : ℝ) < 1 / (j + 1) := by positivity
    obtain ⟨n, hn, hn'⟩ := ((hr.eventually (Ioo_mem_nhdsGT hj)).and
      ((Finset.eventually_all _).2 fun i _ ↦
        Metric.tendsto_nhds.1 (hlim.tendsto_integral (g i)) _ hj)).exists
    exact ⟨r n, hn, hn'⟩
  choose s hs hsC using hex
  have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hs₀ : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨squeeze_zero (fun j ↦ (hs j).1.le) (fun j ↦ (hs j).2.le) h₀, .of_forall fun j ↦ (hs j).1⟩
  -- These dilations converge along a subsequence, to a varifold tangent that agrees with `C₀`.
  obtain ⟨C', φ, hφ, hlim, hC'⟩ := exists_isVarifoldTangent hfin hs₀
  have := hC'.isFiniteMeasureOnCompacts
  suffices C' = C₀ from this ▸ hC'
  refine hg fun i ↦ tendsto_nhds_unique (hlim.tendsto_integral (g i)) ?_
  have hclose : Tendsto (fun j ↦ ∫ q, g i q ∂blowUp V x (s j)) atTop (𝓝 (∫ q, g i q ∂C₀)) :=
    (h.tendsto_integral (g i)).congr_dist ?_
  · exact hclose.comp hφ.tendsto_atTop
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ h₀
  filter_upwards [eventually_ge_atTop i] with j hj
  rw [dist_comm]
  exact (hsC j i (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).le

/-- **Compactness of varifold tangents along sequences.** At a point of finite upper density, every
sequence of varifold tangents of `V` has a subsequence that converges to a varifold tangent of
`V`. -/
theorem exists_subseq_varifoldTendsto_isVarifoldTangent
    (hfin : (weight V).upperDensity k x ≠ ∞) (hC : ∀ j, IsVarifoldTangent V x (C j)) :
    ∃ (C₀ : Measure ((⊤ : Opens E) × grassmannian ℝ E k)) (φ : ℕ → ℕ), StrictMono φ ∧
      VarifoldTendsto (C ∘ φ) C₀ ∧ IsVarifoldTangent V x C₀ := by
  obtain ⟨C₀, φ, hC₀, hφ, hφC, hlim⟩ := exists_subseq_varifoldTendsto C
    (S := {C | IsVarifoldTangent V x C}) (fun K hK ↦ by
      -- The masses over a ball are bounded by the upper density of `V`.
      obtain ⟨R, -, hKR⟩ := ((hK.image continuous_fst).image
        continuous_subtypeVal).isBounded.subset_ball_lt 0 0
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin
        (unitBallVolume_mul_ofReal_pow_ne_top k R)) (iSup₂_le fun C hC ↦ ?_)
      refine le_trans ?_ (hC.weight_ball_le R)
      rw [weight_apply measurableSet_ball]
      exact measure_mono fun q hq ↦ hKR (mem_image_of_mem _ (mem_image_of_mem _ hq)))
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
