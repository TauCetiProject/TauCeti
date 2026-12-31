/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.Comap
import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.Topology.Compactification.StoneCech

/-!
# The Riesz–Markov–Kakutani theorem for tight functionals on `E →ᵇ ℝ`

On a Tychonoff (`T35Space`) space `E`, a positive linear functional `L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ` that is
tight — meaning that for every `ε > 0` there is a compact set `K ⊆ E` such that `L f ≤ ε` whenever
`0 ≤ f ≤ 1` vanishes on `K` — is represented by integration against a finite, regular, tight
Borel measure `μ` on `E` (`LinearMap.exists_isTightMeasureSet_integral_eq`).

The proof passes to the Stone–Čech compactification. Restriction along `stoneCechUnit` turns `L`
into a positive linear functional on `C(StoneCech E, ℝ)`, which the compact Riesz–Markov–Kakutani
theorem (`LinearMap.exists_regular_integral_eq`) represents by a regular measure `m`. By tightness
the image of `E` has full measure for `m`, so `m` is the pushforward of its pullback `μ` to `E`, and
`μ` inherits inner regularity. Every bounded continuous function on `E` extends to `StoneCech E`,
so `μ` represents `L`.

## Main results

* `LinearMap.exists_isTightMeasureSet_integral_eq`: a tight positive linear functional on
  `E →ᵇ ℝ` is integration against a finite, regular, tight Borel measure on `E`.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, §1.3, proof of Theorem 1.3.9.
* D. H. Fremlin, *Measure Theory*, Vol. 4, §436.
-/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace LinearMap

variable {E : Type*} [TopologicalSpace E]

/-- A tight positive linear functional on `E →ᵇ ℝ` is represented on the functions that extend to
`StoneCech E` by a regular measure on `StoneCech E` for which the image of `E` has full measure. -/
private theorem exists_regular_stoneCech_integral_eq [MeasurableSpace (StoneCech E)]
    [BorelSpace (StoneCech E)] (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ) (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f)
    (htight : ∀ ε > 0, ∃ K : Set E, IsCompact K ∧
      ∀ f : E →ᵇ ℝ, 0 ≤ f → (∀ x, f x ≤ 1) → (∀ x ∈ K, f x = 0) → L f ≤ ε) :
    ∃ m : Measure (StoneCech E), m.Regular ∧
      (∀ᵐ y ∂m, y ∈ Set.range (stoneCechUnit : E → StoneCech E)) ∧
      ∀ (h : C(StoneCech E, ℝ)) (f : E →ᵇ ℝ), (∀ x, h (stoneCechUnit x) = f x) →
        ∫ y, h y ∂m = L f := by
  let restr : C(StoneCech E, ℝ) →ₗ[ℝ] E →ᵇ ℝ :=
    (BoundedContinuousFunction.compContinuousCLM ℝ ℝ
      ⟨stoneCechUnit, continuous_stoneCechUnit⟩).toLinearMap ∘ₗ
      (ContinuousMap.linearIsometryBoundedOfCompact (StoneCech E) ℝ ℝ).toLinearEquiv.toLinearMap
  have hrestr (h : C(StoneCech E, ℝ)) (x : E) : restr h x = h (stoneCechUnit x) := by simp [restr]
  obtain ⟨m, hm, hmL⟩ := exists_regular_integral_eq (L ∘ₗ restr) fun h hh ↦
    hpos _ fun x ↦ (hh (stoneCechUnit x)).trans_eq (hrestr h x).symm
  refine ⟨m, hm, ?_, fun h f hf ↦ ?_⟩
  · refine mem_ae_iff.2 (le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le)
    rw [zero_add]
    obtain ⟨K, hK, hKL⟩ := htight ε hε
    have hK' : IsClosed (stoneCechUnit '' K) := (hK.image continuous_stoneCechUnit).isClosed
    refine (measure_mono (compl_subset_compl.2 (image_subset_range _ K))).trans ?_
    rw [hK'.isOpen_compl.measure_eq_iSup_isCompact]
    refine iSup₂_le fun F hFK ↦ iSup_le fun hF ↦ ?_
    -- A Urysohn function vanishing on the image of `K` and equal to `1` on `F` bounds `m F`.
    obtain ⟨h, hhK, hhF, hh⟩ := exists_continuous_zero_one_of_isClosed hK' hF.isClosed
      (subset_compl_iff_disjoint_left.1 hFK)
    have hle : L (restr h) ≤ ε := hKL _ (fun x ↦ (hh _).1.trans_eq (hrestr h x).symm)
      (fun x ↦ (hrestr h x).trans_le (hh _).2)
      fun x hx ↦ (hrestr h x).trans (hhK (mem_image_of_mem _ hx))
    have hF_le : m.real F ≤ ε := by
      rw [← integral_indicator_one hF.measurableSet]
      exact (integral_mono ((integrable_const 1).indicator hF.measurableSet)
        (h.continuous.integrable_of_hasCompactSupport (.of_compactSpace h))
        (indicator_le' (fun y hy ↦ (hhF hy).ge) fun y _ ↦ (hh y).1)).trans
        ((hmL h).trans_le hle)
    rw [← ofReal_measureReal]
    exact (ENNReal.ofReal_le_ofReal hF_le).trans_eq ENNReal.ofReal_coe_nnreal
  · rw [hmL, comp_apply]
    exact congrArg L (BoundedContinuousFunction.ext fun x ↦ (hrestr h x).trans (hf x))

/-- **Riesz–Markov–Kakutani theorem for tight positive linear functionals on `E →ᵇ ℝ`.**
On a Tychonoff (`T35Space`) space `E`, every positive linear functional `L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ`
that is tight — for every `ε > 0`, there is a compact set `K ⊆ E` such that `L f ≤ ε` whenever
`0 ≤ f ≤ 1` vanishes on `K` — is represented by integration against a finite, regular, tight Borel
measure on `E`. -/
theorem exists_isTightMeasureSet_integral_eq [T35Space E] [MeasurableSpace E] [BorelSpace E]
    (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ) (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f)
    (htight : ∀ ε > 0, ∃ K : Set E, IsCompact K ∧
      ∀ f : E →ᵇ ℝ, 0 ≤ f → (∀ x, f x ≤ 1) → (∀ x ∈ K, f x = 0) → L f ≤ ε) :
    ∃ μ : Measure E, IsFiniteMeasure μ ∧ μ.Regular ∧ IsTightMeasureSet {μ} ∧
      ∀ f : E →ᵇ ℝ, ∫ x, f x ∂μ = L f := by
  borelize (StoneCech E)
  obtain ⟨m, hm, hrange, hmL⟩ := exists_regular_stoneCech_integral_eq L hpos htight
  have hu : Topology.IsEmbedding (stoneCechUnit : E → StoneCech E) := isEmbedding_stoneCechUnit
  let μ : Measure E := m.comap stoneCechUnit
  have hmap : μ.map stoneCechUnit = m := by
    refine Measure.map_comap_of_ae_mem_range ?_ hu.injective hrange
    rw [BorelSpace.measurable_eq (X := E), hu.isInducing.comap_borel]
  have hfin : IsFiniteMeasure μ := by
    rw [← Measure.isFiniteMeasure_map_iff continuous_stoneCechUnit.aemeasurable, hmap]
    infer_instance
  have : (μ.map stoneCechUnit).InnerRegular := by rw [hmap]; infer_instance
  have : μ.InnerRegular := .of_map_of_isInducing hu.isInducing (by rwa [hmap])
  refine ⟨μ, hfin, inferInstance, isTightMeasureSet_singleton_of_innerRegular, fun f ↦ ?_⟩
  obtain ⟨g, hg⟩ := f.exists_stoneCech_extension
  rw [← hmL g f hg, ← hmap, integral_map continuous_stoneCechUnit.aemeasurable
    g.continuous.aestronglyMeasurable]
  simp only [hg]

end LinearMap
