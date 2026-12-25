/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Matrix
public import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# The conditional-difference operator on finite Lᵖ spaces

For a finite discrete probability space, the conditional-difference operator sends a terminal
function to its initial conditional expectation and subsequent conditional differences, with
counting measure on the finite time index. Its matrix is independent of the Banach fibre and
of the exponent. The same construction works for any finite measure, including null atoms.
The matrices are `TauCeti.diffCoeff`, with representation theorem
`TauCeti.ae_sum_diffCoeff_smul_eq`.

`TauCeti.finiteCondDiffLp` bundles this operator as a continuous linear map. The construction
using singleton averages and indicators permits the same operator to act on both endpoints
of a Bochner couple.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5, pp. 238–244.
-/

public noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {K E : Type*} [MeasurableSpace K] [DiscreteMeasurableSpace K] [Fintype K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (ν : Measure K) [IsFiniteMeasure ν]
  (F : Filtration ℕ ‹MeasurableSpace K›) (n : ℕ)

/-- The conditional-difference operator up to time `n`, from `Lᵖ(ν; E)` to
`Lᵖ(ν ⊗ count; E)`. It includes `E₀` as coordinate zero. -/
def finiteCondDiffLp : Lp E p ν →L[𝕜] Lp E p (ν.prod (Measure.count : Measure (Fin (n + 1)))) :=
  ∑ z : K × Fin (n + 1),
    (indicatorConstLpL 𝕜 p (measurableSet_singleton z) (measure_ne_top _ _)).comp
      (∑ y : K, diffCoeff ν F z.2 z.1 y • Set.setAverageLp {y} (measure_lt_top ν {y}))

/-- The singleton-average formula for the finite conditional-difference operator. -/
theorem finiteCondDiffLp_apply (f : Lp E p ν) :
    finiteCondDiffLp 𝕜 p ν F n f = ∑ z : K × Fin (n + 1),
      indicatorConstLp p (measurableSet_singleton z) (measure_ne_top _ _)
        (∑ y : K, diffCoeff ν F z.2 z.1 y • ⨍ x in ({y} : Set K), f x ∂ν) := by
  simp only [finiteCondDiffLp, sum_apply,
    ContinuousLinearMap.comp_apply, smul_apply,
    Set.setAverageLp_apply, indicatorConstLpL_apply]

/-- A representative of the finite conditional-difference operator consists of the
conditional differences of its input, including its initial conditional expectation. -/
theorem coeFn_finiteCondDiffLp (f : Lp E p ν) :
    finiteCondDiffLp 𝕜 p ν F n f =ᵐ[ν.prod Measure.count]
      fun z : K × Fin (n + 1) ↦ condDiff ν F f z.2 z.1 := by
  classical
  let u : K → E := fun y ↦ ⨍ x in ({y} : Set K), f x ∂ν
  have hu : u =ᵐ[ν] f := by
    apply ae_iff_of_countable.2
    intro y hy
    dsimp only [u]
    rw [setAverage_congr_fun (measurableSet_singleton y)
      (.of_forall fun x hx ↦ congrArg f (Set.mem_singleton_iff.mp hx)),
      setAverage_const hy (measure_ne_top _ _)]
  have hdiff : ∀ j, condDiff ν F u j =ᵐ[ν] condDiff ν F f j := by
    intro j
    filter_upwards [condExp_congr_ae (m := F j) hu,
      condExp_congr_ae (m := F (j - 1)) hu] with x hx hy
    simp only [condDiff_def, hx, hy]
  rw [finiteCondDiffLp_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum univ fun z : K × Fin (n + 1) ↦
      indicatorConstLp p (measurableSet_singleton z) (measure_ne_top _ _)
        (∑ y, diffCoeff ν F z.2 z.1 y • u y),
    ae_all_iff.2 fun z : K × Fin (n + 1) ↦
      (indicatorConstLp_coeFn (p := p) (μ := ν.prod Measure.count)
        (hs := measurableSet_singleton z) (hμs := measure_ne_top _ _)
        (c := ∑ y, diffCoeff ν F z.2 z.1 y • u y)),
    Measure.quasiMeasurePreserving_fst.ae (ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) fun _ ↦ u),
    Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.2 hdiff)] with z hz hi hm hd
  rw [hz]
  simp only [hi, Set.indicator_apply, Set.mem_singleton_iff,
    Finset.sum_ite_eq, mem_univ, ite_true]
  exact (hm z.2).trans (hd z.2)

end TauCeti
