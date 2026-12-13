/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Lp
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Filtration

/-!
# Mean oscillation along a shifted dyadic filtration

Let `μ` be an additive Haar measure on `ℝᵈ = ι → ℝ`, `f : ℝᵈ → F` and `0 < q`. Along the shifted
dyadic filtration with shift `a` (`TauCeti.shiftedDyadicFiltration`), write
`fₙ(x) = ⨍_{Q(n, x)} f dμ` for the average of `f` over the cube `Q(n, x)` of side `2⁻ⁿ` of the
grid containing `x`. For a locally integrable `f` this is the conditional expectation of `f` at
time `n` (`TauCeti.isRelativeCondExp_shiftedDyadicFiltration`).

Each cube of the grid agrees almost everywhere with an open sup-norm ball
(`TauCeti.shiftedDyadicCube_ae_eq_ball`), so the `q`-th order mean oscillation of `f` on it is at
most the `BMO^q` seminorm `‖f‖_{BMO^q}` (`TauCeti.bmoSeminormLp`). A set `A` measurable at time `n`
is a disjoint union of cubes of side `2⁻ⁿ`, on each of which `fₙ` is the average of `f`. Summing
over these cubes gives

`∫_A ‖f - fₙ‖ ^ q dμ ≤ ‖f‖_{BMO^q} ^ q μ(A)`

(`TauCeti.setLIntegral_enorm_sub_setAverage_shiftedDyadicCube_rpow_le_bmoSeminormLp_rpow_mul`),
with no measurability or integrability assumption on `f`. Dividing by `μ(A)`, every power mean
`(⨍_A ‖f - fₙ‖ ^ q dμ) ^ (1 / q)` is at most `‖f‖_{BMO^q}`
(`TauCeti.setLAverage_enorm_sub_setAverage_shiftedDyadicCube_rpow_rpow_inv_le_bmoSeminormLp`).
For a locally integrable `f` these power means, taken over all times `n` and all such `A`, define
the martingale `BMO^q` norm of `f` along the filtration, so that norm is at most the `BMO^q`
seminorm on cubes.

This bound and the regularity of the filtration for Haar measures
(`TauCeti.exists_shiftedDyadicFiltration_sub_one_superset_addHaar_le`) are the two inputs with
which the John–Nirenberg inequality for adapted sequences, applied to this filtration, compares
the `BMO^p` and `BMO^q` seminorms on cubes.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.2, pp. 196–199.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure (ι → ℝ)} [μ.IsAddHaarMeasure] {q : ℝ}

/-- **Dyadic cube averages oscillate by at most the `BMO^q` seminorm.** For `0 < q` and a set `A`
measurable at time `n` of a shifted dyadic filtration, the `q`-th power of the distance between `f`
and its average over the cube of side `2⁻ⁿ` containing the point integrates over `A` to at most
`‖f‖_{BMO^q} ^ q μ(A)`. -/
theorem setLIntegral_enorm_sub_setAverage_shiftedDyadicCube_rpow_le_bmoSeminormLp_rpow_mul
    (hq : 0 < q) (f : (ι → ℝ) → F) {a : ι → Fin 3} {n : ℤ} {A : Set (ι → ℝ)}
    (hA : MeasurableSet[shiftedDyadicFiltration a n] A) :
    ∫⁻ x in A, ‖f x - ⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ‖ₑ ^ q
      ∂μ ≤ bmoSeminormLp f q μ ^ q * μ A := by
  -- `A` is the disjoint union of the cubes of level `-n` that it meets.
  have hAU := biUnion_shiftedDyadicCube_image_shiftedDyadicIndex hA
  set T := shiftedDyadicIndex a (-n) '' A
  have hT : T.Countable := T.to_countable
  have hdisj : T.PairwiseDisjoint (shiftedDyadicCube a (-n)) :=
    fun _ _ _ _ h => disjoint_shiftedDyadicCube.2 h
  have hmeas : ∀ m ∈ T, MeasurableSet (shiftedDyadicCube a (-n) m) :=
    fun m _ => measurableSet_shiftedDyadicCube a _ m
  rw [← hAU, lintegral_biUnion hT hmeas hdisj, measure_biUnion hT hdisj hmeas,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun m => ?_
  -- On the cube at position `m`, the cube of level `-n` containing the point is that cube.
  rw [setLIntegral_congr_fun (measurableSet_shiftedDyadicCube a _ m) fun x hx => by
    rw [mem_shiftedDyadicCube.1 hx]]
  -- The cube agrees a.e. with a ball, so its mean oscillation is at most the `BMO^q` seminorm.
  rw [← measure_mul_setLAverage _ (measure_shiftedDyadicCube_ne_top a _ _), mul_comm]
  gcongr
  exact (ENNReal.rpow_inv_le_iff hq).1
    (setLAverage_enorm_sub_setAverage_rpow_rpow_inv_le_bmoSeminormLp_of_ae_eq_ball
      (shiftedDyadicCube_ae_eq_ball μ a _ _))

/-- **Dyadic cube averages oscillate by at most the `BMO^q` seminorm**, in power-mean form. For
`0 < q` and a set `A` measurable at time `n` of a shifted dyadic filtration, the power mean over
`A` of order `q` of the distance between `f` and its average over the cube of side `2⁻ⁿ`
containing the point is at most `‖f‖_{BMO^q}`. -/
theorem setLAverage_enorm_sub_setAverage_shiftedDyadicCube_rpow_rpow_inv_le_bmoSeminormLp
    (hq : 0 < q) (f : (ι → ℝ) → F) {a : ι → Fin 3} {n : ℤ} {A : Set (ι → ℝ)}
    (hA : MeasurableSet[shiftedDyadicFiltration a n] A) :
    (⨍⁻ x in A, ‖f x - ⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ‖ₑ ^ q
      ∂μ) ^ q⁻¹ ≤ bmoSeminormLp f q μ := by
  rw [ENNReal.rpow_inv_le_iff hq, setLAverage_eq]
  exact ENNReal.div_le_of_le_mul
    (setLIntegral_enorm_sub_setAverage_shiftedDyadicCube_rpow_le_bmoSeminormLp_rpow_mul hq f hA)

end TauCeti
