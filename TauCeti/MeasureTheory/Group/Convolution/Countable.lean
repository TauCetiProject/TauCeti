/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Power

/-!
# Convolution of measures on a countable group

On a countable group `G` with measurable singletons a measure is determined by its masses at
points, and every measure is s-finite. The convolution `μ ∗ₘ ν`, the image of `μ ⊗ ν` under
multiplication, then has the familiar discrete formula

`(μ ∗ₘ ν) {g} = ∑' x, μ {x} * ν {x⁻¹ * g}`

(`MeasureTheory.Measure.mconv_apply_singleton`), with the finite-sum form for the real masses of
finite measures on a finite group (`MeasureTheory.Measure.measureReal_mconv_singleton`).

As a consequence, masses constant on conjugacy classes are preserved by convolution
(`MeasureTheory.Measure.mconv_apply_singleton_conj`) and hence by convolution powers
(`MeasureTheory.Measure.mconvolutionPower_apply_singleton_conj`). Such measures are the central
elements of the convolution algebra; the law of a random walk on a finite group driven by a measure
constant on conjugacy classes is analysed through the characters of the group for this reason.

## References

* L. Saloff-Coste, *Random walks on finite groups*, in H. Kesten (ed.), *Probability on discrete
  structures*, Encyclopaedia Math. Sci. 110, Springer, 2004, pp. 263–346: the convolution of
  probabilities on p. 266 and central measures on p. 325.

## Attribution

The names, statements and file path of `mconv_apply_singleton` and `measureReal_mconv_singleton`
follow the countable-group convolution formulas of the unmerged Tau Ceti pull request
https://github.com/TauCetiProject/TauCeti/pull/49467 (feat: add finite-group random walks and
convergence to the uniform law) by chrisflav. The proof of `measureReal_mconv_singleton` is adapted
from it; the proof of `mconv_apply_singleton` and the conjugation-invariance results were written
independently.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]

/-- On a countable group with measurable singletons, the mass of `{g}` under `μ ∗ₘ ν` is
`∑' x, μ {x} * ν {x⁻¹ * g}`. -/
@[to_additive /-- On a countable additive group with measurable singletons, the mass of `{g}` under
`μ ∗ ν` is `∑' x, μ {x} * ν {-x + g}`. -/]
theorem mconv_apply_singleton (μ ν : Measure G) (g : G) :
    (μ ∗ₘ ν) {g} = ∑' x, μ {x} * ν {x⁻¹ * g} := by
  rw [mconv, map_apply (by fun_prop) (measurableSet_singleton g),
    prod_apply (measurable_mul (measurableSet_singleton g)), lintegral_countable']
  refine tsum_congr fun x => ?_
  rw [mul_comm]
  congr 2
  ext y
  simp [eq_inv_mul_iff_mul_eq]

/-- If the masses of `μ` and `ν` at points are constant on conjugacy classes, so are those of
`μ ∗ₘ ν`. -/
@[to_additive /-- If the masses of `μ` and `ν` at points are invariant under conjugation
`g ↦ h + g + -h`, so are those of `μ ∗ ν`. -/]
theorem mconv_apply_singleton_conj {μ ν : Measure G} (hμ : ∀ g h, μ {h * g * h⁻¹} = μ {g})
    (hν : ∀ g h, ν {h * g * h⁻¹} = ν {g}) (g h : G) :
    (μ ∗ₘ ν) {h * g * h⁻¹} = (μ ∗ₘ ν) {g} := by
  rw [mconv_apply_singleton, mconv_apply_singleton, ← (MulAut.conj h).toEquiv.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, hμ]
  rw [← hν (x⁻¹ * g) h]
  congr 3
  group

/-- If the masses of `μ` at points are constant on conjugacy classes, so are those of every
convolution power of `μ`. -/
@[to_additive convolutionPower_apply_singleton_addConj /-- If the masses of `μ` at points are
invariant under conjugation `g ↦ h + g + -h`, so are those of every convolution power of `μ`. -/]
theorem mconvolutionPower_apply_singleton_conj {μ : Measure G}
    (hμ : ∀ g h, μ {h * g * h⁻¹} = μ {g}) (n : ℕ) (g h : G) :
    μ.mconvolutionPower n {h * g * h⁻¹} = μ.mconvolutionPower n {g} := by
  induction n generalizing g h with
  | zero =>
    classical
    simp only [mconvolutionPower_zero, dirac_apply, Set.indicator_apply, Set.mem_singleton_iff,
      eq_comm (a := (1 : G)), conj_eq_one_iff]
  | succ n ih => rw [mconvolutionPower_succ, mconv_apply_singleton_conj ih hμ g h]

variable [Fintype G]

/-- On a finite group with measurable singletons, the real mass of `{g}` under the convolution of
two finite measures is `∑_x μ(x) ν(x⁻¹ g)`. -/
@[to_additive /-- On a finite additive group with measurable singletons, the real mass of `{g}`
under the convolution of two finite measures is `∑_x μ(x) ν(-x + g)`. -/]
theorem measureReal_mconv_singleton (μ ν : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g : G) : (μ ∗ₘ ν).real {g} = ∑ x, μ.real {x} * ν.real {x⁻¹ * g} := by
  rw [measureReal_def, mconv_apply_singleton, tsum_fintype,
    ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp [measureReal_def]

end MeasureTheory.Measure
