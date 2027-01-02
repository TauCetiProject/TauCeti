/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.Arrays.Gram.Law
public import TauCeti.Probability.SherringtonKirkpatrick.Basic

/-!
# The overlap array of a mixed `p`-spin model

Given the disorder `ω`, draw infinitely many replicas `x 0, x 1, …` independently from the Gibbs
law. This file defines the law of the infinite array of their overlaps `R(x i, x j)`, averaged over
the disorder, as a measure `TauCeti.SherringtonKirkpatrick.overlapArrayLaw ξ κ ι` on `ℕ × ℕ → ℝ`.

The overlaps are the inner products of the normalized spin vectors `N^(-1/2) σ`
(`TauCeti.normalizedSpin`), so this is the Gram law `TauCeti.Probability.gramLaw` of the random
measure on `EuclideanSpace ℝ ι` which the Gibbs law induces on these vectors. Therefore the array is
jointly exchangeable and almost surely positive semidefinite. Its entries lie in `[-1, 1]`, and the
diagonal entries are `1` when there is at least one site. These are the properties used for the
limits of the array as the number of sites tends to infinity.

## Main definitions

* `TauCeti.SherringtonKirkpatrick.gibbsKernel`: the Gibbs law as a kernel from the disorder to the
  configurations.
* `TauCeti.SherringtonKirkpatrick.overlapArrayLaw ξ κ ι`: the law of the overlap array.

## Main results

* `TauCeti.SherringtonKirkpatrick.overlapArrayLaw_eq_map`: the law in terms of overlaps.
* `TauCeti.SherringtonKirkpatrick.jointlyExchangeable_overlapArrayLaw`,
  `TauCeti.SherringtonKirkpatrick.ae_posSemidef_overlapArrayLaw`,
  `TauCeti.SherringtonKirkpatrick.ae_abs_le_one_overlapArrayLaw` and
  `TauCeti.SherringtonKirkpatrick.ae_diag_eq_one_overlapArrayLaw`: the properties above.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Section 1.3, (1.74).
-/

noncomputable section

public section

open MeasureTheory ProbabilityTheory
open TauCeti.Probability

namespace TauCeti.SherringtonKirkpatrick

variable {ι : Type*} [Fintype ι]

/-- The Gibbs law as a kernel from the disorder to the configurations. -/
def gibbsKernel : Kernel (Disorder ι) (ι → Bool) where
  toFun := gibbsLaw
  measurable' := by
    simp only [funext gibbsLaw_def, exponent_def]
    exact (measurable_gibbs 1).comp (by fun_prop)

@[simp]
theorem gibbsKernel_apply (ω : Disorder ι) : gibbsKernel ω = gibbsLaw ω :=
  (rfl)

instance isMarkovKernel_gibbsKernel : IsMarkovKernel (gibbsKernel : Kernel (Disorder ι) _) :=
  ⟨fun ω ↦ by rw [gibbsKernel_apply]; infer_instance⟩

variable [DecidableEq ι] (ξ : Mixture) (κ : Measure ℝ)

/-- **The law of the overlap array.** Draw the disorder and, given the disorder, infinitely many
independent replicas `x 0, x 1, …` from the Gibbs law; then `overlapArrayLaw ξ κ ι` is the law of
the array of the overlaps `R(x i, x j)`, for a probability measure `κ`. It is defined as the Gram
law of the normalized spin vectors; see `TauCeti.SherringtonKirkpatrick.overlapArrayLaw_eq_map` for
the form with overlaps. -/
def overlapArrayLaw (ξ : Mixture) (κ : Measure ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Measure (ℕ × ℕ → ℝ) :=
  gramLaw (disorderLaw ξ κ ι) (gibbsKernel.map normalizedSpin)

theorem overlapArrayLaw_def :
    overlapArrayLaw ξ κ ι = gramLaw (disorderLaw ξ κ ι) (gibbsKernel.map normalizedSpin) :=
  (rfl)

/-- The overlap array is the array of the overlaps of independent replicas. -/
theorem overlapArrayLaw_eq_map :
    overlapArrayLaw ξ κ ι = (Kernel.infinitePi (fun _ : ℕ ↦ gibbsKernel) ∘ₘ disorderLaw ξ κ ι).map
      fun x p ↦ spinOverlap (x p.1) (x p.2) := by
  simp only [overlapArrayLaw_def, gramLaw_map _ _ (measurable_of_finite _), inner_normalizedSpin]

instance isProbabilityMeasure_overlapArrayLaw [IsProbabilityMeasure κ] :
    IsProbabilityMeasure (overlapArrayLaw ξ κ ι) := by
  have := Kernel.IsMarkovKernel.map (gibbsKernel (ι := ι)) (measurable_of_finite normalizedSpin)
  rw [overlapArrayLaw_def]
  infer_instance

/-- **The overlap array is jointly exchangeable.** -/
theorem jointlyExchangeable_overlapArrayLaw :
    JointlyExchangeable (overlapArrayLaw ξ κ ι) fun p r ↦ r p :=
  jointlyExchangeable_gramLaw _ _

/-- **The overlap array is almost surely positive semidefinite.** -/
theorem ae_posSemidef_overlapArrayLaw :
    ∀ᵐ r ∂overlapArrayLaw ξ κ ι, (Matrix.of fun i j ↦ r (i, j)).PosSemidef :=
  ae_posSemidef_gramLaw _ _

omit [DecidableEq ι] in
private theorem measurable_spinOverlap_array :
    Measurable fun (x : ℕ → ι → Bool) (p : ℕ × ℕ) ↦ spinOverlap (x p.1) (x p.2) :=
  .of_eval fun p ↦ (measurable_of_finite fun z : (ι → Bool) × (ι → Bool) ↦ spinOverlap z.1 z.2).comp
    (by fun_prop : Measurable fun x : ℕ → ι → Bool ↦ (x p.1, x p.2))

/-- The entries of the overlap array are almost surely at most `1` in absolute value. -/
theorem ae_abs_le_one_overlapArrayLaw : ∀ᵐ r ∂overlapArrayLaw ξ κ ι, ∀ p, |r p| ≤ 1 := by
  rw [overlapArrayLaw_eq_map, ae_map_iff measurable_spinOverlap_array.aemeasurable
    (by measurability)]
  exact .of_forall fun x p ↦ abs_spinOverlap_le_one _ _

/-- If there is at least one site, the diagonal entries of the overlap array are almost surely
`1`. -/
theorem ae_diag_eq_one_overlapArrayLaw [Nonempty ι] :
    ∀ᵐ r ∂overlapArrayLaw ξ κ ι, ∀ i, r (i, i) = 1 := by
  rw [overlapArrayLaw_eq_map, ae_map_iff measurable_spinOverlap_array.aemeasurable
    (by measurability)]
  exact .of_forall fun x i ↦ spinOverlap_self _

end TauCeti.SherringtonKirkpatrick
