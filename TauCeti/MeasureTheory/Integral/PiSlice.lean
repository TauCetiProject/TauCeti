/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Orthogonality by integrating out a block of coordinates

Split the coordinates of a finite product of probability measures into the block where a
predicate `p` holds and its complement (`MeasurableEquiv.piEquivPiSubtypeProd`). If `G` does not
depend on the coordinates in the block, and the integral of `F` over the block vanishes for almost
every value of the other coordinates, then `∫ F G = 0`. This is how the terms of a degenerate
kernel in a U-statistic are seen to be orthogonal.

## Main results

* `TauCeti.integral_mul_eq_zero_of_integral_piEquivPiSubtypeProd_symm_eq_zero`: the
  orthogonality statement.

The results are adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Asymptotics/UStatistics/Projection.lean`.
-/

public section

open MeasureTheory

namespace TauCeti

/-- If `G` does not depend on the coordinates where `p` holds, and the integral of `F` over these
coordinates vanishes for almost every value of the others, then `∫ F G = 0` under a finite
product of probability measures. -/
theorem integral_mul_eq_zero_of_integral_piEquivPiSubtypeProd_symm_eq_zero {ι : Type*}
    [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (p : ι → Prop) [DecidablePred p] (F G : (∀ i, α i) → ℝ)
    (hFG : Integrable (fun x ↦ F x * G x) (Measure.pi μ))
    (hGp : ∀ x y : ∀ i, α i, (∀ l, ¬ p l → x l = y l) → G x = G y)
    (hFp : ∀ᵐ w ∂(Measure.pi fun l : {l // ¬ p l} ↦ μ l),
      ∫ u, F ((MeasurableEquiv.piEquivPiSubtypeProd α p).symm (u, w))
        ∂(Measure.pi fun l : {l // p l} ↦ μ l) = 0) :
    ∫ x, F x * G x ∂(Measure.pi μ) = 0 := by
  set e := MeasurableEquiv.piEquivPiSubtypeProd α p
  have hes := (measurePreserving_piEquivPiSubtypeProd μ p).symm e
  rw [← hes.integral_comp' (fun x ↦ F x * G x),
    integral_prod_symm (fun z ↦ F (e.symm z) * G (e.symm z))
      (hes.integrable_comp_of_integrable hFG)]
  refine integral_eq_zero_of_ae ?_
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure (Measure.pi fun l : {l // p l} ↦ μ l)
  filter_upwards [hFp] with w hw
  have hGc (u : ∀ l : {l // p l}, α l) : G (e.symm (u, w)) = G (e.symm (a, w)) :=
    hGp _ _ fun l hl ↦ by simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hl]
  simp_rw [hGc]
  rw [integral_mul_const, hw, zero_mul]
  rfl

end TauCeti
