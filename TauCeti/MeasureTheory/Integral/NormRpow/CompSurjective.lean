/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.Disintegration

/-!
# Powers of the norm of a surjective linear map

For a surjective linear map `A : E → E'` between finite-dimensional real spaces, the function
`y ↦ ‖A y‖ ^ r` is, for `r < 0`, singular along the kernel of `A`, a subspace of codimension
`dim E'`. This file shows that it can be integrable near a point of the kernel only for
`-dim E' < r`.

## Main declarations

* `MeasureTheory.IntegrableOn.neg_finrank_lt_of_norm_rpow_comp_surjective`: if `‖A y‖ ^ r` is
  integrable on a neighbourhood of a point of `ker A`, then `-dim E' < r`.
-/

public section

open scoped Topology

namespace MeasureTheory

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Nontrivial E']
  {μ : Measure E} [μ.IsAddHaarMeasure] {A : E →L[ℝ] E'}

/-- If `y ↦ ‖A y‖ ^ r` is integrable on a neighbourhood of a point of the kernel of a surjective
linear map `A` onto a nontrivial space `E'`, then `-dim E' < r`. -/
theorem IntegrableOn.neg_finrank_lt_of_norm_rpow_comp_surjective {r : ℝ} {s : Set E} {x : E}
    (hs : s ∈ 𝓝 x) (h : IntegrableOn ((fun y : E' => ‖y‖ ^ r) ∘ A) s μ)
    (hA : Function.Surjective A) (hx : A x = 0) : -(Module.finrank ℝ E' : ℝ) < r := by
  have : FiniteDimensional ℝ E' := Module.Finite.of_surjective (A : E →ₗ[ℝ] E') hA
  borelize E'
  obtain ⟨t, ht, hgt⟩ :=
    h.exists_mem_nhds_integrableOn_of_comp_surjective (ν := Measure.addHaar) hs hA
  rw [hx] at ht
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ht
  exact (TauCeti.integrableOn_norm_rpow_ball_iff hδ).1 (hgt.mono_set hball)

end MeasureTheory
