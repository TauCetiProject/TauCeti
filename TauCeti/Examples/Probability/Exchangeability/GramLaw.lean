/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.Arrays.Gram.Law

/-!
# Two Gram laws

The Gram law of a point mass at `v` is the point mass at the constant array `‖v‖ ^ 2`, off the
diagonal as on it. If a random measure is carried by an orthonormal sequence `e`, then the entry at
`(i, j)` of its Gram array is the indicator that the samples `i` and `j` are equal.

These are the checks of Section 3.1 of the roadmap on the Sherrington–Kirkpatrick model.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped InnerProductSpace

namespace TauCeti.Examples.GramLaw

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H] (P : Measure Ω)

/-- The Gram law of the point mass at `v`. -/
theorem gramLaw_const_dirac [IsProbabilityMeasure P] (v : H) :
    gramLaw P (Kernel.const Ω (Measure.dirac v)) = Measure.dirac fun _ ↦ ‖v‖ ^ 2 := by
  have h : Measurable fun (x : ℕ → H) (p : ℕ × ℕ) ↦ ⟪x p.1, x p.2⟫_ℝ := by fun_prop
  simp only [gramLaw_eq_bind_map, Kernel.const_apply, Measure.infinitePi_dirac,
    Measure.map_dirac' h, Measure.bind_const, measure_univ, one_smul, real_inner_self_eq_norm_sq]

/-- The Gram law of a random measure which gives the mass `K ω {k}` to the vector `e k` of an
orthonormal sequence. -/
theorem gramLaw_map_orthonormal {e : ℕ → H} (he : Orthonormal ℝ e) (K : Kernel Ω ℕ) :
    gramLaw P (K.map e) = (Kernel.infinitePi (fun _ : ℕ ↦ K) ∘ₘ P).map
      fun k p ↦ if k p.1 = k p.2 then (1 : ℝ) else 0 := by
  simp only [gramLaw_map P K (measurable_of_countable e), orthonormal_iff_ite.1 he]

end TauCeti.Examples.GramLaw
