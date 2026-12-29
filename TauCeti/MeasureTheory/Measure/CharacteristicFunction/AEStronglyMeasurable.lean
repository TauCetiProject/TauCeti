/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Almost everywhere strong measurability from the characteristic function

For a random vector `Y` in a separable real inner product space, the integral of `exp (i ⟪Y, u⟫)` is
the characteristic function of its law at `u`. The integral is defined for any function `Y`, and it
is zero by convention if the exponential is not integrable. So if it is not zero for enough vectors
`u` near zero, then `Y` is almost everywhere strongly measurable. In this way a hypothesis on these
integrals need not be accompanied by one on the measurability of `Y`.

## Main results

* `MeasureTheory.aestronglyMeasurable_of_frequently_integral_cexp_inner_ne_zero`: a function
  `Y` into a separable real inner product space is almost everywhere strongly measurable if for
  every vector `v` the integral of `exp (i ⟪Y, r • v⟫)` is not zero for some `r ≠ 0` arbitrarily
  close to zero.
-/

public section

namespace MeasureTheory

/-- A function `Y` into a separable real inner product space is almost everywhere strongly
measurable if for every vector `v` there are `r ≠ 0` arbitrarily close to zero for which the
integral of `exp (i ⟪Y, r • v⟫)` is not zero. The hypothesis includes the integrability of these
exponentials, since the integral of a function which is not integrable is zero by convention. -/
theorem aestronglyMeasurable_of_frequently_integral_cexp_inner_ne_zero {Ω E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → E}
    (h : ∀ v : E, ∃ᶠ r : ℝ in nhdsWithin 0 {0}ᶜ,
      ∫ ω, Complex.exp (inner ℝ (Y ω) (r • v) * Complex.I) ∂P ≠ 0) :
    AEStronglyMeasurable Y P := by
  -- `⟪v, Y⟫` is the limit of the difference quotients of `sin (r ⟪v, Y⟫)` at `r = 0`, which are
  -- measurable along a sequence of `r` for which the exponentials are integrable
  refine (TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)).2 fun v ↦ ?_
  obtain ⟨r, hr, hr0⟩ := Filter.exists_seq_forall_of_frequently (h v)
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop (f := fun n ω ↦
    (r n)⁻¹ * (Complex.exp (inner ℝ (Y ω) (r n • v) * Complex.I)).im) (fun n ↦ ?_)
      (.of_forall fun ω ↦ ?_)
  · exact (Complex.continuous_im.comp_aestronglyMeasurable
      (Integrable.of_integral_ne_zero (hr0 n)).aestronglyMeasurable).const_mul _
  · have hd : HasDerivAt (fun x : ℝ ↦ Real.sin (x * inner ℝ v (Y ω))) (inner ℝ v (Y ω)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ v (Y ω))).sin
    simpa [slope_fun_def, Function.comp_def, Complex.exp_ofReal_mul_I_im, inner_smul_right,
      real_inner_comm, ← Complex.ofReal_mul] using hd.tendsto_slope.comp hr

end MeasureTheory
