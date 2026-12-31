/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness
public import TauCeti.Analysis.Sobolev.Wkp.IteratedGraph
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.ForwardDiff
import TauCeti.MeasureTheory.Function.LpSeminorm.Restrict

/-!
# Sobolev estimates for the modulus of smoothness

On a finite-dimensional real normed space with Haar measure, the `Lᵖ` modulus of order `r`
satisfies `ωᵣ(f, t)ₚ ≤ t^r ‖Dʳf‖ₚ` for `1 ≤ p ≤ ∞` and `t ≥ 0`. Only the highest derivative
enters the bound, with constant one.
This controls the smooth term when estimating the modulus of a sum of an `Lᵖ` function
and a Sobolev function in the real interpolation method.

The estimates for `TauCeti.MemWkp` use only diagonal evaluations of the multilinear
weak derivative. `TauCeti.modulusOfSmoothness_sobolevGraph_value_le` uses the highest field
of the Sobolev graph, in particular for complex-valued functions. For real-valued functions
on an inner product space, `TauCeti.Wkp.modulusOfSmoothness_value_le` uses the iterated
gradient of the scalar Sobolev space. The identification is isometric on the top fields
by `TauCeti.SobolevGraphStage.highest_sobolevGraphEquivWkp_symm`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Chapters 2 and 6.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal fwdDiff

namespace TauCeti

section NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {r : ℕ}
  {f : E → F} {D : E → E [×r]→L[ℝ] F}

/-- The order `r` difference of a Sobolev function is bounded by the `Lᵖ` seminorm of
any multilinear field giving the repeated weak derivative in the step direction. -/
theorem MemWkp.eLpNorm_fwdDiff_iter_le (hf : MemWkp r p ⊤ f μ) (hp : 1 ≤ p) {h : E}
    (hD : HasWeakIteratedLineDerivOn μ ⊤ f (fun x => D x (fun _ => h)) (fun _ : Fin r => h)) :
    eLpNorm (Δ_[h]^[r] f) p μ ≤ ‖h‖ₑ ^ r * eLpNorm D p μ := by
  have hlower (j : ℕ) (_ : 0 < j) (hj : j < r) :
      ∃ d, HasWeakIteratedLineDerivOn μ ⊤ f d (fun _ : Fin j => h) := by
    obtain ⟨d, _, hd⟩ := hf.exists_hasWeakIteratedLineDerivOn hj.le (fun _ => h)
    exact ⟨d, hd⟩
  have hdiff := hD.eLpNorm_fwdDiff_iter_smul_le hlower 1 hp
  simp only [one_smul, eNorm_one, one_pow, one_mul] at hdiff
  refine hdiff.trans ?_
  have hm := hD.locallyIntegrableOn_deriv.aestronglyMeasurable
  rw [Opens.coe_top, Measure.restrict_univ] at hm
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (ae_of_all _ fun x => ?_) p
  simpa [mul_comm] using (D x).le_opNorm (fun _ => h)

/-- **Sobolev bound for the modulus of smoothness.** If the diagonal of `D` gives the
repeated weak directional derivatives of `f`, then `ωᵣ(f, t)ₚ ≤ t^r ‖D‖ₚ` for `t ≥ 0`.
For negative radii the supremum is empty. -/
theorem MemWkp.modulusOfSmoothness_le (hf : MemWkp r p ⊤ f μ) (hp : 1 ≤ p)
    (hD : ∀ h : E, HasWeakIteratedLineDerivOn μ ⊤ f (fun x => D x (fun _ => h))
      (fun _ : Fin r => h)) (t : ℝ) :
    μ.modulusOfSmoothness p r f t ≤ ENNReal.ofReal t ^ r * eLpNorm D p μ := by
  refine Measure.modulusOfSmoothness_le_iff.mpr fun h hh =>
    (hf.eLpNorm_fwdDiff_iter_le hp (hD h)).trans ?_
  rw [← ofReal_norm]
  gcongr

/-- The highest weak derivative field of a Banach-valued Sobolev graph controls the
modulus of its value, including at the endpoints `p = 1` and `p = ∞`. -/
theorem modulusOfSmoothness_sobolevGraph_value_le [CompleteSpace F] [Fact (1 ≤ p)]
    (u : (sobolevGraph μ ⊤ p F r).Carrier) (t : ℝ) :
    μ.modulusOfSmoothness p r ((sobolevGraph μ ⊤ p F r).value u) t ≤
      ENNReal.ofReal t ^ r * ‖(sobolevGraph μ ⊤ p F r).highest u‖ₑ := by
  rw [Lp.eNorm_def, eLpNorm_restrict_coe_opens_top]
  exact (memWkp_sobolevGraph_value u).modulusOfSmoothness_le Fact.out
    (fun h => hasWeakIteratedLineDerivOn_sobolevGraph_highest u (fun _ => h)) t

/-- A Sobolev approximant controls the modulus by its error and its highest weak derivative.
The factor `2^r` applies only to the error. -/
theorem modulusOfSmoothness_le_mul_eLpNorm_sub_add_mul_eNorm_highest [CompleteSpace F]
    [Fact (1 ≤ p)] (f : E → F) (u : (sobolevGraph μ ⊤ p F r).Carrier) (t : ℝ) :
    μ.modulusOfSmoothness p r f t ≤
      2 ^ r * eLpNorm (f - ⇑((sobolevGraph μ ⊤ p F r).value u)) p μ +
        ENNReal.ofReal t ^ r * ‖(sobolevGraph μ ⊤ p F r).highest u‖ₑ := by
  let g : E → F := (sobolevGraph μ ⊤ p F r).value u
  have hp : min 1 p = 1 := min_eq_left Fact.out
  calc
    μ.modulusOfSmoothness p r f t ≤
        μ.modulusOfSmoothness p r (f - g) t + μ.modulusOfSmoothness p r g t := by
      simpa only [hp, ENNReal.toReal_one, ENNReal.rpow_one, sub_add_cancel] using
        Measure.modulusOfSmoothness_add_rpow_min_le (μ := μ) (p := p) (r := r) (f - g) g t
    _ ≤ _ := by
      refine add_le_add ?_ (modulusOfSmoothness_sobolevGraph_value_le u t)
      simpa only [hp, ENNReal.toReal_one, ENNReal.rpow_one] using
        Measure.modulusOfSmoothness_rpow_min_le_two_pow_mul (μ := μ) (p := p) (f - g) r t

end NormedSpace

namespace Wkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- The modulus of order `k + 1` of a real Sobolev function on the whole space is
bounded by the corresponding power of the radius times the norm of its highest gradient. -/
theorem modulusOfSmoothness_value_le (u : Wkp μ ⊤ p (k + 1)) (t : ℝ) :
    μ.modulusOfSmoothness p (k + 1) (value (k + 1) u) t ≤
      ENNReal.ofReal t ^ (k + 1) * ‖iteratedGradient k u‖ₑ := by
  have h := modulusOfSmoothness_sobolevGraph_value_le
    ((sobolevGraphEquivWkp μ ⊤ p (k + 1)).symm u) t
  rw [SobolevGraphStage.value_sobolevGraphEquivWkp_symm,
    SobolevGraphStage.highest_sobolevGraphEquivWkp_symm, ← ofReal_norm,
    ContinuousLinearMap.norm_compLp_of_isometry
      (IteratedGradient.toContinuousMultilinearMapₗᵢ E k).isometry, ofReal_norm] at h
  exact h

/-- **Sobolev estimate for forward differences** in terms of the top iterated gradient,
with constant one and no lower-order terms. -/
theorem eLpNorm_fwdDiff_iter_value_le (u : Wkp μ ⊤ p (k + 1)) (h : E) :
    eLpNorm (Δ_[h]^[k + 1] (value (k + 1) u)) p μ ≤ ‖h‖ₑ ^ (k + 1) * ‖iteratedGradient k u‖ₑ := by
  rw [← ofReal_norm]
  exact (Measure.eLpNorm_fwdDiff_iter_le_modulusOfSmoothness le_rfl).trans
    (u.modulusOfSmoothness_value_le ‖h‖)

end Wkp

end TauCeti
