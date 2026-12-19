/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.Distributions.Steinhaus.Moment
import TauCeti.Probability.Independence.Sign

/-!
# The second-moment law norm in an inner product space

For a sign-symmetric probability law supported on the scalar unit sphere, the norm
`MeasureTheory.Measure.lawNorm` at moment two equals the counting ℓ² norm of the coefficients.
This applies to both real signs and uniform complex phases, and does not require completeness.
It identifies the synthesis norm used in Hilbert-space type and cotype tests.

The proof uses the sign-invariant orthogonality identity
`TauCeti.eLpNorm_sum_smul_two_eq_of_map_units_smul_eq`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 54–56.
-/

public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory.Measure

/-- In a real or complex inner product space, the second-moment norm for independent
sign-symmetric unit coefficients is the counting ℓ² norm. -/
@[simp]
theorem lawNorm_two_eq_norm_toLp {𝕜 E ι : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (ν : Measure 𝕜) [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (x : ι → E) :
    lawNorm ν 2 x = ENNReal.ofReal ‖WithLp.toLp 2 x‖ := by
  classical
  let μ := Measure.pi fun _ : ι ↦ ν
  have hr (i : ι) : AEMeasurable (fun z : ι → 𝕜 ↦ z i) μ :=
    (measurable_pi_apply i).aemeasurable
  have hind : iIndepFun (fun i (z : ι → 𝕜) ↦ z i) μ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  have hsign (ε : ι → ℤˣ) :
      μ.map (fun z i ↦ ε i • z i) = μ.map (fun z i ↦ z i) := by
    apply hind.map_units_smul_eq hr
    intro i _
    have hmap : μ.map (fun z : ι → 𝕜 ↦ z i) = ν :=
      (measurePreserving_eval (fun _ : ι ↦ ν) i).map_eq
    rw [hmap]
    infer_instance
  have hunit : ∀ᵐ z ∂μ, ∀ i, ‖z i‖ = 1 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : ι ↦ ν) i).quasiMeasurePreserving.ae hν
  rw [lawNorm_def, TauCeti.eLpNorm_sum_smul_two_eq_of_map_units_smul_eq hr hsign hunit,
    PiLp.norm_eq_of_L2]

end MeasureTheory.Measure
