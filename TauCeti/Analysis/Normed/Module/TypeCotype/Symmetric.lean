/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.Symmetry
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Type and cotype constants of field-symmetric coefficient laws

Let `ν` be a coefficient law on `𝕜` invariant under multiplication by every scalar of norm one,
and let `u` be a law of scalars of norm one, such as uniform signs over `ℝ` or uniform phases
over `ℂ`. Conditioning on the `ν`-coefficients writes each `ν`-random sum as an iterated norm
of `u`-random sums with rescaled vectors (`MeasureTheory.Measure.lawNorm_eq_eLpNorm_lawNorm_smul`).
Applying the `u`-type or `u`-cotype test to every rescaled tuple and integrating compares the
optimal constants at matching sequence exponent and moment `p`:

* `TauCeti.TypeCotype.typeAt_le_eLpNorm_mul_typeAt`: `τᵛ(p;p) ≤ ‖ξ‖ₚ τᵘ(p;p)`;
* `TauCeti.TypeCotype.eLpNorm_mul_cotypeAt_le_cotypeAt`: `‖ξ‖ₚ cᵛ(p;p) ≤ cᵘ(p;p)`,

at every length and uniformly (`TauCeti.TypeCotype.tau_le_eLpNorm_mul_tau`,
`TauCeti.TypeCotype.eLpNorm_mul_cot_le_cot`). Here `‖ξ‖ₚ = eLpNorm id p ν` is the `p`-th moment
of the coefficient law, and `1 ≤ p ≤ ∞`. Neither bound assumes a finite moment of `ν`. When
that moment is infinite and the `u`-cotype constant is finite, the cotype bound forces the
`ν`-cotype constant to vanish.
The scalar identity behind both is `MeasureTheory.eLpNorm_toLp_smul_pi`, which computes the
`Lᵖ` seminorm of the `ℓᵖ` norm of a tuple weighted by independent `ν`-coefficients.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.1.18, pp. 67–68.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {ν u : Measure 𝕜} [IsProbabilityMeasure ν] [IsProbabilityMeasure u] {p : ℝ≥0∞} {n : ℕ}

/-- The `u`-random norms of a tuple rescaled by scalar coefficients depend measurably on
those coefficients. -/
private theorem measurable_lawNorm_smul (x : ι → E) :
    Measurable fun z : ι → 𝕜 ↦ lawNorm u p (fun i ↦ z i • x i) := by
  have hg : Measurable fun zw : (ι → 𝕜) × (ι → 𝕜) ↦ ‖∑ i, zw.2 i • zw.1 i • x i‖ₑ :=
    (by fun_prop : Continuous fun zw : (ι → 𝕜) × (ι → 𝕜) ↦ ‖∑ i, zw.2 i • zw.1 i • x i‖ₑ).measurable
  convert hg.eLpNorm_prod_right (p := p) (ν := Measure.pi fun _ : ι ↦ u) using 1
  funext z
  rw [lawNorm_def, eLpNorm_eNorm _ (by fun_prop)]

/-- For a field-symmetric coefficient law `ν` and almost surely unimodular coefficients `u`,
the `ν`-type constant at sequence exponent and moment `p` is at most the `p`-th moment of `ν`
times the `u`-type constant, at each length. No moment of `ν` needs to be finite. -/
theorem typeAt_le_eLpNorm_mul_typeAt (hν : SymmetricLaw 𝕜 id ν) (hu : ∀ᵐ c ∂u, ‖c‖ = 1)
    (hp : 1 ≤ p) : typeAt E ν p p n ≤ eLpNorm id p ν * typeAt E u p p n := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  refine typeAt_le_iff.2 fun x ↦ ?_
  rw [ν.lawNorm_eq_eLpNorm_lawNorm_smul hν hu x]
  calc
    _ ≤ typeAt E u p p n *
        eLpNorm (fun z : Fin n → 𝕜 ↦ WithLp.toLp p fun i ↦ z i • x i) p
          (Measure.pi fun _ ↦ ν) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
        (measurable_lawNorm_smul x).aestronglyMeasurable (.of_forall fun z ↦ ?_)
      simpa only [eNorm_eq_self, ofReal_norm] using
        lawNorm_le_typeAt_mul (ν := u) (p := p) (s := p) (fun i ↦ z i • x i)
    _ = _ := by rw [eLpNorm_toLp_smul_pi, ofReal_norm, mul_left_comm, mul_assoc]

/-- For a field-symmetric coefficient law `ν` and almost surely unimodular coefficients `u`,
the uniform `ν`-type constant at sequence exponent and moment `p` is at most the `p`-th moment
of `ν` times the uniform `u`-type constant. -/
theorem tau_le_eLpNorm_mul_tau (hν : SymmetricLaw 𝕜 id ν) (hu : ∀ᵐ c ∂u, ‖c‖ = 1)
    (hp : 1 ≤ p) : tau E ν p p ≤ eLpNorm id p ν * tau E u p p := by
  rw [tau_def, tau_def, ENNReal.mul_iSup]
  exact iSup_mono fun n ↦ typeAt_le_eLpNorm_mul_typeAt hν hu hp

/-- For a field-symmetric coefficient law `ν` and almost surely unimodular coefficients `u`,
the `p`-th moment of `ν` times the `ν`-cotype constant at sequence exponent and moment `p` is at
most the `u`-cotype constant, at each length. No moment of `ν` needs to be finite. -/
theorem eLpNorm_mul_cotypeAt_le_cotypeAt (hν : SymmetricLaw 𝕜 id ν) (hu : ∀ᵐ c ∂u, ‖c‖ = 1)
    (hp : 1 ≤ p) : eLpNorm id p ν * cotypeAt E ν p p n ≤ cotypeAt E u p p n := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  set C := cotypeAt E u p p n
  rcases eq_or_ne C ∞ with hC | hC
  · rw [hC]
    exact le_top
  have hu' : MemLp id p u :=
    (memLp_top_of_bound aestronglyMeasurable_id 1 (hu.mono fun _ hc ↦ hc.le)).mono_exponent le_top
  rw [cotypeAt_def, ENNReal.mul_iSup]
  refine iSup_le fun x ↦ ?_
  rw [← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  rw [ν.lawNorm_eq_eLpNorm_lawNorm_smul hν hu x, ofReal_norm, ← eLpNorm_toLp_smul_pi]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
    ((PiLp.continuous_toLp p _).comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  simpa only [eNorm_eq_self, ofReal_norm] using
    hu'.ofReal_norm_toLp_le_cotypeAt_mul (E := E) (q := p) hC (fun i ↦ z i • x i)

/-- For a field-symmetric coefficient law `ν` and almost surely unimodular coefficients `u`,
the `p`-th moment of `ν` times the uniform `ν`-cotype constant at sequence exponent and moment
`p` is at most the uniform `u`-cotype constant. -/
theorem eLpNorm_mul_cot_le_cot (hν : SymmetricLaw 𝕜 id ν) (hu : ∀ᵐ c ∂u, ‖c‖ = 1)
    (hp : 1 ≤ p) : eLpNorm id p ν * cot E ν p p ≤ cot E u p p := by
  rw [cot_def, cot_def, ENNReal.mul_iSup]
  exact iSup_mono fun n ↦ eLpNorm_mul_cotypeAt_le_cotypeAt hν hu hp

end TauCeti.TypeCotype
