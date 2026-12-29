/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.Symmetry
public import TauCeti.Probability.RandomSums.Norm.Symmetric
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Type and cotype constants of field-symmetric coefficient laws

Let `ν` be a coefficient law on `𝕜` invariant under multiplication by every scalar of norm one,
and let `u` be a law of scalars of norm one, such as uniform signs over `ℝ` or uniform phases
over `ℂ`. Conditioning on the `ν`-coefficients expresses the `Lᵖ` norm of each `ν`-random sum
as an iterated `Lᵖ` norm of `u`-random sums with rescaled vectors
(`MeasureTheory.Measure.lawNorm_eq_eLpNorm_lawNorm_smul`).
Applying the `u`-type or `u`-cotype test to every rescaled tuple and integrating compares the
optimal constants at matching sequence exponent and moment `p`:

* `TauCeti.TypeCotype.typeAt_le_eLpNorm_mul_typeAt`: `τᵛ(p;p) ≤ ‖ξ‖ₚ τᵘ(p;p)`;
* `TauCeti.TypeCotype.eLpNorm_mul_cotypeAt_le_cotypeAt`: `‖ξ‖ₚ cᵛ(p;p) ≤ cᵘ(p;p)`,

at every length and uniformly (`TauCeti.TypeCotype.tau_le_eLpNorm_mul_tau`,
`TauCeti.TypeCotype.eLpNorm_mul_cot_le_cot`). Here `‖ξ‖ₚ = eLpNorm id p ν` is the `p`-th moment
of the coefficient law, and `1 ≤ p ≤ ∞`. Neither bound assumes a finite moment of `ν`. When
that moment is infinite and the `u`-cotype constant is finite, the cotype bound forces the
`ν`-cotype constant to vanish.
When `u` is also field-symmetric (`IsUnitLaw u`), the lower type comparisons
`TauCeti.TypeCotype.eLpNorm_one_mul_typeAt_le` and
`TauCeti.TypeCotype.eLpNorm_one_mul_tau_le` give `‖ξ‖₁ τᵘ(r;p) ≤ τᵛ(r;p)`
for every sequence exponent `r` and `1 ≤ p ≤ ∞`, without a finite-moment assumption.
They adapt Emiel Lorist's lower-comparison proofs in
[Tau Ceti PR #63439](https://github.com/TauCetiProject/TauCeti/pull/63439).
The scalar identity behind the upper type and cotype bounds is
`MeasureTheory.eLpNorm_toLp_smul_pi`, which computes the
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
    _ = _ := by
      rw [eLpNorm_toLp_smul_pi aestronglyMeasurable_id, ofReal_norm, mul_left_comm, mul_assoc]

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
  have hu' : MemLp id p u := .of_bound aestronglyMeasurable_id 1 (hu.mono fun _ hc ↦ hc.le)
  rw [cotypeAt_def, ENNReal.mul_iSup]
  refine iSup_le fun x ↦ ?_
  rw [← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  rw [ν.lawNorm_eq_eLpNorm_lawNorm_smul hν hu x, ofReal_norm,
    ← eLpNorm_toLp_smul_pi aestronglyMeasurable_id]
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

variable {r : ℝ≥0∞}

/-- The first absolute moment of a field-symmetric law times the unit-law type constant
is a lower bound for its type constant, at every length and every moment from one to infinity.
The sequence exponent is arbitrary. -/
theorem eLpNorm_one_mul_typeAt_le (hu : IsUnitLaw u)
    (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) :
    eLpNorm id 1 ν * typeAt E u r p n ≤ typeAt E ν r p n := by
  rw [typeAt_def, typeAt_def, ENNReal.mul_iSup]
  refine iSup_mono fun x ↦ ?_
  rw [← mul_div_assoc]
  exact ENNReal.div_le_div_right (eLpNorm_one_mul_lawNorm_le hu hν hp x) _

/-- **Type for a symmetric law, lower bound.** For a symmetric law `u` of unimodular scalars and a
symmetric coefficient law `ν`, `‖ξ‖₁ τ^u(r;p) ≤ τᵛ(r;p)` for every moment `1 ≤ p` and every
sequence exponent `r`. -/
theorem eLpNorm_one_mul_tau_le (hu : IsUnitLaw u)
    (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) :
    eLpNorm id 1 ν * tau E u r p ≤ tau E ν r p := by
  rw [tau_def, tau_def, ENNReal.mul_iSup]
  exact iSup_mono fun _ ↦ eLpNorm_one_mul_typeAt_le hu hν hp

end TauCeti.TypeCotype
