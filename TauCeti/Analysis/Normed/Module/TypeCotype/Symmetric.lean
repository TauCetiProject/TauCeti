/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.Norm.Symmetric
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.Analysis.Normed.Lp.MeasurableSpace

/-!
# Type and cotype for a symmetric coefficient law

Let `μ` be a law of unimodular scalars (for instance real signs or Haar phases) and `ν` a
coefficient law invariant under multiplication by every scalar of modulus one. The optimal type
and cotype constants of `ν` compare with those of `μ` through the moments of `ν`:

* `TauCeti.TypeCotype.typeAt_le_eLpNorm_mul_typeAt`: `τᵛ(p;p) ≤ ‖ξ‖ₚ τ^μ(p;p)` for every `p`;
* `TauCeti.TypeCotype.eLpNorm_one_mul_typeAt_le`: `‖ξ‖₁ τ^μ(r;p) ≤ τᵛ(r;p)` for `1 ≤ p` and
  every sequence exponent `r`, when `μ` is symmetric as well;
* `TauCeti.TypeCotype.eLpNorm_mul_cotypeAt_le`: `‖ξ‖_q cᵛ(q;q) ≤ c^μ(q;q)` for every `q`.

The moments include the essential supremum `p = ∞` or `q = ∞`. Each comparison holds at every
fixed length, and hence for the uniform constants `TauCeti.TypeCotype.tau` and
`TauCeti.TypeCotype.cot`. No moment assumption on `ν` is made: the constants take values in
`[0, ∞]`, and an infinite moment of `ν` makes the corresponding estimate hold trivially or forces
infinite `ν`-constants. All three come from freezing the coefficients `ξ` of law `ν` and
randomizing by independent unimodular scalars
(`MeasureTheory.Measure.lawNorm_eq_eLpNorm_lawNorm_smul`),
together with the moments of `(ξ i • x i)` in `ℓᵖ`
(`MeasureTheory.Measure.eLpNorm_ofReal_norm_toLp_smul`). Thus for `1 ≤ p`, a symmetric unit law
`μ` and a nonzero symmetric law `ν` with finite `p`-th moment, `ν`-type `p` and `μ`-type `p` are
equivalent. For nonzero symmetric `ν` with finite `q`-th moment, unit-law cotype `q` implies
`ν`-cotype `q`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.1.18, pp. 67–68.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {μ ν : Measure 𝕜} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p q r : ℝ≥0∞} {n : ℕ}

/-- **Type for a symmetric law.** For a symmetric coefficient law `ν` and a law `μ` of unimodular
scalars, `τᵛ(p;p) ≤ ‖ξ‖ₚ τ^μ(p;p)` at every length, for every moment `p`. -/
theorem typeAt_le_eLpNorm_mul_typeAt (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1) (hν : SymmetricLaw 𝕜 id ν) :
    typeAt E ν p p n ≤ eLpNorm id p ν * typeAt E μ p p n := by
  refine typeAt_le_iff.2 fun x ↦ ?_
  -- Freeze the coefficients, apply the `μ`-type estimate, and take the `Lᵖ(ν)` norm.
  calc lawNorm ν p x
      = eLpNorm (fun z : Fin n → 𝕜 ↦ lawNorm μ p (z • x)) p (Measure.pi fun _ ↦ ν) :=
        lawNorm_eq_eLpNorm_lawNorm_smul hν hμ x
    _ ≤ typeAt E μ p p n * eLpNorm
          (fun z : Fin n → 𝕜 ↦ ENNReal.ofReal ‖WithLp.toLp p (z • x)‖) p
          (Measure.pi fun _ ↦ ν) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
          (measurable_lawNorm_smul x).aestronglyMeasurable (.of_forall fun z ↦ by
            simpa only [eNorm_eq_self] using lawNorm_le_typeAt_mul (z • x))
    _ = eLpNorm id p ν * typeAt E μ p p n * ENNReal.ofReal ‖WithLp.toLp p x‖ := by
        rw [eLpNorm_ofReal_norm_toLp_smul (measurePreserving_eval _)]
        ring

/-- **Type for a symmetric law.** For a symmetric coefficient law `ν` and a law `μ` of unimodular
scalars, `τᵛ(p;p) ≤ ‖ξ‖ₚ τ^μ(p;p)` for every moment `p`. -/
theorem tau_le_eLpNorm_mul_tau (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1) (hν : SymmetricLaw 𝕜 id ν) :
    tau E ν p p ≤ eLpNorm id p ν * tau E μ p p := by
  rw [tau_def]
  exact iSup_le fun n ↦ (typeAt_le_eLpNorm_mul_typeAt hμ hν).trans
    (mul_le_mul_right (typeAt_le_tau n) _)

/-- **Type for a symmetric law, lower bound.** For a symmetric law `μ` of unimodular scalars and a
symmetric coefficient law `ν`, `‖ξ‖₁ τ^μ(r;p) ≤ τᵛ(r;p)` at every length, for every moment
`1 ≤ p` and every sequence exponent `r`. -/
theorem eLpNorm_one_mul_typeAt_le (hμ : IsUnitLaw μ)
    (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) :
    eLpNorm id 1 ν * typeAt E μ r p n ≤ typeAt E ν r p n := by
  rw [typeAt_def, typeAt_def, ENNReal.mul_iSup]
  refine iSup_mono fun x ↦ ?_
  rw [← mul_div_assoc]
  exact ENNReal.div_le_div_right (eLpNorm_one_mul_lawNorm_le hμ hν hp x) _

/-- **Type for a symmetric law, lower bound.** For a symmetric law `μ` of unimodular scalars and a
symmetric coefficient law `ν`, `‖ξ‖₁ τ^μ(r;p) ≤ τᵛ(r;p)` for every moment `1 ≤ p` and every
sequence exponent `r`. -/
theorem eLpNorm_one_mul_tau_le (hμ : IsUnitLaw μ)
    (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) :
    eLpNorm id 1 ν * tau E μ r p ≤ tau E ν r p := by
  rw [tau_def, tau_def, ENNReal.mul_iSup]
  exact iSup_mono fun _ ↦ eLpNorm_one_mul_typeAt_le hμ hν hp

/-- **Cotype for a symmetric law.** For a symmetric coefficient law `ν` and a law `μ` of
unimodular scalars, `‖ξ‖_q cᵛ(q;q) ≤ c^μ(q;q)` at every length, for every moment `q`. -/
theorem eLpNorm_mul_cotypeAt_le (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1) (hν : SymmetricLaw 𝕜 id ν) :
    eLpNorm id q ν * cotypeAt E ν q q n ≤ cotypeAt E μ q q n := by
  set C := cotypeAt E μ q q n
  by_cases hC : C = ∞
  · simp [hC]
  have hμq : MemLp id q μ := MemLp.of_bound aestronglyMeasurable_id 1 (hμ.mono fun a ha ↦ ha.le)
  rw [cotypeAt_def, ENNReal.mul_iSup]
  refine iSup_le fun x ↦ ?_
  rw [← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  -- Freeze the coefficients, apply the `μ`-cotype estimate, and take the `Lᵠ(ν)` norm.
  calc eLpNorm id q ν * ENNReal.ofReal ‖WithLp.toLp q x‖
      = eLpNorm (fun z : Fin n → 𝕜 ↦ ENNReal.ofReal ‖WithLp.toLp q (z • x)‖) q
          (Measure.pi fun _ ↦ ν) :=
        (eLpNorm_ofReal_norm_toLp_smul (measurePreserving_eval _) q x).symm
    _ ≤ C * eLpNorm (fun z : Fin n → 𝕜 ↦ lawNorm μ q (z • x)) q (Measure.pi fun _ ↦ ν) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q
          (measurable_ofReal_norm_toLp_smul q x).aestronglyMeasurable (.of_forall fun z ↦ by
            simpa only [eNorm_eq_self] using hμq.ofReal_norm_toLp_le_cotypeAt_mul hC (z • x))
    _ = C * lawNorm ν q x := by
        exact congrArg (C * ·) (lawNorm_eq_eLpNorm_lawNorm_smul hν hμ x).symm

/-- **Cotype for a symmetric law.** For a symmetric coefficient law `ν` and a law `μ` of
unimodular scalars, `‖ξ‖_q cᵛ(q;q) ≤ c^μ(q;q)` for every moment `q`. -/
theorem eLpNorm_mul_cot_le (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1) (hν : SymmetricLaw 𝕜 id ν) :
    eLpNorm id q ν * cot E ν q q ≤ cot E μ q q := by
  rw [cot_def, cot_def, ENNReal.mul_iSup]
  exact iSup_mono fun _ ↦ eLpNorm_mul_cotypeAt_le hμ hν

end TauCeti.TypeCotype
