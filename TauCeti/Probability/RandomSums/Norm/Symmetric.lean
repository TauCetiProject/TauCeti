/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.Probability.RandomSums.Norm.Endpoints

/-!
# Random norms with a symmetric coefficient law

Let `ν` be a coefficient law invariant under multiplication by every scalar of modulus one
(`TauCeti.SymmetricLaw 𝕜 id ν`), and let `μ` be a probability law of unimodular scalars. If
`ξ` has independent coordinates of law `ν` and `u` is independent of `ξ` with independent
coordinates of law `μ`, then `(u i * ξ i)` again has independent coordinates of law `ν`. Hence a
random sum with coefficients `ξ` may be computed by first freezing `ξ` and taking the `μ`-moment
of the sum with coefficients `u`:

* `MeasureTheory.Measure.eLpNorm_lawNorm_smul`: `‖ξ ↦ lawNorm μ s (ξ • x)‖_{Lˢ(ν)} = lawNorm ν s x`
  for every moment `s`, including the essential supremum `s = ∞`.

When `μ` is symmetric as well, freezing `ξ` only the moduli of its coordinates matter
(`MeasureTheory.Measure.lawNorm_ofReal_norm_smul`), and Jensen's inequality in `ξ` gives
the lower comparison with the first absolute moment of `ν`:

* `MeasureTheory.Measure.eLpNorm_one_mul_lawNorm_le`: `‖ξ‖₁ Hₚ^μ(x) ≤ Hₚ^ν(x)` for `1 ≤ p ≤ ∞`.

These are the identities behind the comparison of type and cotype constants for different
symmetric coefficient laws.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1 and §7.1, pp. 66–68.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {μ ν : Measure 𝕜} {s : ℝ≥0∞}

/-- For a symmetric coefficient law, multiplying the vectors by scalars of modulus one does not
change the random norm, at every moment. -/
theorem lawNorm_smul_of_forall_norm_eq_one [SigmaFinite ν]
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) {a : ι → 𝕜} (ha : ∀ i, ‖a i‖ = 1) (x : ι → E) :
    lawNorm ν s (a • x) = lawNorm ν s x := by
  have hm : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) (Measure.pi fun _ : ι ↦ ν) :=
    (by fun_prop : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • x i).aestronglyMeasurable
  have := eLpNorm_comp_measurePreserving (p := s) hm
    (hν.measurePreserving_mul_pi ha)
  simpa [lawNorm_def, Function.comp_def, Pi.smul_apply', mul_smul, smul_comm (a _)] using this

/-- For a symmetric coefficient law, freezing the coefficients `ξ` the random norm of `ξ • x`
depends only on the moduli of the coordinates of `ξ`. -/
theorem lawNorm_ofReal_norm_smul [SigmaFinite ν]
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) (ξ : ι → 𝕜) (x : ι → E) :
    lawNorm ν s (fun i ↦ (‖ξ i‖ : 𝕜) • x i) = lawNorm ν s (ξ • x) := by
  classical
  let a : ι → 𝕜 := fun i ↦ if ξ i = 0 then 1 else (‖ξ i‖ : 𝕜) / ξ i
  have ha (i : ι) : ‖a i‖ = 1 := by
    by_cases h : ξ i = 0 <;> simp [a, h, norm_ne_zero_iff.mpr]
  have hax : a • (ξ • x) = fun i ↦ (‖ξ i‖ : 𝕜) • x i := by
    funext i
    by_cases h : ξ i = 0
    · simp [a, h]
    · simp [a, h, smul_smul]
  rw [← hax, lawNorm_smul_of_forall_norm_eq_one hν ha]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Iterated randomization.** For a symmetric coefficient law `ν` and a law `μ` of unimodular
scalars, the `ν`-random norm is the `Lˢ(ν)` norm of the `μ`-random norms with frozen
coefficients. This holds for every moment `s`, including the essential supremum `s = ∞`. -/
theorem eLpNorm_lawNorm_smul (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1) (hν : TauCeti.SymmetricLaw 𝕜 id ν)
    (s : ℝ≥0∞) (x : ι → E) :
    eLpNorm (fun z : ι → 𝕜 ↦ lawNorm μ s (z • x)) s (Measure.pi fun _ : ι ↦ ν) =
      lawNorm ν s x := by
  have hunit : ∀ᵐ a ∂Measure.pi (fun _ : ι ↦ μ), ∀ i, ‖a i‖ = 1 :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval (fun _ : ι ↦ μ) i).quasiMeasurePreserving.ae hμ
  have hP := hν.measurePreserving_mul_prod_pi hunit
  have hF : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) (Measure.pi fun _ : ι ↦ ν) :=
    (by fun_prop : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • x i).aestronglyMeasurable
  rw [lawNorm_def ν, ← eLpNorm_comp_measurePreserving hF hP,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left (hF.comp_measurePreserving hP)]
  simp [lawNorm_def, Pi.smul_apply', smul_smul]

/-- Jensen's inequality in the coefficients: replacing the moduli of independent coefficients of
law `ν` by their mean does not increase the `Lᵖ` norm of a frozen sum, for `1 ≤ p ≤ ∞`. -/
private theorem eNorm_sum_mul_integral_smul_le (hν₁ : Integrable id ν) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ι → 𝕜) (x : ι → E) :
    ‖∑ i, (u i * ((∫ z, ‖z‖ ∂ν : ℝ) : 𝕜)) • x i‖ₑ ≤
      eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, (u i * (‖z i‖ : 𝕜)) • x i) p (Measure.pi fun _ : ι ↦ ν) := by
  have hw (i : ι) : Integrable (fun z : ι → 𝕜 ↦ ‖z i‖) (Measure.pi fun _ : ι ↦ ν) :=
    integrable_comp_eval (μ := fun _ : ι ↦ ν) (i := i) (f := fun z : 𝕜 ↦ ‖z‖) hν₁.norm
  have hF : Integrable (fun z : ι → 𝕜 ↦ ∑ i, (u i * (‖z i‖ : 𝕜)) • x i)
      (Measure.pi fun _ : ι ↦ ν) :=
    integrable_finsetSum _ fun i _ ↦ ((hw i).ofReal.const_mul (u i)).smul_const (x i)
  have hmarg (i : ι) : ∫ z, ‖z i‖ ∂Measure.pi (fun _ : ι ↦ ν) = ∫ z, ‖z‖ ∂ν :=
    integral_comp_eval (μ := fun _ : ι ↦ ν) (i := i) (f := fun z : 𝕜 ↦ ‖z‖) (by fun_prop)
  have h := norm_sum_integral_smul_le_integral_norm (𝕜 := 𝕜) hw (fun i ↦ u i • x i)
  simp_rw [hmarg, smul_smul, mul_comm (RCLike.ofReal _)] at h
  refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le hp)
  rw [hF.eLpNorm_one_eq_ofReal_integral_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

/-- A symmetric coefficient law with infinite first moment gives every nonzero tuple an infinite
random norm at every moment `1 ≤ p`. -/
private theorem lawNorm_eq_top_of_eLpNorm_one_eq_top (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1)
    (hμs : TauCeti.SymmetricLaw 𝕜 id μ) (hν : TauCeti.SymmetricLaw 𝕜 id ν)
    (h₁ : eLpNorm id 1 ν = ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) {x : ι → E} {j : ι}
    (hx : x j ≠ 0) : lawNorm ν p x = ∞ := by
  have : μ.IsNegInvariant := ⟨by
    simpa [Measure.neg_def, Function.comp_def] using
      (TauCeti.symmetricLaw_iff.1 hμs (-1) (by simp)).map_eq⟩
  have hp_top : eLpNorm id p ν = ∞ := top_unique (h₁ ▸ eLpNorm_le_eLpNorm_of_exponent_le hp)
  have hj : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ z j) (Measure.pi fun _ : ι ↦ ν) :=
    (measurable_pi_apply j).aestronglyMeasurable
  have hjν : eLpNorm (fun z : ι → 𝕜 ↦ z j) p (Measure.pi fun _ : ι ↦ ν) = eLpNorm id p ν :=
    eLpNorm_comp_measurePreserving aestronglyMeasurable_id
      (measurePreserving_eval (fun _ : ι ↦ ν) j)
  rw [← eLpNorm_lawNorm_smul hμ hν p x]
  refine top_unique (le_trans ?_ (eLpNorm_mono_eNorm (hj.smul_const (x j)) fun z ↦ ?_))
  · rw [hj.eLpNorm_smul_const, hjν, hp_top, ENNReal.top_mul (eNorm_ne_zero.2 hx)]
  · rw [eNorm_eq_self]
    exact eNorm_le_lawNorm_of_ae_norm_eq_one hμ hp (z • x) j

/-- **Comparison with the first absolute moment.** For symmetric laws `μ` of unimodular scalars
and `ν`, `‖ξ‖₁ Hₚ^μ(x) ≤ Hₚ^ν(x)` for `1 ≤ p ≤ ∞`. When `ν` has infinite first moment and
`x ≠ 0`, both sides are infinite. -/
theorem eLpNorm_one_mul_lawNorm_le (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1) (hμs : TauCeti.SymmetricLaw 𝕜 id μ)
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) {p : ℝ≥0∞} (hp : 1 ≤ p) (x : ι → E) :
    eLpNorm id 1 ν * lawNorm μ p x ≤ lawNorm ν p x := by
  by_cases h₁ : eLpNorm id 1 ν = ∞
  · by_cases hx : x = 0
    · simp [hx]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    rw [lawNorm_eq_top_of_eLpNorm_one_eq_top hμ hμs hν h₁ hp hj]
    exact le_top
  -- Jensen's inequality for each frozen `u`, then iterated `Lᵖ` norms over `μ ⊗ ν` in both orders.
  have hν₁ : Integrable id ν := memLp_one_iff_integrable.mp
    ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (lt_top_iff_ne_top.2 h₁))
  set c : ℝ := ∫ z, ‖z‖ ∂ν
  have hcE : eLpNorm id 1 ν = ‖(c : 𝕜)‖ₑ := by
    rw [hν₁.eLpNorm_one_eq_ofReal_integral_norm, ← ofReal_norm, RCLike.norm_ofReal,
      abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [id]
  have hG : AEStronglyMeasurable (fun w : (ι → 𝕜) × (ι → 𝕜) ↦ ∑ i, (w.1 i * (‖w.2 i‖ : 𝕜)) • x i)
      ((Measure.pi fun _ : ι ↦ μ).prod (Measure.pi fun _ : ι ↦ ν)) :=
    (by fun_prop : Continuous _).aestronglyMeasurable
  calc eLpNorm id 1 ν * lawNorm μ p x
      = eLpNorm (fun u : ι → 𝕜 ↦ ∑ i, (u i * c) • x i) p (Measure.pi fun _ : ι ↦ μ) := by
        simp_rw [hcE, ← lawNorm_smul, lawNorm_def, Pi.smul_apply, smul_smul]
    _ ≤ eLpNorm (fun u : ι → 𝕜 ↦ eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, (u i * (‖z i‖ : 𝕜)) • x i) p
          (Measure.pi fun _ : ι ↦ ν)) p (Measure.pi fun _ : ι ↦ μ) :=
        eLpNorm_mono_eNorm (by fun_prop : Continuous fun u : ι → 𝕜 ↦
          ∑ i, (u i * (c : 𝕜)) • x i).aestronglyMeasurable fun u ↦ by
          simpa using eNorm_sum_mul_integral_smul_le hν₁ hp u x
    _ = eLpNorm (fun z : ι → 𝕜 ↦ lawNorm μ p (z • x)) p (Measure.pi fun _ : ι ↦ ν) := by
        rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hG,
          TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hG]
        simp_rw [← lawNorm_ofReal_norm_smul hμs, lawNorm_def, smul_smul]
    _ = lawNorm ν p x := eLpNorm_lawNorm_smul hμ hν p x

end MeasureTheory.Measure
