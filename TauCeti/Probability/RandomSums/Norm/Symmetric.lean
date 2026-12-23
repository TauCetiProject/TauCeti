/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.UnitRandomization
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.RandomSums.Norm.Sign

/-!
# Random norms with a symmetric coefficient law

Let `ν` be a coefficient law invariant under multiplication by every scalar of modulus one
(`TauCeti.SymmetricLaw 𝕜 id ν`), and let `μ` be a probability law of unimodular scalars.
The iterated randomization identity in `TauCeti.Probability.RandomSums.UnitRandomization`
computes the `ν`-random norm by first freezing the coefficients and taking the `μ`-moment.

Rotating the vectors by measurable unimodular scalar functions on an auxiliary probability space
and averaging over that space leaves the random norm unchanged
(`MeasureTheory.Measure.lawNorm_eq_eLpNorm_eLpNorm_sum_smul`); for the characters of the torus this
is the averaging step that turns one-sided Fourier estimates into type and cotype bounds.

When `μ` is symmetric as well, the frozen `ξ`-coefficients affect the inner random norm
only through their moduli
(`MeasureTheory.Measure.lawNorm_ofReal_norm_smul`), and Jensen's inequality in `ξ` gives
the lower comparison with the first absolute moment of `ν`:

* `MeasureTheory.Measure.eLpNorm_one_mul_lawNorm_le`: `‖ξ‖₁ Hₚ^μ(x) ≤ Hₚ^ν(x)` for `1 ≤ p ≤ ∞`.

These are the identities behind the comparison of type and cotype constants for different
symmetric coefficient laws.

The proofs adapt the lower-comparison argument of Emiel Lorist in
[Tau Ceti PR #63439](https://github.com/TauCetiProject/TauCeti/pull/63439).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.1.18, pp. 67–68.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [RCLike 𝕜] [Fintype ι] {μ ν : Measure 𝕜} {s : ℝ≥0∞}

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- For a symmetric coefficient law, multiplying the vectors by scalars of modulus one does not
change the random norm, at every moment. -/
theorem lawNorm_smul_of_forall_norm_eq_one [SigmaFinite ν]
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) {a : ι → 𝕜} (ha : ∀ i, ‖a i‖ = 1) (x : ι → E) :
    lawNorm ν s (a • x) = lawNorm ν s x := by
  have hm : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) (Measure.pi fun _ : ι ↦ ν) :=
    (by fun_prop : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • x i).aestronglyMeasurable
  have hmp : MeasurePreserving (fun z : ι → 𝕜 ↦ a • z) (Measure.pi fun _ : ι ↦ ν)
      (Measure.pi fun _ : ι ↦ ν) :=
    measurePreserving_pi _ _ (f := fun i z ↦ a i • z) fun i ↦
      ⟨measurable_const_smul (a i), by
        simpa using ((TauCeti.symmetricLaw_iff.mp hν) (a i) (ha i)).map_eq⟩
  have := eLpNorm_comp_measurePreserving (p := s) hm hmp
  simpa [lawNorm_def, Function.comp_def, Pi.smul_apply', smul_eq_mul, mul_smul,
    smul_comm (a _)] using this

/-- For a symmetric coefficient law, freezing the coefficients `ξ` the random norm of `ξ • x`
depends only on the moduli of the coordinates of `ξ`. -/
theorem lawNorm_ofReal_norm_smul [SigmaFinite ν]
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) (ξ : ι → 𝕜) (x : ι → E) :
    lawNorm ν s (fun i ↦ (‖ξ i‖ : 𝕜) • x i) = lawNorm ν s (ξ • x) := by
  choose a ha heq using fun i ↦ RCLike.exists_norm_eq_mul_self (ξ i)
  have hax : a • (ξ • x) = fun i ↦ (‖ξ i‖ : 𝕜) • x i := by
    funext i
    simp only [Pi.smul_apply', smul_smul, ← heq]
  rw [← hax, lawNorm_smul_of_forall_norm_eq_one hν ha]

/-- **Averaging rotated random sums.** For a symmetric coefficient law `ν`, rotating each vector by
a measurable unimodular scalar function `a · i` on a probability space `(Ω, μ)` and taking the
iterated `Lˢ` norm, first over `Ω` and then over the coefficients, returns the random norm:
`‖z ↦ ‖ω ↦ ∑ i, z i • a ω i • x i‖_{Lˢ(μ)}‖_{Lˢ(ν^ι)} = lawNorm ν s x`, at every moment `s`. -/
theorem lawNorm_eq_eLpNorm_eLpNorm_sum_smul [SigmaFinite ν] (hν : TauCeti.SymmetricLaw 𝕜 id ν)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → ι → 𝕜}
    (ha : ∀ i, Measurable fun ω ↦ a ω i) (ha₁ : ∀ ω i, ‖a ω i‖ = 1) (x : ι → E) :
    lawNorm ν s x = eLpNorm (fun z : ι → 𝕜 ↦ eLpNorm (fun ω ↦ ∑ i, z i • a ω i • x i) s μ) s
      (Measure.pi fun _ : ι ↦ ν) := by
  have hF : AEStronglyMeasurable (fun w : (ι → 𝕜) × Ω ↦ ∑ i, w.1 i • a w.2 i • x i)
      ((Measure.pi fun _ : ι ↦ ν).prod μ) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    have hg : Measurable fun w : (ι → 𝕜) × Ω ↦ w.1 i * a w.2 i :=
      ((measurable_pi_apply i).comp measurable_fst).mul ((ha i).comp measurable_snd)
    simpa only [smul_smul] using (hg.stronglyMeasurable.smul_const (x i)).aestronglyMeasurable
  -- For each fixed `ω` the inner random norm is `lawNorm ν s x`, by rotation invariance.
  have hω (ω : Ω) : eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • a ω i • x i) s
      (Measure.pi fun _ : ι ↦ ν) = lawNorm ν s x := by
    rw [← lawNorm_smul_of_forall_norm_eq_one hν (ha₁ ω) x, lawNorm_def]
    simp only [Pi.smul_apply']
  rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hF]
  simp only [hω]
  rcases eq_or_ne s 0 with rfl | hs
  · rw [eLpNorm_exponent_zero aestronglyMeasurable_const, lawNorm_def,
      eLpNorm_exponent_zero (by fun_prop : Continuous fun z : ι → 𝕜 ↦
        ∑ i, z i • x i).aestronglyMeasurable]
  simp only [eLpNorm_const _ hs (IsProbabilityMeasure.ne_zero μ), measure_univ,
    ENNReal.one_rpow, mul_one, eNorm_eq_self]

end Seminormed

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Comparison with the first absolute moment.** For symmetric laws `μ` of unimodular scalars
and `ν`, `‖ξ‖₁ Hₚ^μ(x) ≤ Hₚ^ν(x)` for `1 ≤ p ≤ ∞`. When `ν` has infinite first moment and
`x ≠ 0`, both sides are infinite. -/
theorem eLpNorm_one_mul_lawNorm_le (hμ : IsUnitLaw μ)
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) {p : ℝ≥0∞} (hp : 1 ≤ p) (x : ι → E) :
    eLpNorm id 1 ν * lawNorm μ p x ≤ lawNorm ν p x := by
  classical
  by_cases h₁ : eLpNorm id 1 ν = ∞
  · by_cases hx : x = 0
    · simp [hx]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    have : ν.IsNegInvariant := ⟨by
      simpa [Measure.neg_def, Function.comp_def] using
        ((TauCeti.symmetricLaw_iff.mp hν) (-1) (by simp)).map_eq⟩
    have hp_top : eLpNorm id p ν = ∞ :=
      top_unique (h₁ ▸ eLpNorm_le_eLpNorm_of_exponent_le hp)
    have hsingle := lawNorm_indicator_le (ν := ν) hp {j} x
    rw [Set.indicator_singleton, lawNorm_single, hp_top,
      ENNReal.top_mul (eNorm_ne_zero.2 hj)] at hsingle
    exact le_trans le_top hsingle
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
          simpa only [smul_smul, mul_comm (RCLike.ofReal _), eNorm_eq_self] using
            TauCeti.eNorm_sum_integral_smul_le (ν := ν) (measurePreserving_eval _) hp
              (fun i ↦ u i • x i)
    _ = eLpNorm (fun z : ι → 𝕜 ↦ lawNorm μ p (z • x)) p (Measure.pi fun _ : ι ↦ ν) := by
        rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hG,
          TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hG]
        simp_rw [← lawNorm_ofReal_norm_smul hμ.symmetricLaw, lawNorm_def, smul_smul]
    _ = lawNorm ν p x := (lawNorm_eq_eLpNorm_lawNorm_smul hν hμ.ae_norm_eq_one x).symm

end MeasureTheory.Measure
