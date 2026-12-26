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
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
import TauCeti.Probability.RandomSums.Norm.Sign

/-!
# Random norms with a symmetric coefficient law

Let `ν` be a coefficient law invariant under multiplication by every scalar of modulus one
(`TauCeti.SymmetricLaw 𝕜 id ν`), and let `μ` be a probability law of unimodular scalars.
The iterated randomization identity in `TauCeti.Probability.RandomSums.UnitRandomization`
computes the `ν`-random norm by first freezing the coefficients and taking the `μ`-moment.

When `μ` is symmetric as well, the frozen `ξ`-coefficients affect the inner random norm
only through their moduli
(`MeasureTheory.Measure.lawNorm_ofReal_norm_smul`), and Jensen's inequality in `ξ` gives
the lower comparison with the first absolute moment of `ν`:

* `MeasureTheory.Measure.eLpNorm_one_mul_lawNorm_le`: `‖ξ‖₁ Hₚ^μ(x) ≤ Hₚ^ν(x)` for `1 ≤ p ≤ ∞`.

Splitting coefficient moduli at a nonnegative threshold also gives an upper comparison
with an excess term (`MeasureTheory.Measure.lawNorm_le_add_excess`). It holds without a
finite-moment assumption on the symmetric law.

These are the identities behind the comparison of type and cotype constants for different
symmetric coefficient laws.

The proofs adapt the lower-comparison argument of Emiel Lorist in
[Tau Ceti PR #63439](https://github.com/TauCetiProject/TauCeti/pull/63439).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.1.18, pp. 67–68, and §7.1, pp. 71–73.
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

end Seminormed

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Threshold splitting for symmetric laws.** At moments at least one, splitting each
coefficient modulus at a nonnegative threshold bounds its random norm by the threshold
times the unit-law random norm plus the iterated random norm of the excess moduli.
The symmetric coefficient law need not have finite moments. -/
theorem lawNorm_le_add_excess (hμ : IsUnitLaw μ)
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (x : ι → E) {t : ℝ} (ht : 0 ≤ t) :
    lawNorm ν p x ≤ ENNReal.ofReal t * lawNorm μ p x +
      eLpNorm (fun z : ι → 𝕜 ↦ lawNorm μ p
        (fun i ↦ ((max (‖z i‖ - t) 0 : ℝ) : 𝕜) • x i)) p (Measure.pi fun _ ↦ ν) := by
  rw [lawNorm_eq_eLpNorm_lawNorm_smul hν hμ.ae_norm_eq_one]
  have hsplit (z : ι → 𝕜) :
      lawNorm μ p (fun i ↦ z i • x i) ≤ ENNReal.ofReal t * lawNorm μ p x +
        lawNorm μ p (fun i ↦ ((max (‖z i‖ - t) 0 : ℝ) : 𝕜) • x i) := by
    rw [← Pi.smul_def', ← lawNorm_ofReal_norm_smul hμ.symmetricLaw]
    have heq : (fun i ↦ (‖z i‖ : 𝕜) • x i) =
        (fun i ↦ ((min (‖z i‖) t : ℝ) : 𝕜) • x i) +
          (fun i ↦ ((max (‖z i‖ - t) 0 : ℝ) : 𝕜) • x i) := by
      funext i
      rw [Pi.add_apply, ← add_smul, ← RCLike.ofReal_add]
      congr 2
      grind
    rw [heq]
    refine (lawNorm_add_le hp _ _).trans (add_le_add ?_ le_rfl)
    simpa only [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mk, Pi.smul_def'] using
      lawNorm_smul_le_of_forall_norm_le hμ.symmetricLaw hp
        (a := fun i ↦ ((min (‖z i‖) t : ℝ) : 𝕜)) (M := NNReal.mk t ht) (fun i ↦ by
          rw [RCLike.norm_ofReal, abs_of_nonneg (le_min (norm_nonneg _) ht)]
          exact min_le_right _ _) x
  calc
    _ ≤ eLpNorm (fun z : ι → 𝕜 ↦ ENNReal.ofReal t * lawNorm μ p x +
          lawNorm μ p (fun i ↦ ((max (‖z i‖ - t) 0 : ℝ) : 𝕜) • x i)) p
          (Measure.pi fun _ ↦ ν) :=
      eLpNorm_mono_eNorm (measurable_lawNorm_smul x).aestronglyMeasurable
        (fun z ↦ by simpa only [eNorm_eq_self] using hsplit z)
    _ ≤ _ := by
      simpa only [Pi.add_def, eLpNorm_const_of_isProbabilityMeasure _ (zero_lt_one.trans_le hp).ne',
        eNorm_eq_self] using
        eLpNorm_add_le (μ := Measure.pi fun _ : ι ↦ ν) hp
          (f := fun _ ↦ ENNReal.ofReal t * lawNorm μ p x)
          (g := fun z ↦ lawNorm μ p
            (fun i ↦ ((max (‖z i‖ - t) 0 : ℝ) : 𝕜) • x i))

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
    rw [Set.indicator_singleton, aestronglyMeasurable_id.lawNorm_single, hp_top,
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
