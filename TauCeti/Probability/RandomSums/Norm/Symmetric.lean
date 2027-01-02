/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.UnitRandomization
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LpSeminorm.Const

/-!
# Random norms with a symmetric coefficient law

Multiplying the vectors by scalars of modulus one does not change a random norm with a symmetric
coefficient law (`TauCeti.SymmetricLaw 𝕜 id ν`), so freezing the coefficients leaves a random
norm that depends only on their moduli (`MeasureTheory.Measure.lawNorm_ofReal_norm_smul`).

Let `μ` be a unit law (`MeasureTheory.Measure.IsUnitLaw`), and let `aᵢ` be independent symmetric
scalar coefficients with possibly different laws. The norm of `∑ aᵢ xᵢ` is obtained by freezing
the `aᵢ`, taking the `μ`-random norm of `(aᵢ xᵢ)ᵢ`, and then the `Lᵖ` norm in the `aᵢ`
(`ProbabilityTheory.iIndepFun.eLpNorm_lawNorm_smul_eq_eLpNorm_sum_smul`). For `1 ≤ p ≤ ∞` this
gives comparisons with a separate weight for each coordinate:

* `ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_le_lawNorm_smul`: the norm of `∑ aᵢ xᵢ` is at
  most `Hₚ^μ((cᵢ xᵢ)ᵢ)` if `|aᵢ| ≤ |cᵢ|` almost surely.
* `ProbabilityTheory.iIndepFun.lawNorm_smul_le_eLpNorm_sum_smul`: the norm of `∑ aᵢ xᵢ` is at
  least `Hₚ^μ((cᵢ xᵢ)ᵢ)` if `|cᵢ| ≤ E|aᵢ|`, by Jensen's inequality in the moduli.
* `MeasureTheory.Measure.eLpNorm_one_mul_lawNorm_le`: for coefficients `ξ` with a common
  symmetric law `ν`, the lower comparison becomes `‖ξ‖₁ Hₚ^μ(x) ≤ Hₚ^ν(x)`. It is behind the
  comparison of type and cotype constants for different symmetric coefficient laws.
  Below one, `MeasureTheory.Measure.eLpNorm_one_mul_lawNorm_le_mul_of_momentBound` uses a
  moment multiplier to pass through the first moment.
* `MeasureTheory.Measure.exists_lawNorm_le_mul_of_isStandardGaussianLaw`: since the first absolute
  moment of a standard Gaussian law is positive and finite, unit sums are at most a finite multiple
  of Gaussian sums, uniformly over all finite tuples in every normed space.

Splitting coefficient moduli at a nonnegative threshold also gives an upper comparison
with an excess term (`MeasureTheory.Measure.lawNorm_le_add_excess`). It holds without a
finite-moment assumption on the symmetric law.

Over `ℝ` the unit law is that of a fair sign, and the target may also be a complex space regarded
as real.

The proofs adapt the lower-comparison argument of Emiel Lorist in
[Tau Ceti PR #63439](https://github.com/TauCetiProject/TauCeti/pull/63439).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 10–12, Proposition 7.1.18, pp. 67–68, and §7.1, pp. 71–73.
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
  have := eLpNorm_comp_measurePreserving (p := s) hm (hν.measurePreserving_smul_pi ha)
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

end MeasureTheory.Measure

namespace ProbabilityTheory.iIndepFun

open MeasureTheory.Measure

variable {𝕜 Ω E ι : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] {P : Measure Ω} {a : ι → Ω → 𝕜}
  {μ : Measure 𝕜} [IsProbabilityMeasure μ] {p : ℝ≥0∞}

/-- Freezing independent symmetric scalar coefficients, taking the random norm of the rescaled
vectors with fresh unimodular coefficients, and then the `Lᵖ` norm in the frozen coefficients gives
the norm of the original sum. This holds at every exponent; the fresh coefficient law need not be
symmetric. -/
theorem eLpNorm_lawNorm_smul_eq_eLpNorm_sum_smul (hi : iIndepFun a P)
    (hs : ∀ i, TauCeti.SymmetricLaw 𝕜 (a i) P) (hμ : ∀ᵐ c ∂μ, ‖c‖ = 1) (x : ι → E) :
    eLpNorm (fun ω ↦ μ.lawNorm p (fun i ↦ a i ω • x i)) p P =
      eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p P := by
  borelize E
  have hsmul (i : ι) : Measurable fun c : 𝕜 ↦ c • x i := measurable_smul_const (x i)
  exact (hi.comp _ hsmul).eLpNorm_lawNorm_eq_eLpNorm_sum
    (fun i ↦ (hs i).aemeasurable.aestronglyMeasurable.smul_const (x i))
    (fun i ↦ TauCeti.symmetricLaw_iff.2 fun c hc ↦ by
      simpa only [Function.comp_def, smul_assoc] using
        (TauCeti.symmetricLaw_iff.1 (hs i) c hc).comp (hsmul i)) hμ

/-- **Upper comparison by the moduli.** If independent symmetric scalar coefficients satisfy
`‖aᵢ‖ ≤ ‖cᵢ‖` almost surely, then for every `1 ≤ p ≤ ∞` the `Lᵖ` norm of `∑ aᵢ xᵢ` is at most the
unit-law random norm of `(cᵢ xᵢ)ᵢ`. Zero weights are allowed. -/
theorem eLpNorm_sum_smul_le_lawNorm_smul (hi : iIndepFun a P)
    (hs : ∀ i, TauCeti.SymmetricLaw 𝕜 (a i) P) (hμ : IsUnitLaw μ) (hp : 1 ≤ p) {c : ι → 𝕜}
    (hc : ∀ i, ∀ᵐ ω ∂P, ‖a i ω‖ ≤ ‖c i‖) (x : ι → E) :
    eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p P ≤ μ.lawNorm p (c • x) := by
  have := hi.isProbabilityMeasure
  rw [← hi.eLpNorm_lawNorm_smul_eq_eLpNorm_sum_smul hs hμ.ae_norm_eq_one]
  have hm : AEStronglyMeasurable (fun ω ↦ μ.lawNorm p (fun i ↦ a i ω • x i)) P :=
    ((measurable_lawNorm_smul x).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hs i).aemeasurable)).aestronglyMeasurable
  have h : ∀ᵐ ω ∂P, ‖μ.lawNorm p (fun i ↦ a i ω • x i)‖ₑ ≤ μ.lawNorm p (c • x) := by
    filter_upwards [ae_all_iff.2 hc] with ω hω
    exact lawNorm_smul_mono hμ.symmetricLaw hp hω x
  simpa using eLpNorm_le_of_ae_eNorm_bound (p := p) hm h

/-- **Lower comparison by the mean moduli.** If independent symmetric scalar coefficients satisfy
`‖cᵢ‖ ≤ E‖aᵢ‖`, then for every `1 ≤ p ≤ ∞` the unit-law random norm of `(cᵢ xᵢ)ᵢ` is at most the
`Lᵖ` norm of `∑ aᵢ xᵢ`. The target need not be complete. No integrability is assumed: the integral
of a nonintegrable modulus is zero, so that the corresponding weight vanishes. -/
theorem lawNorm_smul_le_eLpNorm_sum_smul (hi : iIndepFun a P)
    (hs : ∀ i, TauCeti.SymmetricLaw 𝕜 (a i) P) (hμ : IsUnitLaw μ) (hp : 1 ≤ p) {c : ι → 𝕜}
    (hc : ∀ i, ‖c i‖ ≤ ∫ ω, ‖a i ω‖ ∂P) (x : ι → E) :
    μ.lawNorm p (c • x) ≤ eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p P := by
  classical
  have := hi.isProbabilityMeasure
  -- Discard the coefficients without a first moment; their weights vanish.
  let w (i : ι) (ω : Ω) : 𝕜 := if Integrable (a i) P then (‖a i ω‖ : 𝕜) else 0
  have hw (i : ι) : Integrable (w i) P := by
    by_cases h : Integrable (a i) P
    · simpa [w, h] using h.norm.ofReal (𝕜 := 𝕜)
    · simp [w, h]
  have hwc (i : ι) : ‖c i‖ ≤ ‖∫ ω, w i ω ∂P‖ := by
    by_cases h : Integrable (a i) P
    · simpa [w, h, integral_ofReal] using (hc i).trans (le_abs_self _)
    · have h0 : ∫ ω, ‖a i ω‖ ∂P = 0 := integral_undef fun h' ↦
        h ((integrable_norm_iff (hs i).aemeasurable.aestronglyMeasurable).1 h')
      simpa [w, h] using (hc i).trans_eq h0
  have hF : AEStronglyMeasurable (fun q : (ι → 𝕜) × Ω ↦ ∑ i, q.1 i • w i q.2 • x i)
      ((Measure.pi fun _ : ι ↦ μ).prod P) :=
    TauCeti.aestronglyMeasurable_sum_smul_prod (fun i (u : ι → 𝕜) ↦ u i) (fun i ω ↦ w i ω • x i)
      (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable)
      fun i ↦ (hw i).aestronglyMeasurable.smul_const (x i)
  have hwm : AEStronglyMeasurable (fun ω ↦ μ.lawNorm p (fun i ↦ w i ω • x i)) P :=
    ((measurable_lawNorm_smul x).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hw i).aemeasurable)).aestronglyMeasurable
  calc μ.lawNorm p (c • x)
      ≤ μ.lawNorm p (fun i ↦ (∫ ω, w i ω ∂P) • x i) := lawNorm_smul_mono hμ.symmetricLaw hp hwc x
    _ ≤ eLpNorm (fun u : ι → 𝕜 ↦ eLpNorm (fun ω ↦ ∑ i, u i • w i ω • x i) p P) p
          (Measure.pi fun _ : ι ↦ μ) := by
        rw [lawNorm_def]
        refine eLpNorm_mono_eNorm (by fun_prop : Continuous fun u : ι → 𝕜 ↦
          ∑ i, u i • (∫ ω, w i ω ∂P) • x i).aestronglyMeasurable fun u ↦ ?_
        simpa only [smul_comm (u _), eNorm_eq_self] using
          TauCeti.eNorm_sum_integral_smul_le hw hp fun i ↦ u i • x i
    _ = eLpNorm (fun ω ↦ μ.lawNorm p (fun i ↦ w i ω • x i)) p P := by
        rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF,
          TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hF]
        simp_rw [lawNorm_def]
    _ ≤ eLpNorm (fun ω ↦ μ.lawNorm p (fun i ↦ a i ω • x i)) p P :=
        eLpNorm_mono_eNorm hwm fun ω ↦ lawNorm_smul_mono hμ.symmetricLaw hp
          (fun i ↦ by by_cases h : Integrable (a i) P <;> simp [w, h]) x
    _ = _ := hi.eLpNorm_lawNorm_smul_eq_eLpNorm_sum_smul hs hμ.ae_norm_eq_one x

end ProbabilityTheory.iIndepFun

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [RCLike 𝕜] [Fintype ι] {μ ν : Measure 𝕜}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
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
  by_cases h₁ : eLpNorm id 1 ν = ∞
  · by_cases hx : x = 0
    · simp [hx]
    rw [lawNorm_eq_top (ν := ν) (top_unique (h₁ ▸ eLpNorm_le_eLpNorm_of_exponent_le hp)) hx]
    exact le_top
  -- Apply the lower comparison to the coordinates of the product space.
  have hν₁ : Integrable id ν := memLp_one_iff_integrable.mp
    ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (lt_top_iff_ne_top.2 h₁))
  have hc : ‖((∫ z, ‖z‖ ∂ν : ℝ) : 𝕜)‖ = ∫ z, ‖z‖ ∂ν := by
    rw [RCLike.norm_ofReal, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hev (i : ι) : IdentDistrib (fun z : ι → 𝕜 ↦ z i) id (Measure.pi fun _ : ι ↦ ν) ν :=
    (measurePreserving_eval _ i).hasLaw.identDistrib (MeasurePreserving.id ν).hasLaw
  have hcE : eLpNorm id 1 ν = ‖((∫ z, ‖z‖ ∂ν : ℝ) : 𝕜)‖ₑ := by
    rw [hν₁.eLpNorm_one_eq_ofReal_integral_norm, ← ofReal_norm, hc]
    simp only [id]
  rw [hcE, ← lawNorm_smul, lawNorm_def ν]
  exact (iIndepFun_pi (X := fun _ (z : 𝕜) ↦ z) fun _ ↦ aemeasurable_id)
    |>.lawNorm_smul_le_eLpNorm_sum_smul (fun i ↦ hν.of_identDistrib (hev i)) hμ hp
      (c := fun _ ↦ ((∫ z, ‖z‖ ∂ν : ℝ) : 𝕜))
      (fun i ↦ hc.trans_le (hev i).norm.integral_eq.ge) x

/-- **Unit sums are controlled by Gaussian sums.** In every normed space and at every moment
`s ≥ 1`, including infinity, unit sums are bounded by Gaussian sums with one finite multiplier for
all finite tuples. The reciprocal of the first absolute moment of the Gaussian law is such a
multiplier. -/
theorem exists_lawNorm_le_mul_of_isStandardGaussianLaw {g : Measure 𝕜}
    (hg : IsStandardGaussianLaw g)
    (hu : IsUnitLaw μ) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ∃ B : NNReal, ∀ (n : ℕ) (x : Fin n → E), lawNorm μ s x ≤ B * lawNorm g s x := by
  have := hg.isProbabilityMeasure
  have h₀ : eLpNorm id 1 g ≠ 0 := hg.eLpNorm_id_ne_zero one_ne_zero
  refine ⟨(eLpNorm id 1 g)⁻¹.toNNReal, fun n x ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 h₀)]
  exact (ENNReal.mul_le_iff_le_inv h₀ (hg.memLp_id ENNReal.one_ne_top).eLpNorm_ne_top).1
    (eLpNorm_one_mul_lawNorm_le hu hg.symmetricLaw hs x)

/-- The lower comparison by the first absolute moment extends to moments below one at
the cost of a multiplier from the requested moment to the first under the symmetric law. -/
theorem eLpNorm_one_mul_lawNorm_le_mul_of_momentBound (hμ : IsUnitLaw μ)
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) {s : ℝ≥0∞} (hs : s ≤ 1) {B : NNReal}
    (hB : TauCeti.MomentBound ν E 1 s B) (x : ι → E) :
    eLpNorm id 1 ν * lawNorm μ s x ≤ B * lawNorm ν s x := by
  refine (mul_le_mul' le_rfl (lawNorm_mono_exponent hs x)).trans
    ((eLpNorm_one_mul_lawNorm_le hμ hν le_rfl x).trans ?_)
  simpa only [lawNorm_def] using hB.eLpNorm_sum_smul_le x

end MeasureTheory.Measure
