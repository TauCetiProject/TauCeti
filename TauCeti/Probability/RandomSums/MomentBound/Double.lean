/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.MomentBound.Rademacher
public import TauCeti.Probability.RandomSums.Norm.Double
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Probability.RandomSums.Norm.Orthogonal

/-!
# Moment comparison for double random sums

If the `q`-th moment of every single random sum is at most `K` times its `p`-th moment,
where `p ≤ q`, the corresponding double random sums satisfy the same comparison with
multiplier `K²`. Apply the single-sum bound in each variable and interchange the mixed
moments by Minkowski's inequality. On a probability space a multiplier at least one
also covers the reverse ordering, by monotonicity of moments. For a unimodular probability
law every multiplier is admissible in the reverse ordering as well, since testing on one
vector of nonzero norm shows that it is at least one. No independence of the products of row
and column coefficients is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.3, pp. 131–132.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [Fintype κ] {ν : Measure 𝕜} [SigmaFinite ν]
  {p q : ℝ≥0∞} {K : ℝ≥0}

/-- A single-sum moment comparison from `p` to `q ≥ p` gives a double-sum moment comparison
with the squared multiplier. This includes moments below one and the essential supremum,
arbitrary sigma-finite coefficient laws, and incomplete seminormed spaces. -/
theorem MomentBound.doubleNorm_le (h : MomentBound ν E q p K) (hpq : p ≤ q)
    (x : ι × κ → E) : doubleNorm ν q x ≤ (K : ℝ≥0∞) ^ 2 * doubleNorm ν p x := by
  classical
  let μ := Measure.pi fun _ : ι ↦ ν
  let ρ := Measure.pi fun _ : κ ↦ ν
  let F : (ι → 𝕜) × (κ → 𝕜) → E :=
    fun z ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)
  have hF : AEStronglyMeasurable F (μ.prod ρ) :=
    (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable
  have hcol (a : ι → 𝕜) :
      eLpNorm (fun b ↦ F (a, b)) q ρ ≤ K * eLpNorm (fun b ↦ F (a, b)) p ρ := by
    have hsum : (fun b : κ → 𝕜 ↦ ∑ j, b j • ∑ i, a i • x (i, j)) =
        fun b ↦ F (a, b) := by
      funext b
      simp only [F, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm (b _)]
    simpa only [hsum] using h.eLpNorm_sum_smul_le (fun j ↦ ∑ i, a i • x (i, j))
  have hrow (b : κ → 𝕜) :
      eLpNorm (fun a ↦ F (a, b)) q μ ≤ K * eLpNorm (fun a ↦ F (a, b)) p μ := by
    simpa only [F, Finset.smul_sum, smul_smul] using
      h.eLpNorm_sum_smul_le (fun i ↦ ∑ j, b j • x (i, j))
  calc
    doubleNorm ν q x = eLpNorm (fun a ↦ eLpNorm (fun b ↦ F (a, b)) q ρ) q μ :=
      (doubleNorm_def ν q x).trans (eLpNorm_prod_eq_eLpNorm_eLpNorm hF)
    _ ≤ K * eLpNorm (fun a ↦ eLpNorm (fun b ↦ F (a, b)) p ρ) q μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q hF.eLpNorm_prod_right
        (.of_forall fun a ↦ by simpa only [eNorm_eq_self] using hcol a)
    _ ≤ K * eLpNorm (fun b ↦ eLpNorm (fun a ↦ F (a, b)) q μ) p ρ :=
      mul_le_mul' le_rfl (eLpNorm_eLpNorm_swap_le hF.prod_swap hpq)
    _ ≤ K * (K * eLpNorm (fun b ↦ eLpNorm (fun a ↦ F (a, b)) p μ) p ρ) :=
      mul_le_mul' le_rfl (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hF.eLpNorm_prod_left
        (.of_forall fun b ↦ by simpa only [eNorm_eq_self] using hrow b))
    _ = (K : ℝ≥0∞) ^ 2 * doubleNorm ν p x := by
      rw [← eLpNorm_prod_eq_eLpNorm_eLpNorm_left hF, ← mul_assoc, ← pow_two]
      rw [doubleNorm_def]

omit [SigmaFinite ν] in
/-- On a probability space, a single-sum multiplier at least one gives its squared
double-sum multiplier without an ordering assumption on the moments. -/
theorem MomentBound.doubleNorm_le_of_one_le [IsProbabilityMeasure ν]
    (h : MomentBound ν E q p K) (hK : 1 ≤ K) (x : ι × κ → E) :
    doubleNorm ν q x ≤ (K : ℝ≥0∞) ^ 2 * doubleNorm ν p x := by
  rcases le_total p q with hpq | hqp
  · exact h.doubleNorm_le hpq x
  · have hmono : doubleNorm ν q x ≤ doubleNorm ν p x := by
      rw [doubleNorm_def, doubleNorm_def]
      exact eLpNorm_le_eLpNorm_of_exponent_le hqp
    have hK' : (1 : ℝ≥0∞) ≤ (K : ℝ≥0∞) ^ 2 := by
      exact one_le_pow₀ (by exact_mod_cast hK)
    exact hmono.trans (le_mul_of_one_le_left zero_le hK')

omit [SigmaFinite ν] in
/-- For a unimodular probability law, every single-sum multiplier gives its squared double-sum
multiplier, without an ordering assumption on the moments. -/
theorem MomentBound.doubleNorm_le_of_ae_norm_eq_one [IsProbabilityMeasure ν]
    (h : MomentBound ν E q p K) (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (x : ι × κ → E) :
    doubleNorm ν q x ≤ (K : ℝ≥0∞) ^ 2 * doubleNorm ν p x := by
  rcases le_total p q with hpq | hqp
  · exact h.doubleNorm_le hpq x
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  by_cases hE : ∀ v : E, ‖v‖ₑ = 0
  · rw [doubleNorm_def, eLpNorm_zero_of_ae_eNorm_zero'
      (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable (.of_forall fun _ ↦ hE _)]
    exact zero_le
  -- A vector `u` of nonzero norm tests the multiplier: both of its moments are `‖u‖ₑ`.
  obtain ⟨u, hu⟩ := not_forall.1 hE
  have hmom {r : ℝ≥0∞} (hr : r ≠ 0) :
      eLpNorm (fun z : Fin 1 → 𝕜 ↦ ∑ i, z i • u) r (Measure.pi fun _ ↦ ν) = ‖u‖ₑ := by
    have hm : Continuous fun z : Fin 1 → 𝕜 ↦ ∑ i, z i • u := by fun_prop
    have hae : ∀ᵐ z ∂Measure.pi fun _ : Fin 1 ↦ ν, ‖∑ i, z i • u‖ₑ = ‖‖u‖‖ₑ := by
      filter_upwards [Measure.ae_pi_of_ae fun _ : Fin 1 ↦ hν] with z hz
      simp [← ofReal_norm, norm_smul, hz]
    rw [eLpNorm_congr_eNorm_ae hm.aestronglyMeasurable aestronglyMeasurable_const hae,
      eLpNorm_const _ hr (IsProbabilityMeasure.ne_zero _)]
    simp
  have h₁ := momentBound_iff.1 h 1 fun _ ↦ u
  rw [hmom hq, hmom (ne_bot_of_le_ne_bot hq hqp)] at h₁
  exact h.doubleNorm_le_of_one_le
    (ENNReal.one_le_coe_iff.1 (ENNReal.one_le_of_le_mul_left hu eNorm_ne_top h₁)) x

section InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {η : Measure 𝕜} [IsProbabilityMeasure η]

/-- For a centered unimodular law, a moment bound from two gives an upper bound on double
sums with multipliers in the unit ball in terms of the Euclidean norm of the array. -/
theorem MomentBound.eLpNorm_sum_mul_smul_le (hK : MomentBound η H q 2 K)
    (hη : ∀ᵐ z ∂η, ‖z‖ = 1) (h0 : ∫ z, z ∂η = 0) {a : ι × κ → 𝕜}
    (ha : ∀ ij, ‖a ij‖ ≤ 1) (c : ι × κ → H) :
    eLpNorm (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ ij, (z.1 ij.1 * z.2 ij.2 * a ij) • c ij) q
        ((Measure.pi fun _ ↦ η).prod (Measure.pi fun _ ↦ η)) ≤
      (K : ℝ≥0∞) ^ 2 * ENNReal.ofReal ‖WithLp.toLp 2 c‖ := by
  rw [← doubleNorm_smul_eq_eLpNorm_sum]
  refine (hK.doubleNorm_le_of_ae_norm_eq_one hη (a • c)).trans ?_
  rw [doubleNorm_two_eq_ofReal_norm hη h0]
  gcongr
  exact PiLp.norm_mono fun ij ↦ norm_smul_le_of_norm_le_one (ha ij) (c ij)

/-- For a centered unimodular law, a moment bound to two controls the Euclidean norm of
an array by the corresponding moment of its double random sum. -/
theorem MomentBound.ofReal_norm_toLp_le_eLpNorm_sum (hK : MomentBound η H 2 p K)
    (hη : ∀ᵐ z ∂η, ‖z‖ = 1) (h0 : ∫ z, z ∂η = 0) (c : ι × κ → H) :
    ENNReal.ofReal ‖WithLp.toLp 2 c‖ ≤ ((K ^ 2 : ℝ≥0) : ℝ≥0∞) *
      eLpNorm (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ ij, (z.1 ij.1 * z.2 ij.2) • c ij) p
        ((Measure.pi fun _ ↦ η).prod (Measure.pi fun _ ↦ η)) := by
  rw [← doubleNorm_eq_eLpNorm_sum, ENNReal.coe_pow, ← doubleNorm_two_eq_ofReal_norm hη h0]
  exact hK.doubleNorm_le_of_ae_norm_eq_one hη c

end InnerProductSpace

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {E ι κ : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Fintype κ]

/-- Positive finite moments of a double real-sign sum are comparable with the square of
Kahane's multiplier. The multiplier is one when the target moment is smaller. -/
theorem doubleNorm_rademacherMeasure_le_kahaneConst_sq_mul {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (x : ι × κ → E) :
    doubleNorm Probability.rademacherMeasure (.ofReal q) x ≤
      (kahaneConst p q : ℝ≥0∞) ^ 2 * doubleNorm Probability.rademacherMeasure (.ofReal p) x :=
  (momentBound_rademacherMeasure hp hq).doubleNorm_le_of_one_le (one_le_kahaneConst hp.le) x

end MeasureTheory.Measure
