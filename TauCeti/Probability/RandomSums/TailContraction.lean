/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Symmetry
import TauCeti.Analysis.Normed.Module.RademacherSum.TailContraction
import TauCeti.MeasureTheory.Function.LpSeminorm.TailComparison
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Independence.Sign

/-!
# The contraction principle in tail form

Let `Z i` be finitely many independent random vectors in a real or complex normed space `E`,
each field-symmetric (`TauCeti.SymmetricLaw`): its law is invariant under multiplication by every
scalar of norm one. For scalars `a i` with `‖a i‖ ≤ 1` and every real `t`,

  `P(t < ‖∑ i, a i • Z i‖) ≤ 2 P(t < ‖∑ i, Z i‖)`.

Integrating the tails against `p tᵖ⁻¹` gives the moment bound
`‖∑ i, a i • Z i‖ₚ ≤ 2 ^ (1 / p) ‖∑ i, Z i‖ₚ` for every `p > 0`, including `p < 1`,
where the constant one can fail: for independent real signs `r₁, r₂`, deleting `r₂` turns
`‖r₁ + r₂‖ₚ = 2 ^ (1 - 1 / p)` into `‖r₁‖ₚ = 1`. For `1 ≤ p ≤ ∞` the sharper bound with
constant one is `ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_le_of_phase_invariant_except_one`.

The proof rotates away the phases of the coefficients, which does not change the joint law by
field symmetry. It averages over all sign changes, which also preserve the joint law.
On the sign cube it orders the remaining moduli decreasingly. Summation by parts writes the
contracted sum as a combination of partial sums of the reordered family with nonnegative weights
of total mass at most one. Hence the contracted sum has norm at most the largest norm of such a
partial sum. Lévy's inequality bounds the tail of that maximum by twice the tail of the full sum.

The complex estimate assumes invariance under every unit scalar. Sign symmetry alone does
not suffice in general. In complex `ℓ∞²` with independent real signs `r, s`, the summands
`r • (1, 1)` and `(s * I) • (1, -1)` are invariant under negation and their sum has norm `√2`
everywhere. Multiplying the second summand by `-I` gives a sum of norm `2` everywhere, so the
tail comparison fails at `t = 3 / 2`.

## Main results

* `TauCeti.measure_lt_norm_sum_smul_le_of_map_units_smul_eq`: for real contractions of
  a jointly sign-invariant family, the tail probability is at most twice the original one.
* `ProbabilityTheory.iIndepFun.measure_lt_norm_sum_smul_le`: the tail comparison with factor two.
* `ProbabilityTheory.iIndepFun.measure_lt_norm_sum_smul_le_of_aestronglyMeasurable`: the same
  comparison for almost everywhere strongly measurable summands in a space whose σ-algebra
  contains the open sets, which need not be separable.
* `ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_le_two_rpow_inv_mul`: the moment comparison with
  factor `2 ^ (1 / p)` for every exponent.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II:
  Probabilistic Methods and Operator Theory*, Springer, 2017, Theorem 6.6.1, p. 47.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer, 1991, Theorem 4.4
  (the case of Rademacher averages).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open TauCeti
open scoped ENNReal

namespace TauCeti

/-- For coefficients in `[-1, 1]`, the contracted tail probability is at most twice the original
tail probability whenever all coordinatewise sign changes preserve the joint law. Both sums
need only be measurable almost everywhere under that law. -/
theorem measure_lt_norm_sum_smul_le_of_map_units_smul_eq {Ω ι E : Type*}
    [MeasurableSpace Ω] [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableNeg E]
    {μ : Measure Ω} {X : ι → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ)
    (hs : ∀ ε : ι → ℤˣ, μ.map (fun ω i ↦ ε i • X i ω) = μ.map (fun ω i ↦ X i ω))
    {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1)
    (hsum : AEMeasurable (fun z : ι → E ↦ ∑ i, z i) (μ.map fun ω i ↦ X i ω))
    (hweighted : AEMeasurable (fun z : ι → E ↦ ∑ i, a i • z i) (μ.map fun ω i ↦ X i ω))
    (t : ℝ) :
    μ {ω | t < ‖∑ i, a i • X i ω‖} ≤ 2 * μ {ω | t < ‖∑ i, X i ω‖} := by
  classical
  let P (f : (ι → E) → E) (ε : ι → ℤˣ) (ω : Ω) := t < ‖f (fun i ↦ ε i • X i ω)‖
  have hI {f : (ι → E) → E} (hf : AEMeasurable f (μ.map fun ω i ↦ X i ω)) :
      (∫⁻ ω, ({ε | P f ε ω}.encard : ℝ≥0∞) ∂μ) =
        Fintype.card (ι → ℤˣ) * μ {ω | t < ‖f (fun i ↦ X i ω)‖} := by
    have hlaw (ε : ι → ℤˣ) :
        IdentDistrib (fun ω ↦ ‖f (fun i ↦ ε i • X i ω)‖) (fun ω ↦ ‖f (fun i ↦ X i ω)‖) μ μ := by
      have hd : IdentDistrib (fun ω i ↦ ε i • X i ω) (fun ω i ↦ X i ω) μ μ := by
        refine ⟨.of_eval (fun i ↦ ?_), .of_eval hX, hs ε⟩
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp only [h, Units.neg_smul, one_smul]
        exacts [hX i, (hX i).neg]
      exact (hd.symm.comp_of_aemeasurable hf).symm.comp continuous_norm.measurable
    rw [lintegral_encard_setOf_eq_tsum₀ μ (P := P f) fun ε ↦
      (hlaw ε).aemeasurable_fst.nullMeasurableSet_preimage measurableSet_Ioi]
    have hm (ε : ι → ℤˣ) : μ {ω | P f ε ω} = μ {ω | t < ‖f (fun i ↦ X i ω)‖} :=
      (hlaw ε).measure_mem_eq measurableSet_Ioi
    simp [hm, tsum_fintype]
  have hcount (ω : Ω) : ({ε | P (fun z ↦ ∑ i, a i • z i) ε ω}.encard : ℝ≥0∞) ≤
      2 * ({ε | P (fun z ↦ ∑ i, z i) ε ω}.encard : ℝ≥0∞) := by
    rw [← Set.coe_ncard_eq_encard, ← Set.coe_ncard_eq_encard]
    simp only [P, smul_comm (a _) (_ : ℤˣ)]
    exact_mod_cast ncard_lt_norm_sum_smul_le_two_mul a (fun i ↦ X i ω) ha t
  have h := lintegral_mono (μ := μ) hcount
  rw [hI hweighted, lintegral_const_mul' 2 _ (by norm_num), hI hsum] at h
  have hpos : (0 : ℝ≥0∞) < Fintype.card (ι → ℤˣ) := by exact_mod_cast Fintype.card_pos
  exact (ENNReal.mul_le_mul_iff_right hpos.ne' (by simp)).mp (by rwa [mul_left_comm 2] at h)

end TauCeti

namespace ProbabilityTheory.iIndepFun

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure Ω} {Z : ι → Ω → E}

/-- The tail comparison with factor two for independent field-symmetric summands and scalars with
`‖a i‖ ≤ 1`. Addition need not be measurable: it is enough that the sum and the sum weighted by
the moduli `‖a i‖` are a.e. measurable under the joint law. -/
private theorem measure_lt_norm_sum_smul_le_of_aemeasurable_sum [MeasurableConstSMul 𝕜 E]
    (hind : iIndepFun Z μ) (hsym : ∀ i, SymmetricLaw 𝕜 (Z i) μ)
    {a : ι → 𝕜} (ha : ∀ i, ‖a i‖ ≤ 1)
    (hsum : AEMeasurable (fun z : ι → E ↦ ∑ i, z i) (μ.map fun ω i ↦ Z i ω))
    (hweighted : AEMeasurable (fun z : ι → E ↦ ∑ i, (↑‖a i‖ : 𝕜) • z i)
      (μ.map fun ω i ↦ Z i ω)) (t : ℝ) :
    μ {ω | t < ‖∑ i, a i • Z i ω‖} ≤ 2 * μ {ω | t < ‖∑ i, Z i ω‖} := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  have hreal : AEMeasurable (fun z : ι → E ↦ ∑ i, ‖a i‖ • z i)
      (μ.map fun ω i ↦ Z i ω) := by
    simpa only [RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hweighted
  have : MeasurableNeg E :=
    ⟨by simpa only [neg_smul, one_smul] using measurable_const_smul (α := E) (-1 : 𝕜)⟩
  -- Rotate away the phases, then apply the sign-invariant comparison to the moduli.
  choose u hu hau using fun i ↦ RCLike.exists_norm_mul_eq_self (a i)
  have hd := hind.identDistrib_smul_of_symmetricLaw hsym u hu
  have heq := (hd.symm.comp_of_aemeasurable hreal).symm.comp
    continuous_norm.measurable
  have hrot : μ {ω | t < ‖∑ i, ‖a i‖ • (u i • Z i ω)‖} =
      μ {ω | t < ‖∑ i, ‖a i‖ • Z i ω‖} := heq.measure_mem_eq measurableSet_Ioi
  have hcoeff (i : ι) (x : E) : ‖a i‖ • (u i • x) = a i • x := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, mul_comm, hau]
  simp only [hcoeff] at hrot
  rw [hrot]
  have hZ := fun i ↦ (hsym i).aemeasurable
  exact measure_lt_norm_sum_smul_le_of_map_units_smul_eq hZ
    (fun ε ↦ hind.map_units_smul_eq hZ fun i _ ↦
      (symmetricLaw_real_iff.1 (hsym i).restrictScalars).2)
    (a := fun i ↦ ‖a i‖) (by simpa using ha) hsum hreal t

/-- **The contraction principle in tail form.** Let `Z i` be finitely many independent random
vectors in a real or complex normed space, each field-symmetric. For scalars with `‖a i‖ ≤ 1`
and every real `t`, `P(t < ‖∑ i, a i • Z i‖) ≤ 2 P(t < ‖∑ i, Z i‖)`. No moment or
integrability assumption is needed. -/
theorem measure_lt_norm_sum_smul_le [MeasurableAdd₂ E] [MeasurableConstSMul 𝕜 E]
    (hind : iIndepFun Z μ)
    (hsym : ∀ i, SymmetricLaw 𝕜 (Z i) μ) {a : ι → 𝕜} (ha : ∀ i, ‖a i‖ ≤ 1) (t : ℝ) :
    μ {ω | t < ‖∑ i, a i • Z i ω‖} ≤ 2 * μ {ω | t < ‖∑ i, Z i ω‖} :=
  measure_lt_norm_sum_smul_le_of_aemeasurable_sum hind hsym ha
    (Finset.measurable_sum univ fun i _ ↦ measurable_pi_apply i).aemeasurable
    (Finset.measurable_sum univ fun i _ ↦
      (measurable_pi_apply i).const_smul (↑‖a i‖ : 𝕜)).aemeasurable t

/-- **The contraction principle in tail form** for almost everywhere strongly measurable
summands in a space whose σ-algebra contains the open sets, which need not be separable. Let
`Z i` be finitely many independent field-symmetric random vectors. For scalars with `‖a i‖ ≤ 1`
and every real `t`, `P(t < ‖∑ i, a i • Z i‖) ≤ 2 P(t < ‖∑ i, Z i‖)`. -/
theorem measure_lt_norm_sum_smul_le_of_aestronglyMeasurable (hind : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (hsym : ∀ i, SymmetricLaw 𝕜 (Z i) μ)
    {a : ι → 𝕜} (ha : ∀ i, ‖a i‖ ≤ 1) (t : ℝ) :
    μ {ω | t < ‖∑ i, a i • Z i ω‖} ≤ 2 * μ {ω | t < ‖∑ i, Z i ω‖} := by
  -- Independence and field symmetry pass to the coarser Borel σ-algebra, which then replaces
  -- the given one on `E`.
  have hid : @Measurable E E _ (borel E) id := measurable_id'' OpensMeasurableSpace.borel_le
  have hsym' (i : ι) (c : 𝕜) (hc : ‖c‖ = 1) := @IdentDistrib.comp _ _ _ _ _ _ _ (borel E) _ _ _ _
    _ (symmetricLaw_iff.1 (hsym i) c hc) hid
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  replace hind : iIndepFun Z μ := hind.comp (fun _ ↦ id) fun _ ↦ hid
  replace hsym (i : ι) : SymmetricLaw 𝕜 (Z i) μ := symmetricLaw_iff.2 (hsym' i)
  -- Transfer both sums to the coordinate process under the joint law.
  have hm : AEMeasurable (fun ω i ↦ Z i ω) μ := .of_eval fun i ↦ (hZ i).aemeasurable
  have hd := (hasLaw_map hm).identDistrib HasLaw.id
  have hb := hd.comp (Measurable.of_eval fun i ↦
    (measurable_pi_apply i).const_smul (↑‖a i‖ : 𝕜))
  exact measure_lt_norm_sum_smul_le_of_aemeasurable_sum hind hsym ha
    (hd.finsetSum univ fun i _ ↦ hZ i).aemeasurable_snd
    (hb.finsetSum univ fun i _ ↦ (hZ i).const_smul (↑‖a i‖ : 𝕜)).aemeasurable_snd t

/-- **The contraction principle in moment form.** Let `Z i` be finitely many independent
field-symmetric, almost everywhere strongly measurable random vectors in a real or complex
normed space, which need not be separable. For scalars with `‖a i‖ ≤ 1` and every exponent `p`,
`‖∑ i, a i • Z i‖ₚ ≤ 2 ^ (1 / p) ‖∑ i, Z i‖ₚ`, where `1 / p` is read as `p.toReal⁻¹`, so that
the factor is `1` for `p = ∞`. This includes `0 < p < 1`, where the constant one can fail. -/
theorem eLpNorm_sum_smul_le_two_rpow_inv_mul (hind : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (hsym : ∀ i, SymmetricLaw 𝕜 (Z i) μ)
    {a : ι → 𝕜} (ha : ∀ i, ‖a i‖ ≤ 1) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i, a i • Z i ω) p μ ≤
      2 ^ p.toReal⁻¹ * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ :=
  eLpNorm_le_rpow_inv_mul_of_measure_lt_le
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hZ i).const_smul (a i))
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hZ i)
    (fun t _ ↦ measure_lt_norm_sum_smul_le_of_aestronglyMeasurable hind hZ hsym ha t) p

end ProbabilityTheory.iIndepFun
