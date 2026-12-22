/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Symmetry
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.IndependentSeries.SymmetricMaximal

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
field symmetry. It then orders the remaining moduli decreasingly. Summation by parts writes the
contracted sum as a combination of partial sums of the reordered family with nonnegative weights
of total mass at most one. Hence the contracted sum has norm at most the largest norm of such a
partial sum. Lévy's inequality bounds the tail of that maximum by twice the tail of the full sum.

Field symmetry, rather than invariance under negation, is needed for complex coefficients. In
complex `ℓ∞²` with independent real signs `r, s`, the summands `r • (1, 1)` and `(s * I) • (1, -1)`
are invariant under negation and their sum has norm `√2` everywhere. Multiplying the second
summand by `-I` gives a sum of norm `2` everywhere, so the tail comparison fails at `t = 3 / 2`.

## Main results

* `ProbabilityTheory.iIndepFun.measure_lt_norm_sum_smul_le`: the tail comparison with factor two.
* `ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_le_two_rpow_inv_mul`: the moment comparison with
  factor `2 ^ (1 / p)` for every exponent.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II:
  Probabilistic Methods and Operator Theory*, Springer, 2017, Theorem 6.6.1, p. 47.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer, 1991, Theorem 4.4
  (the case of Rademacher averages).
-/

public section

open MeasureTheory Finset
open TauCeti
open TauCeti.Probability (partialSum partialSum_apply)
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MeasurableAdd₂ E] [MeasurableConstSMul 𝕜 E] {μ : Measure Ω} {Z : ι → Ω → E}

/-- Rotating away the phases of the coefficients does not change the law of an independent sum
of field-symmetric random vectors, so its tails are those of the sum with coefficients
`‖a i‖`. -/
private theorem measure_lt_norm_sum_smul_eq_norm (hind : iIndepFun Z μ)
    (hsym : ∀ i, SymmetricLaw 𝕜 (Z i) μ) (a : ι → 𝕜) (t : ℝ) :
    μ {ω | t < ‖∑ i, a i • Z i ω‖} = μ {ω | t < ‖∑ i, ((‖a i‖ : ℝ) : 𝕜) • Z i ω‖} := by
  classical
  let u : ι → 𝕜 := fun i ↦ if a i = 0 then 1 else a i / ((‖a i‖ : ℝ) : 𝕜)
  have hu (i : ι) : ‖u i‖ = 1 := by
    by_cases h : a i = 0
    · simp [u, h]
    · simp [u, h, norm_div]
  have hau (i : ι) : ((‖a i‖ : ℝ) : 𝕜) * u i = a i := by
    by_cases h : a i = 0
    · simp [u, h]
    · have : ((‖a i‖ : ℝ) : 𝕜) ≠ 0 := by simpa using h
      simp only [u, h, ite_false]
      field_simp
  have hφ : Measurable fun z : ι → E ↦ ∑ i, ((‖a i‖ : ℝ) : 𝕜) • z i :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_smul _
  have hid := (hind.identDistrib_smul_of_symmetricLaw hsym u hu).comp hφ
  have hs : MeasurableSet {x : E | t < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  simpa only [Function.comp_def, smul_smul, hau, Set.preimage_ofPred_eq] using
    hid.measure_mem_eq hs

/-- The tail comparison for real coefficients in `[0, 1]`, listed in decreasing order along an
enumeration `e` of the index type. -/
private theorem measure_lt_norm_sum_smul_le_of_antitone (hind : iIndepFun Z μ)
    (hsym : ∀ i, SymmetricLaw 𝕜 (Z i) μ) {n : ℕ} (e : Fin n ≃ ι) {c : ι → ℝ}
    (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1) (hc : Antitone (c ∘ e)) (t : ℝ) :
    μ {ω | t < ‖∑ i, (c i : 𝕜) • Z i ω‖} ≤ 2 * μ {ω | t < ‖∑ i, Z i ω‖} := by
  classical
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : MeasurableNeg E :=
    ⟨by simpa only [neg_smul, one_smul] using measurable_const_smul (α := E) (-1 : 𝕜)⟩
  -- The reordered family, padded by zero after the first `n` indices, and its weights.
  let X : ℕ → Ω → E := fun k ω ↦ if hk : k < n then Z (e ⟨k, hk⟩) ω else 0
  let w : ℕ → ℝ := fun k ↦ if hk : k < n then c (e ⟨k, hk⟩) else 0
  have hXind : iIndepFun X μ := by
    let g : {k : ℕ | k < n} → ι := fun k ↦ e ⟨k.val, k.property⟩
    have hg : Function.Injective g := fun k l hkl ↦
      Subtype.ext (by simpa [g, Fin.ext_iff] using e.injective hkl)
    have hrestrict : (fun k : {k : ℕ | k < n} ↦ X k.val) = fun k ↦ Z (g k) := by
      funext k
      simp [X, g, show k.val < n from k.property]
    refine iIndepFun.of_subtype_of_ae_eq_const_outside (s := {k : ℕ | k < n}) ?_ fun k hk ↦
      ⟨0, Filter.Eventually.of_forall fun ω ↦ by simp_all [X]⟩
    rw [hrestrict]
    exact hind.precomp hg
  have hXsym (k : ℕ) (hk : k < n) : IdentDistrib (fun ω ↦ -X k ω) (X k) μ μ := by
    simpa [X, hk] using symmetricLaw_iff.1 (hsym (e ⟨k, hk⟩)) (-1) (by simp)
  -- The real action of `NormedSpace.restrictScalars ℝ 𝕜 E` is, by definition, the action of the
  -- real scalar coerced to `𝕜`.
  have hsmul (r : ℝ) (x : E) : r • x = (r : 𝕜) • x := (rfl)
  -- By summation by parts, the contracted sum is no larger than some partial sum.
  have hsub : {ω | t < ‖∑ i, (c i : 𝕜) • Z i ω‖} ⊆
      {ω | ∃ k ≤ n, t < ‖partialSum X k ω‖} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hω hcon
    have ht : 0 ≤ t := by simpa using hcon 0 (Nat.zero_le n)
    have hw : AntitoneOn w (Set.Iio n) := fun i hi j hj hij ↦ by
      simpa [w, Set.mem_Iio.1 hi, Set.mem_Iio.1 hj] using
        hc (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
    have hw₀ : 0 ≤ w (n - 1) := by simp only [w]; split_ifs <;> simp [hc₀]
    have hw₁ : w 0 ≤ 1 := by simp only [w]; split_ifs <;> simp [hc₁]
    have habel := TauCeti.norm_sum_range_smul_le_of_antitoneOn (a := fun k ↦ X k ω)
      (fun k hk ↦ by simpa [partialSum_apply] using hcon k hk) hw hw₀
    have heq : ∑ i, (c i : 𝕜) • Z i ω = ∑ k ∈ range n, w k • X k ω := by
      rw [← e.sum_comp, ← Fin.sum_univ_eq_sum_range (fun k ↦ w k • X k ω)]
      simp [w, X, hsmul]
    rw [heq] at hω
    nlinarith
  have hsumX (ω : Ω) : partialSum X n ω = ∑ i, Z i ω := by
    rw [partialSum_apply, ← Fin.sum_univ_eq_sum_range (fun k ↦ X k ω), ← e.sum_comp]
    simp [X]
  calc μ {ω | t < ‖∑ i, (c i : 𝕜) • Z i ω‖}
      ≤ μ {ω | ∃ k ≤ n, t < ‖partialSum X k ω‖} := measure_mono hsub
    _ ≤ 2 * μ {ω | t < ‖partialSum X n ω‖} :=
        hXind.measure_exists_lt_norm_partialSum_le hXsym t
    _ = 2 * μ {ω | t < ‖∑ i, Z i ω‖} := by simp only [hsumX]

/-- **The contraction principle in tail form.** Let `Z i` be finitely many independent random
vectors in a real or complex normed space, each field-symmetric. For scalars with `‖a i‖ ≤ 1`
and every real `t`, `P(t < ‖∑ i, a i • Z i‖) ≤ 2 P(t < ‖∑ i, Z i‖)`. No moment or
integrability assumption is needed. -/
theorem measure_lt_norm_sum_smul_le (hind : iIndepFun Z μ)
    (hsym : ∀ i, SymmetricLaw 𝕜 (Z i) μ) {a : ι → 𝕜} (ha : ∀ i, ‖a i‖ ≤ 1) (t : ℝ) :
    μ {ω | t < ‖∑ i, a i • Z i ω‖} ≤ 2 * μ {ω | t < ‖∑ i, Z i ω‖} := by
  rw [measure_lt_norm_sum_smul_eq_norm hind hsym a t]
  -- Enumerate the indices so that the moduli `‖a i‖` decrease.
  let e₀ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let c : ι → ℝ := fun i ↦ ‖a i‖
  exact measure_lt_norm_sum_smul_le_of_antitone hind hsym ((Tuple.sortDesc (c ∘ e₀)).trans e₀)
    (fun i ↦ norm_nonneg _) ha (Tuple.antitone_sortDesc (c ∘ e₀)) t

/-- **The contraction principle in moment form.** Let `Z i` be finitely many independent
field-symmetric random vectors in a real or complex normed space. For scalars with `‖a i‖ ≤ 1`
and every exponent `p`, `‖∑ i, a i • Z i‖ₚ ≤ 2 ^ (1 / p) ‖∑ i, Z i‖ₚ`, where `1 / p` is read as
`p.toReal⁻¹`, so that the factor is `1` for `p = ∞`. This includes `0 < p < 1`, where the
constant one can fail. -/
theorem eLpNorm_sum_smul_le_two_rpow_inv_mul (hind : iIndepFun Z μ)
    (hsym : ∀ i, SymmetricLaw 𝕜 (Z i) μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    {a : ι → 𝕜} (ha : ∀ i, ‖a i‖ ≤ 1) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i, a i • Z i ω) p μ ≤
      2 ^ p.toReal⁻¹ * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  have hS : AEStronglyMeasurable (fun ω ↦ ∑ i, Z i ω) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hZ i
  have hT : AEStronglyMeasurable (fun ω ↦ ∑ i, a i • Z i ω) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hZ i).const_smul (a i)
  rcases eq_or_ne p 0 with rfl | hp₀
  · simp [eLpNorm_exponent_zero hT, eLpNorm_exponent_zero hS]
  rcases eq_or_ne p ∞ with rfl | hp
  · -- The essential supremum `C` of the full sum bounds the contracted sum almost surely.
    rw [eLpNorm_exponent_top hT, eLpNorm_exponent_top hS, ENNReal.toReal_top, inv_zero,
      ENNReal.rpow_zero, one_mul]
    set C := eLpNormEssSup (fun ω ↦ ∑ i, Z i ω) μ
    rcases eq_or_ne C ∞ with hC | hC
    · exact hC ▸ le_top
    have hnull : μ {ω | C.toReal < ‖∑ i, Z i ω‖} = 0 :=
      measure_eq_zero_iff_ae_notMem.2 <| ae_le_eLpNormEssSup.mono fun ω h ↦ by
        rwa [Set.mem_ofPred_eq, not_lt, ← ENNReal.ofReal_le_iff_le_toReal hC, ofReal_norm]
    have hnull' : μ {ω | C.toReal < ‖∑ i, a i • Z i ω‖} = 0 := le_antisymm
      ((measure_lt_norm_sum_smul_le hind hsym ha _).trans_eq (by rw [hnull, mul_zero]))
      zero_le
    refine eLpNormEssSup_le_of_ae_eNorm_bound <|
      (measure_eq_zero_iff_ae_notMem.1 hnull').mono fun ω h ↦ ?_
    rwa [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hC, ← not_lt]
  have hr := ENNReal.toReal_pos hp₀ hp
  have hint : ∫⁻ ω, ‖∑ i, a i • Z i ω‖ₑ ^ p.toReal ∂μ ≤
      2 * ∫⁻ ω, ‖∑ i, Z i ω‖ₑ ^ p.toReal ∂μ := by
    simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (Filter.Eventually.of_forall
        fun _ ↦ norm_nonneg _) hT.norm.aemeasurable hr,
      lintegral_rpow_eq_lintegral_meas_lt_mul _ (Filter.Eventually.of_forall
        fun _ ↦ norm_nonneg _) hS.norm.aemeasurable hr, mul_left_comm,
      ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine mul_le_mul' le_rfl (lintegral_mono fun t ↦ ?_)
    rw [← mul_assoc]
    exact mul_le_mul' (measure_lt_norm_sum_smul_le hind hsym ha t) le_rfl
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hT,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hS, one_div,
    ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le)]
  gcongr

end ProbabilityTheory.iIndepFun
