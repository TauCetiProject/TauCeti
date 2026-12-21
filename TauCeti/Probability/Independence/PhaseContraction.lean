/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistribIndep
import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction

/-!
# Contraction of independent field-symmetric summands

For independent random vectors in a real or complex normed space, invariance of all but one
marginal law under scalar phases gives the contraction principle with constant one.
The remaining vector can have any law, and no moment assumption is required. The result
includes deletion of any selection of summands by taking coefficients zero or one.

First, phase changes preserve the norm of the sum: divide the phases by the phase at the
exceptional coordinate and use independence. If the total norm is finite, reflecting a
single coordinate recovers its integrability. This permits applying the deterministic
phase contraction estimate in `Lᵖ`, including the essential supremum endpoint.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II:
  Probabilistic Methods and Operator Theory*, §6.1, pp. 5–10.
* The joint-law measurability argument follows the real-sign analogue in
  [Tau Ceti PR #61136](https://github.com/TauCetiProject/TauCeti/pull/61136).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} {Z : ι → Ω → E}

/-- Scalar phases preserve the extended norm of an independent sum when all but one
summand have phase-invariant laws. Every exponent, including infinity and those below one,
is allowed. No moment or completeness assumption is needed. -/
theorem iIndepFun.eLpNorm_sum_smul_eq_of_phase_invariant_except_one
    {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (hind : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (j : ι)
    (hs : ∀ i, i ≠ j → ∀ a : 𝕜, ‖a‖ = 1 → IdentDistrib (fun ω ↦ a • Z i ω) (Z i) μ μ)
    {u : ι → 𝕜} (hu : ∀ i, ‖u i‖ = 1) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i, u i • Z i ω) p μ = eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  have := hind.isProbabilityMeasure
  have huj : u j ≠ 0 := by intro h; simpa [h] using hu j
  let v : ι → 𝕜 := fun i ↦ (u j)⁻¹ * u i
  have hid (i : ι) : IdentDistrib (Z i) (fun ω ↦ v i • Z i ω) μ μ := by
    by_cases hij : i = j
    · subst i
      simpa [v, huj] using IdentDistrib.refl (hZ j).aemeasurable
    exact (hs i hij (v i) (by simp [v, norm_mul, norm_inv, hu])).symm
  have hjoint := IdentDistrib.pi hid hind
    (hind.comp _ fun i ↦ (continuous_const_smul (v i)).measurable)
  -- Summation need only be measurable for the joint law; the ambient space may be
  -- nonseparable. The identity map is strongly measurable for each marginal law.
  have hsum : AEStronglyMeasurable (fun z : ι → E ↦ ∑ i, z i)
      (μ.map fun ω i ↦ Z i ω) := by
    rw [hind.map_fun_eq_pi_map (fun i ↦ (hZ i).aemeasurable)]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hZ i).aestronglyMeasurable_id_map.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun i ↦ μ.map (Z i)) i).quasiMeasurePreserving
  have heq := (hjoint.comp_of_aemeasurable hsum.aemeasurable).eLpNorm_eq p
  have hfactor : (fun ω ↦ ∑ i, u i • Z i ω) =
      u j • (fun ω ↦ ∑ i, v i • Z i ω) := by
    ext ω
    simp [Finset.smul_sum, smul_smul, v, huj]
  rw [hfactor, eLpNorm_const_smul, ← ofReal_norm, hu j, ENNReal.ofReal_one, one_mul]
  exact heq.symm

/-- **Contraction with one arbitrary summand.** Independent field-symmetric random vectors,
except possibly at `j`, satisfy the `Lᵖ` contraction principle with constant one for
`1 ≤ p ≤ ∞`. Every coefficient, including that at `j`, may have modulus at most `M`.
No integrability of the summands or their sum is assumed. -/
theorem iIndepFun.eLpNorm_sum_smul_le_of_phase_invariant_except_one
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (hind : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (j : ι)
    (hs : ∀ i, i ≠ j → ∀ a : 𝕜, ‖a‖ = 1 → IdentDistrib (fun ω ↦ a • Z i ω) (Z i) μ μ)
    {a : ι → 𝕜} {M : ℝ≥0} (ha : ∀ i, ‖a i‖ ≤ M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i, a i • Z i ω) p μ ≤
      M * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  classical
  by_cases hM : M = 0
  · subst M
    have hz : ∀ i, a i = 0 := fun i ↦ norm_le_zero_iff.mp (ha i)
    simp [hz]
  by_cases htop : eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ = ∞
  · simp [htop, hM]
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsum : MemLp (fun ω ↦ ∑ i, Z i ω) p μ :=
    (memLp_iff_eLpNorm_of_pos hp0).2 (lt_top_iff_ne_top.mpr htop)
  have hmem (i : ι) : MemLp (Z i) p μ := by
    let ε : ι → 𝕜 := Function.update (fun _ ↦ 1) i (-1)
    have hε : ∀ k, ‖ε k‖ = 1 := by intro k; by_cases h : k = i <;> simp [ε, h]
    have hreflect : MemLp (fun ω ↦ ∑ k, ε k • Z k ω) p μ := by
      rw [memLp_iff_eLpNorm_of_pos hp0,
        hind.eLpNorm_sum_smul_eq_of_phase_invariant_except_one hZ j hs hε p]
      exact hsum.eLpNorm_lt_top
    have hid : Z i = (2⁻¹ : 𝕜) •
        ((fun ω ↦ ∑ k, Z k ω) - fun ω ↦ ∑ k, ε k • Z k ω) := by
      ext ω
      simp only [Pi.smul_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp [ε, ← two_smul 𝕜, smul_smul]
      · intro k _ hki
        simp [ε, hki]
      · simp
    rw [hid]
    exact (hsum.sub hreflect).const_smul _
  have hbound := eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp
    (s := Finset.univ) (fun i _ ↦ hmem i)
    (fun u hu ↦ by simpa only [Finset.sum_fn, Pi.smul_apply] using
      (hind.eLpNorm_sum_smul_eq_of_phase_invariant_except_one hZ j hs hu p).le)
    (fun i _ ↦ ha i)
  simpa only [Finset.sum_fn, Pi.smul_apply] using hbound

end ProbabilityTheory
