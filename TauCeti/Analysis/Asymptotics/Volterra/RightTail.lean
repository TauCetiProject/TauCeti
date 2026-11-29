/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.ParametricIntegral.MovingEndpoint
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.ODE.Gronwall.Tail
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.Order.Interval.Basic

/-!
# Right-tail Volterra integral equations on order-connected sets

This file proves existence, growth, uniqueness, sharper constant-bound estimates, `C¹`
regularity, and derivative bounds for the right-tail Volterra integral equation
`h x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h v)` on an order-connected set `I ⊆ ℝ`.

See `TauCeti.Analysis.Asymptotics.Volterra` for the full module interface, left-tail equations, and
the half-line `(a, ∞)` specialization `TauCeti.exists_volterra_solution`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974; reprinted
  A K Peters, 1997. Chapter 6, §10.
* NIST Digital Library of Mathematical Functions, §2.7(iii), <https://dlmf.nist.gov/2.7.iii>.
-/

public section

open Asymptotics Filter Set MeasureTheory Function
open scoped Nat Topology

namespace TauCeti

section RightTail

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] {I : Set ℝ} {K : ℝ → ℝ → 𝕜} {J : ℝ → E} {ψ : ℝ → 𝕜} {P Q : ℝ → ℝ}

omit [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- The forcing weights `Q v * ‖J v‖` are nonnegative on `I`. -/
private lemma forcing_weight_nonneg (hQ0 : ∀ v ∈ I, 0 ≤ Q v) :
    ∀ v ∈ I, 0 ≤ Q v * ‖J v‖ :=
  fun v hv ↦ mul_nonneg (hQ0 v hv) (norm_nonneg _)

/-- The coefficient weights `P v * Q v * ‖ψ v‖` are nonnegative on `I`. -/
private lemma coeff_weight_nonneg (hP0 : ∀ v ∈ I, 0 ≤ P v) (hQ0 : ∀ v ∈ I, 0 ≤ Q v) :
    ∀ v ∈ I, 0 ≤ P v * Q v * ‖ψ v‖ :=
  fun v hv ↦ mul_nonneg (mul_nonneg (hP0 v hv) (hQ0 v hv)) (norm_nonneg _)

omit [NormedSpace ℝ E] in
/-- Triangle inequality for the Volterra forcing integrand `J v + ψ v • h v`. -/
private lemma norm_add_smul_le {h : ℝ → E} (v : ℝ) :
    ‖J v + ψ v • h v‖ ≤ ‖J v‖ + ‖ψ v‖ * ‖h v‖ :=
  (norm_add_le _ _).trans_eq (by rw [norm_smul])

omit [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- The tail integrals `∫ v in I ∩ Ioi x, Q v * ‖J v‖` are nonnegative. -/
private lemma integral_forcing_weight_nonneg (hI : MeasurableSet I)
    (hQ0 : ∀ v ∈ I, 0 ≤ Q v) (x : ℝ) :
    0 ≤ ∫ v in I ∩ Ioi x, Q v * ‖J v‖ :=
  setIntegral_nonneg (hI.inter measurableSet_Ioi)
    fun v hv ↦ forcing_weight_nonneg (J := J) hQ0 v hv.1

omit [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- The tail integrals `∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖` are nonnegative. -/
private lemma integral_coeff_weight_nonneg (hI : MeasurableSet I)
    (hP0 : ∀ v ∈ I, 0 ≤ P v) (hQ0 : ∀ v ∈ I, 0 ≤ Q v) (x : ℝ) :
    0 ≤ ∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖ :=
  setIntegral_nonneg (hI.inter measurableSet_Ioi)
    fun v hv ↦ coeff_weight_nonneg (ψ := ψ) hP0 hQ0 v hv.1

/-- The increments of the Picard iteration for the Volterra equation on `I`: the `0`-th is
`x ↦ ∫ v in I ∩ Ioi x, K x v • J v`, and each further one applies
`F ↦ (x ↦ ∫ v in I ∩ Ioi x, K x v • ψ v • F v)` to the previous one. -/
private noncomputable def picardTermOn (I : Set ℝ) (K : ℝ → ℝ → 𝕜) (J : ℝ → E) (ψ : ℝ → 𝕜) :
    ℕ → ℝ → E
  | 0, x => ∫ v in I ∩ Ioi x, K x v • J v
  | k + 1, x => ∫ v in I ∩ Ioi x, K x v • ψ v • picardTermOn I K J ψ k v

omit [NormedSpace ℝ E] in
/-- If `F` is continuous on a measurable set `I` with `‖F v‖ ≤ C * P v` on `I ∩ Ioi x`, then
`Q * ‖ψ • F‖` is integrable on `I ∩ Ioi x`. -/
theorem integrableOn_weight_smul_on (hI : MeasurableSet I)
    (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x))
    {F : ℝ → E} (hF : ContinuousOn F I) {x C : ℝ} (hx : x ∈ I)
    (hFle : ∀ v ∈ I ∩ Ioi x, ‖F v‖ ≤ C * P v) :
    IntegrableOn (fun v ↦ Q v * ‖ψ v • F v‖) (I ∩ Ioi x) := by
  have hcont : ContinuousOn (fun v ↦ Q v * ‖ψ v • F v‖) (I ∩ Ioi x) :=
    (hQ.mul (hψ.smul hF).norm).mono inter_subset_left
  refine Integrable.mono' ((hΨ x hx).const_mul C)
    (hcont.aestronglyMeasurable (hI.inter measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem (hI.inter measurableSet_Ioi)] with v hv
  have hQψ : 0 ≤ Q v * ‖ψ v‖ := mul_nonneg (hQ0 v hv.1) (norm_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hQ0 v hv.1)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))), ← mul_assoc]
  calc Q v * ‖ψ v‖ * ‖F v‖ ≤ Q v * ‖ψ v‖ * (C * P v) :=
        mul_le_mul_of_nonneg_left (hFle v hv) hQψ
    _ = C * (P v * Q v * ‖ψ v‖) := by ring

omit [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- For `x ≤ v` in a measurable set `I` and `f` monotone and nonnegative on `[0, ∞)`, the bound
`P v * Φ v * f (Ψ v)` at `v` is at most `Φ x * f (Ψ x) * P v`. -/
private lemma mul_tail_le_of_le_on (hI : MeasurableSet I) (hP0 : ∀ x ∈ I, 0 ≤ P x)
    (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x))
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0)) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    {x v : ℝ} (hx : x ∈ I) (hv : v ∈ I) (hxv : x ≤ v) :
    P v * (∫ u in I ∩ Ioi v, Q u * ‖J u‖) * f (∫ u in I ∩ Ioi v, P u * Q u * ‖ψ u‖) ≤
      (∫ u in I ∩ Ioi x, Q u * ‖J u‖) * f (∫ u in I ∩ Ioi x, P u * Q u * ‖ψ u‖) * P v := by
  have hPv := hP0 v hv
  have hΦx : 0 ≤ ∫ u in I ∩ Ioi x, Q u * ‖J u‖ := integral_forcing_weight_nonneg hI hQ0 x
  have hΨv : 0 ≤ ∫ u in I ∩ Ioi v, P u * Q u * ‖ψ u‖ :=
    integral_coeff_weight_nonneg hI hP0 hQ0 v
  have hΨle := antitoneOn_integral_inter_Ioi (μ := volume) (I := I)
    ((ae_restrict_iff' hI).2 (ae_of_all _ (coeff_weight_nonneg (ψ := ψ) hP0 hQ0))) hΨ hx hv hxv
  have hfv := hf0 _ hΨv
  calc _ ≤ P v * (∫ u in I ∩ Ioi x, Q u * ‖J u‖) *
        f (∫ u in I ∩ Ioi x, P u * Q u * ‖ψ u‖) := by
        gcongr P v * ?_ * ?_
        · exact antitoneOn_integral_inter_Ioi (μ := volume) (I := I)
            ((ae_restrict_iff' hI).2 (ae_of_all _ (forcing_weight_nonneg (J := J) hQ0)))
            hΦ hx hv hxv
        · exact hf hΨv (hΨv.trans hΨle) hΨle
    _ = _ := by ring

section Iteration

variable (hI : I.OrdConnected)
  (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2})
  (hJ : ContinuousOn J I) (hψ : ContinuousOn ψ I)
  (hP : ContinuousOn P I) (hQ : ContinuousOn Q I)
  (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
  (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v)
  (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x))
  (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x))

include hI hK hJ hψ hP hQ hP0 hQ0 hKle hΦ hΨ

/-- The Picard increments are continuous on `I`, and the `k`-th is bounded by
`P x * Φ x * (Ψ x ^ k / k!)`. -/
private lemma picardTermOn_spec (k : ℕ) :
    ContinuousOn (picardTermOn I K J ψ k) I ∧ ∀ x ∈ I, ‖picardTermOn I K J ψ k x‖ ≤
      P x * (∫ v in I ∩ Ioi x, Q v * ‖J v‖) *
        ((∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖) ^ k / k !) := by
  induction k with
  | zero =>
    refine ⟨continuousOn_integral_kernel_smul_inter_Ioi hI hK hKle hP hQ0
      (hJ.aestronglyMeasurable hI.measurableSet) hΦ, fun x hx ↦ ?_⟩
    simpa [picardTermOn] using norm_integral_kernel_smul_inter_Ioi_le hI.measurableSet (hKle x hx)
      (hΦ x hx)
  | succ k ih =>
    obtain ⟨hcont, hle⟩ := ih
    have hFint : ∀ x ∈ I,
        IntegrableOn (fun v ↦ Q v * ‖ψ v • picardTermOn I K J ψ k v‖) (I ∩ Ioi x) :=
      fun x hx ↦ integrableOn_weight_smul_on hI.measurableSet hψ hQ hQ0 hΨ hcont hx
        (C := (∫ v in I ∩ Ioi x, Q v * ‖J v‖) *
          ((∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖) ^ k / k !)) fun v hv ↦
        (hle v hv.1).trans (mul_tail_le_of_le_on hI.measurableSet hP0 hQ0 hΦ hΨ
          (f := fun t ↦ t ^ k / k !) (fun s (hs : 0 ≤ s) _ _ hst ↦ by dsimp only; gcongr)
          (fun _ _ ↦ by positivity) hx hv.1 hv.2.le)
    refine ⟨continuousOn_integral_kernel_smul_inter_Ioi hI hK hKle hP hQ0
      ((hψ.smul hcont).aestronglyMeasurable hI.measurableSet) hFint, fun x hx ↦ ?_⟩
    set Φx := ∫ v in I ∩ Ioi x, Q v * ‖J v‖
    set g : ℝ → ℝ := fun v ↦ P v * Q v * ‖ψ v‖ with hg
    refine (norm_integral_kernel_smul_inter_Ioi_le hI.measurableSet (hKle x hx)
      (hFint x hx)).trans ?_
    have hint : ∫ v in I ∩ Ioi x, Q v * ‖ψ v • picardTermOn I K J ψ k v‖ ≤
        Φx * ∫ v in I ∩ Ioi x, g v * ((∫ u in I ∩ Ioi v, g u) ^ k / k !) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hFint x hx)
        (((hΨ x hx).mul_pow_integral_inter_Ioi_div_factorial hI.measurableSet k).const_mul _)
        (hI.measurableSet.inter measurableSet_Ioi) fun v hv ↦ ?_
      have := hP0 v hv.1
      have := hQ0 v hv.1
      have : 0 ≤ ∫ u in I ∩ Ioi v, g u :=
        integral_coeff_weight_nonneg (ψ := ψ) hI.measurableSet hP0 hQ0 v
      have hΦle : ∫ u in I ∩ Ioi v, Q u * ‖J u‖ ≤ Φx :=
        antitoneOn_integral_inter_Ioi (μ := volume) (I := I)
          ((ae_restrict_iff' hI.measurableSet).2 (ae_of_all _ (forcing_weight_nonneg (J := J) hQ0)))
          hΦ hx hv.1 hv.2.le
      rw [norm_smul, ← mul_assoc]
      calc Q v * ‖ψ v‖ * ‖picardTermOn I K J ψ k v‖
          ≤ Q v * ‖ψ v‖ * (P v * Φx * ((∫ u in I ∩ Ioi v, g u) ^ k / k !)) := by
            grw [hle v hv.1, hΦle]
        _ = Φx * (g v * ((∫ u in I ∩ Ioi v, g u) ^ k / k !)) := by simp only [hg]; ring
    rw [(hΨ x hx).integral_inter_Ioi_mul_pow_integral_inter_Ioi_div_factorial
      hI.measurableSet k] at hint
    calc P x * ∫ v in I ∩ Ioi x, Q v * ‖ψ v • picardTermOn I K J ψ k v‖
        ≤ P x * (Φx * ((∫ u in I ∩ Ioi x, g u) ^ (k + 1) / (k + 1)!)) :=
          mul_le_mul_of_nonneg_left hint (hP0 x hx)
      _ = P x * Φx * ((∫ u in I ∩ Ioi x, g u) ^ (k + 1) / (k + 1)!) := by ring

/-- At points `v ≥ x` in `I`, the `k`-th Picard increment is at most
`Φ x * (Ψ x ^ k / k!) * P v`. -/
private lemma norm_picardTermOn_le_of_le (k : ℕ) {x v : ℝ} (hx : x ∈ I) (hv : v ∈ I)
    (hxv : x ≤ v) :
    ‖picardTermOn I K J ψ k v‖ ≤ (∫ u in I ∩ Ioi x, Q u * ‖J u‖) *
      ((∫ u in I ∩ Ioi x, P u * Q u * ‖ψ u‖) ^ k / k !) * P v :=
  ((picardTermOn_spec hI hK hJ hψ hP hQ hP0 hQ0 hKle hΦ hΨ k).2 v hv).trans
    (mul_tail_le_of_le_on hI.measurableSet hP0 hQ0 hΦ hΨ (f := fun t ↦ t ^ k / k !)
      (fun s (hs : 0 ≤ s) _ _ hst ↦ by dsimp only; gcongr)
      (fun _ _ ↦ by positivity) hx hv hxv)

/-- The sum of the Picard increments is bounded by `P x * Φ x * exp (Ψ x)`. -/
private lemma norm_tsum_picardTermOn_le {x : ℝ} (hx : x ∈ I) :
    ‖∑' k, picardTermOn I K J ψ k x‖ ≤ P x * (∫ v in I ∩ Ioi x, Q v * ‖J v‖) *
      Real.exp (∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖) :=
  tsum_of_norm_bounded
    ((Real.hasSum_pow_div_factorial (∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖)).mul_left
      (P x * ∫ v in I ∩ Ioi x, Q v * ‖J v‖))
    fun k ↦ (picardTermOn_spec hI hK hJ hψ hP hQ hP0 hQ0 hKle hΦ hΨ k).2 x hx

variable [CompleteSpace E]

/-- The Picard increments are summable at every point of `I`. -/
private lemma summable_picardTermOn {x : ℝ} (hx : x ∈ I) :
    Summable fun k ↦ picardTermOn I K J ψ k x :=
  ((Real.summable_pow_div_factorial (∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖)).mul_left
    (P x * ∫ v in I ∩ Ioi x, Q v * ‖J v‖)).of_norm_bounded
    fun k ↦ (picardTermOn_spec hI hK hJ hψ hP hQ hP0 hQ0 hKle hΦ hΨ k).2 x hx

/-- The sum of the Picard increments is continuous on `I`. -/
private lemma continuousOn_tsum_picardTermOn :
    ContinuousOn (fun x ↦ ∑' k, picardTermOn I K J ψ k x) I := by
  intro x₀ hx₀
  obtain ⟨c, d, hcdI, _, hx₀cd, hcdN⟩ := hI.exists_Icc_mem_nhdsWithin hx₀ hx₀
  obtain ⟨hcx₀, hx₀d⟩ := hx₀cd
  have hcI : c ∈ I := hcdI ⟨le_rfl, hcx₀.trans hx₀d⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hP.mono hcdI)
  refine ((continuousOn_tsum
    (fun k ↦ (picardTermOn_spec hI hK hJ hψ hP hQ hP0 hQ0 hKle hΦ hΨ k).1.mono hcdI)
    ((Real.summable_pow_div_factorial (∫ v in I ∩ Ioi c, P v * Q v * ‖ψ v‖)).mul_left
      ((∫ v in I ∩ Ioi c, Q v * ‖J v‖) * M))
    fun k x hx ↦ ?_) x₀ ⟨hcx₀, hx₀d⟩).mono_of_mem_nhdsWithin hcdN
  have := integral_forcing_weight_nonneg (J := J) hI.measurableSet hQ0 c
  have := integral_coeff_weight_nonneg (ψ := ψ) hI.measurableSet hP0 hQ0 c
  refine (norm_picardTermOn_le_of_le hI hK hJ hψ hP hQ hP0 hQ0 hKle hΦ hΨ k hcI (hcdI hx)
    hx.1).trans ?_
  calc _ ≤ (∫ u in I ∩ Ioi c, Q u * ‖J u‖) *
        ((∫ u in I ∩ Ioi c, P u * Q u * ‖ψ u‖) ^ k / k !) * M :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x hx)) (by positivity)
    _ = _ := by ring

/-- The sum of the Picard increments solves the Volterra equation on `I`. -/
private lemma tsum_picardTermOn_eq {x : ℝ} (hx : x ∈ I) :
    ∑' k, picardTermOn I K J ψ k x = ∫ v in I ∩ Ioi x,
      K x v • (J v + ψ v • ∑' k, picardTermOn I K J ψ k v) := by
  set T := picardTermOn I K J ψ
  set h : ℝ → E := fun x ↦ ∑' k, T k x with h_def
  have hspec := picardTermOn_spec hI hK hJ hψ hP hQ hP0 hQ0 hKle hΦ hΨ
  have hcont : ContinuousOn h I :=
    continuousOn_tsum_picardTermOn hI hK hJ hψ hP hQ hP0 hQ0 hKle hΦ hΨ
  -- split the integral into its `J`-part and its `h`-part
  have hψh : IntegrableOn (fun v ↦ Q v * ‖ψ v • h v‖) (I ∩ Ioi x) :=
    integrableOn_weight_smul_on hI.measurableSet hψ hQ hQ0 hΨ hcont hx
      (C := (∫ u in I ∩ Ioi x, Q u * ‖J u‖) * Real.exp (∫ u in I ∩ Ioi x, P u * Q u * ‖ψ u‖))
      fun v hv ↦
        (norm_tsum_picardTermOn_le hI hK hJ hψ hP hQ hP0 hQ0 hKle hΦ hΨ hv.1).trans
          (mul_tail_le_of_le_on hI.measurableSet hP0 hQ0 hΦ hΨ (Real.exp_monotone.monotoneOn _)
            (fun _ _ ↦ (Real.exp_pos _).le) hx hv.1 hv.2.le)
  have hKJ : IntegrableOn (fun v ↦ K x v • J v) (I ∩ Ioi x) :=
    integrableOn_kernel_smul_inter_Ioi_of_continuousOn hI.measurableSet hK hKle hJ hx (hΦ x hx)
  have hKψh : IntegrableOn (fun v ↦ K x v • ψ v • h v) (I ∩ Ioi x) :=
    integrableOn_kernel_smul_inter_Ioi_of_continuousOn hI.measurableSet hK hKle (hψ.smul hcont) hx
      hψh
  simp only [smul_add]
  rw [integral_add hKJ hKψh]
  -- expand `h v` as the series of increments and interchange the sum and the integral
  set Φx := ∫ u in I ∩ Ioi x, Q u * ‖J u‖
  set Ψx := ∫ u in I ∩ Ioi x, P u * Q u * ‖ψ u‖
  have hTle : ∀ k, ∀ v ∈ I, x ≤ v → ‖T k v‖ ≤ Φx * (Ψx ^ k / k !) * P v := fun k _ hv hxv ↦
    norm_picardTermOn_le_of_le hI hK hJ hψ hP hQ hP0 hQ0 hKle hΦ hΨ k hx hv hxv
  have hFk : ∀ k, IntegrableOn (fun v ↦ K x v • ψ v • T k v) (I ∩ Ioi x) := fun k ↦
    integrableOn_kernel_smul_inter_Ioi_of_continuousOn hI.measurableSet hK hKle
      (hψ.smul (hspec k).1) hx
      (integrableOn_weight_smul_on hI.measurableSet hψ hQ hQ0 hΨ (hspec k).1 hx
        fun v hv ↦ hTle k v hv.1 hv.2.le)
  have hsum : Summable fun k ↦ ∫ v in I ∩ Ioi x, ‖K x v • ψ v • T k v‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ((Real.summable_pow_div_factorial Ψx).mul_left (P x * Φx * Ψx))
    refine (setIntegral_mono_on (hFk k).norm
      ((hΨ x hx).const_mul (P x * Φx * (Ψx ^ k / k !)))
      (hI.measurableSet.inter measurableSet_Ioi) fun v hv ↦ ?_).trans_eq
      (by rw [integral_const_mul]; ring)
    refine (norm_kernel_smul_le (hKle x hx) hv.1 hv.2.le _).trans ?_
    rw [norm_smul]
    have := hP0 x hx
    have := hQ0 v hv.1
    calc P x * (Q v * (‖ψ v‖ * ‖T k v‖))
        ≤ P x * (Q v * (‖ψ v‖ * (Φx * (Ψx ^ k / k !) * P v))) := by grw [hTle k v hv.1 hv.2.le]
      _ = P x * Φx * (Ψx ^ k / k !) * (P v * Q v * ‖ψ v‖) := by ring
  have hser := hasSum_integral_of_summable_integral_norm hFk hsum
  have hinner : ∀ v, ∑' k, K x v • ψ v • T k v = K x v • ψ v • h v := fun v ↦ by
    rw [h_def, tsum_const_smul'', tsum_const_smul'']
  simp only [hinner] at hser
  calc h x = T 0 x + ∑' k, T (k + 1) x := (summable_picardTermOn hI hK hJ hψ hP hQ hP0 hQ0 hKle
        hΦ hΨ hx).tsum_eq_zero_add
    _ = _ := by rw [← hser.tsum_eq]; simp only [T, picardTermOn]

end Iteration

/-- **Volterra integral equations, existence on an interval.** Let `I ⊆ ℝ` be order-connected (for
instance `(a, b)`, `[a, b)`, or `(a, ∞)`), let `K` be continuous on
`{(x, v) | x ∈ I ∧ v ∈ I ∧ x ≤ v}` with `‖K x v‖ ≤ P x * Q v` there, where `P, Q ≥ 0` are
continuous on `I`, and let `J`, `ψ` be continuous on `I` such that
`Φ x = ∫ v in I ∩ Ioi x, Q v * ‖J v‖` and `Ψ x = ∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖` converge
for every `x ∈ I`. Then the Volterra integral equation
`h x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h v)` has a continuous solution on `I` satisfying
`‖h x‖ ≤ P x * Φ x * exp (Ψ x)` for every `x ∈ I` (the existence part of Olver, Chapter 6,
Theorem 10.1). -/
theorem exists_volterra_solution_on [CompleteSpace E] (hI : I.OrdConnected)
    (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2})
    (hJ : ContinuousOn J I) (hψ : ContinuousOn ψ I)
    (hP : ContinuousOn P I) (hQ : ContinuousOn Q I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x)) :
    ∃ h : ℝ → E, ContinuousOn h I ∧
      (∀ x ∈ I, h x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h v)) ∧
      ∀ x ∈ I, ‖h x‖ ≤ P x * (∫ v in I ∩ Ioi x, Q v * ‖J v‖) *
        Real.exp (∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖) :=
  ⟨fun x ↦ ∑' k, picardTermOn I K J ψ k x,
    continuousOn_tsum_picardTermOn hI hK hJ hψ hP hQ hP0 hQ0 hKle hΦ hΨ,
    fun _ hx ↦ tsum_picardTermOn_eq hI hK hJ hψ hP hQ hP0 hQ0 hKle hΦ hΨ hx,
    fun _ hx ↦ norm_tsum_picardTermOn_le hI hK hJ hψ hP hQ hP0 hQ0 hKle hΦ hΨ hx⟩

/-! ### Growth, uniqueness, and sharper exponential bounds -/

omit [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- Any function satisfying the Volterra bound `‖h x‖ ≤ P x * Φ x * exp (Ψ x)` on a measurable
set `I` is `O(P)` uniformly on `I ∩ Ici x` for every `x ∈ I`. -/
theorem isBigO_principal_inter_Ici_of_norm_le_volterra_bound_on (hI : MeasurableSet I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x))
    {h : ℝ → E}
    (hh : ∀ x ∈ I, ‖h x‖ ≤ P x * (∫ v in I ∩ Ioi x, Q v * ‖J v‖) *
      Real.exp (∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖)) :
    ∀ x ∈ I, h =O[𝓟 (I ∩ Ici x)] P := fun x hx ↦
  (isBigO_principal_iff_of_nonneg fun v (hv : v ∈ I ∩ Ici x) ↦ hP0 v hv.1).2
    ⟨(∫ u in I ∩ Ioi x, Q u * ‖J u‖) * Real.exp (∫ u in I ∩ Ioi x, P u * Q u * ‖ψ u‖),
      fun v hv ↦ (hh v hv.1).trans (mul_tail_le_of_le_on hI hP0 hQ0 hΦ hΨ
        (Real.exp_monotone.monotoneOn _) (fun _ _ ↦ (Real.exp_pos _).le) hx hv.1 hv.2)⟩

omit [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- Any function satisfying the Volterra bound `‖h x‖ ≤ P x * Φ x * exp (Ψ x)` on `I` is `O(P)`
towards the right endpoint of `I`. -/
theorem isBigO_of_norm_le_volterra_bound_on (hI : MeasurableSet I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x))
    {h : ℝ → E}
    (hh : ∀ x ∈ I, ‖h x‖ ≤ P x * (∫ v in I ∩ Ioi x, Q v * ‖J v‖) *
      Real.exp (∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖)) :
    h =O[map ((↑) : I → ℝ) atTop] P := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hbot : map ((↑) : (∅ : Set ℝ) → ℝ) atTop = ⊥ := by
      ext s; simp [Set.eq_univ_of_forall]
    simp [hbot]
  have : Nonempty I := ⟨⟨x₀, hx₀⟩⟩
  refine (isBigO_principal_inter_Ici_of_norm_le_volterra_bound_on hI hP0 hQ0 hΦ hΨ hh x₀ hx₀).mono
    (le_principal_iff.2 (eventually_map.2 (eventually_atTop.2
      ⟨⟨x₀, hx₀⟩, fun v hv ↦ ⟨v.property, hv⟩⟩)))

omit [NormedSpace ℝ E] in
/-- If `h` is continuous on `I` and `h = O(P)` towards the right endpoint of `I`, then
`Q * ‖ψ • h‖` is integrable on every right tail `I ∩ Ioi x` (`x ∈ I`). -/
theorem integrableOn_weight_smul_of_isBigO (hI : I.OrdConnected)
    (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x))
    {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atTop] P)
    {x : ℝ} (hx : x ∈ I) :
    IntegrableOn (fun v ↦ Q v * ‖ψ v • h v‖) (I ∩ Ioi x) := by
  have hO' : (fun v ↦ Q v * ‖ψ v • h v‖) =O[map ((↑) : I → ℝ) atTop] fun v ↦ P v * Q v * ‖ψ v‖ := by
    rw [Asymptotics.isBigO_iff] at hO ⊢
    obtain ⟨C, hC⟩ := hO
    refine ⟨C, ?_⟩
    rw [eventually_map] at hC ⊢
    filter_upwards [hC] with v hv
    have hQv := hQ0 v v.property
    have hPv := hP0 v v.property
    rw [Real.norm_of_nonneg (mul_nonneg hQv (norm_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg hPv hQv) (norm_nonneg _)), norm_smul]
    calc Q v * (‖ψ v‖ * ‖h v‖) ≤ Q v * (‖ψ v‖ * (C * ‖P v‖)) := by gcongr
      _ = C * (P v * Q v * ‖ψ v‖) := by rw [Real.norm_of_nonneg hPv]; ring
  exact (hQ.mul (hψ.smul hh).norm).locallyIntegrableOn hI.measurableSet
    |>.integrableOn_inter_Ioi_of_isBigO hI hO' hx (hΨ x hx)

omit [NormedSpace ℝ E] in
/-- If `h` is continuous on `I` and `h = O(P)` towards the right endpoint of `I`, then
`Q * ‖J + ψ • h‖` is integrable on every right tail `I ∩ Ioi x` (`x ∈ I`). -/
theorem integrableOn_forcing_add_smul_of_isBigO (hI : I.OrdConnected)
    (hJ : ContinuousOn J I) (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x))
    {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atTop] P)
    {x : ℝ} (hx : x ∈ I) :
    IntegrableOn (fun v ↦ Q v * ‖J v + ψ v • h v‖) (I ∩ Ioi x) := by
  have hψh := integrableOn_weight_smul_of_isBigO hI hψ hQ hP0 hQ0 hΨ hh hO hx
  refine Integrable.mono' ((hΦ x hx).add hψh)
    ((hQ.mul (hJ.add (hψ.smul hh)).norm).mono inter_subset_left |>.aestronglyMeasurable
      (hI.measurableSet.inter measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem (hI.measurableSet.inter measurableSet_Ioi)] with v hv
  have hQv := hQ0 v hv.1
  rw [Real.norm_of_nonneg (by positivity)]
  calc Q v * ‖J v + ψ v • h v‖ ≤ Q v * (‖J v‖ + ‖ψ v • h v‖) := by gcongr; exact norm_add_le _ _
    _ = Q v * ‖J v‖ + Q v * ‖ψ v • h v‖ := by ring

omit [NormedSpace ℝ E] in
/-- If `K x`, `J`, `ψ` and `h` are almost everywhere strongly measurable on `I ∩ Ioi x` with
respect to `μ`, `Φ x` and `Ψ x` converge, and `h = O(P)` on `I ∩ Ici x`, then the Volterra
integrand `v ↦ K x v • (J v + ψ v • h v)` is integrable on `I ∩ Ioi x`. -/
theorem integrableOn_volterra_of_isBigO_on {μ : Measure ℝ} (hI : MeasurableSet I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v)
    {x : ℝ} (hx : x ∈ I)
    (hKm : AEStronglyMeasurable (K x) (μ.restrict (I ∩ Ioi x)))
    (hJm : AEStronglyMeasurable J (μ.restrict (I ∩ Ioi x)))
    (hψm : AEStronglyMeasurable ψ (μ.restrict (I ∩ Ioi x)))
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x) μ)
    (hΨ : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x) μ) {h : ℝ → E}
    (hm : AEStronglyMeasurable h (μ.restrict (I ∩ Ioi x)))
    (hh : h =O[𝓟 (I ∩ Ici x)] P) :
    IntegrableOn (fun v ↦ K x v • (J v + ψ v • h v)) (I ∩ Ioi x) μ := by
  obtain ⟨C, hC⟩ := (isBigO_principal_iff_of_nonneg fun v (hv : v ∈ I ∩ Ici x) ↦ hP0 v hv.1).1 hh
  refine integrableOn_kernel_smul_inter_Ioi hI (hKle x hx) hKm (hJm.add (hψm.smul hm))
    (B := fun v ↦ ‖J v‖ + ‖ψ v‖ * (C * P v))
    (fun v hv ↦ (norm_add_smul_le v).trans (by gcongr; exact hC v ⟨hv.1, hv.2.le⟩)) ?_
  refine (hΦ.add (hΨ.const_mul C)).congr_fun (fun v _ ↦ ?_) (hI.inter measurableSet_Ioi)
  simp only [Pi.add_apply]; ring

/-- Every continuous solution of the Volterra equation with `h = O(P)` towards the right endpoint
of `I` satisfies `‖h v‖ ≤ C * P v` on `I ∩ Ici x` for every `x ∈ I`. -/
private lemma exists_norm_le_mul_of_isBigO (hI : I.OrdConnected)
    (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x))
    {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atTop] P)
    (heq : ∀ x ∈ I, h x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h v))
    {x : ℝ} (hx : x ∈ I) :
    ∃ C ≥ 0, ∀ v ∈ I, x ≤ v → ‖h v‖ ≤ C * P v := by
  have hψh := integrableOn_weight_smul_of_isBigO hI hψ hQ hP0 hQ0 hΨ hh hO hx
  have hSmeas : MeasurableSet (I ∩ Ioi x) := hI.measurableSet.inter measurableSet_Ioi
  have hC0 : 0 ≤ (∫ u in I ∩ Ioi x, Q u * ‖J u‖) + ∫ u in I ∩ Ioi x, Q u * ‖ψ u • h u‖ :=
    add_nonneg (integral_forcing_weight_nonneg hI.measurableSet hQ0 x)
      (setIntegral_nonneg hSmeas fun u hu ↦ mul_nonneg (hQ0 u hu.1) (norm_nonneg _))
  refine ⟨_, hC0, fun v hv hxv ↦ ?_⟩
  have hsub : I ∩ Ioi v ⊆ I ∩ Ioi x := inter_subset_inter_right I (Ioi_subset_Ioi hxv)
  have hdom : IntegrableOn (fun u ↦ P v * (Q u * ‖J u‖ + Q u * ‖ψ u • h u‖)) (I ∩ Ioi v) :=
    ((hΦ v hv).add (hψh.mono_set hsub)).const_mul (P v)
  have hbound : ‖h v‖ ≤ ∫ u in I ∩ Ioi v, P v * (Q u * ‖J u‖ + Q u * ‖ψ u • h u‖) := by
    rw [heq v hv]
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem (hI.measurableSet.inter measurableSet_Ioi)] with u hu
    refine (norm_kernel_smul_le (hKle v hv) hu.1 hu.2.le _).trans ?_
    have := hP0 v hv
    have := hQ0 u hu.1
    grw [norm_add_le, mul_add]
  have hΦle := setIntegral_mono_set (hΦ x hx)
    ((ae_restrict_iff' hSmeas).2 (ae_of_all _ fun u hu ↦ forcing_weight_nonneg (J := J) hQ0 u hu.1))
    hsub.eventuallySubset
  have hψhle := setIntegral_mono_set hψh
    ((ae_restrict_iff' hSmeas).2 (ae_of_all _ fun u hu ↦ mul_nonneg (hQ0 u hu.1) (norm_nonneg _)))
    hsub.eventuallySubset
  calc ‖h v‖ ≤ P v * ((∫ u in I ∩ Ioi v, Q u * ‖J u‖) +
        ∫ u in I ∩ Ioi v, Q u * ‖ψ u • h u‖) := by
        rwa [integral_const_mul, integral_add (hΦ v hv) (hψh.mono_set hsub)] at hbound
    _ ≤ P v * ((∫ u in I ∩ Ioi x, Q u * ‖J u‖) + ∫ u in I ∩ Ioi x, Q u * ‖ψ u • h u‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hΦle hψhle) (hP0 v hv)
    _ = _ := by ring

/-- **A priori Volterra bound on a measurable right tail.** Let `I ⊆ ℝ` be measurable,
`‖K y v‖ ≤ P y * Q v` for `y ≤ v` in `I`, `P ≥ 0` on `I`, and `Φ x = ∫ v in I ∩ Ioi x, Q v * ‖J v‖`
and `Ψ x = ∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖` converge at `x ∈ I`. Then every solution of
`h y = ∫ v in I ∩ Ioi y, K y v • (J v + ψ v • h v)` on `I ∩ Ici x` with `h = O(P)` on `I ∩ Ici x`
satisfies `‖h x‖ ≤ P x * Φ x * exp (Ψ x)`. Requires no continuity or measurability of `h`. -/
theorem norm_volterra_solution_le_of_isBigO_principal_Ici_on (hI : MeasurableSet I)
    (hP0 : ∀ v ∈ I, 0 ≤ P v) (hKle : ∀ y ∈ I, ∀ v ∈ I, y ≤ v → ‖K y v‖ ≤ P y * Q v)
    {x : ℝ} (hx : x ∈ I) {h : ℝ → E}
    (h_eq : ∀ y ∈ I, x ≤ y → h y = ∫ v in I ∩ Ioi y, K y v • (J v + ψ v • h v))
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x))
    (hΨ : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x))
    (h_isBigO : h =O[𝓟 (I ∩ Ici x)] P) :
    ‖h x‖ ≤ P x * (∫ v in I ∩ Ioi x, Q v * ‖J v‖) *
      Real.exp (∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖) := by
  rcases (hP0 x hx).eq_or_lt with hPx | hPx
  · rw [← hPx, zero_mul, zero_mul, h_eq x hx le_rfl]
    refine (norm_integral_le_of_norm_le (g := fun _ ↦ (0 : ℝ)) (integrable_zero _ _ _)
      ?_).trans_eq (by simp)
    filter_upwards [ae_restrict_mem (hI.inter measurableSet_Ioi)] with v hv
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right ((hKle x hx v hv.1 hv.2.le).trans_eq
      (by rw [← hPx, zero_mul])) (norm_nonneg _)).trans_eq (zero_mul _)
  have hQ0 : ∀ v ∈ I, x ≤ v → 0 ≤ Q v := fun v hv hxv ↦
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hKle x hx v hv hxv)) hPx
  obtain ⟨C, hC⟩ :=
    (isBigO_principal_iff_of_nonneg fun v (hv : v ∈ I ∩ Ici x) ↦ hP0 v hv.1).1 h_isBigO
  have hΨ' : IntegrableOn (fun v ↦ P v * (Q v * ‖ψ v‖)) (I ∩ Ioi x) := by
    simpa only [mul_assoc] using hΨ
  simpa only [mul_assoc] using le_mul_exp_integral_inter_Ioi_of_le_mul_add_integral_inter_Ioi hI
    (u := fun y ↦ ‖h y‖) (A := ∫ v in I ∩ Ioi x, Q v * ‖J v‖) hx hΨ'
    (fun y hy hxy ↦ hC y ⟨hy, hxy⟩) fun y hy hxy b hb hgb ↦ by
    have hsub : I ∩ Ioi y ⊆ I ∩ Ioi x := inter_subset_inter_right I (Ioi_subset_Ioi hxy)
    have hJy := hΦ.mono_set hsub
    rw [h_eq y hy hxy]
    calc ‖∫ v in I ∩ Ioi y, K y v • (J v + ψ v • h v)‖
        ≤ ∫ v in I ∩ Ioi y, P y * (Q v * ‖J v‖ + Q v * ‖ψ v‖ * b v) := by
          refine norm_integral_le_of_norm_le ((hJy.add hgb).const_mul (P y)) ?_
          filter_upwards [ae_restrict_mem (hI.inter measurableSet_Ioi)] with v hv
          have hQv := hQ0 v hv.1 (hxy.trans hv.2.le)
          refine (norm_kernel_smul_le (hKle y hy) hv.1 hv.2.le _).trans ?_
          gcongr P y * ?_
          · exact hP0 y hy
          calc Q v * ‖J v + ψ v • h v‖ ≤ Q v * (‖J v‖ + ‖ψ v‖ * b v) := by
                gcongr
                exact (norm_add_smul_le v).trans (by gcongr; exact hb v hv)
            _ = _ := by ring
      _ = P y * ((∫ v in I ∩ Ioi y, Q v * ‖J v‖) + ∫ v in I ∩ Ioi y, Q v * ‖ψ v‖ * b v) := by
          rw [integral_const_mul, integral_add hJy hgb]
      _ ≤ P y * ((∫ v in I ∩ Ioi x, Q v * ‖J v‖) + ∫ v in I ∩ Ioi y, Q v * ‖ψ v‖ * b v) := by
          refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (hP0 y hy)
          exact setIntegral_mono_set hΦ ((ae_restrict_iff' (hI.inter measurableSet_Ioi)).2
            (ae_of_all _ fun v hv ↦ mul_nonneg (hQ0 v hv.1 hv.2.le) (norm_nonneg _)))
            hsub.eventuallySubset

/-- **Volterra integral equations, uniqueness among solutions with integrable integrands.** Let
`I ⊆ ℝ` be measurable, `‖K x v‖ ≤ P x * Q v` for `x ≤ v` in `I` with `P ≥ 0`, and
`Ψ x = ∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖` converge for every `x ∈ I`. Then any two solutions
`h₁, h₂` on `I` whose integrands are integrable on `I ∩ Ioi x` and which are `O(P)` on `I ∩ Ici x`
for every `x ∈ I` agree on `I`. -/
theorem volterra_solution_eqOn_of_integrableOn (hI : MeasurableSet I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v)
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x)) {h₁ h₂ : ℝ → E}
    (h₁_int : ∀ x ∈ I, IntegrableOn (fun v ↦ K x v • (J v + ψ v • h₁ v)) (I ∩ Ioi x))
    (h₂_int : ∀ x ∈ I, IntegrableOn (fun v ↦ K x v • (J v + ψ v • h₂ v)) (I ∩ Ioi x))
    (h₁_eq : ∀ x ∈ I, h₁ x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h₁ v))
    (h₂_eq : ∀ x ∈ I, h₂ x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h₂ v))
    (h₁_isBigO : ∀ x ∈ I, h₁ =O[𝓟 (I ∩ Ici x)] P)
    (h₂_isBigO : ∀ x ∈ I, h₂ =O[𝓟 (I ∩ Ici x)] P) :
    EqOn h₁ h₂ I := by
  intro x hx
  have hd : ∀ y ∈ I, x ≤ y → (h₁ - h₂) y =
      ∫ v in I ∩ Ioi y, K y v • ((0 : ℝ → E) v + ψ v • (h₁ - h₂) v) := fun y hy _ ↦ by
    rw [Pi.sub_apply, h₁_eq y hy, h₂_eq y hy, ← integral_sub (h₁_int y hy) (h₂_int y hy)]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp only [Pi.sub_apply, Pi.zero_apply, zero_add, smul_sub, smul_add]
    abel
  have hle := norm_volterra_solution_le_of_isBigO_principal_Ici_on hI hP0 hKle hx hd
    (by simp) (hΨ x hx) ((h₁_isBigO x hx).sub (h₂_isBigO x hx))
  simp only [Pi.zero_apply, norm_zero, mul_zero, integral_zero, zero_mul] at hle
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

/-- **Volterra integral equations, uniqueness among measurable solutions.** Under measurable-data
hypotheses on a measurable set `I ⊆ ℝ`, any two solutions `h₁, h₂` on `I` that are
`AEStronglyMeasurable` on `I` and `O(P)` on `I ∩ Ici x` for every `x ∈ I` agree on `I`. -/
theorem volterra_solution_eqOn_of_aestronglyMeasurable (hI : MeasurableSet I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v)
    (hKm : ∀ x ∈ I, AEStronglyMeasurable (K x) (volume.restrict (I ∩ Ioi x)))
    (hJm : AEStronglyMeasurable J (volume.restrict I))
    (hψm : AEStronglyMeasurable ψ (volume.restrict I))
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x)) {h₁ h₂ : ℝ → E}
    (h₁_meas : AEStronglyMeasurable h₁ (volume.restrict I))
    (h₂_meas : AEStronglyMeasurable h₂ (volume.restrict I))
    (h₁_eq : ∀ x ∈ I, h₁ x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h₁ v))
    (h₂_eq : ∀ x ∈ I, h₂ x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h₂ v))
    (h₁_isBigO : ∀ x ∈ I, h₁ =O[𝓟 (I ∩ Ici x)] P)
    (h₂_isBigO : ∀ x ∈ I, h₂ =O[𝓟 (I ∩ Ici x)] P) :
    EqOn h₁ h₂ I := by
  have hint {h : ℝ → E} (hm : AEStronglyMeasurable h (volume.restrict I))
      (hh : ∀ x ∈ I, h =O[𝓟 (I ∩ Ici x)] P) (x : ℝ) (hx : x ∈ I) :
      IntegrableOn (fun v ↦ K x v • (J v + ψ v • h v)) (I ∩ Ioi x) :=
    integrableOn_volterra_of_isBigO_on hI hP0 hKle hx (hKm x hx)
      (hJm.mono_set inter_subset_left) (hψm.mono_set inter_subset_left)
      (hΦ x hx) (hΨ x hx) (hm.mono_set inter_subset_left) (hh x hx)
  exact volterra_solution_eqOn_of_integrableOn hI hP0 hKle hΨ (hint h₁_meas h₁_isBigO)
    (hint h₂_meas h₂_isBigO) h₁_eq h₂_eq h₁_isBigO h₂_isBigO

/-- **A priori Volterra bound.** Every continuous solution `h` of the Volterra integral equation
on an order-connected set `I` with `h = O(P)` towards the right endpoint of `I` satisfies
`‖h x‖ ≤ P x * Φ x * exp (Ψ x)` for every `x ∈ I`. -/
theorem norm_volterra_solution_le_on (hI : I.OrdConnected)
    (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x))
    {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atTop] P)
    (heq : ∀ x ∈ I, h x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h v)) :
    ∀ x ∈ I, ‖h x‖ ≤ P x * (∫ v in I ∩ Ioi x, Q v * ‖J v‖) *
      Real.exp (∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖) := by
  intro x hx
  obtain ⟨C, _, hCle⟩ := exists_norm_le_mul_of_isBigO hI hψ hQ hP0 hQ0 hKle hΦ hΨ hh hO heq hx
  have hO' : h =O[𝓟 (I ∩ Ici x)] P :=
    (isBigO_principal_iff_of_nonneg fun v (hv : v ∈ I ∩ Ici x) ↦ hP0 v hv.1).2
      ⟨C, fun v hv ↦ hCle v hv.1 hv.2⟩
  exact norm_volterra_solution_le_of_isBigO_principal_Ici_on hI.measurableSet hP0 hKle hx
    (fun y hy _ ↦ heq y hy) (hΦ x hx) (hΨ x hx) hO'

/-- **Volterra integral equations, uniqueness.** Any two continuous solutions on an order-connected
set `I` that are `O(P)` towards the right endpoint of `I` agree on `I`. -/
theorem volterra_solution_eqOn (hI : I.OrdConnected)
    (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2})
    (hJ : ContinuousOn J I) (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x))
    {h₁ h₂ : ℝ → E} (hh₁ : ContinuousOn h₁ I) (hh₂ : ContinuousOn h₂ I)
    (hO₁ : h₁ =O[map ((↑) : I → ℝ) atTop] P) (hO₂ : h₂ =O[map ((↑) : I → ℝ) atTop] P)
    (heq₁ : ∀ x ∈ I, h₁ x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h₁ v))
    (heq₂ : ∀ x ∈ I, h₂ x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h₂ v)) :
    EqOn h₁ h₂ I := by
  have hO_tail {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atTop] P)
      (heq : ∀ x ∈ I, h x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h v)) :
      ∀ x ∈ I, h =O[𝓟 (I ∩ Ici x)] P := fun x hx ↦ by
    obtain ⟨C, _, hCle⟩ := exists_norm_le_mul_of_isBigO hI hψ hQ hP0 hQ0 hKle hΦ hΨ hh hO heq hx
    exact (isBigO_principal_iff_of_nonneg fun v (hv : v ∈ I ∩ Ici x) ↦ hP0 v hv.1).2
      ⟨C, fun v hv ↦ hCle v hv.1 hv.2⟩
  have hint {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atTop] P) (x : ℝ)
      (hx : x ∈ I) :
      IntegrableOn (fun v ↦ K x v • (J v + ψ v • h v)) (I ∩ Ioi x) :=
    integrableOn_kernel_smul_inter_Ioi_of_continuousOn hI.measurableSet hK hKle
      (hJ.add (hψ.smul hh)) hx
      (integrableOn_forcing_add_smul_of_isBigO hI hJ hψ hQ hP0 hQ0 hΦ hΨ hh hO hx)
  exact volterra_solution_eqOn_of_integrableOn hI.measurableSet hP0 hKle hΨ
    (hint hh₁ hO₁) (hint hh₂ hO₂) heq₁ heq₂ (hO_tail hh₁ hO₁ heq₁) (hO_tail hh₂ hO₂ heq₂)

/-- Shared `exp (∫ w) - 1` Grönwall comparison for bounded Volterra solutions on `I ∩ Ici x` when
`‖K y v‖ * ‖J v + ψ v • h v‖ ≤ w v * (1 + ‖h v‖)`. -/
private lemma norm_volterra_solution_le_exp_sub_one_of_weight (hI : MeasurableSet I) {x : ℝ}
    (hx : x ∈ I) {w : ℝ → ℝ} (hwint : IntegrableOn w (I ∩ Ioi x)) {h : ℝ → E}
    (h_isBigO : h =O[𝓟 (I ∩ Ici x)] fun _ ↦ (1 : ℝ))
    (h_eq : ∀ y ∈ I, x ≤ y → h y = ∫ v in I ∩ Ioi y, K y v • (J v + ψ v • h v))
    (hpt : ∀ y ∈ I, x ≤ y → ∀ v ∈ I ∩ Ioi y,
      ‖K y v‖ * ‖J v + ψ v • h v‖ ≤ w v * (1 + ‖h v‖)) :
    ‖h x‖ ≤ Real.exp (∫ v in I ∩ Ioi x, w v) - 1 := by
  obtain ⟨C, hC⟩ := isBigO_principal.1 h_isBigO
  have hle := le_mul_exp_integral_inter_Ioi_of_le_mul_add_integral_inter_Ioi hI
    (u := fun y ↦ 1 + ‖h y‖) (P := fun _ ↦ 1) (g := w) (A := 1) (C := 1 + C) hx
    (by simpa only [one_mul] using hwint)
    (fun y hy hxy ↦ by have := hC y ⟨hy, hxy⟩; rw [norm_one, mul_one] at this; linarith)
    fun y hy hxy b hb hgb ↦ by
      rw [one_mul, h_eq y hy hxy]
      gcongr
      refine norm_integral_le_of_norm_le hgb ?_
      filter_upwards [ae_restrict_mem (hI.inter measurableSet_Ioi)] with v hv
      have hw0 : 0 ≤ w v := nonneg_of_mul_nonneg_left
        ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hpt y hy hxy v hv)) (by positivity)
      rw [norm_smul]
      exact (hpt y hy hxy v hv).trans (mul_le_mul_of_nonneg_left (hb v hv) hw0)
  simp only [one_mul] at hle
  linarith

/-- **Volterra integral equations, sharper bound on a measurable right tail.** Let `I ⊆ ℝ` be
measurable, `‖K y v‖ ≤ Q v` for `y ≤ v` in `I`, `‖J v‖ ≤ ‖ψ v‖` on `I`, and
`Φ x = ∫ v in I ∩ Ioi x, Q v * ‖ψ v‖` converge at `x ∈ I`. Then every solution of
`h y = ∫ v in I ∩ Ioi y, K y v • (J v + ψ v • h v)` on `I ∩ Ici x` that is bounded on `I ∩ Ici x`
satisfies `‖h x‖ ≤ exp (Φ x) - 1`. -/
theorem norm_volterra_solution_le_exp_sub_one_of_isBigO_principal_Ici_on (hI : MeasurableSet I)
    (hKle : ∀ y ∈ I, ∀ v ∈ I, y ≤ v → ‖K y v‖ ≤ Q v) (hJψ : ∀ v ∈ I, ‖J v‖ ≤ ‖ψ v‖)
    {x : ℝ} (hx : x ∈ I) {h : ℝ → E}
    (h_eq : ∀ y ∈ I, x ≤ y → h y = ∫ v in I ∩ Ioi y, K y v • (J v + ψ v • h v))
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖ψ v‖) (I ∩ Ioi x))
    (h_isBigO : h =O[𝓟 (I ∩ Ici x)] fun _ ↦ (1 : ℝ)) :
    ‖h x‖ ≤ Real.exp (∫ v in I ∩ Ioi x, Q v * ‖ψ v‖) - 1 :=
  norm_volterra_solution_le_exp_sub_one_of_weight hI hx hΦ h_isBigO h_eq fun y hy _ v hv ↦ by
    have hKv := hKle y hy v hv.1 hv.2.le
    calc ‖K y v‖ * ‖J v + ψ v • h v‖
        ≤ Q v * (‖ψ v‖ + ‖ψ v‖ * ‖h v‖) :=
          mul_le_mul hKv ((norm_add_smul_le v).trans (by gcongr; exact hJψ v hv.1))
            (norm_nonneg _) ((norm_nonneg _).trans hKv)
      _ = Q v * ‖ψ v‖ * (1 + ‖h v‖) := by ring

/-- **Sharper Volterra bound for constant `P₀` and `‖ψ‖ ≤ ‖J‖`.** When `‖K x v‖ ≤ P₀ * Q v` with a
constant `P₀` and `‖ψ v‖ ≤ ‖J v‖` on `I` (for instance `ψ = J` when `E = 𝕜`), every continuous
solution `h` that is bounded towards the right endpoint of `I` satisfies
`‖h x‖ ≤ exp (P₀ * Φ x) - 1` for every `x ∈ I`. -/
theorem norm_volterra_solution_le_exp_sub_one_of_norm_le_on {P₀ : ℝ} (hI : I.OrdConnected)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P₀ * Q v)
    (hψJ : ∀ v ∈ I, ‖ψ v‖ ≤ ‖J v‖)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x))
    {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atTop] fun _ ↦ (1 : ℝ))
    (heq : ∀ x ∈ I, h x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h v)) :
    ∀ x ∈ I, ‖h x‖ ≤ Real.exp (P₀ * ∫ v in I ∩ Ioi x, Q v * ‖J v‖) - 1 := fun x hx ↦ by
  have hO' := hO.isBigO_principal_inter_Ici_of_continuousOn hI hh continuousOn_const
    (fun _ _ ↦ by simp) hx
  simpa only [integral_const_mul] using norm_volterra_solution_le_exp_sub_one_of_weight
    hI.measurableSet hx ((hΦ x hx).const_mul P₀) hO' (fun y hy _ ↦ heq y hy)
    fun y hy _ v hv ↦ by
    have hKv := hKle y hy v hv.1 hv.2.le
    calc ‖K y v‖ * ‖J v + ψ v • h v‖
        ≤ (P₀ * Q v) * (‖J v‖ + ‖J v‖ * ‖h v‖) :=
          mul_le_mul hKv ((norm_add_smul_le v).trans (by gcongr; exact hψJ v hv.1))
            (norm_nonneg _) ((norm_nonneg _).trans hKv)
      _ = P₀ * (Q v * ‖J v‖) * (1 + ‖h v‖) := by ring

/-- **Sharper Volterra bound for constant `P₀` and `‖J‖ ≤ ‖ψ‖`.** When `‖K x v‖ ≤ P₀ * Q v` with
a constant `P₀` and `‖J v‖ ≤ ‖ψ v‖` on `I`, every continuous solution `h` that is bounded towards
the right endpoint of `I` satisfies `‖h x‖ ≤ exp (P₀ * ∫ v in I ∩ Ioi x, Q v * ‖ψ v‖) - 1` for
every `x ∈ I`. -/
theorem norm_volterra_solution_le_exp_sub_one_on {P₀ : ℝ} (hI : I.OrdConnected)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P₀ * Q v)
    (hJψ : ∀ v ∈ I, ‖J v‖ ≤ ‖ψ v‖)
    (hψint : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖ψ v‖) (I ∩ Ioi x))
    {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atTop] fun _ ↦ (1 : ℝ))
    (heq : ∀ x ∈ I, h x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h v)) :
    ∀ x ∈ I, ‖h x‖ ≤ Real.exp (P₀ * ∫ v in I ∩ Ioi x, Q v * ‖ψ v‖) - 1 := fun x hx ↦ by
  have hO' := hO.isBigO_principal_inter_Ici_of_continuousOn hI hh continuousOn_const
    (fun _ _ ↦ by simp) hx
  simpa only [mul_assoc, integral_const_mul] using
    norm_volterra_solution_le_exp_sub_one_of_isBigO_principal_Ici_on hI.measurableSet
      (Q := fun v ↦ P₀ * Q v) hKle hJψ hx (fun y hy _ ↦ heq y hy)
      (by simp_rw [mul_assoc]; exact (hψint x hx).const_mul P₀) hO'

omit [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- A function satisfying the bound `‖h x‖ ≤ exp (Φ x) - 1` on a measurable set `I`, where
`Φ x = ∫ v in I ∩ Ioi x, Q v * ‖ψ v‖` with `Q ≥ 0`, is bounded on `I ∩ Ici x` for every
`x ∈ I`. -/
theorem isBigO_principal_inter_Ici_one_of_norm_le_exp_sub_one_on (hI : MeasurableSet I)
    (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖ψ v‖) (I ∩ Ioi x)) {h : ℝ → E}
    (hh : ∀ x ∈ I, ‖h x‖ ≤ Real.exp (∫ v in I ∩ Ioi x, Q v * ‖ψ v‖) - 1) :
    ∀ x ∈ I, h =O[𝓟 (I ∩ Ici x)] fun _ ↦ (1 : ℝ) := fun x hx ↦
  isBigO_principal.2 ⟨Real.exp (∫ v in I ∩ Ioi x, Q v * ‖ψ v‖) - 1, fun v hv ↦ by
    rw [norm_one, mul_one]
    refine (hh v hv.1).trans ?_
    gcongr Real.exp ?_ - 1
    exact antitoneOn_integral_inter_Ioi (μ := volume) (I := I)
      ((ae_restrict_iff' hI).2 (ae_of_all _ fun u hu ↦ mul_nonneg (hQ0 u hu) (norm_nonneg _)))
      hΦ hx hv.1 hv.2⟩

/-- **Volterra integral equations, existence with the sharper bound (`‖J‖ ≤ ‖ψ‖`).** When
`‖K x v‖ ≤ P₀ * Q v` with a constant `P₀` and `‖J v‖ ≤ ‖ψ v‖` on `I`, and
`Φ x = ∫ v in I ∩ Ioi x, Q v * ‖ψ v‖` converges for every `x ∈ I`, the Volterra equation has a
continuous solution on `I` satisfying `‖h x‖ ≤ exp (P₀ * Φ x) - 1` for every `x ∈ I`. -/
theorem exists_volterra_solution_exp_sub_one_on [CompleteSpace E] {P₀ : ℝ} (hI : I.OrdConnected)
    (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2})
    (hJ : ContinuousOn J I) (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P₀ * Q v)
    (hJψ : ∀ v ∈ I, ‖J v‖ ≤ ‖ψ v‖)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖ψ v‖) (I ∩ Ioi x)) :
    ∃ h : ℝ → E, ContinuousOn h I ∧
      (∀ x ∈ I, h x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h v)) ∧
      ∀ x ∈ I, ‖h x‖ ≤ Real.exp (P₀ * ∫ v in I ∩ Ioi x, Q v * ‖ψ v‖) - 1 := by
  let W : ℝ → ℝ := fun v ↦ P₀ * Q v
  have hW : ContinuousOn W I := continuousOn_const.mul hQ
  have hW0 : ∀ v ∈ I, 0 ≤ W v := fun v hv ↦ (norm_nonneg (K v v)).trans (hKle v hv v hv le_rfl)
  have hKle' : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ (1 : ℝ) * W v := fun x hx v hv hxv ↦
    (hKle x hx v hv hxv).trans_eq (one_mul _).symm
  have hΦW : ∀ x ∈ I, IntegrableOn (fun v ↦ W v * ‖J v‖) (I ∩ Ioi x) := fun x hx ↦ by
    refine ((hΦ x hx).const_mul P₀).mono'
      (((hW.mul hJ.norm).mono inter_subset_left).aestronglyMeasurable
        (hI.measurableSet.inter measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem (hI.measurableSet.inter measurableSet_Ioi)] with v hv
    have hWv := hW0 v hv.1
    rw [Real.norm_of_nonneg (mul_nonneg hWv (norm_nonneg _))]
    calc W v * ‖J v‖ ≤ W v * ‖ψ v‖ := mul_le_mul_of_nonneg_left (hJψ v hv.1) hWv
      _ = P₀ * (Q v * ‖ψ v‖) := by simp only [W]; ring
  have hΨW : ∀ x ∈ I, IntegrableOn (fun v ↦ (1 : ℝ) * W v * ‖ψ v‖) (I ∩ Ioi x) := fun x hx ↦
    IntegrableOn.congr_fun (f := fun v ↦ P₀ * (Q v * ‖ψ v‖))
      ((hΦ x hx).const_mul P₀) (fun v _ ↦ by simp only [one_mul, W, mul_assoc])
      (hI.measurableSet.inter measurableSet_Ioi)
  obtain ⟨h, hcont, heq, hle⟩ := exists_volterra_solution_on (P := fun _ ↦ (1 : ℝ)) (Q := W)
    hI hK hJ hψ continuousOn_const hW (fun _ _ ↦ zero_le_one) hW0 hKle' hΦW hΨW
  have hO1 := isBigO_of_norm_le_volterra_bound_on (P := fun _ ↦ (1 : ℝ)) (Q := W)
    hI.measurableSet (fun _ _ ↦ zero_le_one) hW0 hΦW hΨW hle
  exact ⟨h, hcont, heq, norm_volterra_solution_le_exp_sub_one_on hI hKle hJψ hΦ hcont hO1 heq⟩

/-! ### Differentiability (`C¹`) and derivative bounds -/

section Differentiability

variable [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 E] {K' : ℝ → ℝ → 𝕜} {P₁ : ℝ → ℝ}

/-- **Volterra integral equations, derivative formula.** On an open order-connected set `I`, if
`K x x = 0` and `∂K/∂x (x, v) = K' x v` for `x < v` satisfies `‖K' x v‖ ≤ P₁ x * Q v` for a
continuous `P₁`, then every continuous solution `h` with `h = O(P)` towards the right endpoint of
`I` is differentiable at every `x ∈ I` with derivative
`∫ v in I ∩ Ioi x, K' x v • (J v + ψ v • h v)`. -/
theorem hasDerivAt_volterra_solution_on (hIopen : IsOpen I) (hI : I.OrdConnected)
    (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2})
    (hKdiag : ∀ x ∈ I, K x x = 0)
    (hKderiv : ∀ x ∈ I, ∀ v ∈ I, x < v → HasDerivAt (fun t ↦ K t v) (K' x v) x)
    (hJ : ContinuousOn J I) (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hP₁ : ContinuousOn P₁ I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v)
    (hK'le : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K' x v‖ ≤ P₁ x * Q v)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x))
    {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atTop] P)
    (heq : ∀ x ∈ I, h x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h v)) :
    ∀ x ∈ I, HasDerivAt h (∫ v in I ∩ Ioi x, K' x v • (J v + ψ v • h v)) x := by
  intro x hx
  have hd := hasDerivAt_integral_kernel_smul_inter_Ioi hIopen hK hKdiag hKderiv hx
    hP₁ hQ0 hKle hK'le ((hJ.add (hψ.smul hh)).aestronglyMeasurable hIopen.measurableSet)
    (fun t ht ↦ integrableOn_forcing_add_smul_of_isBigO hI hJ hψ hQ hP0 hQ0 hΦ hΨ hh hO ht)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hIopen.mem_nhds hx] with t ht
  exact heq t ht

/-- **Volterra integral equations, `C¹` regularity.** Under the hypotheses of
`TauCeti.hasDerivAt_volterra_solution_on` together with joint continuity of `K'` on
`{(x, v) | x ∈ I ∧ v ∈ I ∧ x ≤ v}`, the solution `h` is continuously differentiable on `I`. -/
theorem contDiffOn_volterra_solution_on (hIopen : IsOpen I) (hI : I.OrdConnected)
    (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2})
    (hKdiag : ∀ x ∈ I, K x x = 0)
    (hKderiv : ∀ x ∈ I, ∀ v ∈ I, x < v → HasDerivAt (fun t ↦ K t v) (K' x v) x)
    (hK' : ContinuousOn (uncurry K') {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2})
    (hJ : ContinuousOn J I) (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hP₁ : ContinuousOn P₁ I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v)
    (hK'le : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K' x v‖ ≤ P₁ x * Q v)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x))
    {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atTop] P)
    (heq : ∀ x ∈ I, h x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h v)) :
    ContDiffOn ℝ 1 h I := by
  have hderiv := hasDerivAt_volterra_solution_on hIopen hI hK hKdiag hKderiv hJ hψ hQ hP₁
    hP0 hQ0 hKle hK'le hΦ hΨ hh hO heq
  have hcont_deriv : ContinuousOn (derivWithin h I) I :=
    (continuousOn_integral_kernel_smul_inter_Ioi hI hK' hK'le hP₁ hQ0
      ((hJ.add (hψ.smul hh)).aestronglyMeasurable hIopen.measurableSet)
      fun t ht ↦ integrableOn_forcing_add_smul_of_isBigO hI hJ hψ hQ hP0 hQ0 hΦ hΨ hh hO ht
      ).congr fun x hx ↦ by rw [derivWithin_of_isOpen hIopen hx, (hderiv x hx).deriv]; rfl
  exact (contDiffOn_one_iff_derivWithin hIopen.uniqueDiffOn).2
    ⟨fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt, hcont_deriv⟩

end Differentiability

/-- **Derivative bound for a Volterra solution.** If `h` satisfies the Volterra bound
`‖h v‖ ≤ P v * Φ v * exp (Ψ v)` on `I ∩ Ioi x` and has derivative
`∫ v in I ∩ Ioi x, K' x v • (J v + ψ v • h v)` at `x`, with `‖K' x v‖ ≤ P₁ x * Q v`, then
`‖deriv h x‖ ≤ P₁ x * Φ x * exp (Ψ x)`. -/
theorem norm_deriv_volterra_solution_le_on {K' : ℝ → ℝ → 𝕜} {P₁ : ℝ → ℝ} (hI : MeasurableSet I)
    (hP0 : ∀ v ∈ I, 0 ≤ P v) (hQ0 : ∀ v ∈ I, 0 ≤ Q v) {x : ℝ}
    (hK'le : ∀ v ∈ I, x ≤ v → ‖K' x v‖ ≤ P₁ x * Q v)
    (hΦ : IntegrableOn (fun u ↦ Q u * ‖J u‖) (I ∩ Ioi x))
    (hΨ : IntegrableOn (fun u ↦ P u * Q u * ‖ψ u‖) (I ∩ Ioi x))
    {h : ℝ → E}
    (hhle : ∀ v ∈ I ∩ Ioi x, ‖h v‖ ≤ P v * (∫ u in I ∩ Ioi v, Q u * ‖J u‖) *
      Real.exp (∫ u in I ∩ Ioi v, P u * Q u * ‖ψ u‖))
    (hderiv : HasDerivAt h (∫ v in I ∩ Ioi x, K' x v • (J v + ψ v • h v)) x) :
    ‖deriv h x‖ ≤ P₁ x * (∫ v in I ∩ Ioi x, Q v * ‖J v‖) *
      Real.exp (∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖) := by
  set Φx := ∫ v in I ∩ Ioi x, Q v * ‖J v‖
  set g : ℝ → ℝ := fun u ↦ P u * Q u * ‖ψ u‖
  set Ψ : ℝ → ℝ := fun v ↦ ∫ u in I ∩ Ioi v, g u
  have hexp : IntegrableOn (fun v ↦ g v * Real.exp (Ψ v)) (I ∩ Ioi x) :=
    hΨ.mul_exp_integral_inter_Ioi hI
  rw [hderiv.deriv]
  calc ‖∫ v in I ∩ Ioi x, K' x v • (J v + ψ v • h v)‖
      ≤ ∫ v in I ∩ Ioi x, P₁ x * (Q v * ‖J v‖ + Φx * (g v * Real.exp (Ψ v))) := by
        refine norm_integral_le_of_norm_le ((hΦ.add (hexp.const_mul Φx)).const_mul (P₁ x)) ?_
        filter_upwards [ae_restrict_mem (hI.inter measurableSet_Ioi)] with v hv
        have hPv := hP0 v hv.1
        have hPQ : 0 ≤ P₁ x * Q v := (norm_nonneg _).trans (hK'le v hv.1 hv.2.le)
        have hΦle : ∫ u in I ∩ Ioi v, Q u * ‖J u‖ ≤ Φx :=
          setIntegral_mono_set hΦ ((ae_restrict_iff' (hI.inter measurableSet_Ioi)).2
            (ae_of_all _ fun u hu ↦ forcing_weight_nonneg (J := J) hQ0 u hu.1))
            (inter_subset_inter_right I (Ioi_subset_Ioi hv.2.le)).eventuallySubset
        rw [norm_smul]
        calc ‖K' x v‖ * ‖J v + ψ v • h v‖
            ≤ (P₁ x * Q v) * (‖J v‖ + ‖ψ v‖ * ‖h v‖) :=
              mul_le_mul (hK'le v hv.1 hv.2.le) (norm_add_smul_le v) (norm_nonneg _) hPQ
          _ ≤ (P₁ x * Q v) * (‖J v‖ + ‖ψ v‖ * (P v * Φx * Real.exp (Ψ v))) := by
              gcongr
              exact (hhle v hv).trans (by gcongr)
          _ = P₁ x * (Q v * ‖J v‖ + Φx * (g v * Real.exp (Ψ v))) := by simp only [g]; ring
    _ = P₁ x * (Φx + Φx * (Real.exp (Ψ x) - 1)) := by
        rw [integral_const_mul, integral_add hΦ (hexp.const_mul Φx),
          integral_const_mul, hΨ.integral_inter_Ioi_mul_exp_integral_inter_Ioi hI]
    _ = P₁ x * Φx * Real.exp (Ψ x) := by ring

/-- **Sharper derivative bound for constant `P₀` and `‖ψ‖ ≤ ‖J‖`.** If `h` satisfies
`‖h v‖ ≤ exp (P₀ * Φ v) - 1` on `I ∩ Ioi x` and has derivative
`∫ v in I ∩ Ioi x, K' x v • (J v + ψ v • h v)` at `x`, with `‖K' x v‖ ≤ P₁ x * Q v` and
`‖ψ v‖ ≤ ‖J v‖`, then `P₀ * ‖deriv h x‖ ≤ P₁ x * (exp (P₀ * Φ x) - 1)`. -/
theorem mul_norm_deriv_volterra_solution_le_mul_exp_sub_one_on {K' : ℝ → ℝ → 𝕜} {P₁ : ℝ → ℝ}
    {P₀ : ℝ} (hI : MeasurableSet I) (hP₀ : 0 ≤ P₀) (hψJ : ∀ v ∈ I, ‖ψ v‖ ≤ ‖J v‖) {x : ℝ}
    (hK'le : ∀ v ∈ I, x ≤ v → ‖K' x v‖ ≤ P₁ x * Q v)
    (hΦ : IntegrableOn (fun u ↦ Q u * ‖J u‖) (I ∩ Ioi x))
    {h : ℝ → E}
    (hhle : ∀ v ∈ I ∩ Ioi x, ‖h v‖ ≤ Real.exp (P₀ * ∫ u in I ∩ Ioi v, Q u * ‖J u‖) - 1)
    (hderiv : HasDerivAt h (∫ v in I ∩ Ioi x, K' x v • (J v + ψ v • h v)) x) :
    P₀ * ‖deriv h x‖ ≤ P₁ x * (Real.exp (P₀ * ∫ v in I ∩ Ioi x, Q v * ‖J v‖) - 1) := by
  set g : ℝ → ℝ := fun u ↦ P₀ * (Q u * ‖J u‖)
  have hgint : IntegrableOn g (I ∩ Ioi x) := hΦ.const_mul P₀
  have hexp_int : IntegrableOn (fun v ↦ g v * Real.exp (∫ u in I ∩ Ioi v, g u)) (I ∩ Ioi x) :=
    hgint.mul_exp_integral_inter_Ioi hI
  rw [hderiv.deriv]
  calc P₀ * ‖∫ v in I ∩ Ioi x, K' x v • (J v + ψ v • h v)‖
      = ‖∫ v in I ∩ Ioi x, P₀ • (K' x v • (J v + ψ v • h v))‖ := by
        rw [integral_smul, norm_smul, Real.norm_of_nonneg hP₀]
    _ ≤ ∫ v in I ∩ Ioi x, P₁ x * (g v * Real.exp (∫ u in I ∩ Ioi v, g u)) := by
        refine norm_integral_le_of_norm_le (hexp_int.const_mul (P₁ x)) ?_
        filter_upwards [ae_restrict_mem (hI.inter measurableSet_Ioi)] with v hv
        have hPQ : 0 ≤ P₁ x * Q v := (norm_nonneg _).trans (hK'le v hv.1 hv.2.le)
        have hGeq : ∫ u in I ∩ Ioi v, g u = P₀ * ∫ u in I ∩ Ioi v, Q u * ‖J u‖ :=
          integral_const_mul P₀ _
        rw [norm_smul, Real.norm_of_nonneg hP₀, norm_smul]
        calc P₀ * (‖K' x v‖ * ‖J v + ψ v • h v‖)
            ≤ P₀ * ((P₁ x * Q v) * (‖J v‖ + ‖ψ v‖ * ‖h v‖)) := by
              gcongr
              · exact hK'le v hv.1 hv.2.le
              · exact norm_add_smul_le v
          _ ≤ P₀ * ((P₁ x * Q v) * (‖J v‖ + ‖J v‖ *
              (Real.exp (P₀ * ∫ u in I ∩ Ioi v, Q u * ‖J u‖) - 1))) := by
              gcongr
              · exact hψJ v hv.1
              · exact hhle v hv
          _ = P₁ x * (g v * Real.exp (∫ u in I ∩ Ioi v, g u)) := by
              rw [hGeq]; simp only [g]; ring
    _ = P₁ x * (Real.exp (P₀ * ∫ v in I ∩ Ioi x, Q v * ‖J v‖) - 1) := by
        rw [integral_const_mul,
          hgint.integral_inter_Ioi_mul_exp_integral_inter_Ioi hI,
          integral_const_mul]

end RightTail

end TauCeti
