/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Zigzag
public import TauCeti.Probability.Martingale.PaleyWalsh
public import TauCeti.Probability.Process.Filtration.Comp

/-!
# Zigzag-concave functions along Paley–Walsh paths

A zigzag-concave function evaluated on a Paley–Walsh martingale and its predictable
unimodular transform is a supermartingale. Consequently its terminal expectation is
bounded by its value at the initial pair. This is the telescoping estimate used to turn
a Burkholder majorant into a martingale transform inequality.

No continuity or measurability of the zigzag-concave function is assumed: at every
finite time the two paths take only finitely many values. The scalar field may be real
or complex, and the transform coefficient may depend on all preceding bits.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 329–336.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E 𝕂 : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedField 𝕂] [Module 𝕂 E]
  {r : ℕ → Ω → Bool} {U : E → E → ℝ}

namespace ZigzagConcave

/-- Conditional Jensen's inequality for one fair binary split with past-dependent
base points, amplitude and unimodular coefficient. -/
theorem condExp_binary_step_le (hU : ZigzagConcave 𝕂 U)
    (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r μ)
    (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹) (n : ℕ)
    (x y z : (Fin n → Bool) → E) (c : (Fin n → Bool) → 𝕂)
    (hc : ∀ e, ‖c e‖ = 1) :
    μ[(fun ω ↦ U
      (x (bitPrefix r n ω) + if r n ω then z (bitPrefix r n ω) else -z (bitPrefix r n ω))
      (y (bitPrefix r n ω) + if r n ω then c (bitPrefix r n ω) • z (bitPrefix r n ω)
        else -(c (bitPrefix r n ω) • z (bitPrefix r n ω)))) |
      MeasurableSpace.comap (bitPrefix r n) inferInstance] ≤ᵐ[μ]
      fun ω ↦ U (x (bitPrefix r n ω)) (y (bitPrefix r n ω)) := by
  have := hind.isProbabilityMeasure
  let φ : (Fin (n + 1) → Bool) → ℝ := fun e ↦ U
    (x (Fin.init e) + if e (Fin.last n) then z (Fin.init e) else -z (Fin.init e))
    (y (Fin.init e) + if e (Fin.last n) then c (Fin.init e) • z (Fin.init e)
      else -(c (Fin.init e) • z (Fin.init e)))
  have heq : (fun ω ↦ U
      (x (bitPrefix r n ω) + if r n ω then z (bitPrefix r n ω) else -z (bitPrefix r n ω))
      (y (bitPrefix r n ω) + if r n ω then c (bitPrefix r n ω) • z (bitPrefix r n ω)
        else -(c (bitPrefix r n ω) • z (bitPrefix r n ω)))) =
      φ ∘ bitPrefix r (n + 1) := by
    ext ω
    simp [φ, bitPrefix_succ]
  rw [heq]
  have hint : Integrable (φ ∘ bitPrefix r (n + 1)) μ :=
    Integrable.comp_measurable Integrable.of_finite (measurable_bitPrefix hr _)
  filter_upwards [condExp_comap_bitPrefix_ae_eq hr hind hfair n hint] with ω hω
  rw [hω, setIntegral_bitPrefix_preimage_singleton_eq_add hr n _ hint]
  simp only [Function.comp_apply]
  rw [setIntegral_bitPrefix_preimage_singleton_comp hr hind hfair,
    setIntegral_bitPrefix_preimage_singleton_comp hr hind hfair]
  have hmass : (2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ (n + 1) = 1 / 2 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  simp only [φ, Fin.init_snoc, Fin.snoc_last, ite_true, Bool.false_eq_true, ite_false,
    smul_eq_mul, mul_add, ← mul_assoc, hmass]
  have h := (hU.concaveOn (x (bitPrefix r n ω)) (y (bitPrefix r n ω))
    (hc (bitPrefix r n ω))).2 (x := z (bitPrefix r n ω)) (Set.mem_univ _)
      (y := -z (bitPrefix r n ω)) (Set.mem_univ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simpa only [smul_neg, add_neg_cancel, smul_zero, add_zero, smul_eq_mul] using h

/-- A zigzag-concave function of a Paley–Walsh process and its predictable unimodular
transform is a supermartingale, with no regularity assumption on the function. -/
theorem supermartingale_paleyWalshProcess (hU : ZigzagConcave 𝕂 U)
    (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r μ)
    (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹) (x y : E)
    (v : (n : ℕ) → (Fin n → Bool) → E)
    (c : (n : ℕ) → (Fin n → Bool) → 𝕂) (hc : ∀ n e, ‖c n e‖ = 1) :
    Supermartingale (fun n : ℕ ↦ fun ω ↦ U (paleyWalshProcess r x v n ω)
      (paleyWalshProcess r y (fun k e ↦ c k e • v k e) n ω))
      ((binaryFiltration hr).comp (Nat.mono_cast : Monotone (Nat.cast : ℕ → ℤ))) μ := by
  have := hind.isProbabilityMeasure
  have hfactor (n : ℕ) : ∃ X Y : (Fin n → Bool) → E,
      paleyWalshProcess r x v n = X ∘ bitPrefix r n ∧
      paleyWalshProcess r y (fun k e ↦ c k e • v k e) n = Y ∘ bitPrefix r n := by
    have hX := paleyWalshProcess_eq_comp_bitPrefix r x v n
    have hY := paleyWalshProcess_eq_comp_bitPrefix r y (fun k e ↦ c k e • v k e) n
    simp only [Int.toNat_natCast] at hX hY
    exact ⟨_, _, hX, hY⟩
  refine supermartingale_nat ?_ ?_ ?_
  · intro n
    obtain ⟨X, Y, hX, hY⟩ := hfactor n
    simp only [hX, hY, Function.comp_apply]
    rw [Filtration.stronglyMeasurable_comp_iff, binaryFiltration_apply, Int.toNat_natCast]
    exact (StronglyMeasurable.of_discrete (f := fun e ↦ U (X e) (Y e))).comp_measurable
      (comap_measurable (bitPrefix r n))
  · intro n
    obtain ⟨X, Y, hX, hY⟩ := hfactor n
    simp only [hX, hY, Function.comp_apply]
    exact Integrable.comp_measurable (g := fun e ↦ U (X e) (Y e))
      Integrable.of_finite (measurable_bitPrefix hr _)
  · intro n
    obtain ⟨X, Y, hX, hY⟩ := hfactor n
    simp only [Filtration.comp_apply, binaryFiltration_apply, Int.toNat_natCast,
      Nat.cast_add, Nat.cast_one, paleyWalshProcess_natCast_add_one]
    simp only [hX, hY, Function.comp_apply]
    exact hU.condExp_binary_step_le hr hind hfair n X Y (v n) (c n) (hc n)

/-- The expected value of a zigzag-concave function along a Paley–Walsh path and its
predictable unimodular transform is bounded by the value at the initial pair. -/
theorem integral_paleyWalshProcess_le (hU : ZigzagConcave 𝕂 U)
    (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r μ)
    (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹) (x y : E)
    (v : (n : ℕ) → (Fin n → Bool) → E)
    (c : (n : ℕ) → (Fin n → Bool) → 𝕂) (hc : ∀ n e, ‖c n e‖ = 1) (n : ℕ) :
    ∫ ω, U (paleyWalshProcess r x v n ω)
      (paleyWalshProcess r y (fun k e ↦ c k e • v k e) n ω) ∂μ ≤ U x y := by
  have := hind.isProbabilityMeasure
  have h := (hU.supermartingale_paleyWalshProcess hr hind hfair x y v c hc).setIntegral_le
    (Nat.zero_le n) MeasurableSet.univ
  simpa using h

/-- A zigzag-concave majorant of the power difference gives the corresponding `Lᵖ`
bound for every finite zero-start Paley–Walsh transform. Predictable unimodular
coefficients are allowed, and the majorant needs no regularity. -/
theorem eLpNorm_paleyWalshProcess_le (hU : ZigzagConcave 𝕂 U)
    {p : ℝ≥0∞} (hptop : p ≠ ∞) (C : ℝ≥0)
    (hmajorant : ∀ x y, ‖y‖ ^ p.toReal - (C : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal ≤ U x y)
    (hzero : U 0 0 ≤ 0) (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r μ)
    (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹)
    (v : (n : ℕ) → (Fin n → Bool) → E)
    (c : (n : ℕ) → (Fin n → Bool) → 𝕂) (hc : ∀ n e, ‖c n e‖ = 1) (n : ℕ) :
    eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k e • v k e) n) p μ ≤
      C * eLpNorm (paleyWalshProcess r 0 v n) p μ := by
  have := hind.isProbabilityMeasure
  by_cases hp₀ : p = 0
  · subst p
    rw [eLpNorm_exponent_zero
      (memLp_paleyWalshProcess hr 0 (fun k e ↦ c k e • v k e) n 0).aestronglyMeasurable]
    exact zero_le
  let f := paleyWalshProcess r 0 v n
  let g := paleyWalshProcess r 0 (fun k e ↦ c k e • v k e) n
  have hf : MemLp f p μ := memLp_paleyWalshProcess hr 0 v n p
  have hg : MemLp g p μ := memLp_paleyWalshProcess hr 0 _ n p
  have hfi := hf.integrable_norm_rpow hp₀ hptop
  have hgi := hg.integrable_norm_rpow hp₀ hptop
  have hUi : Integrable (fun ω ↦ U (f ω) (g ω)) μ :=
    (hU.supermartingale_paleyWalshProcess hr hind hfair 0 0 v c hc).integrable n
  have hmoment : (∫ ω, ‖g ω‖ ^ p.toReal ∂μ) ≤
      (C : ℝ) ^ p.toReal * ∫ ω, ‖f ω‖ ^ p.toReal ∂μ := by
    have hle := integral_mono (hgi.sub (hfi.const_mul _)) hUi
      (fun ω ↦ hmajorant (f ω) (g ω))
    simp only [Pi.sub_apply] at hle
    rw [integral_sub hgi (hfi.const_mul _), integral_const_mul] at hle
    have hterminal := hU.integral_paleyWalshProcess_le hr hind hfair 0 0 v c hc n
    exact sub_nonpos.mp (hle.trans (hterminal.trans hzero))
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hptop
  have hnonneg : 0 ≤ ∫ ω, ‖f ω‖ ^ p.toReal ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [hg.eLpNorm_eq_integral_rpow_norm hp₀ hptop,
    hf.eLpNorm_eq_integral_rpow_norm hp₀ hptop,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((C : ℝ) ^ p.toReal * ∫ ω, ‖f ω‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹ :=
      Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hmoment (inv_nonneg.mpr hq.le)
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg C.coe_nonneg _) hnonneg,
        ← Real.rpow_mul C.coe_nonneg, mul_inv_cancel₀ hq.ne', Real.rpow_one]

end ZigzagConcave

end TauCeti
