/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Zigzag
public import TauCeti.Probability.Martingale.PaleyWalsh
public import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm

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
  [NormedField 𝕂] {r : ℕ → Ω → Bool}

section BinaryStep

variable [AddCommGroup E] [Module ℝ E] [Module 𝕂 E] {U : E → E → ℝ}

namespace ZigzagConcave

/-- Conditional Jensen's inequality for one fair binary split with past-dependent
base points, amplitude and unimodular coefficient. Only the new bit must be fair and
independent of the measurable history; the history need not be uniform. -/
theorem condExp_comap_bitPrefix_ae_le [IsProbabilityMeasure μ] (hU : ZigzagConcave 𝕂 U)
    (n : ℕ) (hr : Measurable (bitPrefix r n)) (hn : Measurable (r n))
    (hind : IndepFun (bitPrefix r n) (r n) μ)
    (hfair : ∀ b, μ (r n ⁻¹' {b}) = 2⁻¹)
    (x y z : (Fin n → Bool) → E) (c : (Fin n → Bool) → 𝕂)
    (hc : ∀ e, ‖c e‖ = 1) :
    μ[(fun ω ↦ U
      (x (bitPrefix r n ω) + if r n ω then z (bitPrefix r n ω) else -z (bitPrefix r n ω))
      (y (bitPrefix r n ω) + if r n ω then c (bitPrefix r n ω) • z (bitPrefix r n ω)
        else -(c (bitPrefix r n ω) • z (bitPrefix r n ω)))) |
      MeasurableSpace.comap (bitPrefix r n) inferInstance] ≤ᵐ[μ]
      fun ω ↦ U (x (bitPrefix r n ω)) (y (bitPrefix r n ω)) := by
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
  filter_upwards [condExp_comap_bitPrefix_succ_ae_eq n hr hn hind hfair φ] with ω hω
  rw [hω]
  simp only [φ, Fin.init_snoc, Fin.snoc_last, ite_true, Bool.false_eq_true, ite_false,
    smul_eq_mul, mul_add]
  have h := (hU.concaveOn (x (bitPrefix r n ω)) (y (bitPrefix r n ω))
    (hc (bitPrefix r n ω))).2 (x := z (bitPrefix r n ω)) (Set.mem_univ _)
      (y := -z (bitPrefix r n ω)) (Set.mem_univ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simpa only [smul_neg, add_neg_cancel, smul_zero, add_zero, smul_eq_mul, one_div] using h

end ZigzagConcave

end BinaryStep

variable [NormedAddCommGroup E] [Module ℝ E] [Module 𝕂 E] {U : E → E → ℝ}

namespace ZigzagConcave

/-- A zigzag-concave function of a Paley–Walsh process and its predictable unimodular
transform is a supermartingale, with no regularity assumption on the function. -/
theorem supermartingale_paleyWalshProcess (hU : ZigzagConcave 𝕂 U)
    (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r μ)
    (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹) (x y : E)
    (v : (n : ℕ) → (Fin n → Bool) → E)
    (c : (n : ℕ) → (Fin n → Bool) → 𝕂) (hc : ∀ n e, ‖c n e‖ = 1) :
    Supermartingale (fun j : ℤ ↦ fun ω ↦ U (paleyWalshProcess r x v j ω)
      (paleyWalshProcess r y (fun k e ↦ c k e • v k e) j ω)) (binaryFiltration hr) μ := by
  have := hind.isProbabilityMeasure
  have hnat : Supermartingale (fun n : ℕ ↦ fun ω ↦ U (paleyWalshProcess r x v n ω)
      (paleyWalshProcess r y (fun k e ↦ c k e • v k e) n ω))
      ((binaryFiltration hr).comp (Nat.mono_cast : Monotone (Nat.cast : ℕ → ℤ))) μ := by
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
      exact integrable_comp_paleyWalshProcess U x y v (fun k e ↦ c k e • v k e) n
        (measurable_bitPrefix hr _).aemeasurable
    · intro n
      obtain ⟨X, Y, hX, hY⟩ := hfactor n
      simp only [Filtration.comp_apply, binaryFiltration_apply, Int.toNat_natCast,
        Nat.cast_add, Nat.cast_one, paleyWalshProcess_natCast_add_one]
      simp only [hX, hY, Function.comp_apply]
      exact hU.condExp_comap_bitPrefix_ae_le n (measurable_bitPrefix hr n) (hr n)
        (indepFun_bitPrefix (fun i : Fin (n + 1) ↦ hr i)
          (hind.precomp Fin.val_injective) (Fin.last n)) (hfair n) X Y (v n) (c n) (hc n)
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · rw [binaryFiltration_apply]
    have hj := hnat.stronglyAdapted j.toNat
    rw [Filtration.stronglyMeasurable_comp_iff, binaryFiltration_apply] at hj
    simpa only [paleyWalshProcess_apply, Int.toNat_natCast] using hj
  · simpa only [Filtration.comp_apply, binaryFiltration_apply, paleyWalshProcess_apply,
      Int.toNat_natCast] using hnat.condExp_ae_le (Int.toNat_le_toNat hij)
  · simpa only [paleyWalshProcess_apply, Int.toNat_natCast] using hnat.integrable j.toNat

/-- The expected value of a zigzag-concave function along a Paley–Walsh path and its
predictable unimodular transform is bounded by the value at the initial pair. Only the
first `n` bits must be measurable, independent and fair, and only the coefficients before
`n` must be unimodular. -/
theorem integral_paleyWalshProcess_le (hU : ZigzagConcave 𝕂 U) {n : ℕ}
    (hr : ∀ i : Fin n, Measurable (r i)) (hind : iIndepFun (fun i : Fin n ↦ r i) μ)
    (hfair : ∀ (i : Fin n) b, μ (r i ⁻¹' {b}) = 2⁻¹) (x y : E)
    (v : (n : ℕ) → (Fin n → Bool) → E)
    (c : (n : ℕ) → (Fin n → Bool) → 𝕂) (hc : ∀ k < n, ∀ e, ‖c k e‖ = 1) :
    ∫ ω, U (paleyWalshProcess r x v n ω)
      (paleyWalshProcess r y (fun k e ↦ c k e • v k e) n ω) ∂μ ≤ U x y := by
  have := hind.isProbabilityMeasure
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : Measurable (bitPrefix r n) :=
      Measurable.of_eval fun i ↦ by
        simpa only [bitPrefix_apply, Fin.val_castSucc] using hr i.castSucc
    obtain ⟨X, hX⟩ : ∃ X : (Fin n → Bool) → E,
        paleyWalshProcess r x v n = X ∘ bitPrefix r n :=
      ⟨_, by simpa only [Int.toNat_natCast] using
        paleyWalshProcess_eq_comp_bitPrefix r x v (n : ℤ)⟩
    obtain ⟨Y, hY⟩ : ∃ Y : (Fin n → Bool) → E,
        paleyWalshProcess r y (fun k e ↦ c k e • v k e) n = Y ∘ bitPrefix r n :=
      ⟨_, by simpa only [Int.toNat_natCast] using
        paleyWalshProcess_eq_comp_bitPrefix r y (fun k e ↦ c k e • v k e) (n : ℤ)⟩
    have hstep := hU.condExp_comap_bitPrefix_ae_le n hp (hr (Fin.last n))
      (indepFun_bitPrefix hr hind (Fin.last n)) (hfair (Fin.last n)) X Y (v n) (c n)
      (hc n (by omega))
    have hint₀ : Integrable (fun ω ↦ U (X (bitPrefix r n ω)) (Y (bitPrefix r n ω))) μ :=
      Integrable.comp_measurable (g := fun e ↦ U (X e) (Y e)) Integrable.of_finite hp
    have hle := integral_mono_ae integrable_condExp hint₀ hstep
    rw [integral_condExp hp.comap_le] at hle
    refine le_trans ?_ (ih (fun i ↦ hr i.castSucc) (hind.precomp (Fin.castSucc_injective n))
      (fun i ↦ hfair i.castSucc) (fun k hk ↦ hc k (by omega)))
    simpa only [Nat.cast_add, Nat.cast_one, paleyWalshProcess_natCast_add_one, hX, hY,
      Function.comp_apply] using hle

/-- A zigzag-concave majorant of the power difference gives the corresponding `Lᵖ`
bound for every finite zero-start Paley–Walsh transform. Predictable unimodular
coefficients are allowed, and the majorant needs no regularity. The majorant must be
nonpositive at the origin, and the exponent `p` must be finite (including zero). Only
the first `n` bits and coefficients are constrained. -/
theorem eLpNorm_paleyWalshProcess_le (hU : ZigzagConcave 𝕂 U) {n : ℕ}
    {p : ℝ≥0∞} (hptop : p ≠ ∞) (C : ℝ≥0)
    (hmajorant : ∀ x y, ‖y‖ ^ p.toReal - (C : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal ≤ U x y)
    (hzero : U 0 0 ≤ 0) (hr : ∀ i : Fin n, Measurable (r i))
    (hind : iIndepFun (fun i : Fin n ↦ r i) μ)
    (hfair : ∀ (i : Fin n) b, μ (r i ⁻¹' {b}) = 2⁻¹)
    (v : (n : ℕ) → (Fin n → Bool) → E)
    (c : (n : ℕ) → (Fin n → Bool) → 𝕂) (hc : ∀ k < n, ∀ e, ‖c k e‖ = 1) :
    eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k e • v k e) n) p μ ≤
      C * eLpNorm (paleyWalshProcess r 0 v n) p μ := by
  have := hind.isProbabilityMeasure
  have hpref : AEMeasurable (bitPrefix r (n : ℤ).toNat) μ := by
    simpa only [Int.toNat_natCast] using
      (Measurable.of_eval (fun i ↦ by simpa only [bitPrefix_apply] using hr i) :
        Measurable (bitPrefix r n)).aemeasurable
  by_cases hp₀ : p = 0
  · subst p
    rw [eLpNorm_exponent_zero
      (memLp_paleyWalshProcess 0 (fun k e ↦ c k e • v k e) n 0 hpref).aestronglyMeasurable]
    exact zero_le
  let f := paleyWalshProcess r 0 v n
  let g := paleyWalshProcess r 0 (fun k e ↦ c k e • v k e) n
  have hf : MemLp f p μ := memLp_paleyWalshProcess 0 v n p hpref
  have hg : MemLp g p μ := memLp_paleyWalshProcess 0 _ n p hpref
  have hfi := hf.integrable_norm_rpow hp₀ hptop
  have hgi := hg.integrable_norm_rpow hp₀ hptop
  have hUi : Integrable (fun ω ↦ U (f ω) (g ω)) μ :=
    integrable_comp_paleyWalshProcess U 0 0 v (fun k e ↦ c k e • v k e) n
      hpref
  have hmoment : (∫ ω, ‖g ω‖ ^ p.toReal ∂μ) ≤
      (C : ℝ) ^ p.toReal * ∫ ω, ‖f ω‖ ^ p.toReal ∂μ := by
    have hle := integral_mono (hgi.sub (hfi.const_mul _)) hUi
      (fun ω ↦ hmajorant (f ω) (g ω))
    simp only [Pi.sub_apply] at hle
    rw [integral_sub hgi (hfi.const_mul _), integral_const_mul] at hle
    have hterminal := hU.integral_paleyWalshProcess_le hr hind hfair 0 0 v c hc
    exact sub_nonpos.mp (hle.trans (hterminal.trans hzero))
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hptop
  apply (ENNReal.rpow_le_rpow_iff hq).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    hg.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) hp₀ hptop,
    hf.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) hp₀ hptop,
    RCLike.ofReal_real_eq_id, Function.id_def,
    Real.eNorm_eq_ofReal (integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _),
    Real.eNorm_eq_ofReal (integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg C.coe_nonneg hq.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg C.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hmoment

end ZigzagConcave

end TauCeti
