/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.SharpReconstruction.SignedBands
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.SteinhausSeries
import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Lp

/-!
# Randomized Littlewood–Paley series on the line

The signed dyadic projections of any complex UMD-valued `Lᵖ` function, randomized
by independent uniform phases, sum in product `Lᵖ` over arbitrary finite sets.
The norm of the sum and the input norm control each other with constant `18 h β`,
where `h` is the line Hilbert multiplier norm and `β` is the complex UMD constant.

The inhomogeneous system has one phase for the whole interval `(-1, 1)`.
Every nonzero block agrees almost everywhere with a homogeneous band. Separating
the low projection costs at most `h` for analysis and one for synthesis, giving
the common bound `19 h β`.

The conversion of the finite estimates to norms of Bochner classes follows the
shell argument in `TauCeti.Analysis.Fourier.LittlewoodPaley.SharpReconstruction.Series`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.1 and 5.3, especially Theorem 5.3.24.
-/

public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal FourierTransform Topology

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {B C : ℝ≥0}

open fourierInvLpDomain in
private theorem lineBand_core_bounds
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 < p)
    {n : ℕ} {b : Fin n → Bool × ℤ} (hb : Injective b)
    (a : fourierInvLpDomain ℝ X (.ofReal p)) (f : Fin n → Lp X (.ofReal p) (volume : Measure ℝ))
    (hf : ∀ i, ⇑(f i) =ᵐ[volume] 𝓕⁻ ((dyadicLineBand (b i)).indicator a.val)) :
    let K := (18 * C * B : ℝ≥0)
    steinhausMoment p f ≤ K * ‖toLp a‖ ∧ ‖∑ i, f i‖ ≤ K * steinhausMoment p f := by
  let g (i) := (dyadicLineBand (b i)).indicator a.val
  have hu := h.eLpNorm_steinhausMoment_dyadicLineBand_le hB hp.le hb (integrable a) (memLp a)
  have hl := h.eLpNorm_sum_fourierInv_le_steinhausMoment_of_dyadicLineBand hB hp hb
    (a := g) (fun i ↦ (integrable a).indicator (isOpen_dyadicLineBand _).measurableSet)
    (fun _ ↦ .of_forall fun _ hξ ↦ indicator_of_notMem hξ _)
    (fun i ↦ (Lp.memLp (f i)).ae_eq (hf i))
  have hr : ENNReal.ofReal (steinhausMoment p f) =
      eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ (g i) x)) (.ofReal p) volume := by
    rw [ofReal_steinhausMoment_Lp]
    apply eLpNorm_congr_ae
    filter_upwards [ae_all_iff.mpr hf] with x hx
    exact congrArg (steinhausMoment p) (funext hx)
  have hs : ⇑(∑ i, f i) =ᵐ[volume] fun x ↦ ∑ i, 𝓕⁻ (g i) x :=
    (Lp.coeFn_fun_finsetSum _ f).trans <| (ae_all_iff.mpr hf).mono fun _ hx ↦
      Finset.sum_congr rfl fun i _ ↦ hx i
  rw [← hr, ← eLpNorm_congr_ae (toLp_ae a), ← Lp.eNorm_def] at hu
  rw [← hr, ← eLpNorm_congr_ae hs, ← Lp.eNorm_def] at hl
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm,
    ENNReal.toReal_ofReal (steinhausMoment_nonneg _)] using
    And.intro (ENNReal.toReal_mono (by finiteness) hu) (ENNReal.toReal_mono (by finiteness) hl)

open fourierInvLpDomain in
private theorem highBlock_core_bounds
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 < p)
    {n : ℕ} {k : Fin n → ℤ} (hk : Injective k) (h0 : ∀ i, k i ≠ 0)
    (a : fourierInvLpDomain ℝ X (.ofReal p)) (f : Fin n → Lp X (.ofReal p) (volume : Measure ℝ))
    (hf : ∀ i, ⇑(f i) =ᵐ[volume] 𝓕⁻ ({ξ | dyadicBlockIndex ξ = k i}.indicator a.val)) :
    let K := (18 * C * B : ℝ≥0)
    steinhausMoment p f ≤ K * ‖toLp a‖ ∧ ‖∑ i, f i‖ ≤ K * steinhausMoment p f := by
  let b (i) := (decide (0 < k i), |k i| - 1)
  have hb : Injective b := by
    intro i j hij
    apply hk
    simp only [b, Prod.mk.injEq, decide_eq_decide, abs_eq_max_neg] at hij
    omega
  refine lineBand_core_bounds h hB hp hb a f fun i ↦ (hf i).trans ?_
  exact .of_forall (Real.fourierInv_congr_ae (indicator_ae_eq_of_ae_eq_set
    (fiber_dyadicBlockIndex_ae_eq_dyadicLineBand (h0 i))))

open fourierInvLpDomain in
private theorem block_core_bounds
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 < p)
    {n : ℕ} {k : Fin n → ℤ} (hk : Injective k)
    (a : fourierInvLpDomain ℝ X (.ofReal p)) (f : Fin n → Lp X (.ofReal p) (volume : Measure ℝ))
    (hf : ∀ i, ⇑(f i) =ᵐ[volume] 𝓕⁻ ({ξ | dyadicBlockIndex ξ = k i}.indicator a.val))
    (hlo : ∀ i, k i = 0 → ‖f i‖ ≤ C * ‖toLp a‖) :
    let K := (19 * C * B : ℝ≥0)
    steinhausMoment p f ≤ K * ‖toLp a‖ ∧ ‖∑ i, f i‖ ≤ K * steinhausMoment p f := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · have hf0 : f = 0 := funext fun _ ↦ Lp.ext (.of_forall fun _ ↦ Subsingleton.elim _ _)
    constructor
    · rw [hf0, steinhausMoment_zero]
      positivity
    · simp [hf0]
  have hp0 := (zero_lt_one.trans_le (ENNReal.one_le_ofReal.mpr hp.le)).ne'
  have hC : (1 : ℝ) ≤ C := by exact_mod_cast h.one_le_of_hilbert hp0
  have hβ : (1 : ℝ) ≤ B := by exact_mod_cast hB.one_le hp0
  by_cases hz : ∀ i, k i ≠ 0
  · obtain ⟨hu, hl⟩ := highBlock_core_bounds h hB hp hk hz a f hf
    have hK : ((18 * C * B : ℝ≥0) : ℝ) ≤ (19 * C * B : ℝ≥0) := by gcongr; norm_num
    exact ⟨hu.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _)),
      hl.trans (mul_le_mul_of_nonneg_right hK (steinhausMoment_nonneg _))⟩
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := i.succAboveEmb
    have hne (j) : (k ∘ e) j ≠ 0 := fun he ↦ i.succAbove_ne j (hk (he.trans hi.symm))
    obtain ⟨hu, hl⟩ := highBlock_core_bounds h hB hp (hk.comp e.injective) hne a
      (f ∘ e) (fun j ↦ hf (e j))
    have hsplit : f = Pi.single i (f i) + Function.extend e (f ∘ e) 0 := by
      funext j
      cases j using i.succAboveCases with
      | x =>
        have hn : i ∉ Set.range e := by simp [e]
        simp [Function.extend_apply' _ _ _ hn]
      | p j =>
        simp only [Pi.add_apply, Pi.single_eq_of_ne (i.succAbove_ne j), zero_add]
        exact (e.injective.extend_apply (f ∘ e) 0 j).symm
    have hsum := steinhausMoment_add_le hp.le (Pi.single i (f i)) (Function.extend e (f ∘ e) 0)
    rw [← hsplit, steinhausMoment_single (zero_lt_one.trans hp),
      steinhausMoment_extend_zero] at hsum
    have hm := steinhausMoment_comp_embedding_le hp.le f e
    have hn := norm_le_steinhausMoment hp.le f i
    simp only [NNReal.coe_mul, NNReal.coe_ofNat] at hu hl ⊢
    constructor
    · refine hsum.trans ((add_le_add (hlo i hi) hu).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
    · rw [Fin.sum_univ_succAbove f i]
      refine (norm_add_le _ _).trans ((add_le_add hn (hl.trans
        (mul_le_mul_of_nonneg_left hm (by positivity)))).trans ?_)
      rw [← one_add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith [one_le_mul_of_one_le_of_one_le hC hβ])
        (steinhausMoment_nonneg _)

/-- **Homogeneous Littlewood–Paley theorem on the line.** The signed dyadic
bands reconstruct every input unconditionally. With independent phases their
series converges in product `Lᵖ` with both norm bounds at constant `18 h β`. -/
theorem exists_unconditional_dyadicLineBand_steinhausSeries
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) :
    let P := ENNReal.ofReal p
    let K := 18 * fourierMultiplierNorm P
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) * UMD.beta ℂ X P
    let ν := Measure.infinitePi fun _ : (Bool × ℤ) ↦ (volume : Measure (AddCircle (1 : ℝ)))
    let μ := (volume : Measure ℝ)
    ∃ D : ProjectionFamily (Bool × ℤ) ℂ (Lp X P μ),
      (∀ i (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) P μ),
        ⇑(D.component i (hap.toLp (𝓕⁻ a))) =ᵐ[μ] 𝓕⁻ ((dyadicLineBand i).indicator a)) ∧
      D.Unconditional ∧ ∀ f, ∃ F : Lp X P (ν.prod μ),
        Tendsto (fun s : Finset (Bool × ℤ) ↦ eLpNorm (fun z ↦
          (∑ i ∈ s, AddCircle.fourier (1 : ℤ) (z.1 i) • D.component i f z.2) - F z)
            P (ν.prod μ)) atTop (𝓝 0) ∧ ‖F‖ₑ ≤ K * ‖f‖ₑ ∧ ‖f‖ₑ ≤ K * ‖F‖ₑ := by
  intro P K ν μ
  obtain ⟨hβ, hB, hH, h⟩ := cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top
    (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top hX
  obtain ⟨D, -, hD, -, hu⟩ := exists_dyadicLineBandProjectionFamily h hB hp
  refine ⟨D, hD, ?_⟩
  have hb := D.unconditional_and_exists_steinhausSeries_of_bounds hu.dense
    (fourierInvLpDomain.denseRange_toLp ENNReal.ofReal_ne_top)
    (fun k hk a ↦ lineBand_core_bounds h hB hp hk a _ (fun i ↦ by
      rw [fourierInvLpDomain.toLp_def]
      exact hD (k i) a (fourierInvLpDomain.integrable a) (fourierInvLpDomain.memLp a)))
  simpa only [K, P, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_toNNReal hH,
    ENNReal.coe_toNNReal hβ] using hb

/-- **Inhomogeneous Littlewood–Paley theorem on the line.** The low interval
`(-1, 1)` has one phase, and the positive and negative bands at all nonnegative
scales have separate independent phases. Both norm bounds hold with `19 h β`. -/
theorem exists_unconditional_dyadicBlockIndex_steinhausSeries
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) :
    let P := ENNReal.ofReal p
    let K := 19 * fourierMultiplierNorm P
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) * UMD.beta ℂ X P
    let ν := Measure.infinitePi fun _ : ℤ ↦ (volume : Measure (AddCircle (1 : ℝ)))
    let μ := (volume : Measure ℝ)
    ∃ D : ProjectionFamily ℤ ℂ (Lp X P μ),
      (∀ i (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) P μ),
        ⇑(D.component i (hap.toLp (𝓕⁻ a))) =ᵐ[μ] 𝓕⁻ ({ξ | dyadicBlockIndex ξ = i}.indicator a)) ∧
      D.Unconditional ∧ ∀ f, ∃ F : Lp X P (ν.prod μ),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun z ↦
          (∑ i ∈ s, AddCircle.fourier (1 : ℤ) (z.1 i) • D.component i f z.2) - F z)
            P (ν.prod μ)) atTop (𝓝 0) ∧ ‖F‖ₑ ≤ K * ‖f‖ₑ ∧ ‖f‖ₑ ≤ K * ‖F‖ₑ := by
  intro P K ν μ
  obtain ⟨hβ, hB, hH, h⟩ := cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top
    (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top hX
  obtain ⟨D, hnorm, hD, hu⟩ := exists_dyadicBlockIndexProjectionFamily h hB hp
  refine ⟨D, hD, ?_⟩
  have hb := D.unconditional_and_exists_steinhausSeries_of_bounds hu.dense
    (fourierInvLpDomain.denseRange_toLp ENNReal.ofReal_ne_top)
    (fun k hk a ↦ block_core_bounds h hB hp hk a _ (fun i ↦ by
      rw [fourierInvLpDomain.toLp_def]
      exact hD (k i) a (fourierInvLpDomain.integrable a) (fourierInvLpDomain.memLp a))
      (fun i _ ↦ (D.component (k i)).le_of_opNorm_le (hnorm _) _))
  simpa only [K, P, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_toNNReal hH,
    ENNReal.coe_toNNReal hβ] using hb

end TauCeti
