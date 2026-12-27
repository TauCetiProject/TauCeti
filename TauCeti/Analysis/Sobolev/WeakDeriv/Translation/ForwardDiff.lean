/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.SegmentTranslation

/-!
# Forward differences along a weakly differentiable direction

An order `r` difference along `v` is controlled by the weak derivative of order `r` along
that same direction. This directional form of the Sobolev estimate for moduli of smoothness
requires neither transverse nor intermediate weak derivatives.

Following the test function argument of
`TauCeti.HasWeakLineDerivOn.ae_comp_add_sub_eq_intervalIntegral`, taking a difference
replaces one weak differentiation by averaging the top derivative over a segment.
Iterating this identity and applying Minkowski controls the difference on a set by the
norms of the top derivative on translates of the set. For periodic functions we can
thus work on a single period cell.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Chapter 2 (moduli of smoothness).
-/

public section

open MeasureTheory Set TopologicalSpace LineDeriv
open scoped ENNReal fwdDiff Distributions

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : E → F} {v : E}

/-- Weak directional differentiation on the whole space commutes with iterated forward
differences, even when the step and differentiation directions differ. -/
theorem HasWeakLineDerivOn.fwdDiff_iter (hfg : HasWeakLineDerivOn μ ⊤ f g v) (h : E) (r : ℕ) :
    HasWeakLineDerivOn μ ⊤ (Δ_[h]^[r] f) (Δ_[h]^[r] g) v := by
  induction r with
  | zero => exact hfg
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ih.comp_add_right (h := h) (V := ⊤) (fun _ _ => Opens.mem_top _)).sub ih

variable [FiniteDimensional ℝ E] {r : ℕ} {p : ℝ≥0∞}

/-- Taking a difference along the last direction lowers the order of a weak derivative
by one. The new derivative is the integral of the original one along the step, multiplied
by the step parameter. No lower weak derivatives are assumed. -/
theorem HasWeakIteratedLineDerivOn.fwdDiff_smul {w : Fin r → E}
    (hfg : HasWeakIteratedLineDerivOn μ ⊤ f g (Fin.snoc w v)) (t : ℝ) :
    HasWeakIteratedLineDerivOn μ ⊤ (Δ_[t • v] f)
      (t • fun x => ∫ s in Ioc (0 : ℝ) 1, g (x + s • t • v)) w := by
  have := hfg.completeSpace
  have hf := hfg.locallyIntegrableOn
  have hg := hfg.locallyIntegrableOn_deriv
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (· + s • t • v) (⊤ : Opens E) (⊤ : Opens E) :=
    fun _ _ _ _ => Opens.mem_top _
  have hshift : MapsTo (· + t • v) (⊤ : Opens E) (⊤ : Opens E) := fun _ _ => Opens.mem_top _
  have hft := hf.comp_add_right_of_mapsTo hshift
  have havg := (⊤ : Opens E).isOpen.isLocallyClosed.locallyIntegrableOn_setIntegral_comp_add_smul
    hseg hg
  refine hasWeakIteratedLineDerivOn_iff_testFunction.mpr
    ⟨this, hft.sub hf, havg.smul t, fun φ => ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_testFunction_eq_intervalIntegral hseg φ
  have hline : t • (∂_{v} Φ) = φ - translateTestFunction hshift φ := by
    rw [← lineDerivOp_left_smul]
    ext y
    simp only [TestFunction.lineDerivOp_apply, IsSubApply.sub_apply, translateTestFunction_apply]
    rw [funext hΦ]
    simpa using (φ.continuous.hasLineDerivAt_intervalIntegral_comp_sub 0 1 y).lineDeriv
  have htr (y : E) : (∂^{w} (translateTestFunction hshift φ)) y =
      (∂^{w} φ) (y - t • v) := by
    simp only [TestFunction.iteratedLineDerivOp_apply_eq_iteratedFDeriv]
    rw [funext (translateTestFunction_apply hshift φ), iteratedFDeriv_comp_sub]
  -- Differentiate the test function identity in the remaining directions.
  have hdiff (y : E) : t • (∂^{Fin.snoc w v} Φ) y =
      (∂^{w} φ) y - (∂^{w} φ) (y - t • v) := by
    rw [iteratedLineDerivOp_succ_right, Fin.init_snoc, Fin.snoc_last,
      ← IsSMulApply.smul_apply, ← iteratedLineDerivOp_smul, hline]
    simp only [sub_eq_add_neg, iteratedLineDerivOp_add, iteratedLineDerivOp_neg,
      IsAddApply.add_apply, IsNegApply.neg_apply, htr]
  -- Pair with the weak derivative and transfer the segment average back to g.
  have hweak := congrArg (t • ·) (hfg.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul Φ)
  rw [← integral_smul] at hweak
  simp only [← smul_assoc t (_ : ℝ) (_ : F), hdiff, hΦ] at hweak
  rw [φ.continuous.integral_intervalIntegral_comp_sub_smul_smul φ.hasCompactSupport
    (fun _ _ s hs => hseg s hs (Opens.mem_top _)) hg] at hweak
  have htrans : ∫ x, (∂^{w} φ) x • f (x + t • v) ∂μ =
      ∫ y, (∂^{w} φ) (y - t • v) • f y ∂μ := by
    simpa using integral_add_right_eq_self (μ := μ) (fun y => (∂^{w} φ) (y - t • v) • f y) (t • v)
  simp only [fwdDiff, smul_sub, Pi.smul_apply, smul_comm (_ : ℝ) t (_ : F), integral_smul]
  rw [integral_sub ((∂^{w} φ).integrable_smul hft) ((∂^{w} φ).integrable_smul hf), htrans]
  simp only [sub_smul, pow_succ, mul_neg_one, neg_smul, smul_neg] at hweak
  have hi := (∂^{w} (translateTestFunction hshift φ)).integrable_smul hf
  simp only [htr] at hi
  rw [integral_sub ((∂^{w} φ).integrable_smul hf) hi, ← neg_sub] at hweak
  simpa only [smul_assoc] using neg_injective hweak

/-- The order `r` difference on `S` is bounded by `|t|^r C` if the order `r` weak derivative
along `v` has `Lᵖ` seminorm at most `C` on each translate of `S` by `s • (t • v)`, `0 ≤ s ≤ r`.
No lower derivatives are required. -/
theorem HasWeakIteratedLineDerivOn.eLpNorm_fwdDiff_iter_smul_restrict_le_of_forall
    (hfg : HasWeakIteratedLineDerivOn μ ⊤ f g (fun _ : Fin r => v))
    (t : ℝ) (hp : 1 ≤ p) {S : Set E} {C : ℝ≥0∞}
    (hg : ∀ s ∈ Icc (0 : ℝ) r,
      eLpNorm (fun x => g (x + s • t • v)) p (μ.restrict S) ≤ C) :
    eLpNorm (Δ_[t • v]^[r] f) p (μ.restrict S) ≤ ‖t‖ₑ ^ r * C := by
  induction r generalizing f g C with
  | zero =>
    have heq := ((hasWeakIteratedLineDerivOn_fin_zero_iff _).mp hfg).2.2
    rw [Opens.coe_top, Measure.restrict_univ] at heq
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    rw [eLpNorm_congr_ae (ae_restrict_of_ae heq.symm)]
    simpa using hg 0 (by simp)
  | succ r ih =>
    have hgm := hfg.locallyIntegrableOn_deriv.aestronglyMeasurable
    rw [Opens.coe_top, Measure.restrict_univ] at hgm
    rw [← Fin.snoc_init_self (fun _ : Fin (r + 1) => v)] at hfg
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    refine ih (hfg.fwdDiff_smul t) ?_
    intro a ha
    simp only [Pi.smul_apply, ← Pi.smul_def, eLpNorm_const_smul]
    refine mul_le_mul_right ?_ _
    have hm : AEStronglyMeasurable (fun z : E × ℝ => g (z.1 + a • t • v + z.2 • t • v))
        ((μ.restrict S).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      simp_rw [add_right_comm _ (a • t • v)]
      exact ((hgm.comp_measurePreserving (measurePreserving_add_right μ (a • t • v))).restrict
        (s := univ)).comp_quasiMeasurePreserving
          (quasiMeasurePreserving_add_smul_prod fun _ _ => mapsTo_univ _ _)
    -- The nonnegative kernel version of Minkowski also covers p = ∞.
    have hK := eLpNorm_lintegral_mul_le_of_eLpNorm_le
      (K := fun x s => ‖g (x + a • t • v + s • t • v)‖ₑ) (f := fun _ => 1) (C := C)
      aemeasurable_const hm.eNorm hp (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hm.prod_swap.prodMk_left] with s hs hms
        refine (eLpNorm_eNorm _ hms).trans_le ?_
        simp only [Prod.fst_swap, Prod.snd_swap, add_assoc, ← add_smul]
        exact hg (a + s) ⟨add_nonneg ha.1 hs.1.le, by push_cast; exact add_le_add ha.2 hs.2⟩)
    simp only [one_mul, setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one] at hK
    refine le_trans (eLpNorm_mono_eNorm hm.integral_prod_right' fun x => ?_) hK
    rw [eNorm_eq_self]
    exact eNorm_integral_le_lintegral_eNorm _

/-- The order `r` difference along `v` is controlled by the order `r` weak derivative
alone, without global integrability of `f` or existence of intermediate weak derivatives. -/
theorem HasWeakIteratedLineDerivOn.eLpNorm_fwdDiff_iter_smul_le
    (hfg : HasWeakIteratedLineDerivOn μ ⊤ f g (fun _ : Fin r => v)) (t : ℝ) (hp : 1 ≤ p) :
    eLpNorm (Δ_[t • v]^[r] f) p μ ≤ ‖t‖ₑ ^ r * eLpNorm g p μ := by
  simpa using hfg.eLpNorm_fwdDiff_iter_smul_restrict_le_of_forall t hp
    (S := univ) (C := eLpNorm g p μ) (fun _ _ => by simp [eLpNorm_comp_add_right])

end TauCeti
