/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Kernel
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.UnitDisc.Basic
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.RepresentationTheory.SU11.DiscreteSeries.Basic

/-!
# The Bergman kernel of the unit disc

The transformation law of the measure and the mean value property give the Bergman kernel
`(1 - z conj w) ^ (-k)` of the disc.

* `TauCeti.integral_kernel_mul_bergmanMeasure`: the reproducing property
  `∫ (1 - w conj z) ^ (-k) h(z) dμ(z) = h(w)` for `k ≥ 2` and integrable holomorphic `h`.
* `TauCeti.kernel_weightedBergmanSpace_bergmanMeasure`: the reproducing kernel of the weighted
  Bergman space of the disc is `(1 - z conj w) ^ (-k)`.

## References

* W. Miller, *Lie Theory and Special Functions*, Academic Press, 1968, §5-18,
  (5.171)–(5.176), pp. 234–236.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.4.6, pp. 309–310.
-/

public noncomputable section

open Complex MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace TauCeti

/-- The Bergman kernel with one variable in the disc is essentially bounded on the disc. -/
private theorem memLp_top_kernel (k : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    MemLp (fun z : ℂ ↦ (1 - w * conj z) ^ (-(k : ℤ))) ∞ (bergmanMeasure k) := by
  refine memLp_top_of_bound (Measurable.aestronglyMeasurable (by fun_prop)) ((1 - ‖w‖)⁻¹ ^ k) ?_
  filter_upwards [ae_mem_bergmanMeasure k] with z hz
  rw [zpow_neg, zpow_natCast, ← inv_pow, norm_pow, norm_inv]
  have hle : 1 - ‖w‖ ≤ ‖1 - w * conj z‖ := by
    have h1 := norm_sub_norm_le 1 (w * conj z)
    rw [norm_one] at h1
    exact le_trans (sub_le_sub_left (norm_mul_le_of_norm_le_one_right (q := conj z)
      (by rw [Complex.norm_conj]; exact (mem_ball_zero_iff.1 hz).le) w) _) h1
  have := sub_pos.2 hw
  gcongr

/-- **Reproducing property of the Bergman kernel.** For `k ≥ 2`, a function `h` holomorphic on the
unit disc and integrable for the weighted Bergman measure satisfies
`∫ (1 - w conj z) ^ (-k) h(z) dμ(z) = h(w)` for `|w| < 1`. -/
theorem integral_kernel_mul_bergmanMeasure {k : ℕ} (hk : 2 ≤ k) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hint : Integrable h (bergmanMeasure k)) {w : ℂ}
    (hw : ‖w‖ < 1) :
    ∫ z, (1 - w * conj z) ^ (-(k : ℤ)) * h z ∂bergmanMeasure k = h w := by
  obtain ⟨g, rfl⟩ := SU11.exists_diskAct_zero_eq hw
  have ha : conj g.entryA ^ (-(k : ℤ)) ≠ 0 :=
    zpow_ne_zero _ ((map_ne_zero _).2 (norm_ne_zero_iff.1 g.norm_entryA_pos.ne'))
  set f : ℂ → ℂ := fun z ↦
    conj g.entryA ^ (-(k : ℤ)) * ((1 - g.diskAct 0 * conj z) ^ (-(k : ℤ)) * h z) with hf
  have hfint : Integrable f (bergmanMeasure k) :=
    (hint.mul_of_top_right (memLp_top_kernel k hw)).const_mul _
  have hd : Measurable fun z ↦ ‖(g.circleDenominator z)⁻¹‖ₑ ^ (2 * k) := by fun_prop
  have hfin : ∀ᵐ z ∂bergmanMeasure k, ‖(g.circleDenominator z)⁻¹‖ₑ ^ (2 * k) < ∞ :=
    ae_of_all _ fun z ↦ by finiteness
  -- The factor of the transformation law turns `f` at the moved point into `T(g) h`.
  have hkey : (fun z ↦ (‖(g.circleDenominator z)⁻¹‖ₑ ^ (2 * k)).toReal • f (g.diskAct z))
      =ᵐ[bergmanMeasure k] SU11.discreteAction k g h := by
    filter_upwards [ae_mem_bergmanMeasure k] with z hz
    have hz0 := g.circleDenominator_ne_zero (mem_ball_zero_iff.1 hz).le
    have hcancel (d : ℂ) :
        ((‖d⁻¹‖ ^ (2 * k) : ℝ) : ℂ) * (conj d)⁻¹ ^ (-(k : ℤ)) = d ^ (-(k : ℤ)) := by
      rw [inv_zpow]
      simp only [zpow_neg, zpow_natCast, inv_inv]
      rw [norm_inv, pow_mul, inv_pow, Complex.sq_norm, ofReal_pow]
      rw [← mul_pow, mul_comm, ← Complex.inv_def, inv_pow]
    simp only [hf, SU11.discreteAction_def, ENNReal.toReal_pow, toReal_eNorm, Complex.real_smul]
    rw [← mul_assoc (conj g.entryA ^ _), ← mul_zpow,
      g.conj_entryA_mul_one_sub_diskAct_zero_mul_conj_diskAct hz0, ← mul_assoc, hcancel]
  have hmp := SU11.measurePreserving_diskAct k g
  have hTint : Integrable (SU11.discreteAction k g h) (bergmanMeasure k) :=
    ((integrable_withDensity_iff_integrable_smul' hd hfin).1
      ((hmp.integrable_comp hfint.aestronglyMeasurable).2 hfint)).congr hkey
  have hmain : ∫ z, f z ∂bergmanMeasure k = SU11.discreteAction k g h 0 := by
    rw [← integral_bergmanMeasure_of_differentiableOn hk
      (SU11.differentiableOn_discreteAction k g hh) hTint, ← integral_congr_ae hkey,
      ← integral_withDensity_eq_integral_toReal_smul hd hfin,
      ← integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hfint.1),
      hmp.map_eq]
  rw [hf, integral_const_mul, SU11.discreteAction_def, SU11.circleDenominator_def, mul_zero,
    zero_add] at hmain
  exact mul_left_cancel₀ ha hmain

/-- **The Bergman kernel of the unit disc.** When the weighted Bergman measure of exponent `k` is a
Bergman measure for the disc, that is for `k ≥ 2`
(`TauCeti.isBergmanMeasure_bergmanMeasure_iff`), the reproducing kernel of the Bergman
space of the disc is `(1 - z conj w) ^ (-k)`. -/
theorem kernel_weightedBergmanSpace_bergmanMeasure (k : ℕ)
    [Fact (2 ≤ k)] (z w : unitBallOpens ℂ) :
    RKHS.kernel (weightedBergmanSpace ℂ (unitBallOpens ℂ) (bergmanMeasure k)) z w 1 =
      (1 - (z : ℂ) * conj (w : ℂ)) ^ (-(k : ℤ)) := by
  have hk : 2 ≤ k := Fact.out
  have hw : ‖(w : ℂ)‖ < 1 := mem_unitBallOpens.1 w.property
  set K : ℂ → ℂ := fun x ↦ (1 - x * conj (w : ℂ)) ^ (-(k : ℤ)) with hK
  have hconj (x : ℂ) : conj (K x) = (1 - (w : ℂ) * conj x) ^ (-(k : ℤ)) := by
    simp [hK, mul_comm]
  have hKd : DifferentiableOn ℂ K (unitBallOpens ℂ) := by
    refine DifferentiableOn.zpow (by fun_prop) (Or.inl fun x hx ↦ ?_)
    rw [mul_comm]
    exact one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_unitBallOpens.1 hx).le hw
  have hKm : MemLp K 2 (bergmanMeasure k) :=
    ((memLp_top_kernel k hw).mono_exponent le_top).congr_norm
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x ↦ by rw [← hconj, Complex.norm_conj])
  have hker : RKHS.kerFun (weightedBergmanSpace ℂ (unitBallOpens ℂ) (bergmanMeasure k)) w 1 =
      WeightedBergmanSpace.of K hKd hKm := by
    refine ext_inner_right ℂ fun u ↦ ?_
    have hu := WeightedBergmanSpace.coeFn_ae_eq_representative u
    have hint : Integrable (WeightedBergmanSpace.representative u) (bergmanMeasure k) :=
      (((Lp.memLp (u : Lp ℂ 2 (bergmanMeasure k))).ae_eq hu).integrable one_le_two)
    rw [WeightedBergmanSpace.kerFun_one_inner, Submodule.coe_inner, L2.inner_def,
      ← integral_kernel_mul_bergmanMeasure hk (by
        simpa using WeightedBergmanSpace.differentiableOn_representative u) hint hw]
    refine integral_congr_ae ?_
    filter_upwards [hu, WeightedBergmanSpace.coeFn_of K hKd hKm] with x hx hx'
    rw [hx, hx', RCLike.inner_apply, hconj, mul_comm]
  rw [← WeightedBergmanSpace.representative_kerFun, hker,
    WeightedBergmanSpace.representative_of _ _ _ z.property]

end TauCeti
