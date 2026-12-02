/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Chart
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# The pre-gluing error of the pre-glued PSS plane in `L²`

Let `u` be a PSS plane on `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, solving the Floer equation of
data `(J, K_s, K_t)` that are, beyond the height `r` of the end lift
`φ(s, t) = exp (2π (s + i t))` of the positive plane, a continuous family `J_e(t)` of almost
complex structures and the perturbation of the plane for a period-one Hamiltonian `H`. Suppose
that `u ∘ φ` converges exponentially to a one-periodic orbit `x` of `H`, and let `v` be a Floer
cylinder for `(J_e, H)` breaking off the end at `x`. Gluing the broken plane `(u, v)` starts from
the pre-glued plane `w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`, which is `u` up to the
height `R - 1` of the end and the translate `v(s - 2R, t)` beyond `R + 1`. The Newton iteration
that corrects `w_R` to a solution starts from its Floer operator `F(w_R)`, which must be small in
the norm of the target of the linearized operator `D_{w_R} : W^{1,2}(ℂ) → L²(ℂ)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the cylindrical weight
`TauCeti.Floer.PSSPlane.cylindricalWeight`), that is `L²` for the Lebesgue measure of the plane.

This file proves that it is exponentially small there: for every large `R`, `F(w_R)` lies in
`L²(ℂ)` with `‖F(w_R)‖_{L²} ≤ C' e^{-κ R}`
(`TauCeti.Floer.PSSPlane.exists_eventually_memLp_and_eLpNorm_floerOperator_preglueEnd_le`). The
pointwise bound in the end lift is
`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEnd_comp_realChart_le`.

* **Off the neck `F(w_R)` vanishes.** Below the height `R - 1`, the pole included, `w_R` agrees
  with `u` near the point, so `F(w_R) = F(u) = 0`. Beyond the height `R + 1` the Floer operator
  `F'` of the end data along `w_R ∘ φ` is that of the translate of `v`, which vanishes
  (`TauCeti.SymplecticForm.floerOperator_preglueEndChart_comp_eq_zero`).
* **On the end, the two Floer operators determine each other.** Since `φ` is holomorphic with
  `dφ = a + i b`, the Floer operator of the end data along `w ∘ φ` at `ζ` is `F' = a F - b J F`
  for the Floer operator `F` of `w` at `φ ζ` (`TauCeti.SymplecticForm.floerOperator_comp_of_chart`).
  Applying `a + b J` gives `(a² + b²) F`, and `a² + b²` is the Jacobian of `φ`, so the Jacobian
  times `‖F‖²` is at most `((1 + M) ‖F'‖)²` where `‖J‖ ≤ M`.
* **On the neck it is small.** On `[R - 1, R + 1] × [0, 1]` the pre-glued plane stays near the
  orbit, where the structures are bounded, and `F'` is at most a constant times `e^{-κ R}`.
* **Changing variables.** The end lift maps the neck `[R - 1, R + 1] × [0, 1)` injectively onto
  the annulus on which `F(w_R)` is supported, so `∫ ‖F(w_R)‖²` is the integral over the neck of
  the Jacobian times `‖F(w_R) ∘ φ‖²`, which is at most twice the square of the bound of `F'`.

The target is a symplectic vector space. Every PSS plane is the positive plane for the Hamiltonian
`ε H(ε t)` (`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so the estimate covers the
negative plane as well.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction and its error estimate.
-/

public section

open Filter Set Topology Function MeasureTheory Real ContinuousLinearMap
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal

namespace TauCeti.Floer.PSSPlane

open SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {r : ℝ} {Ks Kt : ℝ × ℝ → V → ℝ}

omit [FiniteDimensional ℝ V] in
/-- **Inverting the transformation law.** If `F' = a F - b J F` for an almost complex structure
`J` with `‖J y‖ ≤ M ‖y‖`, then `(a² + b²) ‖F‖² ≤ ((1 + M) ‖F'‖)²`: applying `a + b J` to `F'` gives
`(a² + b²) F`, and `(|a| + |b| M)² ≤ (a² + b²) (1 + M)²`. -/
private theorem sq_add_sq_mul_norm_sq_le {Jc : AlmostComplexStructure V} {a b M : ℝ}
    (hM : 0 ≤ M) (hJ : ∀ y, ‖Jc y‖ ≤ M * ‖y‖) {F F' : V} (hF : F' = a • F - b • Jc F) :
    (a ^ 2 + b ^ 2) * ‖F‖ ^ 2 ≤ ((1 + M) * ‖F'‖) ^ 2 := by
  set D := a ^ 2 + b ^ 2
  have hinv : D • F = a • F' + b • Jc F' := by
    rw [hF, Jc.smul_add_smul_apply_smul_sub_smul]
  have h₁ : D * ‖F‖ ≤ (|a| + |b| * M) * ‖F'‖ := by
    have h := congrArg norm hinv
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [hJ F', abs_nonneg b, abs_nonneg a, norm_nonneg F']
  -- `(|a| + |b| M)² ≤ (a² + b²) (1 + M)²`, since `2 |a| |b| ≤ a² + b²`.
  have h₂ : (|a| + |b| * M) ^ 2 ≤ D * (1 + M) ^ 2 := by
    nlinarith [mul_nonneg hM (sq_nonneg (|a| - |b|)), sq_abs a, sq_abs b,
      mul_nonneg (mul_nonneg hM hM) (sq_nonneg a), mul_nonneg hM (sq_nonneg a),
      mul_nonneg hM (sq_nonneg b)]
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).eq_or_lt with h0 | hD
  · rw [show D = 0 from h0.symm, zero_mul]
    positivity
  have h₃ : (D * ‖F‖) ^ 2 ≤ ((|a| + |b| * M) * ‖F'‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h₁ 2
  have h₄ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖F'‖)
  refine le_of_mul_le_mul_left ?_ hD
  nlinarith

/-- **The Floer operator of the end, read in the end lift.** Beyond the height `r` of the end
lift `φ`, where the structures are `J_e(t)` and the data are the perturbation of the positive plane,
and from the height `2` on, where that perturbation pulls back to `H(t) dt`, the Floer operator of
the end data `(J_e, 0, H)` along `w ∘ φ` at `ζ` is `a F(w) - b J F(w)` for the Floer operator
`F(w)` at `φ ζ` and `(a, b) = dφ (1, 0)`. -/
private theorem floerOperator_comp_realChart_eq (ω : SymplecticForm V) (hH : Periodic H 1)
    (hHs : ContDiff ℝ 2 (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, r < ζ.1 →
      Ks (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y 1) ∧
      Kt (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y Complex.I))
    {w : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hr : r < ζ.1) (h2 : 2 ≤ ζ.1)
    (hw : DifferentiableAt ℝ w (realChart positive.cylindricalEndLift ζ)) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) (w ∘ realChart positive.cylindricalEndLift) ζ =
      (fderiv ℝ (realChart positive.cylindricalEndLift) ζ stdComplexLineReal).1 •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
            (realChart positive.cylindricalEndLift ζ) -
        (fderiv ℝ (realChart positive.cylindricalEndLift) ζ stdComplexLineReal).2 •
          Je ζ.2 (w (realChart positive.cylindricalEndLift ζ))
            (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
              (realChart positive.cylindricalEndLift ζ)) := by
  obtain ⟨hKs, hKt⟩ := hK ζ hr
  -- The pullback at `ζ` sees `Ks` and `Kt` only at `φ ζ`, where they are the components of the
  -- perturbation of the plane.
  have hpb (e : ℝ × ℝ) : perturbationPullback (realChart positive.cylindricalEndLift) Ks Kt e ζ =
      perturbationPullback (realChart positive.cylindricalEndLift)
        (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) e ζ := by
    funext y
    simp only [perturbationPullback_apply, hKs, hKt]
  have h := ω.floerOperator_comp_of_chart hHs
    ((contDiff_realChart positive.contDiff_cylindricalEndLift (n := 1)).differentiable
      one_ne_zero ζ)
    (isComplexLinearMap_fderiv_realChart (positive.hasDerivAt_cylindricalEndLift _))
    (TauCeti.Complex.fderiv_realChart_ne_zero (positive.hasDerivAt_cylindricalEndLift _)
      (mul_ne_zero (by simp [Real.pi_ne_zero]) (positive.cylindricalEndLift_ne_zero _)))
    (hJeq ζ hr)
    (by rw [hpb, perturbationPullback_realChart_cylindricalEndLift_stdComplexLineReal]; rfl)
    (by
      rw [hpb, perturbationPullback_realChart_cylindricalEndLift_stdComplexLineImag positive hH]
      funext y
      simp [Real.smoothTransition.one_of_one_le (show 1 ≤ ζ.1 - 1 by linarith)])
    hw
  rwa [hJeq ζ hr] at h

/-- **The structures along the neck are bounded.** If `u ∘ φ` converges to the orbit `x`
exponentially as `s → ∞` and `v` as `s → -∞`, uniformly in `t ∈ [0, 1]`, then for every large `R`
the pre-glued plane read in the end lift stays within `1` of `x` on the neck
`[R - 1, R + 1] × [0, 1]`, where a continuous family `J_e` is bounded. -/
private theorem exists_eventually_norm_le_preglueEnd_comp {Je : ℝ → V → V →L[ℝ] V}
    (hJe : Continuous (uncurry Je)) {x : ℝ → V} (hxc : Continuous x) (hxp : Periodic x 1)
    {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s)) :
    ∃ M, ∀ᶠ R in atTop, ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1,
      ‖Je ζ.2 ((preglueEnd x u v R ∘ realChart positive.cylindricalEndLift) ζ)‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : V) 1)).exists_bound_of_continuousOn
    (f := fun p : ℝ × V ↦ Je p.1 (x p.1 + p.2))
    (hJe.comp (continuous_fst.prodMk ((hxc.comp continuous_fst).add continuous_snd))).continuousOn
  -- Far out on the end `u` is within `1 / 2` of the orbit, and so is `v` far down.
  have h₁ : Tendsto (fun s : ℝ ↦ C * Real.exp (-(κ * s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul C
  have h₂ : Tendsto (fun s : ℝ ↦ C * Real.exp (κ * s)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul C
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1
    (hux.and (h₁.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1
    (hvx.and (h₂.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  refine ⟨M, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (s₁ + 1),
    eventually_ge_atTop (1 - s₂)] with R hR1 hRs₁ hRs₂ ζ hζ
  have e₂ : ζ - ((R, 0) : ℝ × ℝ) - (R, 0) = (ζ.1 - 2 * R, ζ.2) := by
    ext <;> simp; ring
  have h := norm_preglue_sub_le (x := x) (u := u ∘ realChart positive.cylindricalEndLift) (v := v)
    (R := R) (z := ζ - (R, 0))
  simp only [sub_add_cancel, Prod.snd_sub, sub_zero, e₂] at h
  obtain ⟨hu₁, hu₂⟩ := hs₁ ζ.1 (by linarith [hζ.1.1])
  obtain ⟨hv₁, hv₂⟩ := hs₂ (ζ.1 - 2 * R) (by linarith [hζ.1.2])
  have hξ : ‖(preglueEnd x u v R ∘ realChart positive.cylindricalEndLift) ζ - x ζ.2‖ ≤ 1 := by
    rw [preglueEnd_comp_realChart hxp hvp hR1]
    exact h.trans (by linarith [(hu₁ ζ.2 hζ.2).trans hu₂, (hv₁ ζ.2 hζ.2).trans hv₂])
  simpa using hM (ζ.2, _ - x ζ.2) ⟨hζ.2, by simpa using hξ⟩

/-- **The pre-gluing error vanishes off the neck.** For `R ≥ max (r + 1) 2 + 2`, the Floer
operator of the pre-glued plane vanishes at every point of the plane which is not the image under
the end lift `φ` of a point of the neck `[R - 1, R + 1] × [0, 1)`: below the neck `w_R` agrees with
the Floer plane `u` near the point, and beyond it the Floer operator of the end data along
`w_R ∘ φ` vanishes. -/
private theorem floerOperator_preglueEnd_eq_zero_of_notMem (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, r < ζ.1 →
      Ks (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y 1) ∧
      Kt (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y Complex.I))
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiff ℝ 1 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {R : ℝ} (hR : max (r + 1) 2 + 2 ≤ R) {z : ℝ × ℝ}
    (hz : z ∉ realChart positive.cylindricalEndLift '' (Icc (R - 1) (R + 1) ×ˢ Ico (0 : ℝ) 1)) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
      (preglueEnd x u v R) z = 0 := by
  have hT₁ := le_max_left (r + 1) 2
  have hT₂ := le_max_right (r + 1) 2
  have hR1 : 1 ≤ R := by linarith
  rcases lt_or_ge ‖Complex.equivRealProdCLM.symm z‖ (Real.exp (2 * π * (R - 1))) with h | h
  · -- Below the neck `w_R` agrees with `u` near `z`, and `F(u) = 0`.
    have hlog : Real.log ‖Complex.equivRealProdCLM.symm z‖ < 2 * π * (R - 1) := by
      rcases (norm_nonneg (Complex.equivRealProdCLM.symm z)).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]
        nlinarith [Real.pi_pos]
      · rwa [Real.log_lt_iff_lt_exp h0]
    have hlt : (positive.endCoord (Complex.equivRealProdCLM.symm z)).re < R - 1 := by
      rw [re_endCoord, endSign_positive, div_mul_eq_mul_div, one_mul,
        div_lt_iff₀ Real.two_pi_pos]
      linarith
    have hwu : preglueEnd x u v R =ᶠ[𝓝 z] u := preglueEnd_eventuallyEq_of_lt hlt
    have h := huF z
    rw [floerOperator_def] at h
    simpa only [floerOperator_def, hwu.fderiv_eq, hwu.eq_of_nhds] using h
  -- Beyond the neck `z = φ ζ`, and the Floer operator of the end data along `w_R ∘ φ` vanishes
  -- at `ζ`.
  obtain ⟨ζ, hζ1, hζ2, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq (T := max (r + 1) 2)
    ((Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])).trans_le h)
  rw [endSign_positive, one_mul] at hζ1
  have hN : ζ.1 ∉ Icc (R - 1) (R + 1) := fun hN ↦ hz ⟨ζ, ⟨hN, hζ2⟩, rfl⟩
  have huF' (ζ' : ℝ × ℝ) (hζ' : max (r + 1) 2 ≤ ζ'.1) :
      ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) (u ∘ realChart positive.cylindricalEndLift) ζ' = 0 := by
    rw [floerOperator_comp_realChart_eq ω hH hHs hJeq hK (by linarith) (by linarith)
      (hu.differentiable one_ne_zero _), huF, smul_zero, map_zero, smul_zero, sub_zero]
  have hF' := floerOperator_preglueEndChart_comp_eq_zero ω isEndChart_realChart_positive hR1 hxp
    hvp huF' hvF hζ1.le hN
  rw [← preglueEnd_eq_preglueEndChart, floerOperator_comp_realChart_eq ω hH hHs hJeq hK
    (by linarith) (by linarith)
    ((contDiff_preglueEnd hx hxp hu hv hvp hR1).differentiable one_ne_zero _)] at hF'
  -- Applying `a + b J` to `a F - b J F = 0` gives `(a² + b²) F = 0`, and `a² + b² > 0`.
  have hD : 0 < (fderiv ℝ (realChart positive.cylindricalEndLift) ζ stdComplexLineReal).1 ^ 2 +
      (fderiv ℝ (realChart positive.cylindricalEndLift) ζ stdComplexLineReal).2 ^ 2 := by
    rw [stdComplexLineReal_eq,
      TauCeti.Complex.sq_add_sq_fderiv_realChart (positive.hasDerivAt_cylindricalEndLift _)]
    exact det_fderiv_realChart_cylindricalEndLift_pos positive ζ
  have h₀ := (Je ζ.2 (preglueEnd x u v R
    (realChart positive.cylindricalEndLift ζ))).smul_add_smul_apply_smul_sub_smul
    (fderiv ℝ (realChart positive.cylindricalEndLift) ζ stdComplexLineReal).1
    (fderiv ℝ (realChart positive.cylindricalEndLift) ζ stdComplexLineReal).2
    (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
      (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ))
  rw [hF', smul_zero, map_zero, smul_zero, add_zero] at h₀
  exact (smul_eq_zero.1 h₀.symm).resolve_left hD.ne'

/-- **The Floer operator is continuous on the end.** On the part `‖w‖ > exp (2π r)` of the plane,
where the structures are the continuous family `J_e(t)` read in the end lift and the data are the
perturbation of the plane, the Floer operator of a `C¹` map is continuous. -/
private theorem continuousOn_floerOperator (ω : SymplecticForm V) (hH : Periodic H 1)
    (hHs : ContDiff ℝ 2 (uncurry H))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, r < ζ.1 →
      Ks (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y 1) ∧
      Kt (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y Complex.I))
    {w : ℝ × ℝ → V} (hw : ContDiff ℝ 1 w) :
    ContinuousOn (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w)
      {z | Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖} := by
  set Ps : ℝ × ℝ → V → ℝ :=
    fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1
  set Pt : ℝ × ℝ → V → ℝ :=
    fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I
  -- On the end, `K_s` and `K_t` are the components of the perturbation of the plane.
  have hFG : EqOn (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ps Pt w)
      (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w)
      {z | Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖} := fun z hz ↦ by
    obtain ⟨ζ, hζ, -, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq hz
    obtain ⟨hKs, hKt⟩ := hK ζ (by simpa using hζ)
    simp only [floerOperator_def, hKs, hKt, Ps, Pt]
  refine ContinuousOn.congr (fun z hz ↦ ContinuousAt.continuousWithinAt ?_) hFG.symm
  have hd := hw.continuous_fderiv one_ne_zero
  have hXs := (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (K := Ps)
    (contDiff_uncurry_perturbation (p := positive) hH (hHs.of_le (by norm_num)) 1)).continuous
  have hXt := (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (K := Pt)
    (contDiff_uncurry_perturbation (p := positive) hH (hHs.of_le (by norm_num))
      Complex.I)).continuous
  -- On the end, `J` is continuous jointly in the domain and the target point.
  have hJz : ContinuousAt (fun z ↦ (J z (w z)).toLinearMap.toContinuousLinearMap) z :=
    ((contDiffAt_of_comp_realChart_cylindricalEndLift_eq positive (n := 0)
      (contDiff_zero.2 hJe) (fun ζ hζ ↦ hJeq ζ (by simpa using hζ)) hz (w z)).continuousAt).comp
      (f := fun z ↦ (z, w z)) (continuous_id.prodMk hw.continuous).continuousAt
  rw [funext (ω.floerOperator_def (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ps Pt w)]
  exact ((hd.clm_apply continuous_const).sub
    (hXs.comp (continuous_id.prodMk hw.continuous))).continuousAt.add
    (hJz.clm_apply ((hd.clm_apply continuous_const).sub
      (hXt.comp (continuous_id.prodMk hw.continuous))).continuousAt)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **A function supported on the image of the neck.** Let `F` be continuous on the part
`‖w‖ > exp (2π r)` of the plane and vanish off the image under the end lift `φ` of the neck
`N = [R - 1, R + 1] × [0, 1)`, with `r < R - 1`, and let the Jacobian of `φ` times `‖F ∘ φ‖²` be at
most `c²` on `N`. Then `F` lies in `L²` with `‖F‖_{L²} ≤ 2 c`: changing variables along `φ`, which
is injective on `N`, `∫ ‖F‖²` is at most `c²` times the area `2` of `N`. -/
private theorem memLp_and_eLpNorm_le_of_eq_zero_of_notMem_image {F : ℝ × ℝ → V} {r R c : ℝ}
    (hc : 0 ≤ c) (hrR : r < R - 1)
    (hF : ContinuousOn F {z | Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖})
    (hvan : ∀ z ∉ realChart positive.cylindricalEndLift '' (Icc (R - 1) (R + 1) ×ˢ Ico (0 : ℝ) 1),
      F z = 0)
    (hbd : ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Ico (0 : ℝ) 1,
      (fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det *
        ‖F (realChart positive.cylindricalEndLift ζ)‖ ^ 2 ≤ c ^ 2) :
    MemLp F 2 ∧ (eLpNorm F 2).toReal ≤ 2 * c := by
  set N := Icc (R - 1) (R + 1) ×ˢ Ico (0 : ℝ) 1
  -- `F` vanishes off the part `‖w‖ > exp (2π r)`, which contains the image of the neck.
  have hFm : AEStronglyMeasurable F volume := by
    set O := {z : ℝ × ℝ | Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖}
    have hO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
    have hFO : O.indicator F = F := indicator_eq_self.2 fun z hz ↦ by
      obtain ⟨ζ, hζ, rfl⟩ := not_not.1 fun h ↦ hz (hvan z h)
      exact exp_lt_norm_realChart_positive (by linarith [hζ.1.1])
    rw [← hFO]
    exact (aestronglyMeasurable_indicator_iff hO.measurableSet).2
      (hF.aestronglyMeasurable hO.measurableSet)
  have hN : MeasurableSet N := measurableSet_Icc.prod measurableSet_Ico
  have hvolN : volume N = 2 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ico]
    norm_num
  have hlint : ∫⁻ z, ‖F z‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * c ^ 2) := by
    rw [← setLIntegral_eq_of_support_subset (s := realChart positive.cylindricalEndLift '' N)
        fun z hz ↦ by_contra fun h ↦ hz (by simp [hvan z h]),
      lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (ℝ × ℝ)) hN
        (fun ζ _ ↦ ((contDiff_realChart positive.contDiff_cylindricalEndLift
          (n := 1)).differentiable one_ne_zero ζ).hasFDerivAt.hasFDerivWithinAt)
        ((injOn_realChart_cylindricalEndLift positive 0).mono
          (prod_mono (subset_univ _) (by rw [zero_add])))]
    calc ∫⁻ ζ in N, ENNReal.ofReal |(fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det| *
          ‖F (realChart positive.cylindricalEndLift ζ)‖ₑ ^ 2
        ≤ ∫⁻ _ in N, ENNReal.ofReal (c ^ 2) := setLIntegral_mono' hN fun ζ hζ ↦ by
          have hdet := det_fderiv_realChart_cylindricalEndLift_pos positive ζ
          rw [abs_of_pos hdet, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_mul hdet.le]
          exact ENNReal.ofReal_le_ofReal (hbd ζ hζ)
      _ = ENNReal.ofReal (2 * c ^ 2) := by
        rw [setLIntegral_const, hvolN, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          mul_comm]
  have hle : eLpNorm F 2 ≤ ENNReal.ofReal (2 * c) := by
    refine eLpNorm_le_of_lintegral_rpow_le two_ne_zero ENNReal.ofNat_ne_top hFm ?_
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    refine hlint.trans ?_
    rw [← ENNReal.ofReal_pow (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  exact ⟨hle.trans_lt ENNReal.ofReal_lt_top, ENNReal.toReal_le_of_le_ofReal (by linarith) hle⟩

/-- **The pre-gluing error of a PSS plane in `L²`.** Let `H` be a jointly `C²` Hamiltonian of
period one, and let `(J, K_s, K_t)` be Floer data on the positive PSS plane which, beyond the height
`r` of the end lift `φ(s, t) = exp (2π (s + i t))`, are a continuous family `J_e(t)` of almost
complex structures and the perturbation of the plane for `H`. Let `u` be `C¹` on the plane and
solve the Floer equation `F(u) = 0`, with `u ∘ φ` converging to a one-periodic orbit `x` of `H` in
`C¹` at the exponential rate `κ > 0`, and let `v` be a `C¹` Floer cylinder of period one in `t` for
`(J_e, H)` converging to `x` at the same rate as `s → -∞`. Then for every large `R` the Floer
operator of the pre-glued plane `w_R = preglueEnd x u v R` lies in `L²` of the plane and has `L²`
norm at most `C' e^{-κ R}`. -/
theorem exists_eventually_memLp_and_eLpNorm_floerOperator_preglueEnd_le (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, r < ζ.1 →
      Ks (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y 1) ∧
      Kt (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y Complex.I))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (κ * s)) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R)) 2 ∧
        (eLpNorm (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R)) 2).toReal ≤ C' * Real.exp (-(κ * R)) := by
  set φ := realChart positive.cylindricalEndLift
  set Je' : ℝ → V → V →L[ℝ] V := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap
  set T := max (r + 1) 2
  have hT₁ : r + 1 ≤ T := le_max_left _ _
  have hT₂ : 2 ≤ T := le_max_right _ _
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHs.of_le (by norm_num)) hx
  -- Beyond the height `T` the end of `u` solves the Floer equation of the end data, so the
  -- pre-gluing error read in `φ` is at most `C' e^{-κ R}` there.
  have hUF : ∀ ζ ∈ Ioi T ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun p ↦ Je' p.2) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) (u ∘ φ) ζ = 0 := fun ζ hζ ↦ by
    have hζ1 : T < ζ.1 := hζ.1
    rw [floerOperator_comp_realChart_eq ω hH hHs hJeq hK (by linarith) (by linarith)
      (hu.differentiable one_ne_zero _), huF, smul_zero, map_zero, smul_zero, sub_zero]
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueEnd_comp_realChart_le
    (J := Je') (T := T) hHs hJe hx hxp hκ
    (.of_forall fun s t _ ↦
      ((hu.comp (contDiff_realChart positive.contDiff_cylindricalEndLift)).differentiable
        one_ne_zero) (s, t)) hux hdux hUF
    (.of_forall fun s t _ ↦ hv.differentiable one_ne_zero (s, t)) hvx hdvx hvp fun z _ ↦ hvF z
  obtain ⟨M, hM⟩ := exists_eventually_norm_le_preglueEnd_comp hJe hx₁.continuous hxp hvp hκ hux hvx
  refine ⟨2 * ((1 + max M 0) * C'), ?_⟩
  filter_upwards [hC', hM, eventually_ge_atTop (T + 2)] with R hR hMR hRT
  have hw : ContDiff ℝ 1 (preglueEnd x u v R) := contDiff_preglueEnd hx₁ hxp hu hv hvp (by linarith)
  set c := (1 + max M 0) * (C' * Real.exp (-(κ * R)))
  have hc0 : 0 ≤ c := by
    have := (norm_nonneg _).trans (hR (R, 0) ⟨show T < R by linarith, by simp⟩)
    positivity
  -- Off the neck the pre-gluing error vanishes.
  have hvan (z : ℝ × ℝ) (hz : z ∉ φ '' (Icc (R - 1) (R + 1) ×ˢ Ico (0 : ℝ) 1)) :
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd x u v R) z = 0 :=
    floerOperator_preglueEnd_eq_zero_of_notMem ω hH hHs hJeq hK hx₁ hxp hu huF hv hvp hvF hRT hz
  -- On the neck, the Jacobian of `φ` times `‖F(w_R) ∘ φ‖²` is at most `c²`.
  refine (memLp_and_eLpNorm_le_of_eq_zero_of_notMem_image hc0 (by linarith)
    (continuousOn_floerOperator ω hH hHs hJe hJeq hK hw) hvan fun ζ hζ ↦ ?_).imp_right
    fun h ↦ h.trans_eq (by simp only [c]; ring)
  have hζT : T < ζ.1 := by linarith [hζ.1.1]
  have hζI : ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1 := ⟨hζ.1, Ico_subset_Icc_self hζ.2⟩
  rw [← TauCeti.Complex.sq_add_sq_fderiv_realChart (positive.hasDerivAt_cylindricalEndLift _),
    ← stdComplexLineReal_eq]
  refine (sq_add_sq_mul_norm_sq_le (le_max_right M 0) (fun y ↦ ?_)
    (floerOperator_comp_realChart_eq ω hH hHs hJeq hK (by linarith) (by linarith)
      (hw.differentiable one_ne_zero (φ ζ)))).trans ?_
  · exact (Je' ζ.2 _).le_of_opNorm_le ((hMR ζ hζI).trans (le_max_left M 0)) y
  · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (hR ζ ⟨hζT, hζI.2⟩) (by positivity)) 2

end TauCeti.Floer.PSSPlane
