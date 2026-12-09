/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.AreaMeasure
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Transfer
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# The pre-gluing error of the pre-glued pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose
end `q` converges exponentially to a one-periodic orbit `x`, and let `v` be a Floer cylinder
breaking off that end at `x`. Gluing the broken configuration `(u, v)` starts from the pre-glued
pair of pants `w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`), which is `u` up to the
height `R - 1` of the end `q` and the translate `v(s - 2R, t)` beyond `R + 1`. The Newton
iteration that corrects `w_R` to a solution starts from its Floer operator `F(w_R)`, which must be
small in the norm of the target of the linearized operator
`D_{w_R} : W^{1,2}_0(S) → L²(S)` (`TauCeti.SymplecticForm.floerConformalSobolevOperator`), that is
`L²(S)` for the Lebesgue measure of the coordinates. On `W^{1,p}_0(S)` of the cylindrical metric
`ρ (ds² + dt²)`, for the cylindrical weight `ρ = TauCeti.Floer.cylindricalWeight` and `p > 2`, the
linearized operator `TauCeti.SymplecticForm.floerConformalW1pOperator` takes values in
`Lᵖ(S, ρ ds dt)`, and the defect is `ρ^(-1/2) F(w_R)`, the Floer operator measured in the metric.

This file proves that it is exponentially small in both norms: for every large `R`, `F(w_R)` lies
in `L²(S)` with `‖F(w_R)‖_{L²(S)} ≤ C' e^{-κ R}`
(`TauCeti.SymplecticForm.exists_eventually_memLp_and_eLpNorm_floerOperator_preglueEnd_le`), and
for every exponent `p`, `ρ^(-1/2) F(w_R)` lies in `Lᵖ(S, ρ ds dt)` with norm at most
`C'_p e^{-κ R}` (in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le`). The pointwise
bound in the end chart is
`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEnd_comp_le`; the cylinder
version of the `L²` bound is, in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero`.

The proof reads `F(w_R)` in the positive end chart `φ'_q`, which covers `S` up to a point.

* **Off the neck `F(w_R)` vanishes.** Below the height `R - 1` of the end `q`, and away from it,
  `w_R` agrees with `u` near the point, so `F(w_R) = F(u) = 0`. Beyond the height `R + 1` the
  Floer operator of the end data along `w_R ∘ φ'_q` is that of the translate of `v`, which
  vanishes.
* **On the end, the two Floer operators determine each other.** Since `φ'_q` is holomorphic with
  `dφ'_q = a + i b`, the Floer operator of the end data along `w ∘ φ'_q` at `ζ` is
  `F' = a F(w) - b J F(w)` at `φ'_q ζ` (`TauCeti.SymplecticForm.floerOperator_comp_of_chart`), and
  conversely `F(w) = (a² + b²)⁻¹ (a F' + b J F')`, as `(a + b J)(a - b J) = a² + b²`. The
  conformal scale `λ` of `φ'_q` has `λ² = a² + b²`
  (`TauCeti.Floer.sq_positiveEndChartScale_eq_sq_add_sq`), so
  `λ F(w_R) ∘ φ'_q = λ⁻¹ (a F' + b J F')`, the scaled end error
  (`TauCeti.SymplecticForm.scaledEndError`,
  `TauCeti.SymplecticForm.positiveEndChartScale_smul_eq_scaledEndError`), has norm at most
  `(1 + ‖J‖) ‖F'‖` (`TauCeti.SymplecticForm.norm_scaledEndError_le`).
* **On the neck it is small.** On `[R - 1, R + 1] × [0, 1]` the pre-glued map stays near the orbit,
  where the structures are bounded
  (`TauCeti.SymplecticForm.exists_eventually_norm_le_preglueEnd_comp`), and `F'` is at most a
  constant times `e^{-κ R}`, so the scaled end error is too (in the namespace
  `TauCeti.SymplecticForm`, `exists_eventually_continuousOn_and_norm_scaledEndError_preglueEnd_le`).
* **Changing variables.** The function `λ F(w_R) ∘ φ'_q` on the strip, supported in the neck of
  area `2`, has `L²` norm at most `2 (1 + M) C e^{-κ R}`, and reading it back on `S` divided by
  `λ` preserves the `L²` norm (`TauCeti.ConformalBandChart.eLpNorm_inv_smul_comp_bandCoord`,
  `TauCeti.Floer.memLp_and_eLpNorm_le_of_ae_eq_inv_smul_indicator`).
* **The cylindrical metric.** On the neck `s ≥ 0`, so the cylindrical weight compares with the
  conformal scale: `2π ≤ λ √ρ`
  (`TauCeti.Floer.two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`) and
  `ρ λ² ≤ 20π²`
  (`TauCeti.Floer.cylindricalWeight_positiveEndChart_mul_sq_positiveEndChartScale_le`). Hence
  `ρ^(-1/2) F(w_R)` is at most `(1 + M) C e^{-κ R} / (2π)` on the part of `S` over the neck, which
  has area at most `40π²` for `ρ ds dt`, and vanishes elsewhere
  (`TauCeti.ConformalBandChart.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator`,
  `TauCeti.Floer.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction and its error estimate.
-/

public section

open Filter Set Topology Function MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.Floer

open Real

/-- **Reading a neck function back on `S`, in `Lᵖ` of the cylindrical metric.** Let `Φ` be
continuous on the neck `N = [R - 1, R + 1] × [0, 1]` of the strip, with `R ≥ 1`, and bounded there
by `c`. If a function `g` on `S` is almost everywhere `λ⁻¹ 1_N Φ` read in the band coordinates of
the end `q`, then for every exponent `p` and the cylindrical weight `ρ`, `ρ^(-1/2) g` lies in
`Lᵖ(S, ρ ds dt)` with norm at most `(40π²)^(1/p) c / (2π)`. -/
theorem memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (q : Puncture) {Φ : ℝ × ℝ → W} {R c : ℝ}
    (hR : 1 ≤ R) (hΦ : ContinuousOn Φ (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1))
    (hc : ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1, ‖Φ ζ‖ ≤ c) {g : ℝ × ℝ → W}
    (hg : g =ᵐ[volume.restrict thricePuncturedSphereReal] fun z ↦
      (positiveEndChartScale q (endBandCoord q z))⁻¹ •
        (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator Φ (endBandCoord q z)) (p : ℝ≥0∞) :
    MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ • g z) p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
      (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ • g z) p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
        (40 * π ^ 2) ^ p.toReal⁻¹ * (c / (2 * π)) := by
  set N := Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  have hN : MeasurableSet N := measurableSet_Icc.prod measurableSet_Icc
  have hN2 : StripSobolev.stripMeasure N = ENNReal.ofReal 2 := by
    rw [StripSobolev.stripMeasure_Icc_prod_Icc]
    ring_nf
  have hc0 : 0 ≤ c :=
    (norm_nonneg _).trans (hc (R, 0) ⟨⟨by linarith, by linarith⟩, le_rfl, zero_le_one⟩)
  -- On the neck, `s ≥ 0`, where `2π ≤ λ √ρ` and `ρ λ² ≤ 20π²` for the cylindrical weight `ρ`.
  obtain ⟨h₁, h₂⟩ :=
    ConformalBandChart.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator
    (positiveEndBandChart q) measurable_cylindricalWeight.aemeasurable hN
    (by rw [hN2]; exact ENNReal.ofReal_ne_top)
    (a := 2 * π) (b := 20 * π ^ 2) (by positivity)
    (fun ζ _ ↦ two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ)
    (fun ζ hζ ↦ by
      simpa only [positiveEndBandChart_scale, positiveEndBandChart_chart] using
        cylindricalWeight_positiveEndChart_mul_sq_positiveEndChartScale_le q
          (by linarith [hζ.1.1] : (0 : ℝ) ≤ ζ.1))
    (hΦ.aestronglyMeasurable hN) hc
    (by simpa only [positiveEndBandChart_scale, positiveEndBandChart_bandCoord] using hg) p
  have hK : 0 ≤ (40 * π ^ 2) ^ p.toReal⁻¹ := by positivity
  refine ⟨h₁, ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK (div_nonneg hc0 (by positivity)))
    (h₂.trans_eq ?_)⟩
  rw [hN2, ← ENNReal.ofReal_mul (by positivity), show 20 * π ^ 2 * 2 = 40 * π ^ 2 by ring,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul hK]

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ} {q : Puncture} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ} {Ks Kt : ℝ × ℝ → V → ℝ}

/-- **The scaled end error.** The Floer operator `F'` of the end data `(J_e, 0, H_e)` along a map
`W` of the end chart, read back on `S` by inverting the transformation law under `φ'_q` and
multiplied by the conformal scale `λ` of `φ'_q`: the vector `λ⁻¹ (a F' + b J_e F')` at `ζ`, for
`(a, b) = dφ'_q (1, 0)`. Where `W = w ∘ φ'_q` and the data of `S` are the end data, it is `λ F(w)`
at `φ'_q ζ` (`positiveEndChartScale_smul_eq_scaledEndError`). -/
noncomputable def scaledEndError (ω : SymplecticForm V) (q : Puncture)
    (Je : ℝ → V → V →L[ℝ] V) (He : ℝ → V → ℝ) (W : ℝ × ℝ → V) (ζ : ℝ × ℝ) : V :=
  (positiveEndChartScale q ζ)⁻¹ •
    ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 •
        ω.floerOperator (fun p ↦ Je p.2) (fun _ _ ↦ 0) (fun p ↦ He p.2) W ζ +
      (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 •
        Je ζ.2 (W ζ) (ω.floerOperator (fun p ↦ Je p.2) (fun _ _ ↦ 0) (fun p ↦ He p.2) W ζ))

theorem scaledEndError_def (ω : SymplecticForm V) (q : Puncture) (Je : ℝ → V → V →L[ℝ] V)
    (He : ℝ → V → ℝ) (W : ℝ × ℝ → V) (ζ : ℝ × ℝ) :
    scaledEndError ω q Je He W ζ = (positiveEndChartScale q ζ)⁻¹ •
      ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 •
          ω.floerOperator (fun p ↦ Je p.2) (fun _ _ ↦ 0) (fun p ↦ He p.2) W ζ +
        (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 •
          Je ζ.2 (W ζ) (ω.floerOperator (fun p ↦ Je p.2) (fun _ _ ↦ 0) (fun p ↦ He p.2) W ζ)) :=
  (rfl)

/-- **The Floer operator on the end, from its reading in the positive end chart.** If the Floer
operator `F'` of the end data `(J_e, 0, H_e)` along `w ∘ φ'_q` at `ζ` is `a F - b J_e F` for a
vector `F` and `(a, b) = dφ'_q (1, 0)`, as it is for the Floer operator `F = F(w)` on `S` at
`φ'_q ζ` where the data of `S` are the end data (`floerOperator_comp_of_chart`), then the conformal
scale `λ` of `φ'_q` times `F` is the scaled end error `λ⁻¹ (a F' + b J_e F')`. -/
theorem positiveEndChartScale_smul_eq_scaledEndError (ω : SymplecticForm V) (q : Puncture)
    {Je : ℝ → V → AlmostComplexStructure V} {He : ℝ → V → ℝ} {w : ℝ × ℝ → V} {ζ : ℝ × ℝ} {F : V}
    (h : ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ He p.2) (w ∘ positiveEndChart q) ζ =
      (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 • F -
        (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 • Je ζ.2 (w (positiveEndChart q ζ)) F) :
    positiveEndChartScale q ζ • F =
      scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) He
        (w ∘ positiveEndChart q) ζ := by
  have hsc := positiveEndChartScale_pos q ζ
  rw [scaledEndError, h]
  simp only [LinearMap.coe_toContinuousLinearMap', Function.comp_apply]
  rw [AlmostComplexStructure.smul_add_smul_apply_smul_sub_smul,
    ← sq_positiveEndChartScale_eq_sq_add_sq, smul_smul, sq, ← mul_assoc,
    inv_mul_cancel₀ hsc.ne', one_mul]

/-- **The scaled end error is controlled by the end error.**
`‖λ⁻¹ (a F' + b J F')‖ ≤ (1 + M) ‖F'‖` when `‖J‖ ≤ M`, since `|a|, |b| ≤ λ`. -/
theorem norm_scaledEndError_le (ω : SymplecticForm V) (q : Puncture)
    (Je : ℝ → V → V →L[ℝ] V) (He : ℝ → V → ℝ) (W : ℝ × ℝ → V) {ζ : ℝ × ℝ} {M : ℝ}
    (hM : ‖Je ζ.2 (W ζ)‖ ≤ M) :
    ‖scaledEndError ω q Je He W ζ‖ ≤
      (1 + M) * ‖ω.floerOperator (fun p ↦ Je p.2) (fun _ _ ↦ 0) (fun p ↦ He p.2) W ζ‖ := by
  set Fc := ω.floerOperator (fun p ↦ Je p.2) (fun _ _ ↦ 0) (fun p ↦ He p.2) W ζ
  have hsc := positiveEndChartScale_pos q ζ
  have hJF : ‖Je ζ.2 (W ζ) Fc‖ ≤ M * ‖Fc‖ := (Je ζ.2 (W ζ)).le_of_opNorm_le hM Fc
  rw [scaledEndError, norm_smul, Real.norm_of_nonneg (inv_pos.2 hsc).le, inv_mul_le_iff₀ hsc]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ positiveEndChartScale q ζ * ‖Fc‖ + positiveEndChartScale q ζ * (M * ‖Fc‖) :=
        add_le_add (mul_le_mul_of_nonneg_right (abs_fst_fderiv_positiveEndChart_le q ζ)
          (norm_nonneg _)) (mul_le_mul (abs_snd_fderiv_positiveEndChart_le q ζ) hJF
            (norm_nonneg _) hsc.le)
    _ = _ := by ring

/-- The scaled end error `λ⁻¹ (a F' + b J F')` is continuous on an open set where the map `W` is
`C¹`, for a continuous family `J_e` and a `C¹` Hamiltonian `H_e`. -/
theorem continuousOn_scaledEndError (ω : SymplecticForm V) (q : Puncture)
    {Je : ℝ → V → V →L[ℝ] V} (hJe : Continuous (uncurry Je)) {He : ℝ → V → ℝ}
    (hHe : ContDiff ℝ 1 (uncurry He)) {W : ℝ × ℝ → V} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hW : ContDiffOn ℝ 1 W U) :
    ContinuousOn (scaledEndError ω q Je He W) U := by
  have hJW : ContinuousOn (fun ζ : ℝ × ℝ ↦ Je ζ.2 (W ζ)) U :=
    hJe.comp_continuousOn (continuous_snd.continuousOn.prodMk hW.continuousOn)
  have hd := hW.continuousOn_fderiv_of_isOpen hU le_rfl
  -- The Hamiltonian vector fields of the end data are continuous.
  have hS := (ω.contDiff_hamiltonianVectorField_uncurry (n := 0)
    (K := fun (_ : ℝ × ℝ) (_ : V) ↦ (0 : ℝ)) contDiff_const).continuous
  have hT := (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (K := fun p : ℝ × ℝ ↦ He p.2)
    (hHe.comp (contDiff_fst.snd.prodMk contDiff_snd))).continuous
  have hFc : ContinuousOn
      (ω.floerOperator (fun p ↦ Je p.2) (fun _ _ ↦ 0) (fun p ↦ He p.2) W) U := by
    rw [funext (ω.floerOperator_def (fun p ↦ Je p.2) (fun _ _ ↦ 0) (fun p ↦ He p.2) W)]
    exact ((hd.clm_apply (continuousOn_const (c := stdComplexLineReal))).sub
      (hS.comp_continuousOn (continuousOn_id.prodMk hW.continuousOn))).add
      (hJW.clm_apply ((hd.clm_apply (continuousOn_const (c := stdComplexLineImag))).sub
        (hT.comp_continuousOn (continuousOn_id.prodMk hW.continuousOn))))
  have hab := ((contDiff_positiveEndChart q 1).continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := ((1 : ℝ), (0 : ℝ))))
  exact ((continuous_positiveEndChartScale q).continuousOn.inv₀ fun ζ _ ↦
    (positiveEndChartScale_pos q ζ).ne').smul ((hab.fst.continuousOn.smul hFc).add
      (hab.snd.continuousOn.smul (hJW.clm_apply hFc)))

/-- **The structures along the neck are bounded.** If `u ∘ φ'_q` converges to the orbit `x`
exponentially as `s → ∞` and `v` as `s → -∞`, uniformly in `t ∈ [0, 1]`, then for every large `R`
the pre-glued pair of pants read in the end chart stays within `1` of `x` on the neck
`[R - 1, R + 1] × [0, 1]`, where a continuous family `J_e` is bounded. -/
theorem exists_eventually_norm_le_preglueEnd_comp {Je : ℝ → V → V →L[ℝ] V}
    (hJe : Continuous (uncurry Je)) {x : ℝ → V} (hxc : Continuous x) (hxp : Periodic x 1)
    {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s)) :
    ∃ M, ∀ᶠ R in atTop, ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1,
      ‖Je ζ.2 ((preglueEnd q x u v R ∘ positiveEndChart q) ζ)‖ ≤ M := by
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
  have h := norm_preglue_sub_le (x := x) (u := u ∘ positiveEndChart q) (v := v) (R := R)
    (z := ζ - (R, 0))
  simp only [sub_add_cancel, Prod.snd_sub, sub_zero, e₂] at h
  obtain ⟨hu₁, hu₂⟩ := hs₁ ζ.1 (by linarith [hζ.1.1])
  obtain ⟨hv₁, hv₂⟩ := hs₂ (ζ.1 - 2 * R) (by linarith [hζ.1.2])
  have hξ : ‖(preglueEnd q x u v R ∘ positiveEndChart q) ζ - x ζ.2‖ ≤ 1 := by
    rw [preglueEnd_comp_positiveEndChart hxp hvp hR1]
    exact h.trans (by linarith [(hu₁ ζ.2 hζ.2).trans hu₂, (hv₁ ζ.2 hζ.2).trans hv₂])
  simpa using hM (ζ.2, _ - x ζ.2) ⟨hζ.2, by simpa using hξ⟩

/-- **The scaled end error on the neck.** Let `H_e` be a `C²` Hamiltonian and `J_e` a continuous
family of endomorphisms, the cylindrical data of the end `q` in its positive end chart `φ'_q`, and
let `x` be an orbit of `X_{H_e}` of period one. Let `u` be `C¹` on `S`, with `u ∘ φ'_q` solving the
Floer equation of the datum `H_e(t) dt` beyond the height `T` and converging to `x` in `C¹` at the
exponential rate `κ > 0`, and let `v` be `C¹`, of period one in `t`, solving that equation for
`s ≤ 0` and converging to `x` at the same rate as `s → -∞`. Then there is a constant `c` such that
for every large `R` the scaled end error `Φ_R` of the end datum along `w_R ∘ φ'_q`, for the
pre-glued pair of pants `w_R = preglueEnd q x u v R`, is continuous on the neck
`[R - 1, R + 1] × [0, 1]` and bounded there by `c e^{-κ R}`. -/
theorem exists_eventually_continuousOn_and_norm_scaledEndError_preglueEnd_le
    (ω : SymplecticForm V) (q : Puncture) {Je : ℝ → V → V →L[ℝ] V} {He : ℝ → V → ℝ}
    (hHe : ContDiff ℝ 2 (uncurry He)) (hJe : Continuous (uncurry Je)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (He t) (x t)) t) (hxp : Periodic x 1)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) {T : ℝ}
    (huF : ∀ ζ ∈ Ioi T ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun p ↦ Je p.2) (fun _ _ ↦ 0)
      (fun p ↦ He p.2) (u ∘ positiveEndChart q) ζ = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : EqOn (ω.floerOperator (fun p ↦ Je p.2) (fun _ _ ↦ 0) (fun p ↦ He p.2) v) 0
      (Iic 0 ×ˢ Icc (0 : ℝ) 1))
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (He t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (He t) (x t))‖ ≤ C * Real.exp (κ * s)) :
    ∃ c, ∀ᶠ R in atTop,
      ContinuousOn (scaledEndError ω q Je He (preglueEnd q x u v R ∘ positiveEndChart q))
          (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1) ∧
        ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1,
          ‖scaledEndError ω q Je He (preglueEnd q x u v R ∘ positiveEndChart q) ζ‖ ≤
            c * Real.exp (-(κ * R)) := by
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHe.of_le (by norm_num)) hx
  -- On the neck `s - 2R ≤ 0`, so the end error is at most `C' e^{-κ R}` there.
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_eqOn q
    (T := T) hHe hJe hx hxp hκ
    ((eventually_gt_atTop 0).mono fun s hs t _ ↦
      ((contDiffAt_positiveEndChart_of_contDiffOn hu hs).comp (s, t)
        (contDiff_positiveEndChart q 1).contDiffAt).differentiableAt one_ne_zero)
    hux hdux huF (.of_forall fun s t _ ↦ hv.differentiable one_ne_zero (s, t)) hvx hdvx hvp hvF
  obtain ⟨M, hM⟩ := exists_eventually_norm_le_preglueEnd_comp hJe hx₁.continuous hxp hvp hκ hux hvx
  refine ⟨(1 + max M 0) * C', ?_⟩
  filter_upwards [hC', hM, eventually_ge_atTop (max T 0 + 2)] with R hR hMR hRT
  have hR1 : 1 ≤ R := by linarith [le_max_right T 0]
  refine ⟨(continuousOn_scaledEndError ω q hJe (hHe.of_le (by norm_num))
      (isOpen_lt continuous_const continuous_fst)
      (contDiffOn_preglueEnd_comp_positiveEndChart hx₁ hxp hu hv hvp hR1)).mono fun ζ hζ ↦
        (by linarith [hζ.1.1, le_max_right T 0] : (0 : ℝ) < ζ.1),
    fun ζ hζ ↦ (norm_scaledEndError_le ω q Je _ _ ((hMR ζ hζ).trans (le_max_left M 0))).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hR ζ ⟨by simp only [mem_Ioi]; linarith [hζ.1.1, le_max_left T 0], hζ.2⟩
      (by simp only [mem_Iic]; linarith [hζ.1.2])) (by positivity)

/-- **The pre-gluing error on `S`, read in the end chart.** For `R ≥ max R₁ 2 + 2`, at every
point `z` of `S` the Floer operator of the pre-glued pair of pants `w_R` is `λ⁻¹ 1_N Φ` read in the
band coordinates of the end `q`, where `N = [R - 1, R + 1] × [0, 1]` is the neck and
`Φ = λ⁻¹ (a F' + b J F')` for the Floer operator `F'` of the end data along `w_R ∘ φ'_q`: below the
neck `w_R` agrees with the Floer pair of pants `u`, and beyond it `F'` vanishes. -/
private theorem floerOperator_preglueEnd_eq_inv_smul_indicator (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {R : ℝ} (hR : max R₁ 2 + 2 ≤ R) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd q x u v R) z =
      (positiveEndChartScale q (endBandCoord q z))⁻¹ •
        (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator
          (scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
            (positiveEndHamiltonian H q) (preglueEnd q x u v R ∘ positiveEndChart q))
          (endBandCoord q z) := by
  have hR1 : 1 ≤ R := by linarith [le_max_right R₁ 2]
  set ζ := endBandCoord q z
  have hzc : Complex.equivRealProdCLM.symm z ≠ q.endCenter :=
    Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q
  have hφ : positiveEndChart q ζ = z := positiveEndChart_endBandCoord q hzc
  have hζ2 : ζ.2 ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (endBandCoord_mem q z).2
  have hsc := positiveEndChartScale_pos q ζ
  have hwd : DifferentiableAt ℝ (preglueEnd q x u v R) (positiveEndChart q ζ) := by
    rw [hφ]
    exact ((contDiffOn_preglueEnd hx hxp hu hv hvp hR1).contDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz)).differentiableAt one_ne_zero
  -- Beyond the height `max R₁ 2`, `λ F(w_R)` at `z` is `Φ ζ`.
  have hΦ (hζ : max R₁ 2 ≤ ζ.1) : positiveEndChartScale q ζ • ω.floerOperator
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R) z =
        scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
          (positiveEndHamiltonian H q) (preglueEnd q x u v R ∘ positiveEndChart q) ζ := by
    have h := positiveEndChartScale_smul_eq_scaledEndError ω q
      (floerOperator_comp_positiveEndChart_eq_of_le ω hH hHs hJeq hK hζ hwd)
    rwa [hφ] at h
  by_cases hζN : ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hζN, ← hΦ (by linarith [hζN.1.1]), smul_smul,
      inv_mul_cancel₀ hsc.ne', one_smul]
  rw [indicator_of_notMem hζN, smul_zero]
  rcases lt_or_ge ζ.1 (R - 1) with h | h
  · -- Below the neck `w_R` agrees with `u` near `z`, and `F(u) = 0`.
    have hwu : preglueEnd q x u v R =ᶠ[𝓝 z] u := preglueEnd_eventuallyEq_of_lt hzc
      (by rwa [← hφ, fst_positiveEndCoord_positiveEndChart])
    have h := huF z hz
    rw [floerOperator_def] at h
    simpa only [floerOperator_def, hwu.fderiv_eq, hwu.eq_of_nhds] using h
  -- Beyond the neck the Floer operator of the end data along `w_R ∘ φ'_q` is that of the
  -- translate of `v`, which vanishes; so does `λ F(w_R)`.
  have h' : R + 1 < ζ.1 := lt_of_not_ge fun h' ↦ hζN ⟨⟨h, h'⟩, hζ2⟩
  set Je' : ℝ → V → V →L[ℝ] V := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap
  have hFc : ω.floerOperator (fun p ↦ Je' p.2) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2) (preglueEnd q x u v R ∘ positiveEndChart q) ζ = 0 :=
    preglueEnd_eq_preglueEndChart q x u v R ▸
      ω.floerOperator_preglueEndChart_comp_eq_zero (isEndChart_positiveEndChart q) Je'
        (positiveEndHamiltonian H q) hR1 hxp hvp
        (fun _ hζ' _ ↦
          floerOperator_comp_positiveEndChart_eq_zero_of_le ω hH hHs hJeq hK hu huF hζ')
        hvF (by linarith) hζ2
        fun h ↦ by linarith [h.2]
  have h0 := hΦ (by linarith)
  rw [scaledEndError, hFc, map_zero, smul_zero, smul_zero, add_zero, smul_zero,
    smul_eq_zero] at h0
  exact h0.resolve_left hsc.ne'

/-- **The pre-gluing error on `S`, read back from the neck.** Under the hypotheses of
`exists_eventually_memLp_and_eLpNorm_floerOperator_preglueEnd_le`, there is a constant `c` such that
for every large `R` the scaled end error `Φ_R` of the pre-glued pair of pants `w_R` is continuous
on the neck `N = [R - 1, R + 1] × [0, 1]` and bounded there by `c e^{-κ R}`, and `F(w_R)` is
almost everywhere `λ⁻¹ 1_N Φ_R` read in the band coordinates of the end `q`. -/
private theorem exists_eventually_floerOperator_preglueEnd_ae_eq_inv_smul_indicator
    (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (κ * s)) :
    ∃ c, ∀ᶠ R in atTop,
      ContinuousOn (scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
          (positiveEndHamiltonian H q) (preglueEnd q x u v R ∘ positiveEndChart q))
          (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1,
          ‖scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
            (positiveEndHamiltonian H q) (preglueEnd q x u v R ∘ positiveEndChart q) ζ‖ ≤
              c * Real.exp (-(κ * R))) ∧
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v R) =ᵐ[volume.restrict thricePuncturedSphereReal] fun z ↦
          (positiveEndChartScale q (endBandCoord q z))⁻¹ •
            (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator
              (scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
                (positiveEndHamiltonian H q) (preglueEnd q x u v R ∘ positiveEndChart q))
              (endBandCoord q z) := by
  have hH' := contDiff_uncurry_positiveEndHamiltonian hHs
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH'.of_le (by norm_num)) hx
  -- Beyond the height `max R₁ 2` the end of `u` solves the Floer equation of the end data.
  obtain ⟨c, hc⟩ := ω.exists_eventually_continuousOn_and_norm_scaledEndError_preglueEnd_le q hH'
    hJe hx hxp hu (T := max R₁ 2) (fun _ hζ ↦
      floerOperator_comp_positiveEndChart_eq_zero_of_le ω hH hHs hJeq hK hu huF hζ.1.out.le)
    hv hvp (fun z _ ↦ hvF z) hκ hux hdux hvx hdvx
  refine ⟨c, ?_⟩
  filter_upwards [hc, eventually_ge_atTop (max R₁ 2 + 2)] with R ⟨hcont, hbd⟩ hRT
  exact ⟨hcont, hbd, ae_restrict_of_forall_mem isOpen_thricePuncturedSphereReal.measurableSet
    fun z hz ↦ floerOperator_preglueEnd_eq_inv_smul_indicator ω hH hHs hJeq hK hx₁ hxp hu huF hv hvp
      hvF hRT hz⟩

/-- **The pre-gluing error of a Floer pair of pants in `L²`.** Let `H_q` be a `C²` Hamiltonian of
period one, and let `(J, K_s, K_t)` be Floer data on `S = ℂ ∖ {0, 1}` which beyond the height
`R₁` of the end `q`, in its positive end chart `φ'_q`, are a continuous family `J_e(t)` of almost
complex structures and the pair-of-pants perturbation. Let `u` be `C¹` on `S` and solve the Floer
equation `F(u) = 0` there, with its end `q` converging to a one-periodic orbit `x` of the end
Hamiltonian `H'_q` in `C¹` at the exponential rate `κ > 0`, and let `v` be a `C¹` Floer cylinder
of period one in `t` for `(J_e, H'_q)` converging to `x` at the same rate as `s → -∞`. Then for
every large `R` the Floer operator of the pre-glued pair of pants `w_R = preglueEnd q x u v R` lies
in `L²(S)` and has `L²` norm at most `C' e^{-κ R}`. -/
theorem exists_eventually_memLp_and_eLpNorm_floerOperator_preglueEnd_le (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (κ * s)) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)) 2 (volume.restrict thricePuncturedSphereReal) ∧
        (eLpNorm (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)) 2 (volume.restrict thricePuncturedSphereReal)).toReal ≤
          C' * Real.exp (-(κ * R)) := by
  obtain ⟨c, hc⟩ := exists_eventually_floerOperator_preglueEnd_ae_eq_inv_smul_indicator ω hH hHs
    hJe hJeq hK hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx
  refine ⟨2 * c, ?_⟩
  filter_upwards [hc] with R ⟨hcont, hbd, hae⟩
  obtain ⟨h₁, h₂⟩ := memLp_and_eLpNorm_le_of_ae_eq_inv_smul_indicator q hcont hbd hae
  exact ⟨h₁, h₂.trans_eq (by ring)⟩

/-- **The pre-gluing error of a Floer pair of pants in `Lᵖ` of the cylindrical metric.** Under the
hypotheses of `exists_eventually_memLp_and_eLpNorm_floerOperator_preglueEnd_le`, for every exponent
`p` and every large `R` the Floer operator of the pre-glued pair of pants
`w_R = preglueEnd q x u v R`, measured in the cylindrical metric `ρ (ds² + dt²)` of `S` for the
cylindrical weight `ρ = cylindricalWeight`, is exponentially small: `ρ^(-1/2) F(w_R)` lies in
`Lᵖ(S, ρ ds dt)` with norm at most `C' e^{-κ R}`. For `p > 2` this space is the target of the
linearized operator on `W^{1,p}_0(S)` of the cylindrical metric
(`TauCeti.SymplecticForm.floerConformalW1pOperator`), in which a Newton iteration measures the
defect of an approximate solution. -/
theorem exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le
    (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (κ * s)) (p : ℝ≥0∞) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v R) z) p
          (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v R) z) p
          (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          C' * Real.exp (-(κ * R)) := by
  obtain ⟨c, hc⟩ := exists_eventually_floerOperator_preglueEnd_ae_eq_inv_smul_indicator ω hH hHs
    hJe hJeq hK hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx
  refine ⟨(40 * Real.pi ^ 2) ^ p.toReal⁻¹ * (c / (2 * Real.pi)), ?_⟩
  filter_upwards [hc, eventually_ge_atTop 1] with R ⟨hcont, hbd, hae⟩ hR
  obtain ⟨h₁, h₂⟩ :=
    memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator q hR hcont hbd hae p
  exact ⟨h₁, h₂.trans_eq (by ring)⟩

end TauCeti.SymplecticForm
