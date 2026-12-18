/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.Analysis.Sobolev.Conformal.BandChart.AreaMeasure
import TauCeti.Geometry.Symplectic.Floer.Plane.Linearization
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# The pre-gluing error of the pre-glued PSS plane in `L²` and in `Lᵖ`

Let `u` be a map on the positive PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, solving the
Floer equation of data `(J, K_s, K_t)` that are, beyond the height `r` of the end lift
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
  for the Floer operator `F` of `w` at `φ ζ`
  (`TauCeti.SymplecticForm.floerOperator_comp_realChart_cylindricalEndLift`). Applying `a + b J`
  gives `(a² + b²) F`, and `a² + b²` is the Jacobian of `φ`, so the Jacobian times `‖F‖²` is at
  most `((1 + M) ‖F'‖)²` where `‖J‖ ≤ M`
  (`TauCeti.SymplecticForm.det_mul_norm_floerOperator_sq_le_comp_realChart_cylindricalEndLift`).
* **On the neck it is small.** On `[R - 1, R + 1] × [0, 1]` the pre-glued plane stays near the
  orbit, where the structures are bounded, and `F'` is at most a constant times `e^{-κ R}`.
* **Changing variables.** The end lift maps the neck `[R - 1, R + 1] × [0, 1)` injectively onto
  the annulus on which `F(w_R)` is supported, so `∫ ‖F(w_R)‖²` is the integral over the neck of
  the Jacobian times `‖F(w_R) ∘ φ‖²`
  (`TauCeti.Floer.PSSPlane.setLIntegral_ofReal_comp_realChart_cylindricalEndLift_eq`), which is at
  most `2 ((1 + M) c)²` for the bound `c` of `F'`.

The Newton iteration on `W^{1,p}`, `p > 2`, of the Floer section of the cylindrical metric
`ρ (ds² + dt²)` measures the defect instead by `ρ^(-1/2) F(w_R)` in `Lᵖ(ℂ, ρ ds dt)`, the norm of
the target of the `W^{1,p}` realization of the linearized operator
(`TauCeti.SymplecticForm.floerConformalW1pOperator`). It is exponentially small there too, for every
`2 ≤ p < ∞` (`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le`, in
the namespace `TauCeti.Floer.PSSPlane`): on the neck the conformal scale `λ` of `φ` times
`‖F(w_R) ∘ φ‖` is at most `(1 + M) c`, and the area factor `λ² ρ ∘ φ` of the cylindrical metric in
the end lift is at least `2π²` where `s ≥ 0`
(`two_mul_pi_sq_le_cylindricalWeight_mul_det_fderiv_realChart_cylindricalEndLift`, in the
namespace `TauCeti.Floer.PSSPlane`), which bounds the `Lᵖ` norm of a function supported on the
image of the neck (`TauCeti.ConformalBandChart.memLp_inv_sqrt_smul_areaMeasure_and_eLpNorm_le`).

The target is a symplectic vector space. Every PSS plane is the positive plane for the Hamiltonian
`ε H(ε t)` (`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so the estimates cover the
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
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (s₁ + 1),
    eventually_ge_atTop (1 - s₂)] with R hR2 hRs₁ hRs₂ ζ hζ
  obtain ⟨hu₁, hu₂⟩ := hs₁ ζ.1 (by linarith [hζ.1.1])
  simp only [comp_apply] at hu₁
  obtain ⟨hv₁, hv₂⟩ := hs₂ (ζ.1 - 2 * R) (by linarith [hζ.1.2])
  have h := norm_preglueEndChart_chart_sub_le (u := u) (R := R) isEndChart_realChart_positive hxp
    hvp (show 0 < ζ.1 by linarith [hζ.1.1]) ζ.2
  rw [← preglueEnd_eq_preglueEndChart] at h
  have hξ : ‖(preglueEnd x u v R ∘ realChart positive.cylindricalEndLift) ζ - x ζ.2‖ ≤ 1 :=
    h.trans (by linarith [(hu₁ ζ.2 hζ.2).trans hu₂, (hv₁ ζ.2 hζ.2).trans hv₂])
  simpa using hM (ζ.2, _ - x ζ.2) ⟨hζ.2, by simpa using hξ⟩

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
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← setLIntegral_eq_of_support_subset (s := realChart positive.cylindricalEndLift '' N)
        fun z hz ↦ by_contra fun h ↦ hz (by simp [hvan z h]),
      ← positive.setLIntegral_ofReal_comp_realChart_cylindricalEndLift_eq (t₀ := 0) hN
        (fun ζ hζ ↦ by simpa using hζ.2) (f := fun z ↦ ‖F z‖ ^ 2)
        (g := fun ζ ↦ (fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det *
          ‖F (realChart positive.cylindricalEndLift ζ)‖ ^ 2) fun _ _ ↦ rfl]
    calc ∫⁻ ζ in N, ENNReal.ofReal ((fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det *
          ‖F (realChart positive.cylindricalEndLift ζ)‖ ^ 2)
        ≤ ∫⁻ _ in N, ENNReal.ofReal (c ^ 2) :=
          setLIntegral_mono' hN fun ζ hζ ↦ ENNReal.ofReal_le_ofReal (hbd ζ hζ)
      _ = ENNReal.ofReal (2 * c ^ 2) := by
        rw [setLIntegral_const, hvolN, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          mul_comm]
  have hle : eLpNorm F 2 ≤ ENNReal.ofReal (2 * c) := by
    refine eLpNorm_le_of_lintegral_rpow_le two_ne_zero ENNReal.ofNat_ne_top hFm ?_
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    refine hlint.trans ?_
    rw [← ENNReal.ofReal_pow (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hle.trans_lt ENNReal.ofReal_lt_top),
    ENNReal.toReal_le_of_le_ofReal (by linarith) hle⟩

omit [FiniteDimensional ℝ V] in
/-- **A function supported on the image of the neck, in `Lᵖ` of the cylindrical metric.** Let
`R ≥ 1`, `r < R - 1` and `c ≥ 0`, and let `F` be continuous on the part `‖w‖ > exp (2π r)` of the
plane, vanish off the image under the end lift `φ` of the neck `[R - 1, R + 1] × [0, 1)`, and let
the Jacobian of `φ` times `‖F ∘ φ‖²` be at most `c²` on the neck. Then for `2 ≤ p < ∞` the function
`ρ^(-1/2) F` lies in `Lᵖ(ℂ, ρ ds dt)` for the cylindrical weight `ρ` of the plane, with norm at
most `(2 (2π²)^(1 - p/2))^(1/p) c`: on the neck the conformal scale `λ` of `φ` times `‖F ∘ φ‖` is
at most `c`, and the area factor `λ² ρ ∘ φ` of the cylindrical metric in the end lift is at least
`2π²` where `s ≥ 0`. -/
theorem memLp_and_eLpNorm_inv_sqrt_smul_le_of_eq_zero_of_notMem_image {F : ℝ × ℝ → V}
    {r R c : ℝ} (hc : 0 ≤ c) (hrR : r < R - 1) (hR1 : 1 ≤ R)
    (hF : ContinuousOn F {z | Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖})
    (hvan : ∀ z ∉ realChart positive.cylindricalEndLift '' (Icc (R - 1) (R + 1) ×ˢ Ico (0 : ℝ) 1),
      F z = 0)
    (hbd : ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Ico (0 : ℝ) 1,
      (fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det *
        ‖F (realChart positive.cylindricalEndLift ζ)‖ ^ 2 ≤ c ^ 2)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ∞) :
    MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ • F z) p
        (ConformalSobolev.areaMeasure univ cylindricalWeight) ∧
      (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ • F z) p
        (ConformalSobolev.areaMeasure univ cylindricalWeight)).toReal ≤
        (2 * (2 * π ^ 2) ^ (1 - p.toReal / 2)) ^ p.toReal⁻¹ * c := by
  have h := endLiftBandChart.memLp_inv_sqrt_smul_areaMeasure_and_eLpNorm_le
    continuous_cylindricalWeight.measurable.aemeasurable hp hp'
    (memLp_and_eLpNorm_le_of_eq_zero_of_notMem_image hc hrR hF hvan
      hbd).1.aestronglyMeasurable.restrict (a := R - 1)
    (b := R + 1) (c := c) (m := 2 * π ^ 2) (by linarith) (by positivity)
    (.of_forall fun z hz ↦ hvan z ?_) (fun ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_)
  · refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [show R + 1 - (R - 1) = 2 by ring]
  · -- A point of the image of the neck has band coordinates in the neck.
    rintro ⟨ζ, hζ, rfl⟩
    have hb := endLiftBandChart.bandCoord_chart hζ.2
    rw [endLiftBandChart_chart] at hb
    exact hz (by rw [hb]; exact hζ.1)
  · -- On the neck, the conformal scale times `F` read in the chart is at most `c`.
    rw [endLiftBandChart_scale, endLiftBandChart_chart]
    refine (pow_le_pow_iff_left₀ (mul_nonneg (endLiftScale_pos ζ).le (norm_nonneg _)) hc
      two_ne_zero).1 ?_
    rw [mul_pow, sq_endLiftScale]
    exact hbd ζ hζ
  · -- The area factor of the cylindrical metric along the end lift is at least `2π²`.
    rw [endLiftBandChart_scale, endLiftBandChart_chart, sq_endLiftScale]
    exact (two_mul_pi_sq_le_cylindricalWeight_mul_det_fderiv_realChart_cylindricalEndLift positive
      (by rw [endSign_positive, one_mul]; linarith [hζ.1.1])).trans_eq (mul_comm _ _)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **A function vanishing below and beyond the neck vanishes off its image.** Let `R > 1`, let `F`
vanish at the points of the plane of longitudinal coordinate less than `R - 1`, and let the
Jacobian of the end lift `φ` at `ζ` times `‖F(φ ζ)‖²` be at most `0` whenever `ζ.1 > R + 1` and
`ζ.2 ∈ [0, 1)`. Then `F` vanishes off the image under `φ` of the neck `[R - 1, R + 1] × [0, 1)`. -/
theorem eq_zero_of_notMem_image_of_det_mul_norm_sq_le_zero {F : ℝ × ℝ → V} {R : ℝ} (hR : 1 < R)
    (hlt : ∀ z, (positive.endCoord (Complex.equivRealProdCLM.symm z)).re < R - 1 → F z = 0)
    (hgt : ∀ ζ : ℝ × ℝ, R + 1 < ζ.1 → ζ.2 ∈ Ico (0 : ℝ) 1 →
      (fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det *
        ‖F (realChart positive.cylindricalEndLift ζ)‖ ^ 2 ≤ 0)
    {z : ℝ × ℝ}
    (hz : z ∉ realChart positive.cylindricalEndLift '' (Icc (R - 1) (R + 1) ×ˢ Ico (0 : ℝ) 1)) :
    F z = 0 := by
  rcases lt_or_ge ‖Complex.equivRealProdCLM.symm z‖ (Real.exp (2 * π * (R - 1))) with h | h
  · -- Below the neck the longitudinal coordinate is less than `R - 1`.
    refine hlt z ?_
    have hlog : Real.log ‖Complex.equivRealProdCLM.symm z‖ < 2 * π * (R - 1) := by
      rcases (norm_nonneg (Complex.equivRealProdCLM.symm z)).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]
        nlinarith [Real.pi_pos]
      · rwa [Real.log_lt_iff_lt_exp h0]
    rw [re_endCoord_positive, div_lt_iff₀ Real.two_pi_pos]
    linarith
  -- Beyond the neck `z = φ ζ` with `ζ.1 > R + 1`.
  obtain ⟨ζ, -, hζ2, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq (T := R - 2)
    ((Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])).trans_le h)
  have hζR : R + 1 < ζ.1 := by
    rw [norm_symm_realChart_cylindricalEndLift, endSign_positive, one_mul, Real.exp_le_exp] at h
    exact lt_of_not_ge fun h' ↦
      hz ⟨ζ, ⟨⟨le_of_mul_le_mul_left h Real.two_pi_pos, h'⟩, hζ2⟩, rfl⟩
  -- Since the Jacobian of `φ` is positive, `‖F(φ ζ)‖² ≤ 0`.
  have h₀ := le_of_mul_le_mul_left ((hgt ζ hζR hζ2).trans_eq (mul_zero _).symm)
    (det_fderiv_realChart_cylindricalEndLift_pos positive ζ)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₀ (sq_nonneg _)))

/-- **The Floer operator is continuous on the end.** On the part `‖w‖ > exp (2π r)` of the plane,
where the structures `J` are the continuous family `J_e(t)` read in the end lift, the Floer
operator of a `C¹` map for perturbation data `(P_s, P_t)` which are `C¹` on the whole plane is
continuous. -/
theorem continuousOn_floerOperator_of_contDiff (ω : SymplecticForm V)
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    {Ps Pt : ℝ × ℝ → V → ℝ} (hPs : ContDiff ℝ 1 (uncurry Ps)) (hPt : ContDiff ℝ 1 (uncurry Pt))
    {w : ℝ × ℝ → V} (hw : ContDiff ℝ 1 w) :
    ContinuousOn (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ps Pt w)
      {z | Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖} := by
  refine fun z hz ↦ ContinuousAt.continuousWithinAt ?_
  have hd := hw.continuous_fderiv one_ne_zero
  have hXs := (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) hPs).continuous
  have hXt := (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) hPt).continuous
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

/-- **A bound on the neck from a bound by an operator of the end.** Let `u ∘ φ` converge to the
orbit `x` exponentially as `s → ∞` and `v` as `s → -∞`, uniformly in `t ∈ [0, 1]`, and let `J_e`
be a continuous family. Suppose that for every large `R`, at every point `ζ` of the neck
`[R - 1, R + 1] × [0, 1]`, `‖E_R(ζ)‖ ≤ C' e^{-κ R}`, and the Jacobian of the end lift `φ` at `ζ`
times `‖F_R(φ ζ)‖²` is at most `((1 + ‖J_e(ζ.2, w_R(φ ζ))‖) ‖E_R(ζ)‖)²` for the pre-glued plane
`w_R = preglueEnd x u v R`. Then there is `c₀` such that for every large `R`, `c₀ e^{-κ R} ≥ 0`
and the Jacobian of `φ` times `‖F_R ∘ φ‖²` is at most `(c₀ e^{-κ R})²` on
`[R - 1, R + 1] × [0, 1)`. -/
theorem exists_eventually_det_mul_norm_sq_le_of_norm_le {Je : ℝ → V → V →L[ℝ] V}
    (hJe : Continuous (uncurry Je)) {x : ℝ → V} (hxc : Continuous x) (hxp : Periodic x 1)
    {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    {F E : ℝ → ℝ × ℝ → V} {C' : ℝ}
    (hE : ∀ᶠ R in atTop, ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1,
      ‖E R ζ‖ ≤ C' * Real.exp (-(κ * R)))
    (hF : ∀ᶠ R in atTop, ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1,
      (fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det *
          ‖F R (realChart positive.cylindricalEndLift ζ)‖ ^ 2 ≤
        ((1 + ‖Je ζ.2 (preglueEnd x u v R (realChart positive.cylindricalEndLift ζ))‖) *
          ‖E R ζ‖) ^ 2) :
    ∃ c₀, ∀ᶠ R in atTop, 0 ≤ c₀ * Real.exp (-(κ * R)) ∧
      ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Ico (0 : ℝ) 1,
        (fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det *
          ‖F R (realChart positive.cylindricalEndLift ζ)‖ ^ 2 ≤
            (c₀ * Real.exp (-(κ * R))) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_eventually_norm_le_preglueEnd_comp hJe hxc hxp hvp hκ hux hvx
  refine ⟨(1 + max M 0) * C', ?_⟩
  filter_upwards [hE, hF, hM] with R hER hFR hMR
  have hc0 : 0 ≤ (1 + max M 0) * C' * Real.exp (-(κ * R)) := by
    have := (norm_nonneg _).trans (hER (R, 0) ⟨⟨by linarith, by linarith⟩, by simp⟩)
    rw [mul_assoc]
    positivity
  refine ⟨hc0, fun ζ hζ ↦ ?_⟩
  have hζI : ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1 := ⟨hζ.1, Ico_subset_Icc_self hζ.2⟩
  refine (hFR ζ hζI).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  rw [mul_assoc]
  exact mul_le_mul (by gcongr; exact (hMR ζ hζI).trans (le_max_left M 0)) (hER ζ hζI)
    (norm_nonneg _) (by positivity)

/-! ### Floer data agreeing with the end data on the end

Throughout, `ω` is a symplectic form on `V`, `H` a jointly `C²` Hamiltonian of period one, and the
Floer data `(J, K_s, K_t)` of the plane are, beyond the height `r` of the end lift `φ`, the
structures `J_e(t)` and the perturbation of the positive plane for `H`. -/

section EndData

variable (ω : SymplecticForm V) (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
  (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
  (hK : ∀ ζ : ℝ × ℝ, r < ζ.1 →
    Ks (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
      (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y 1) ∧
    Kt (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
      (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y Complex.I))

include hH hHs hJeq hK

/-- **The end law beyond the height `max (r + 1) 2`.** There the Floer data are the end data, so
if `F(w) = 0` at `φ ζ` then the Floer operator of the end data along `w ∘ φ` vanishes at `ζ`. -/
private theorem floerOperator_comp_realChart_eq_zero_of_max_le {w : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : max (r + 1) 2 ≤ ζ.1) (hw : DifferentiableAt ℝ w (realChart positive.cylindricalEndLift ζ))
    (hF : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
      (realChart positive.cylindricalEndLift ζ) = 0) :
    ω.floerOperator (fun q y ↦ (Je q.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun q ↦ H q.2) (w ∘ realChart positive.cylindricalEndLift) ζ = 0 := by
  have hr : r < ζ.1 := by linarith [le_max_left (r + 1) 2]
  exact ω.floerOperator_comp_realChart_cylindricalEndLift_eq_zero hH hHs
    (by rw [endSign_positive, one_mul]; linarith [le_max_right (r + 1) 2])
    (hJeq ζ hr) (hK ζ hr).1 (hK ζ hr).2 hw hF

/-- **The inverted end law beyond the height `max (r + 1) 2`.** There the Floer data are the end
data, so the Jacobian of `φ` at `ζ` times `‖F(w)‖²` at `φ ζ` is at most `((1 + ‖J_e‖) ‖F'‖)²` for
the Floer operator `F'` of the end data along `w ∘ φ` at `ζ`. -/
private theorem det_mul_norm_floerOperator_sq_le_of_max_le {w : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : max (r + 1) 2 ≤ ζ.1)
    (hw : DifferentiableAt ℝ w (realChart positive.cylindricalEndLift ζ)) :
    (fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det *
        ‖ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
          (realChart positive.cylindricalEndLift ζ)‖ ^ 2 ≤
      ((1 + ‖LinearMap.toContinuousLinearMap
          (Je ζ.2 (w (realChart positive.cylindricalEndLift ζ))).toLinearMap‖) *
        ‖ω.floerOperator (fun q y ↦ (Je q.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun q ↦ H q.2) (w ∘ realChart positive.cylindricalEndLift) ζ‖) ^ 2 := by
  have hr : r < ζ.1 := by linarith [le_max_left (r + 1) 2]
  exact ω.det_mul_norm_floerOperator_sq_le_comp_realChart_cylindricalEndLift hH hHs
    (by rw [endSign_positive, one_mul]; linarith [le_max_right (r + 1) 2])
    (hJeq ζ hr) (hK ζ hr).1 (hK ζ hr).2 hw

/-- **The pre-gluing error vanishes off the neck.** For `R ≥ max (r + 1) 2 + 2`, the Floer
operator of the pre-glued plane vanishes at every point of the plane which is not the image under
the end lift `φ` of a point of the neck `[R - 1, R + 1] × [0, 1)`: below the neck `w_R` agrees with
the Floer plane `u` near the point, and beyond it the Floer operator of the end data along
`w_R ∘ φ` vanishes. -/
private theorem floerOperator_preglueEnd_eq_zero_of_notMem {x : ℝ → V} (hx : ContDiff ℝ 1 x)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {R : ℝ} (hR : max (r + 1) 2 + 2 ≤ R) {z : ℝ × ℝ}
    (hz : z ∉ realChart positive.cylindricalEndLift '' (Icc (R - 1) (R + 1) ×ˢ Ico (0 : ℝ) 1)) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
      (preglueEnd x u v R) z = 0 := by
  have hT₂ := le_max_right (r + 1) 2
  have hR1 : 1 ≤ R := by linarith
  refine eq_zero_of_notMem_image_of_det_mul_norm_sq_le_zero (by linarith) (fun z hlt ↦ ?_)
    (fun ζ hζR hζ2 ↦ ?_) hz
  · -- Below the neck `w_R` agrees with `u` near `z`, and `F(u) = 0`.
    have hwu : preglueEnd x u v R =ᶠ[𝓝 z] u := preglueEnd_eventuallyEq_of_lt hlt
    have h := huF z
    rw [floerOperator_def] at h
    simpa only [floerOperator_def, hwu.fderiv_eq, hwu.eq_of_nhds] using h
  -- Beyond the neck the Floer operator of the end data along `w_R ∘ φ` vanishes at `ζ`, so by the
  -- inverted transformation law the Jacobian times `‖F(w_R)‖²` is at most `0`.
  have hζT : max (r + 1) 2 ≤ ζ.1 := by linarith
  have hF' := ω.floerOperator_preglueEndChart_comp_eq_zero isEndChart_realChart_positive
    (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) H hR1 hxp hvp
    (fun _ hζ' _ ↦ floerOperator_comp_realChart_eq_zero_of_max_le ω hH hHs hJeq hK hζ'
      (hu.differentiable one_ne_zero _) (huF _)) hvF hζT (Ico_subset_Icc_self hζ2)
    fun hN ↦ by linarith [hN.2]
  rw [← preglueEnd_eq_preglueEndChart] at hF'
  refine (det_mul_norm_floerOperator_sq_le_of_max_le ω hH hHs hJeq hK hζT
    ((contDiff_preglueEnd hx hxp hu hv hvp hR1).differentiable one_ne_zero _)).trans_eq ?_
  rw [hF', norm_zero, mul_zero, zero_pow two_ne_zero]

/-- **The Floer operator is continuous on the end.** On the part `‖w‖ > exp (2π r)` of the plane,
where the structures are the continuous family `J_e(t)` read in the end lift and the data are the
perturbation of the plane, the Floer operator of a `C¹` map is continuous. -/
private theorem continuousOn_floerOperator
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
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
  exact (continuousOn_floerOperator_of_contDiff ω hJeq hJe
    (contDiff_uncurry_perturbation (p := positive) hH (hHs.of_le (by norm_num)) 1)
    (contDiff_uncurry_perturbation (p := positive) hH (hHs.of_le (by norm_num)) Complex.I)
    hw).congr hFG.symm

/-- **The pre-gluing error on the neck, uniformly in `R`.** Under the hypotheses of
`exists_eventually_memLp_and_eLpNorm_floerOperator_preglueEnd_le`, there is `c₀` such that for every
large `R` the Floer operator of the pre-glued plane `w_R` is continuous on the part
`‖w‖ > exp (2π r)` of the plane, vanishes off the image under the end lift `φ` of the neck
`N = [R - 1, R + 1] × [0, 1)`, which lies in that part, and the Jacobian of `φ` times
`‖F(w_R) ∘ φ‖²` is at most `(c₀ e^{-κ R})²` on `N`. -/
private theorem exists_eventually_floerOperator_preglueEnd_bound
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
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
    ∃ c₀, ∀ᶠ R in atTop, 0 ≤ c₀ * Real.exp (-(κ * R)) ∧ r < R - 1 ∧
      ContinuousOn (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R))
        {z | Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖} ∧
      (∀ z ∉ realChart positive.cylindricalEndLift '' (Icc (R - 1) (R + 1) ×ˢ Ico (0 : ℝ) 1),
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R) z = 0) ∧
      ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Ico (0 : ℝ) 1,
        (fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det *
          ‖ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ)‖ ^ 2 ≤
            (c₀ * Real.exp (-(κ * R))) ^ 2 := by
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
      (fun p ↦ H p.2) (u ∘ φ) ζ = 0 := fun ζ hζ ↦
    floerOperator_comp_realChart_eq_zero_of_max_le ω hH hHs hJeq hK hζ.1.le
      (hu.differentiable one_ne_zero _) (huF _)
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueEnd_comp_realChart_le
    (J := Je') (T := T) hHs hJe hx hxp hκ
    (.of_forall fun s t _ ↦
      ((hu.comp (contDiff_realChart positive.contDiff_cylindricalEndLift)).differentiable
        one_ne_zero) (s, t)) hux hdux hUF
    (.of_forall fun s t _ ↦ hv.differentiable one_ne_zero (s, t)) hvx hdvx hvp fun z _ ↦ hvF z
  -- On the neck the inverted transformation law bounds the Jacobian of `φ` times `‖F(w_R) ∘ φ‖²`.
  obtain ⟨c₀, hc₀⟩ := exists_eventually_det_mul_norm_sq_le_of_norm_le hJe hx₁.continuous hxp hvp hκ
    hux hvx (F := fun R ↦ ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      Ks Kt (preglueEnd x u v R))
    (E := fun R ↦ ω.floerOperator (fun p ↦ Je' p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
      (preglueEnd x u v R ∘ φ))
    ((hC'.and (eventually_ge_atTop (T + 2))).mono fun R ⟨hR, hRT⟩ ζ hζ ↦
      hR ζ ⟨show T < ζ.1 by linarith [hζ.1.1, hRT], hζ.2⟩)
    ((eventually_ge_atTop (T + 2)).mono fun R hRT ζ hζ ↦
      det_mul_norm_floerOperator_sq_le_of_max_le ω hH hHs hJeq hK (by linarith [hζ.1.1])
        ((contDiff_preglueEnd hx₁ hxp hu hv hvp (by linarith)).differentiable one_ne_zero _))
  refine ⟨c₀, ?_⟩
  filter_upwards [hc₀, eventually_ge_atTop (T + 2)] with R ⟨hc0, hbd⟩ hRT
  have hw : ContDiff ℝ 1 (preglueEnd x u v R) := contDiff_preglueEnd hx₁ hxp hu hv hvp (by linarith)
  exact ⟨hc0, by linarith, continuousOn_floerOperator ω hH hHs hJeq hK hJe hw,
    fun z hz ↦ floerOperator_preglueEnd_eq_zero_of_notMem ω hH hHs hJeq hK hx₁ hxp hu huF hv hvp
      hvF hRT hz, hbd⟩

/-- **The pre-gluing error of a PSS plane in `L²`.** Let `H` be a jointly `C²` Hamiltonian of
period one, and let `(J, K_s, K_t)` be Floer data on the positive PSS plane which, beyond the height
`r` of the end lift `φ(s, t) = exp (2π (s + i t))`, are a continuous family `J_e(t)` of almost
complex structures and the perturbation of the plane for `H`. Let `u` be `C¹` on the plane and
solve the Floer equation `F(u) = 0`, with `u ∘ φ` converging to a one-periodic orbit `x` of `H` in
`C¹` at the exponential rate `κ > 0`, and let `v` be a `C¹` Floer cylinder of period one in `t` for
`(J_e, H)` converging to `x` at the same rate as `s → -∞`. Then for every large `R` the Floer
operator of the pre-glued plane `w_R = preglueEnd x u v R` lies in `L²` of the plane and has `L²`
norm at most `C' e^{-κ R}`. -/
theorem exists_eventually_memLp_and_eLpNorm_floerOperator_preglueEnd_le
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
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
  obtain ⟨c₀, hc₀⟩ := exists_eventually_floerOperator_preglueEnd_bound ω hH hHs hJeq hK hJe hx hxp
    hu huF hv hvp hvF hκ hux hdux hvx hdvx
  refine ⟨2 * c₀, ?_⟩
  filter_upwards [hc₀] with R ⟨hc, hrR, hF, hvan, hbd⟩
  exact (memLp_and_eLpNorm_le_of_eq_zero_of_notMem_image hc hrR hF hvan hbd).imp_right
    fun h ↦ h.trans_eq (by ring)

/-- **The pre-gluing error of a PSS plane in `Lᵖ`, `2 ≤ p < ∞`.** Under the hypotheses of
`exists_eventually_memLp_and_eLpNorm_floerOperator_preglueEnd_le`, for every large `R` the defect
`ρ^(-1/2) F(w_R)` of the pre-glued plane `w_R = preglueEnd x u v R`, for the cylindrical weight `ρ`
of the plane, lies in `Lᵖ(ℂ, ρ ds dt)` and has norm at most `C' e^{-κ R}`. This is the norm of the
target of the `W^{1,p}` realization of the linearized operator of the cylindrical metric
(`TauCeti.SymplecticForm.floerConformalW1pOperator`), in which the Newton iteration of the Floer
section of a conformal metric measures the defect of an approximate solution. -/
theorem exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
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
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (κ * s))
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ∞) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd x u v R) z) p (ConformalSobolev.areaMeasure univ cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd x u v R) z) p
          (ConformalSobolev.areaMeasure univ cylindricalWeight)).toReal ≤
          C' * Real.exp (-(κ * R)) := by
  obtain ⟨c₀, hc₀⟩ := exists_eventually_floerOperator_preglueEnd_bound ω hH hHs hJeq hK hJe hx hxp
    hu huF hv hvp hvF hκ hux hdux hvx hdvx
  refine ⟨(2 * (2 * π ^ 2) ^ (1 - p.toReal / 2)) ^ p.toReal⁻¹ * c₀, ?_⟩
  filter_upwards [hc₀, eventually_ge_atTop 1] with R ⟨hc, hrR, hF, hvan, hbd⟩ hR1
  exact (memLp_and_eLpNorm_inv_sqrt_smul_le_of_eq_zero_of_notMem_image hc hrR hR1 hF hvan hbd hp
    hp').imp_right fun h ↦ h.trans_eq (by ring)

end EndData

end TauCeti.Floer.PSSPlane
