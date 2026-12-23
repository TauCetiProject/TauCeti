/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Complex.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Module
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Polar integration over a closed annulus

The polar-coordinate change of variables for a translated closed annulus is the integral on
`[a, b] × [-π, π]` with radial Jacobian `r`, when `a ≥ 0`; for its closed upper half
`{z | z₀.im ≤ z.im}` it is the integral on `[a, b] × [0, π]`
(`Complex.integral_comp_polarCoord_symm_Icc_zero_pi`). The two angular endpoints have
measure zero, so the closed polar rectangle gives the same integral as the slit-plane chart.
This form of Mathlib's `Complex.integral_comp_polarCoord_symm` is suitable for combining polar
integration with Green's formula on a rectangle, without extending a map across the inner disc.
For a density in a real normed space that is integrable on the closed annulus,
`TauCeti.integral_annulus_eq_integral_circleMap` expresses the same integral as an iterated
integral with the radial variable outermost, and
`TauCeti.integral_upperHalfAnnulus_eq_integral_circleMap` does the same on its closed upper half,
with the angular variable running over `[0, π]`. The complex polar pullback with radial Jacobian is
integrable on the polar chart exactly when the planar function is integrable
(`TauCeti.integrableOn_comp_complexPolarCoord_symm_iff`). For a radial function,
`TauCeti.integral_fun_norm_complex` reduces the integral over `ℂ` to `2π` times its radial
integral against `r`; for instance, the integral of `(1 + |w|²)⁻¹` over the closed disc of
radius `a` is `π log (1 + a²)` (`TauCeti.setIntegral_closedBall_inv_one_add_sq_norm`), and the
lower Lebesgue integral of `‖z - c‖⁻¹` over the disc of radius `ρ` about `c` is `2πρ`
(`TauCeti.setLIntegral_ball_ofReal_inv_norm_sub`).
For a function of `|w|²` times a monomial `w ^ a * conj w ^ b`,
`TauCeti.integral_fun_sq_norm_mul_pow_mul_conj_pow` separates the angle from the radius: the
integral vanishes unless `a = b`, and is then `π` times an integral in `t = |w|²`;
`TauCeti.setIntegral_ball_fun_sq_norm_mul_pow_mul_conj_pow` is the same on a disc about `0`.

The identity `LinearMap.apply_exp_circleMap_sub_swap` evaluates the alternating part of a
bilinear pairing on the radial and angular vectors as its value on `1` and `Complex.I`,
multiplied by the radial Jacobian. The vector formulas live in
`TauCeti.Analysis.SpecialFunctions.Complex.PolarCoord`.
-/

public section

open MeasureTheory Set
open scoped Real

namespace TauCeti

open Complex

/-- A constant-radius slice of the translated polar map is the circle parametrization. -/
theorem add_polarCoord_symm_eq_circleMap (z₀ : ℂ) (p : ℝ × ℝ) :
    z₀ + Complex.polarCoord.symm p = circleMap z₀ p.1 p.2 := by
  simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]

/-- A polar point whose radius lies in a nonnegative closed interval maps into the annulus. -/
theorem add_polarCoord_symm_mem_annulus (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a)
    {p : ℝ × ℝ} (hp : p.1 ∈ Icc a b) :
    z₀ + Complex.polarCoord.symm p ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
  rw [add_polarCoord_symm_eq_circleMap]
  exact circleMap_mem_setOf_le_norm_sub_le ha hp p.2

/-- A polar point of the rectangle `[a, b] × [0, π]`, with `0 ≤ a`, maps into the closed upper
half of the annulus. -/
theorem add_polarCoord_symm_mem_upperHalfAnnulus (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a)
    {p : ℝ × ℝ} (hp : p ∈ Icc (a, 0) (b, π)) :
    z₀ + Complex.polarCoord.symm p ∈ {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
  rw [add_polarCoord_symm_eq_circleMap]
  exact circleMap_mem_upperHalfAnnulus ha ⟨hp.1.1, hp.2.1⟩ ⟨hp.1.2, hp.2.2⟩

/-- A polar point of the open rectangle `(a, b) × (0, π)`, with `0 ≤ a`, maps into the open
upper half-annulus of radii `a` and `b` about `z₀`. -/
theorem add_polarCoord_symm_mem_openUpperHalfAnnulus (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a)
    {p : ℝ × ℝ} (hp : p ∈ Ioo a b ×ˢ Ioo 0 π) :
    z₀ + Complex.polarCoord.symm p ∈ {z : ℂ | z₀.im < z.im ∧ a < ‖z - z₀‖ ∧ ‖z - z₀‖ < b} := by
  obtain ⟨⟨hr₁, hr₂⟩, hθ₁, hθ₂⟩ := hp
  have hr : 0 < p.1 := ha.trans_lt hr₁
  rw [mem_ofPred_eq, add_sub_cancel_left, Complex.norm_polarCoord_symm, abs_of_pos hr,
    add_polarCoord_symm_eq_circleMap, circleMap_im, lt_add_iff_pos_right]
  exact ⟨mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ₁ hθ₂), hr₁, hr₂⟩

/-- The alternating part of a bilinear map, after a real-linear map `L`, evaluated
on the radial and angular polar-coordinate vectors is the radius times its value on `1` and `I`.
The identity holds for every real radius, including zero and negative radii. -/
theorem _root_.LinearMap.apply_exp_circleMap_sub_swap
    {V W : Type*} [AddCommMonoid V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (L : ℂ →ₗ[ℝ] V) (r θ : ℝ) :
    B (L (Complex.exp (θ * I))) (L (circleMap 0 r θ * I)) -
        B (L (circleMap 0 r θ * I)) (L (Complex.exp (θ * I))) =
      r • (B (L 1) (L I) - B (L I) (L 1)) := by
  have he : Complex.exp (θ * I) = Real.cos θ • (1 : ℂ) + Real.sin θ • I := by
    simp [Complex.exp_mul_I, real_smul]
  have hI : circleMap 0 r θ * I = (-r * Real.sin θ) • (1 : ℂ) + (r * Real.cos θ) • I := by
    apply Complex.ext <;> simp [circleMap, Complex.exp_mul_I]
  rw [he, hI]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  match_scalars <;> linarith [congrArg (r * ·) (Real.sin_sq_add_cos_sq θ)]

end TauCeti

namespace Complex

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The complex polar pullback of a planar function, weighted by the radial Jacobian, is
integrable on the polar chart exactly when the function is integrable. Integrability of the
pullback does not give integrability on every angular slice; exceptional radii are only null. -/
theorem _root_.TauCeti.integrableOn_comp_complexPolarCoord_symm_iff {f : ℂ → W} :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p))
      _root_.polarCoord.target ↔ Integrable f := by
  rw [← volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      measurableEquivRealProd.symm.measurableEmbedding, ← integrableOn_univ,
    ← integrableOn_congr_set_ae polarCoord_source_ae_eq_univ,
    ← _root_.polarCoord.symm_image_target_eq_source,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      _root_.polarCoord.open_target.measurableSet
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) _root_.polarCoord.symm.injOn]
  refine integrableOn_congr_fun (fun p hp => ?_) _root_.polarCoord.open_target.measurableSet
  simp only [Function.comp_apply, det_fderivPolarCoordSymm, abs_of_pos (mem_Ioi.mp hp.1),
    measurableEquivRealProd_symm_polarCoord_symm_apply]

/-- Polar Fubini for an integrable planar function, with angular slices understood almost
everywhere in the radius. Integrable point singularities require no continuous extension. -/
theorem _root_.MeasureTheory.Integrable.integral_eq_integral_circleMap {f : ℂ → W}
    (hf : Integrable f volume) (c : ℂ) :
    (∫ z, f z) = ∫ r in Ioi (0 : ℝ), r • ∫ θ in -π..π, f (circleMap c r θ) := by
  have hg : Integrable (fun z : ℂ => f (c + z)) volume := hf.comp_add_left c
  have hp := TauCeti.integrableOn_comp_complexPolarCoord_symm_iff.mpr hg
  rw [← integral_add_left_eq_self f c, ← Complex.integral_comp_polarCoord_symm]
  rw [_root_.polarCoord_target, Measure.volume_eq_prod] at hp ⊢
  rw [setIntegral_prod _ hp]
  simp only [TauCeti.add_polarCoord_symm_eq_circleMap, integral_smul,
    ← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]

/-- Polar integration over a region `S` whose polar points in the slit-plane chart are exactly
those of `[a, b] × T`, for an angular set `T` that agrees almost everywhere with its part in
`(-π, π)`. -/
private theorem integral_comp_polarCoord_symm_prod (f : ℂ → W) (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a)
    {T : Set ℝ} (hT : MeasurableSet T) (hTae : Ioo (-π) π ∩ T =ᵐ[volume] T) {S : Set ℂ}
    (hS : MeasurableSet S)
    (hST : ∀ r θ, 0 < r → θ ∈ Ioo (-π) π →
      (z₀ + Complex.polarCoord.symm (r, θ) ∈ S ↔ r ∈ Icc a b ∧ θ ∈ T)) :
    (∫ p in Icc a b ×ˢ T, p.1 • f (z₀ + Complex.polarCoord.symm p)) = ∫ z in S, f z := by
  rw [← integral_indicator hS, ← integral_add_left_eq_self (S.indicator f) z₀,
    ← Complex.integral_comp_polarCoord_symm]
  have hEq : EqOn (fun p : ℝ × ℝ ↦ p.1 • S.indicator f (z₀ + Complex.polarCoord.symm p))
      ((Icc a b ×ˢ T).indicator (fun p : ℝ × ℝ ↦ p.1 • f (z₀ + Complex.polarCoord.symm p)))
      _root_.polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    dsimp only
    by_cases h : z₀ + Complex.polarCoord.symm (r, θ) ∈ S
    · rw [indicator_of_mem h, indicator_of_mem ((hST r θ hr hθ).1 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hST r θ hr hθ).2 h), smul_zero]
  rw [setIntegral_congr_fun (by simp [_root_.polarCoord_target]; measurability) hEq,
    setIntegral_indicator (measurableSet_Icc.prod hT)]
  have he : _root_.polarCoord.target ∩ (Icc a b ×ˢ T) =
      (Ioi 0 ∩ Icc a b) ×ˢ (Ioo (-π) π ∩ T) := by
    ext ⟨r, θ⟩
    simp only [_root_.polarCoord_target, mem_inter_iff, mem_prod]
    tauto
  have hrad : Ioi (0 : ℝ) ∩ Icc a b =ᵐ[volume] Icc a b :=
    (Ioi_ae_eq_Ici.inter .rfl).trans
      (inter_eq_right.mpr (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).eventuallyEqSet
  rw [he, Measure.volume_eq_prod]
  exact setIntegral_congr_set (Measure.set_prod_ae_eq hrad hTae).symm

/-- Polar integration over the closed annulus of radii `a` and `b` about `z₀`, with radial
Jacobian `p.1`, including the disc case `a = 0`. The angular interval includes both endpoints,
whose contribution is null. -/
theorem integral_comp_polarCoord_symm_Icc (f : ℂ → W) (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a) :
    (∫ p in Icc (a, -π) (b, π), p.1 • f (z₀ + Complex.polarCoord.symm p)) =
      ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, f z := by
  have hS : MeasurableSet {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} :=
    (TauCeti.isCompact_setOf_le_norm_sub_le z₀ a b).isClosed.measurableSet
  rw [Icc_prod_eq]
  refine integral_comp_polarCoord_symm_prod f z₀ ha measurableSet_Icc ?_ hS
    fun r θ hr hθ ↦ ?_
  · rw [inter_eq_left.2 Ioo_subset_Icc_self]
    exact Ioo_ae_eq_Icc
  · simp only [mem_ofPred_eq, add_sub_cancel_left, Complex.norm_polarCoord_symm, abs_of_pos hr]
    exact ⟨fun h ↦ ⟨h, Ioo_subset_Icc_self hθ⟩, And.left⟩

/-- Polar integration over the closed upper half of the annulus of radii `a` and `b` about `z₀`,
with radial Jacobian `p.1`, including the half-disc case `a = 0`. The angular interval `[0, π]`
includes both endpoints, whose contribution is null. -/
theorem integral_comp_polarCoord_symm_Icc_zero_pi (f : ℂ → W) (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a) :
    (∫ p in Icc (a, 0) (b, π), p.1 • f (z₀ + Complex.polarCoord.symm p)) =
      ∫ z in {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, f z := by
  have hS : MeasurableSet {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} :=
    (TauCeti.isClosed_upperHalfAnnulus z₀ a b).measurableSet
  have hang : Ioo (-π) π ∩ Icc 0 π =ᵐ[volume] Icc (0 : ℝ) π := by
    have : Ioo (-π) π ∩ Icc 0 π = Ico 0 π := by
      ext θ
      simp only [mem_inter_iff, mem_Ioo, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨⟨_, h⟩, h0, _⟩
        exact ⟨h0, h⟩
      · rintro ⟨h0, h⟩
        exact ⟨⟨by linarith [Real.pi_pos], h⟩, h0, h.le⟩
    rw [this]
    exact Ico_ae_eq_Icc
  rw [Icc_prod_eq]
  refine integral_comp_polarCoord_symm_prod f z₀ ha measurableSet_Icc hang hS
    fun r θ hr hθ ↦ ?_
  have him : z₀.im ≤ (z₀ + Complex.polarCoord.symm (r, θ)).im ↔ θ ∈ Icc 0 π := by
    rw [TauCeti.add_polarCoord_symm_eq_circleMap]
    exact TauCeti.im_le_circleMap_im_iff hr (Ioo_subset_Ioc_self hθ)
  simp only [mem_ofPred_eq, him, add_sub_cancel_left, Complex.norm_polarCoord_symm,
    abs_of_pos hr, mem_Icc]
  tauto

end Complex

namespace TauCeti

open Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The radial step of polar Fubini over a region `S` meeting each circle of radius `r > 0` only
when `r ∈ [a, b]`: if, for such radii, the angular integral of `S.indicator f` over the whole
circle is a quantity `G r`, then the integral of `f` over `S` is the radial integral of `r • G r`
over `[a, b]`. -/
private theorem integral_eq_intervalIntegral_of_eqOn_indicator {f : ℂ → F} {z₀ : ℂ} {a b : ℝ}
    {S : Set ℂ} {G : ℝ → F} (ha : 0 ≤ a) (hab : a ≤ b) (hS : MeasurableSet S)
    (hf : IntegrableOn f S)
    (hslice : EqOn (fun r : ℝ ↦ r • ∫ θ in -π..π, S.indicator f (circleMap z₀ r θ))
      ((Icc a b).indicator fun r ↦ r • G r) (Ioi 0)) :
    (∫ z in S, f z) = ∫ r in a..b, r • G r := by
  rw [← integral_indicator hS, (hf.integrable_indicator hS).integral_eq_integral_circleMap z₀]
  -- The radial integral over `Ioi 0` is one over `Ici 0 ⊇ Icc a b` up to the null point `0`.
  rw [setIntegral_congr_fun measurableSet_Ioi hslice, setIntegral_congr_set Ioi_ae_eq_Ici,
    setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))]
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

/-- Polar Fubini for a density integrable on a closed annulus in a real normed space, including
the disc case `a = 0`, with the radial integral outermost and the angular variable running once
around the circle. Angular slices are understood almost everywhere in the radius. -/
theorem integral_annulus_eq_integral_circleMap {f : ℂ → F} {z₀ : ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : IntegrableOn f {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}) :
    (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, f z) =
      ∫ r in a..b, r • ∫ θ in -π..π, f (circleMap z₀ r θ) := by
  set S := {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
  refine integral_eq_intervalIntegral_of_eqOn_indicator (z₀ := z₀) ha hab
    (isCompact_setOf_le_norm_sub_le z₀ a b).isClosed.measurableSet hf fun r hr ↦ ?_
  -- A circle of positive radius `r` lies in `S` when `r ∈ [a, b]` and misses it otherwise.
  have hmem (θ : ℝ) : circleMap z₀ r θ ∈ S ↔ r ∈ Icc a b := by
    simp only [S, mem_ofPred_eq, norm_circleMap_sub_center z₀ (le_of_lt hr), mem_Icc]
  by_cases h : r ∈ Icc a b
  · simp [indicator_of_mem h, indicator_of_mem ((hmem _).2 h)]
  · simp [indicator_of_notMem h, indicator_of_notMem (mt (hmem _).1 h)]

/-- Polar Fubini for a density integrable on the closed upper half of an annulus in a real normed
space, including the half-disc case `a = 0`, with the radial integral outermost and the angular
variable running over the half-circle `[0, π]`. Angular slices are understood almost everywhere
in the radius. -/
theorem integral_upperHalfAnnulus_eq_integral_circleMap {f : ℂ → F} {z₀ : ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : IntegrableOn f {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}) :
    (∫ z in {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, f z) =
      ∫ r in a..b, r • ∫ θ in 0..π, f (circleMap z₀ r θ) := by
  set S := {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
  refine integral_eq_intervalIntegral_of_eqOn_indicator (z₀ := z₀) ha hab
    (isClosed_upperHalfAnnulus z₀ a b).measurableSet hf fun r hr ↦ ?_
  have hr : 0 < r := hr
  -- On `(-π, π]`, the circle of radius `r ∈ [a, b]` meets `S` exactly over `[0, π]`.
  have hmem (θ : ℝ) (hθ : θ ∈ Ioc (-π) π) :
      circleMap z₀ r θ ∈ S ↔ r ∈ Icc a b ∧ θ ∈ Icc 0 π := by
    simp only [S, mem_ofPred_eq, im_le_circleMap_im_iff hr hθ,
      norm_circleMap_sub_center z₀ hr.le, ← mem_Icc]
    exact and_comm
  dsimp only
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases h : r ∈ Icc a b
  · have hint : (∫ θ in Ioc (-π) π, S.indicator f (circleMap z₀ r θ)) =
        ∫ θ in Ioc (-π) π, (Icc 0 π).indicator (fun θ ↦ f (circleMap z₀ r θ)) θ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
      have hθS : circleMap z₀ r θ ∈ S ↔ θ ∈ Icc 0 π := by simpa [h] using hmem θ hθ
      by_cases h' : θ ∈ Icc 0 π
      · rw [indicator_of_mem (hθS.2 h'), indicator_of_mem h']
      · rw [indicator_of_notMem (mt hθS.1 h'), indicator_of_notMem h']
    have hset : Ioc (-π) π ∩ Icc 0 π = Icc 0 π :=
      inter_eq_right.mpr (Icc_subset_Ioc_iff Real.pi_pos.le |>.mpr
        ⟨by linarith [Real.pi_pos], le_rfl⟩)
    rw [hint, setIntegral_indicator measurableSet_Icc, hset, indicator_of_mem h,
      intervalIntegral.integral_of_le Real.pi_pos.le, integral_Icc_eq_integral_Ioc]
  · rw [indicator_of_notMem h]
    refine (smul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_))
    exact indicator_of_notMem (fun h' ↦ h ((hmem θ hθ).1 h').1) _

/-- Polar coordinates on `ℂ` for a radial function: the integral of a function of `‖z‖` is `2π`,
the length of the unit circle, times its radial integral against `r`. No integrability is
assumed: when one side is not integrable, neither is the other and both are `0`. -/
theorem integral_fun_norm_complex (f : ℝ → F) :
    ∫ z : ℂ, f ‖z‖ = (2 * π) • ∫ r in Ioi (0 : ℝ), r • f r := by
  rw [integral_fun_norm_addHaar volume f, Complex.finrank_real_complex,
    Complex.volume_real_ball 0 zero_le_one, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

/-- The integral of `(1 + |w|²)⁻¹` over the closed disc `|w| ≤ a` of `ℂ` is `π log (1 + a²)`. -/
theorem setIntegral_closedBall_inv_one_add_sq_norm {a : ℝ} (ha : 0 ≤ a) :
    ∫ w in Metric.closedBall (0 : ℂ) a, (1 + ‖w‖ ^ 2)⁻¹ = π * Real.log (1 + a ^ 2) := by
  set f : ℝ → ℝ := (Iic a).indicator fun r ↦ (1 + r ^ 2)⁻¹
  have hf : (Metric.closedBall (0 : ℂ) a).indicator (fun w ↦ (1 + ‖w‖ ^ 2)⁻¹) =
      fun w ↦ f ‖w‖ := by
    funext w
    by_cases h : ‖w‖ ≤ a <;> simp [f, h]
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet, hf, integral_fun_norm_complex]
  -- The radial integral is `∫₀ᵃ r / (1 + r²) dr = log (1 + a²) / 2`.
  have hrad : ∫ r in Ioi (0 : ℝ), r • f r = Real.log (1 + a ^ 2) / 2 := by
    have hind : (fun r ↦ r • f r) = (Iic a).indicator fun r ↦ r * (1 + r ^ 2)⁻¹ := by
      funext r
      by_cases h : r ≤ a <;> simp [f, h]
    rw [hind, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le ha]
    have hderiv (r : ℝ) : HasDerivAt (fun r ↦ Real.log (1 + r ^ 2) / 2)
        (r * (1 + r ^ 2)⁻¹) r := by
      have h := (((hasDerivAt_pow 2 r).const_add 1).log (by positivity)).div_const 2
      convert h using 1
      field_simp
      norm_num
      ring
    have hcont : Continuous fun r : ℝ ↦ r * (1 + r ^ 2)⁻¹ :=
      continuous_id.mul ((by fun_prop : Continuous fun r : ℝ ↦ 1 + r ^ 2).inv₀ fun r ↦ by
        positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      (hcont.intervalIntegrable _ _)]
    simp
  rw [hrad, smul_eq_mul]
  ring

open scoped ComplexConjugate

/-- Polar coordinates on `ℂ` for a function of `|w|²` times a monomial `w ^ a * conj w ^ b`: the
integral vanishes unless `a = b`, and for `a = b` it is `π` times the integral of `g t * t ^ a`
over `t > 0`. No integrability is assumed. When `a = b`, nonintegrability on one side implies
nonintegrability on the other, so both integrals are `0`. For `a ≠ b`, the integral vanishes
without any integrability assumption. -/
theorem integral_fun_sq_norm_mul_pow_mul_conj_pow (g : ℝ → ℂ) (a b : ℕ) :
    ∫ w : ℂ, g (‖w‖ ^ 2) * w ^ a * conj w ^ b =
      if a = b then π * ∫ t in Ioi (0 : ℝ), g t * t ^ a else 0 := by
  -- In polar coordinates the integrand is a product of a radial and an angular factor.
  have hprod : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      p.1 • (g (‖Complex.polarCoord.symm p‖ ^ 2) * Complex.polarCoord.symm p ^ a *
        conj (Complex.polarCoord.symm p) ^ b) =
      ((p.1 : ℂ) * (g (p.1 ^ 2) * (p.1 : ℂ) ^ (a + b))) *
        (exp (p.2 * I) ^ a * exp (-(p.2 * I)) ^ b) := by
    rintro ⟨r, θ⟩ -
    have hw : Complex.polarCoord.symm (r, θ) = r * exp (θ * I) := by
      rw [Complex.polarCoord_symm_apply, exp_mul_I, ofReal_cos, ofReal_sin]
    have hc : conj (Complex.polarCoord.symm (r, θ)) = r * exp (-(θ * I)) := by
      rw [hw, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
    rw [norm_polarCoord_symm, sq_abs, hc, hw, real_smul]
    ring
  -- The radial integral in the variable `t = r ^ 2`.
  have hrad : ∫ r in Ioi (0 : ℝ), (r : ℂ) * (g (r ^ 2) * (r : ℂ) ^ (a + a)) =
      2⁻¹ * ∫ t in Ioi (0 : ℝ), g t * t ^ a := by
    rw [← integral_comp_rpow_Ioi (fun t : ℝ ↦ g t * (t : ℂ) ^ a) two_ne_zero,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    simp only [Real.rpow_two, h1, Real.rpow_one, abs_two, real_smul]
    push_cast
    ring
  have hang : ∫ θ in Ioo (-π) π, exp (θ * I) ^ a * exp (-(θ * I)) ^ b =
      if a = b then (2 * π : ℂ) else 0 := by
    have hexp (θ : ℝ) : exp (θ * I) ^ a * exp (-(θ * I)) ^ b =
        exp ((((a : ℤ) - b : ℤ) : ℂ) * θ * I) := by
      rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hexp]
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (neg_le_self Real.pi_nonneg),
      integral_cexp_intCast_mul_mul_I]
    simp only [sub_eq_zero, Nat.cast_inj]
  rw [← Complex.integral_comp_polarCoord_symm, _root_.polarCoord_target,
    setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hprod,
    Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ ↦ (r : ℂ) * (g (r ^ 2) * (r : ℂ) ^ (a + b)))
      (fun θ : ℝ ↦ exp (θ * I) ^ a * exp (-(θ * I)) ^ b),
    hang]
  split_ifs with h
  · subst h
    rw [hrad]
    ring
  · rw [mul_zero]

/-- The integral over the disc `|w| < R` of a function of `|w|²` times a monomial
`w ^ a * conj w ^ b` vanishes unless `a = b`, and for `a = b` it is `π` times the integral of
`g t * t ^ a` over `0 < t < R ^ 2`. No integrability is assumed. -/
theorem setIntegral_ball_fun_sq_norm_mul_pow_mul_conj_pow (g : ℝ → ℂ) (a b : ℕ) {R : ℝ}
    (hR : 0 ≤ R) :
    ∫ w in Metric.ball (0 : ℂ) R, g (‖w‖ ^ 2) * w ^ a * conj w ^ b =
      if a = b then π * ∫ t in Ioo (0 : ℝ) (R ^ 2), g t * t ^ a else 0 := by
  have hind : (Metric.ball (0 : ℂ) R).indicator (fun w ↦ g (‖w‖ ^ 2) * w ^ a * conj w ^ b) =
      fun w ↦ (Iio (R ^ 2)).indicator g (‖w‖ ^ 2) * w ^ a * conj w ^ b := by
    funext w
    by_cases h : ‖w‖ < R
    · rw [indicator_of_mem (mem_ball_zero_iff.2 h),
        indicator_of_mem (pow_lt_pow_left₀ h (norm_nonneg w) two_ne_zero)]
    · rw [indicator_of_notMem (mt mem_ball_zero_iff.1 h), indicator_of_notMem
        (not_lt.2 (pow_le_pow_left₀ hR (not_lt.1 h) 2)), zero_mul, zero_mul]
  have hind' : (fun t : ℝ ↦ (Iio (R ^ 2)).indicator g t * (t : ℂ) ^ a) =
      (Iio (R ^ 2)).indicator fun t : ℝ ↦ g t * (t : ℂ) ^ a := by
    exact funext fun t ↦ (indicator_mul_left (Iio (R ^ 2)) g (fun t : ℝ ↦ (t : ℂ) ^ a)).symm
  rw [← integral_indicator Metric.isOpen_ball.measurableSet, hind,
    integral_fun_sq_norm_mul_pow_mul_conj_pow, hind', setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio]

/-- The lower Lebesgue integral of `‖z - c‖⁻¹` over the disc of radius `ρ` about `c` is `2πρ`: in
polar coordinates about `c` the integrand `r⁻¹` against the area element `r dr dθ` is `1` on
`(0, ρ) × (-π, π)`. For `ρ ≤ 0` both sides vanish. -/
theorem setLIntegral_ball_ofReal_inv_norm_sub (c : ℂ) (ρ : ℝ) :
    ∫⁻ z in Metric.ball c ρ, ENNReal.ofReal ‖z - c‖⁻¹ = ENNReal.ofReal (2 * π * ρ) := by
  set F : ℂ → ENNReal := (Metric.ball (0 : ℂ) ρ).indicator fun z ↦ ENNReal.ofReal ‖z‖⁻¹
  -- Translate the disc to the origin.
  have htrans : ∫⁻ z in Metric.ball c ρ, ENNReal.ofReal ‖z - c‖⁻¹ = ∫⁻ z, F z := by
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
      ← lintegral_sub_right_eq_self F c]
    refine lintegral_congr fun z ↦ ?_
    have hmem : z - c ∈ Metric.ball (0 : ℂ) ρ ↔ z ∈ Metric.ball c ρ := by
      rw [mem_ball_zero_iff, mem_ball_iff_norm]
    simp only [F]
    by_cases h : z ∈ Metric.ball c ρ
    · rw [indicator_of_mem h, indicator_of_mem (hmem.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.1 h)]
  -- In polar coordinates the integrand is the indicator of `(0, ρ) × (-π, π)`.
  have hpolar : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) =
      (Iio ρ ×ˢ univ).indicator 1 p := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [norm_polarCoord_symm, abs_of_pos hp1]
    simp only [F]
    by_cases h : p.1 < ρ
    · rw [indicator_of_mem (mem_ball_zero_iff.2 (hnorm ▸ h)), indicator_of_mem
        (mk_mem_prod h (mem_univ p.2)), hnorm, smul_eq_mul, ← ENNReal.ofReal_mul hp1.le,
        mul_inv_cancel₀ hp1.ne', ENNReal.ofReal_one, Pi.one_apply]
    · rw [indicator_of_notMem (fun h' ↦ h (hnorm ▸ mem_ball_zero_iff.1 h')),
        indicator_of_notMem fun (h' : p ∈ Iio ρ ×ˢ univ) ↦ h h'.1, smul_zero]
  rw [htrans, ← Complex.lintegral_comp_polarCoord_symm,
    setLIntegral_congr_fun polarCoord.open_target.measurableSet hpolar,
    lintegral_indicator_one (measurableSet_Iio.prod MeasurableSet.univ),
    Measure.restrict_apply (measurableSet_Iio.prod MeasurableSet.univ), polarCoord_target,
    prod_inter_prod, Iio_inter_Ioi, univ_inter, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul' (by linarith [Real.pi_pos])]
  ring_nf

end TauCeti
