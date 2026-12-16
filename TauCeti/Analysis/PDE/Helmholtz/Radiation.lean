/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.PDE.Helmholtz.Basic
public import TauCeti.Analysis.Sobolev.Fractional.Boundary
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Euclidean.Volume.Divergence
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# The Sommerfeld condition and mean square on spheres

For a complex solution of the Helmholtz equation outside a ball the imaginary part of the
flux `∫ conj(u) ∂ᵣu` through a concentric sphere is independent of its radius. This is the
flux of the divergence-free real field `Re(u) ∇Im(u) - Im(u) ∇Re(u)`.

The Sommerfeld condition makes the sphere integral of `|∂ᵣu - iku|²` tend to zero. The
conserved flux therefore controls the sphere integrals of both `|∂ᵣu|²` and `k²|u|²`. This
bound is used to discard the outer sphere in Green's representation of a radiating field.

The main results for `IsHelmholtzOn` are `IsHelmholtzOn.im_integral_conj_mul_radialDeriv_eq`
and, under `IsRadiating`, `IsHelmholtzOn.exists_bound_integral_norm_sq` and
`IsHelmholtzOn.tendsto_integral_norm_sq`. The last identifies the limiting surface integral
of `|u|²` with the conserved imaginary flux divided by the nonzero wave number.

## References

* D. Colton and R. Kress, *Inverse Acoustic and Electromagnetic Scattering Theory*,
  4th ed., Springer, 2019, Chapter 2, in particular the proof of Theorem 2.5.
-/

public section

open MeasureTheory Metric Module Filter Topology Asymptotics
open scoped Gradient Laplacian RealInnerProductSpace ComplexConjugate

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The **Sommerfeld radiation condition** for the time dependence `exp(-ikt)`.
In finite dimension `d ≥ 1` the residual `∂ᵣu - iku` is `o(|x|^(-(d-1)/2))`
uniformly in direction. -/
def IsRadiating (k : ℝ) (u : V → ℂ) : Prop :=
  Tendsto (fun x ↦ (‖x‖ ^ (((finrank ℝ V - 1 : ℕ) : ℝ) / 2) : ℝ) •
    (fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * k * u x)) (cocompact V) (𝓝 0)

variable {k R₀ r s : ℝ} {u v : V → ℂ}

/-- The weighted radial residual tends to zero at infinity. -/
theorem isRadiating_iff : IsRadiating k u ↔
    Tendsto (fun x ↦ (‖x‖ ^ (((finrank ℝ V - 1 : ℕ) : ℝ) / 2) : ℝ) •
      (fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * k * u x)) (cocompact V) (𝓝 0) := (Iff.rfl)

/-- The zero field satisfies the Sommerfeld condition. -/
@[simp] theorem IsRadiating.zero : IsRadiating k (0 : V → ℂ) := by
  simp [isRadiating_iff, tendsto_const_nhds]

/-- The sum of two radiating fields radiates if both are differentiable outside compact sets. -/
theorem IsRadiating.add (hu : IsRadiating k u) (hv : IsRadiating k v)
    (du : ∀ᶠ x in cocompact V, DifferentiableAt ℝ u x)
    (dv : ∀ᶠ x in cocompact V, DifferentiableAt ℝ v x) : IsRadiating k (u + v) := by
  have h := (isRadiating_iff.mp hu).add (isRadiating_iff.mp hv)
  rw [zero_add] at h
  refine isRadiating_iff.mpr (h.congr' ?_)
  filter_upwards [du, dv] with x hx hy
  simp only [fderiv_add hx hy, add_apply, Pi.add_apply, mul_add, ← smul_add, sub_add_sub_comm]

/-- Multiplication by a complex constant preserves the Sommerfeld condition. -/
theorem IsRadiating.const_smul (hu : IsRadiating k u) (c : ℂ) : IsRadiating k (c • u) := by
  refine isRadiating_iff.mpr (((isRadiating_iff.mp hu).const_smul_zero c).congr fun x ↦ ?_)
  rw [smul_comm c]
  simp only [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_sub, mul_smul_comm]

/-- Negating a radiating field preserves the Sommerfeld condition. -/
theorem IsRadiating.neg (hu : IsRadiating k u) : IsRadiating k (-u) := by
  simpa using hu.const_smul (-1)

/-- The difference of radiating fields radiates if both are differentiable outside compact sets. -/
theorem IsRadiating.sub (hu : IsRadiating k u) (hv : IsRadiating k v)
    (du : ∀ᶠ x in cocompact V, DifferentiableAt ℝ u x)
    (dv : ∀ᶠ x in cocompact V, DifferentiableAt ℝ v x) : IsRadiating k (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg du (dv.mono fun _ hx ↦ hx.neg)

omit [InnerProductSpace ℝ V] in
private theorem sphere_subset_exterior (hr : R₀ < r) :
    sphere (0 : V) r ⊆ {x | R₀ < ‖x‖} :=
  fun _ hx ↦ hr.trans_eq (mem_sphere_zero_iff_norm.1 hx).symm

variable [FiniteDimensional ℝ V]

/-- The real vector field whose radial component is `Im(conj(u) ∂ᵣu)`. -/
private noncomputable def current (u : V → ℂ) (x : V) : V :=
  (Complex.reCLM ∘ u) x • ∇ (Complex.imCLM ∘ u) x -
    (Complex.imCLM ∘ u) x • ∇ (Complex.reCLM ∘ u) x

private theorem contDiffAt_current {x : V} (h : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (current u) x := by
  have ha := Complex.reCLM.contDiff.contDiffAt.comp x h
  have hb := Complex.imCLM.contDiff.contDiffAt.comp x h
  exact ((ha.of_le one_le_two).smul (hb.gradient_right (m := 1) le_rfl)).sub
    ((hb.of_le one_le_two).smul (ha.gradient_right (m := 1) le_rfl))

/-- The cross terms cancel by symmetry of the real inner product, and the zeroth-order
terms cancel because the wave number is real. -/
private theorem trace_fderiv_current_eq_zero {x : V} (h : ContDiffAt ℝ 2 u x)
    (hΔ : Δ u x = -((k : ℂ) ^ 2 * u x)) :
    LinearMap.trace ℝ V (fderiv ℝ (current u) x : V →ₗ[ℝ] V) = 0 := by
  have ha := Complex.reCLM.contDiff.contDiffAt.comp x h
  have hb := Complex.imCLM.contDiff.contDiffAt.comp x h
  have da := ha.differentiableAt (by simp)
  have db := hb.differentiableAt (by simp)
  have ga := (ha.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have gb := (hb.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  unfold current
  rw [fderiv_fun_sub (da.fun_smul gb) (db.fun_smul ga), ContinuousLinearMap.toLinearMap_sub,
    map_sub, trace_fderiv_smul da gb, trace_fderiv_smul db ga]
  simp only [← laplacian_eq_trace_fderiv_gradient, ← inner_gradient_left,
    h.laplacian_CLM_comp_left]
  rw [real_inner_comm]
  simp only [hΔ, pow_two, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

private theorem inner_current_div_norm {x : V} (h : DifferentiableAt ℝ u x) :
    ⟪current u x, x⟫ / ‖x‖ = (conj (u x) * fderiv ℝ u x (‖x‖⁻¹ • x)).im := by
  simp only [current, inner_sub_left, real_inner_smul_left, inner_gradient_left,
    Complex.reCLM.fderiv_comp_left h, Complex.imCLM.fderiv_comp_left h,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    map_smul, Complex.real_smul, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Function.comp_apply]
  ring

/-- The restriction of a classical exterior solution to a sphere is continuous. -/
theorem IsHelmholtzOn.continuousOn_sphere (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖})
    (hr : R₀ < r) : ContinuousOn u (sphere 0 r) :=
  hu.contDiffOn.continuousOn.mono (sphere_subset_exterior hr)

/-- The radial derivative of a classical exterior solution is continuous on each sphere.
At radius zero the sphere is a singleton. -/
theorem IsHelmholtzOn.continuousOn_sphere_radialDeriv
    (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖}) (hr : R₀ < r) :
    ContinuousOn (fun x ↦ fderiv ℝ u x (‖x‖⁻¹ • x)) (sphere 0 r) := by
  have hd := hu.contDiffOn.continuousOn_fderiv_of_isOpen
    (isOpen_lt continuous_const continuous_norm) (by simp)
  refine ((hd.mono (sphere_subset_exterior hr)).clm_apply
    ((continuousOn_const (c := r⁻¹)).smul continuousOn_id)).congr ?_
  intro x hx
  simp [mem_sphere_zero_iff_norm.1 hx]

variable [MeasurableSpace V] [BorelSpace V]

/-- Identify the imaginary flux with the flux of the real current. A nonpositive radius
gives an empty ball and the current has zero radial flux on the singleton at radius zero. -/
private theorem IsHelmholtzOn.im_integral_eq_current
    (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖}) (hr : R₀ < r) :
    (∫ x, conj (u x) * fderiv ℝ u x (‖x‖⁻¹ • x) ∂boundaryMeasure (ball 0 r)).im =
      ∫ x in sphere (0 : V) (max r 0), ⟪current u x, x - 0⟫ / ‖x - 0‖
        ∂μHE[finrank ℝ V - 1] := by
  rcases le_or_gt r 0 with h | h
  · simp [boundaryMeasure_ball_of_nonpos _ h, max_eq_right h]
  rw [boundaryMeasure_ball _ h.ne', max_eq_left h.le]
  have hi : IntegrableOn (fun x ↦ conj (u x) * fderiv ℝ u x (‖x‖⁻¹ • x)) (sphere 0 r)
      μHE[finrank ℝ V - 1] :=
    ((hu.continuousOn_sphere hr).conj.mul
      (hu.continuousOn_sphere_radialDeriv hr)).integrableOn_sphere_euclideanHausdorffMeasure
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi]
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
  have hd := hu.contDiffAt (isOpen_lt continuous_const continuous_norm)
    (sphere_subset_exterior hr hx)
  rw [sub_zero, inner_current_div_norm (hd.differentiableAt (by simp))]
  exact Complex.imCLM_apply _

/-- **Conservation of imaginary flux.** For a solution outside a ball, the imaginary
part of the integral of `conj(u) ∂ᵣu` is the same on any two exterior spheres. No radiation
condition is needed. -/
theorem IsHelmholtzOn.im_integral_conj_mul_radialDeriv_eq
    (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖}) (hr : R₀ < r) (hs : R₀ < s) :
    (∫ x, conj (u x) * fderiv ℝ u x (‖x‖⁻¹ • x) ∂boundaryMeasure (ball 0 r)).im =
      (∫ x, conj (u x) * fderiv ℝ u x (‖x‖⁻¹ • x) ∂boundaryMeasure (ball 0 s)).im := by
  wlog hrs : r ≤ s generalizing r s
  · exact (this hs hr (le_of_not_ge hrs)).symm
  rw [hu.im_integral_eq_current hr, hu.im_integral_eq_current hs]
  have h {x : V} (hx : x ∉ ball (0 : V) (max r 0)) : R₀ < ‖x‖ :=
    (hr.trans_le (le_max_left _ _)).trans_le (not_lt.1 (mt mem_ball_zero_iff.2 hx))
  have hd {x : V} (hx : x ∉ ball (0 : V) (max r 0)) : ContDiffAt ℝ 2 u x :=
    hu.contDiffAt (isOpen_lt continuous_const continuous_norm) (h hx)
  have he := integral_divergence_ball_sdiff_closedBall (V := current u) (c := 0)
    (le_max_right r 0) (max_le_max hrs le_rfl)
    fun _ hx ↦ contDiffAt_current (hd hx.2)
  rw [setIntegral_eq_zero_of_forall_eq_zero
    fun x (hx : x ∈ ball (0 : V) (max s 0) \ closedBall 0 (max r 0)) ↦
      trace_fderiv_current_eq_zero (hd (fun hy ↦ hx.2 (ball_subset_closedBall hy)))
        (hu.laplacian x (h (fun hy ↦ hx.2 (ball_subset_closedBall hy))))] at he
  exact (sub_eq_zero.mp he.symm).symm

/-- **The spherical energy identity.** The difference between the radial energy and
the mean square Sommerfeld residual is twice the wave number times the imaginary flux.
This identity only uses continuity of the two traces. -/
theorem integral_sphere_norm_radialDeriv_sq_add (k : ℝ) (hu : ContinuousOn u (sphere 0 r))
    (hd : ContinuousOn (fun x ↦ fderiv ℝ u x (‖x‖⁻¹ • x)) (sphere 0 r)) :
    ∫ x, (‖fderiv ℝ u x (‖x‖⁻¹ • x)‖ ^ 2 + k ^ 2 * ‖u x‖ ^ 2) ∂boundaryMeasure (ball 0 r) =
      (∫ x, ‖fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * k * u x‖ ^ 2
        ∂boundaryMeasure (ball 0 r)) +
      2 * k * (∫ x, conj (u x) * fderiv ℝ u x (‖x‖⁻¹ • x) ∂boundaryMeasure (ball 0 r)).im := by
  rcases le_or_gt r 0 with h | h
  · simp [boundaryMeasure_ball_of_nonpos _ h]
  rw [boundaryMeasure_ball _ h.ne']
  let v := fun x ↦ fderiv ℝ u x (‖x‖⁻¹ • x)
  have hi : IntegrableOn (fun x ↦ conj (u x) * v x) (sphere 0 r) μHE[finrank ℝ V - 1] :=
    (hu.conj.mul hd).integrableOn_sphere_euclideanHausdorffMeasure
  have hj : IntegrableOn (fun x ↦ ‖v x - Complex.I * k * u x‖ ^ 2) (sphere 0 r)
      μHE[finrank ℝ V - 1] :=
    ((hd.sub (continuousOn_const.mul hu)).norm.pow 2).integrableOn_sphere_euclideanHausdorffMeasure
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi, ← integral_const_mul,
    ← integral_add hj ((Complex.imCLM.integrable_comp hi).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [v, Complex.imCLM_apply, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Decay in mean square of the Sommerfeld residual.** Its squared norm decays
faster than the reciprocal area, so the surface integral tends to zero. -/
theorem IsRadiating.tendsto_integral_norm_radialDeriv_sub_sq (hrad : IsRadiating k u) :
    Tendsto (fun r ↦ ∫ x, ‖fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * k * u x‖ ^ 2
      ∂boundaryMeasure (ball 0 r)) atTop (𝓝 0) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine tendsto_const_nhds.congr' ?_
    exact Eventually.of_forall fun r ↦ by simp [boundaryMeasure_def]
  let d := finrank ℝ V - 1
  have hd : finrank ℝ V = d + 1 := (Nat.sub_add_cancel (finrank_pos (R := ℝ) (M := V))).symm
  let f := fun x ↦ ‖fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * k * u x‖ ^ 2
  have hf : f =o[cocompact V] (fun x ↦ ‖x‖ ^ (-(d : ℝ))) := by
    refine (isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
      exact fun h ↦ absurd h (Real.rpow_pos_of_pos hx _).ne'
    have ht := (isRadiating_iff.mp hrad).norm.pow 2
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0)] at ht
    refine ht.congr fun x ↦ ?_
    have hpow : (‖x‖ ^ ((d : ℝ) / 2)) ^ 2 = ‖x‖ ^ (d : ℝ) := by
      rw [← Real.rpow_mul_natCast (norm_nonneg _)]
      norm_num
    simp only [f, d, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      mul_pow, hpow, Real.rpow_neg (norm_nonneg _), div_inv_eq_mul, mul_comm]
  rw [← Metric.cobounded_eq_cocompact] at hf
  refine (tendsto_setIntegral_sphere_of_isLittleO hd hf).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [boundaryMeasure_ball _ hr.ne']

/-- For a radiating solution the total radial energy on large spheres tends to
`2k` times the imaginary flux through any fixed exterior sphere. -/
theorem IsHelmholtzOn.tendsto_integral_norm_radialDeriv_sq_add
    (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖}) (hrad : IsRadiating k u) (hs : R₀ < s) :
    Tendsto (fun r ↦ ∫ x, (‖fderiv ℝ u x (‖x‖⁻¹ • x)‖ ^ 2 + k ^ 2 * ‖u x‖ ^ 2)
        ∂boundaryMeasure (ball 0 r)) atTop
      (𝓝 (2 * k * (∫ x, conj (u x) * fderiv ℝ u x (‖x‖⁻¹ • x)
        ∂boundaryMeasure (ball 0 s)).im)) := by
  have ht := hrad.tendsto_integral_norm_radialDeriv_sub_sq.add_const
    (2 * k * (∫ x, conj (u x) * fderiv ℝ u x (‖x‖⁻¹ • x)
      ∂boundaryMeasure (ball 0 s)).im)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop R₀] with r hr
  rw [integral_sphere_norm_radialDeriv_sq_add k (hu.continuousOn_sphere hr)
    (hu.continuousOn_sphere_radialDeriv hr), hu.im_integral_conj_mul_radialDeriv_eq hr hs]

/-- Away from the inner boundary, continuity gives a uniform bound on the sphere
integrals over each bounded interval of radii. -/
private theorem IsHelmholtzOn.exists_bound_integral_norm_sq_Icc
    (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖}) (hs : R₀ < s) (T : ℝ) :
    ∃ C : ℝ, ∀ r ∈ Set.Icc s T, (∫ x, ‖u x‖ ^ 2 ∂boundaryMeasure (ball 0 r)) ≤ C := by
  have hc := hu.contDiffOn.continuousOn.norm.pow 2
  have hK := (isCompact_closedBall (0 : V) T).diff (isOpen_ball (x := 0) (ε := s))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono fun x hx ↦
    hs.trans_le (not_lt.1 (mt mem_ball_zero_iff.2 hx.2)))
  refine ⟨|B| * (μHE[finrank ℝ V - 1] (sphere (0 : V) T)).toReal, fun r hr ↦ ?_⟩
  rcases le_or_gt r 0 with h | h
  · rw [boundaryMeasure_ball_of_nonpos _ h, integral_zero_measure]
    positivity
  rw [boundaryMeasure_ball _ h.ne']
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (f := fun x ↦ ‖u x‖ ^ 2) (C := |B|) (euclideanHausdorffMeasure_sphere_lt_top _ _)
    fun x hx ↦ ?_).trans ?_
  · have hx' := mem_sphere_zero_iff_norm.1 hx
    exact (hB x ⟨mem_closedBall_zero_iff.2 (hx'.trans_le hr.2),
      fun hxs ↦ hr.1.not_gt (hx'.symm.trans_lt (mem_ball_zero_iff.1 hxs))⟩).trans (le_abs_self _)
  · rw [measureReal_def]
    refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ?_ ?_) (abs_nonneg _)
    · exact (euclideanHausdorffMeasure_sphere_lt_top _ _).ne
    rw [euclideanHausdorffMeasure_sphere _ h, euclideanHausdorffMeasure_sphere _ (h.trans_le hr.2)]
    gcongr
    exact hr.2

/-- **Bounded mean square on exterior spheres.** For a radiating solution at nonzero
wave number the surface integrals of `|u|²` are uniformly bounded for all radii above
any fixed exterior radius. -/
theorem IsHelmholtzOn.exists_bound_integral_norm_sq
    (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖}) (hrad : IsRadiating k u)
    (hk : k ≠ 0) (hs : R₀ < s) :
    ∃ C : ℝ, ∀ r ≥ s, (∫ x, ‖u x‖ ^ 2 ∂boundaryMeasure (ball 0 r)) ≤ C := by
  obtain ⟨B, hB⟩ := (hu.tendsto_integral_norm_radialDeriv_sq_add hrad hs).isBoundedUnder_le
  obtain ⟨T, hT⟩ := eventually_atTop.1 hB
  obtain ⟨C, hC⟩ := hu.exists_bound_integral_norm_sq_Icc hs (max T 0)
  refine ⟨max C (B / k ^ 2), fun r hr ↦ ?_⟩
  rcases le_or_gt r (max T 0) with ht | ht
  · exact (hC r ⟨hr, ht⟩).trans (le_max_left _ _)
  refine le_max_of_le_right ((le_div_iff₀ (sq_pos_of_ne_zero hk)).2 ?_)
  rw [mul_comm, ← integral_const_mul]
  refine le_trans ?_ (hT r ((le_max_left _ _).trans ht.le))
  dsimp only
  rw [boundaryMeasure_ball _ ((le_max_right _ _).trans_lt ht).ne']
  have hr' := hs.trans_le hr
  have ha := (hu.continuousOn_sphere_radialDeriv hr').norm.pow 2
  have hb := (hu.continuousOn_sphere hr').norm.pow 2
  have ia := ha.integrableOn_sphere_euclideanHausdorffMeasure
  have ib := hb.integrableOn_sphere_euclideanHausdorffMeasure.const_mul (k ^ 2)
  exact integral_mono ib (ia.add ib) fun x ↦ le_add_of_nonneg_left (sq_nonneg _)

/-- The error in replacing the imaginary flux by `k ∫ |u|²` is bounded by the
product of the surface `L²` norms of the field and the Sommerfeld residual. -/
private theorem IsHelmholtzOn.sq_im_integral_sub_le
    (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖}) (hr : R₀ < r) :
    ((∫ x, conj (u x) * fderiv ℝ u x (‖x‖⁻¹ • x) ∂boundaryMeasure (ball 0 r)).im -
        k * ∫ x, ‖u x‖ ^ 2 ∂boundaryMeasure (ball 0 r)) ^ 2 ≤
      (∫ x, ‖u x‖ ^ 2 ∂boundaryMeasure (ball 0 r)) *
        ∫ x, ‖fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * k * u x‖ ^ 2
          ∂boundaryMeasure (ball 0 r) := by
  rcases le_or_gt r 0 with hr₀ | hr₀
  · simp [boundaryMeasure_ball_of_nonpos _ hr₀]
  rw [boundaryMeasure_ball _ hr₀.ne']
  let v := fun x ↦ fderiv ℝ u x (‖x‖⁻¹ • x)
  let w := fun x ↦ v x - Complex.I * k * u x
  let μ := (μHE[finrank ℝ V - 1] : Measure V).restrict (sphere 0 r)
  have ha := hu.continuousOn_sphere hr
  have hb := hu.continuousOn_sphere_radialDeriv hr
  have hw : ContinuousOn w (sphere 0 r) := hb.sub (continuousOn_const.mul ha)
  have hi : Integrable (fun x ↦ conj (u x) * v x) μ :=
    (ha.conj.mul hb).integrableOn_sphere_euclideanHausdorffMeasure
  have hj : Integrable (fun x ↦ ‖u x‖ ^ 2) μ :=
    (ha.norm.pow 2).integrableOn_sphere_euclideanHausdorffMeasure
  have hu₂ : MemLp u 2 μ := (memLp_two_iff_integrable_sq_norm
    ha.integrableOn_sphere_euclideanHausdorffMeasure.aestronglyMeasurable).2 hj
  have hw₂ : MemLp w 2 μ := (memLp_two_iff_integrable_sq_norm
    hw.integrableOn_sphere_euclideanHausdorffMeasure.aestronglyMeasurable).2
      (hw.norm.pow 2).integrableOn_sphere_euclideanHausdorffMeasure
  have he : (∫ x, conj (u x) * v x ∂μ).im - k * (∫ x, ‖u x‖ ^ 2 ∂μ) =
      (∫ x, conj (u x) * w x ∂μ).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi, ← integral_const_mul,
      ← integral_sub (Complex.imCLM.integrable_comp hi) (hj.const_mul _),
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm
        (φ := fun x ↦ conj (u x) * w x)
        (ha.conj.mul hw).integrableOn_sphere_euclideanHausdorffMeasure]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [w, Complex.imCLM_apply, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [he, ← sq_abs]
  refine le_trans (pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans
    (norm_integral_le_integral_norm _)) 2) ?_
  simp only [norm_mul, Complex.norm_conj]
  exact sq_integral_mul_le_integral_sq_mul_integral_sq hu₂.norm hw₂.norm

/-- **The limiting mean square.** At nonzero wave number the surface integral of
`|u|²` tends to the imaginary flux through any exterior sphere divided by `k`.
In particular, zero flux gives the vanishing mean square in Rellich's lemma. -/
theorem IsHelmholtzOn.tendsto_integral_norm_sq
    (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖}) (hrad : IsRadiating k u)
    (hk : k ≠ 0) (hs : R₀ < s) :
    Tendsto (fun r ↦ ∫ x, ‖u x‖ ^ 2 ∂boundaryMeasure (ball 0 r)) atTop
      (𝓝 ((∫ x, conj (u x) * fderiv ℝ u x (‖x‖⁻¹ • x) ∂boundaryMeasure (ball 0 s)).im / k)) := by
  let F := (∫ x, conj (u x) * fderiv ℝ u x (‖x‖⁻¹ • x) ∂boundaryMeasure (ball 0 s)).im
  obtain ⟨C, hC⟩ := hu.exists_bound_integral_norm_sq hrad hk hs
  have ht : Tendsto (fun r ↦ F - k * (∫ x, ‖u x‖ ^ 2 ∂boundaryMeasure (ball 0 r)))
      atTop (𝓝 0) := by
    have h := hrad.tendsto_integral_norm_radialDeriv_sub_sq.const_mul C
    rw [mul_zero] at h
    refine Real.tendsto_sq_nhds_zero_iff.mp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
        (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop s] with r hr
    dsimp only [F]
    rw [hu.im_integral_conj_mul_radialDeriv_eq hs (hs.trans_le hr)]
    exact (hu.sq_im_integral_sub_le (hs.trans_le hr)).trans
      (mul_le_mul_of_nonneg_right (hC r hr) (integral_nonneg fun _ ↦ sq_nonneg _))
  have ht' := (ht.const_sub F).div_const k
  rw [sub_zero] at ht'
  exact ht'.congr fun r ↦ by rw [sub_sub_cancel, mul_div_cancel_left₀ _ hk]

end TauCeti
