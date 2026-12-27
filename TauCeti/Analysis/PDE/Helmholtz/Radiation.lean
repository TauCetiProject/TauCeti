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
import TauCeti.Analysis.InnerProductSpace.Laplacian.GreenShell
import TauCeti.Analysis.Normed.Group.BallSphere
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# The Sommerfeld condition and mean square on spheres

For two complex solutions `u`, `v` of the Helmholtz equation outside a ball, the flux
`∫ (u ∂ᵣv - v ∂ᵣu)` through a concentric sphere is independent of its radius: this is Green's
second identity on a shell, whose volume term `u Δv - v Δu` vanishes. Since the wave number is
real, `conj u` is a solution too, and the pair `conj u`, `u` shows that the imaginary part of the
flux `∫ conj(u) ∂ᵣu` is independent of the radius.

The Sommerfeld condition makes the sphere integral of `|∂ᵣu - iku|²` tend to zero. The
conserved flux therefore controls the sphere integrals of both `|∂ᵣu|²` and `k²|u|²`. This
bound is used to discard the outer sphere in Green's representation of a radiating field.

The main results for `IsHelmholtzOn` are `IsHelmholtzOn.im_integral_conj_mul_radialDeriv_eq`
and, under `IsRadiating`, `IsHelmholtzOn.exists_bound_integral_norm_sq` and
`IsHelmholtzOn.tendsto_integral_norm_sq`. The last identifies the limiting surface integral
of `|u|²` with the conserved imaginary flux divided by the nonzero wave number. For two radiating
solutions the flux `∫ (u ∂ᵣv - v ∂ᵣu)` is conserved
(`IsHelmholtzOn.integral_mul_radialDeriv_sub_mul_radialDeriv_eq`) and tends to zero, so it
vanishes (`IsHelmholtzOn.integral_mul_radialDeriv_sub_mul_radialDeriv_eq_zero`).

## References

* D. Colton and R. Kress, *Inverse Acoustic and Electromagnetic Scattering Theory*,
  4th ed., Springer, 2019, Chapter 2, in particular the proof of Theorem 2.5.
-/

public section

open MeasureTheory Metric Module Filter Topology Asymptotics
open scoped Laplacian ComplexConjugate

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V]
variable {k R₀ r s : ℝ} {u v : V → ℂ}

section

variable [NormedSpace ℝ V]

/-- The **Sommerfeld radiation condition** for the time dependence `exp(-ikt)`.
In finite dimension `d ≥ 1` the residual `∂ᵣu - iku` is `o(|x|^(-(d-1)/2))`
uniformly in direction. -/
def IsRadiating (k : ℝ) (u : V → ℂ) : Prop :=
  Tendsto (fun x ↦ (‖x‖ ^ (((finrank ℝ V - 1 : ℕ) : ℝ) / 2) : ℝ) •
    (fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * k * u x)) (cocompact V) (𝓝 0)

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

end

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] in
/-- The flux `∫ (u ∂ᵣv - v ∂ᵣu)` against the surface measure on the sphere of radius `max r 0`
is the flux against `boundaryMeasure (ball 0 r)`. At a nonpositive radius both vanish: the
boundary measure is zero, and the radial derivative at the origin is zero. -/
private theorem setIntegral_sphere_max_mul_radialDeriv_sub (u v : V → ℂ) (r : ℝ) :
    ∫ x in sphere (0 : V) (max r 0), (u x * fderiv ℝ v x (‖x‖⁻¹ • x) -
        v x * fderiv ℝ u x (‖x‖⁻¹ • x)) ∂μHE[finrank ℝ V - 1] =
      ∫ x, (u x * fderiv ℝ v x (‖x‖⁻¹ • x) - v x * fderiv ℝ u x (‖x‖⁻¹ • x))
        ∂boundaryMeasure (ball 0 r) := by
  rcases le_or_gt r 0 with h | h
  · rw [boundaryMeasure_ball_of_nonpos _ h, integral_zero_measure, max_eq_right h, sphere_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [Set.mem_singleton_iff.1 hx]
  · rw [boundaryMeasure_ball _ h.ne', max_eq_left h.le]

/-- **Conservation of the flux of two solutions.** For two solutions `u`, `v` outside a ball, the
flux `∫ (u ∂ᵣv - v ∂ᵣu)` is the same through any two exterior spheres. This is Green's second
identity on the shell between them, whose volume term `u Δv - v Δu` vanishes. No radiation
condition is needed. -/
theorem IsHelmholtzOn.integral_mul_radialDeriv_sub_mul_radialDeriv_eq
    (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖}) (hv : IsHelmholtzOn k v {x | R₀ < ‖x‖})
    (hr : R₀ < r) (hs : R₀ < s) :
    ∫ x, (u x * fderiv ℝ v x (‖x‖⁻¹ • x) - v x * fderiv ℝ u x (‖x‖⁻¹ • x))
        ∂boundaryMeasure (ball 0 r) =
      ∫ x, (u x * fderiv ℝ v x (‖x‖⁻¹ • x) - v x * fderiv ℝ u x (‖x‖⁻¹ • x))
        ∂boundaryMeasure (ball 0 s) := by
  wlog hrs : r ≤ s generalizing r s
  · exact (this hs hr (le_of_not_ge hrs)).symm
  have h {x : V} (hx : x ∉ ball (0 : V) (max r 0)) : R₀ < ‖x‖ :=
    (hr.trans_le (le_max_left _ _)).trans_le (not_lt.1 (mt mem_ball_zero_iff.2 hx))
  have hU : IsOpen {x : V | R₀ < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have he := setIntegral_ball_sdiff_closedBall_mul_laplacian_sub_mul_laplacian (c := (0 : V))
    (u := u) (w := v) (le_max_right r 0) (max_le_max hrs le_rfl)
    (fun _ hx ↦ hu.contDiffAt hU (h hx.2)) fun _ hx ↦ hv.contDiffAt hU (h hx.2)
  rw [setIntegral_eq_zero_of_forall_eq_zero
    fun x (hx : x ∈ ball (0 : V) (max s 0) \ closedBall 0 (max r 0)) ↦ by
      have hx' := h fun hy ↦ hx.2 (ball_subset_closedBall hy)
      rw [hu.laplacian x hx', hv.laplacian x hx']
      ring] at he
  simp only [sub_zero] at he
  rw [← setIntegral_sphere_max_mul_radialDeriv_sub, ← setIntegral_sphere_max_mul_radialDeriv_sub]
  exact (sub_eq_zero.1 he.symm).symm

/-- The flux of Green's second identity for `conj u` and `u` is `2i` times the imaginary flux of
`u`. Both vanish at a nonpositive radius, where the boundary measure is zero. -/
private theorem IsHelmholtzOn.integral_conj_mul_radialDeriv_sub_eq
    (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖}) (hr : R₀ < r) :
    ∫ x, ((Complex.conjCLE ∘ u) x * fderiv ℝ u x (‖x‖⁻¹ • x) -
        u x * fderiv ℝ (Complex.conjCLE ∘ u) x (‖x‖⁻¹ • x)) ∂boundaryMeasure (ball 0 r) =
      (2 * (∫ x, conj (u x) * fderiv ℝ u x (‖x‖⁻¹ • x) ∂boundaryMeasure (ball 0 r)).im : ℝ) *
        Complex.I := by
  rcases le_or_gt r 0 with h | h
  · simp [boundaryMeasure_ball_of_nonpos _ h]
  rw [← Complex.sub_conj, ← integral_conj, boundaryMeasure_ball _ h.ne']
  have hc : ContinuousOn (fun x ↦ conj (u x) * fderiv ℝ u x (‖x‖⁻¹ • x)) (sphere 0 r) :=
    (hu.continuousOn_sphere hr).conj.mul (hu.continuousOn_sphere_radialDeriv hr)
  rw [← integral_sub hc.integrableOn_sphere_euclideanHausdorffMeasure
    hc.conj.integrableOn_sphere_euclideanHausdorffMeasure]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  beta_reduce
  rw [Complex.conjCLE.comp_fderiv]
  simp

/-- **Conservation of imaginary flux.** For a solution outside a ball, the imaginary
part of the integral of `conj(u) ∂ᵣu` is the same on any two exterior spheres. No radiation
condition is needed. -/
theorem IsHelmholtzOn.im_integral_conj_mul_radialDeriv_eq
    (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖}) (hr : R₀ < r) (hs : R₀ < s) :
    (∫ x, conj (u x) * fderiv ℝ u x (‖x‖⁻¹ • x) ∂boundaryMeasure (ball 0 r)).im =
      (∫ x, conj (u x) * fderiv ℝ u x (‖x‖⁻¹ • x) ∂boundaryMeasure (ball 0 s)).im := by
  -- `conj u` is a solution too, since the wave number is real.
  have hc : IsHelmholtzOn k (Complex.conjCLE ∘ u) {x | R₀ < ‖x‖} :=
    ⟨Complex.conjCLE.contDiff.comp_contDiffOn hu.contDiffOn, fun x hx ↦ by
      rw [InnerProductSpace.laplacian_CLE_comp_left]
      simp [hu.laplacian x hx]⟩
  have he := hc.integral_mul_radialDeriv_sub_mul_radialDeriv_eq hu hr hs
  rw [hu.integral_conj_mul_radialDeriv_sub_eq hr, hu.integral_conj_mul_radialDeriv_sub_eq hs,
    mul_left_inj' Complex.I_ne_zero, Complex.ofReal_inj] at he
  linarith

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
    simp only [f, d, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      mul_pow, Real.rpow_div_two_sq (norm_nonneg x), Real.rpow_neg (norm_nonneg _),
      div_inv_eq_mul, mul_comm]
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

/-- **Bounded mean square on exterior spheres.** For a radiating solution at nonzero
wave number the surface integrals of `|u|²` are uniformly bounded for all radii above
any fixed exterior radius. -/
theorem IsHelmholtzOn.exists_bound_integral_norm_sq
    (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖}) (hrad : IsRadiating k u)
    (hk : k ≠ 0) (hs : R₀ < s) :
    ∃ C : ℝ, ∀ r ≥ s, (∫ x, ‖u x‖ ^ 2 ∂boundaryMeasure (ball 0 r)) ≤ C := by
  obtain ⟨B, hB⟩ := (hu.tendsto_integral_norm_radialDeriv_sq_add hrad hs).isBoundedUnder_le
  obtain ⟨T, hT⟩ := eventually_atTop.1 hB
  have hc : ContinuousOn (fun x ↦ ‖u x‖ ^ 2) (closedBall 0 (max T 0) \ ball 0 s) :=
    (hu.contDiffOn.continuousOn.norm.pow 2).mono fun x hx ↦
      hs.trans_le (not_lt.1 (mt mem_ball_zero_iff.2 hx.2))
  obtain ⟨C, hC₀, hC⟩ := hc.exists_bound_norm_setIntegral_sphere
  refine ⟨max C (B / k ^ 2), fun r hr ↦ ?_⟩
  rcases le_or_gt r (max T 0) with ht | ht
  · refine le_max_of_le_left ?_
    rcases le_or_gt r 0 with h | h
    · rwa [boundaryMeasure_ball_of_nonpos _ h, integral_zero_measure]
    rw [boundaryMeasure_ball _ h.ne']
    exact (le_abs_self _).trans (hC r ⟨hr, ht⟩)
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

/-- **The limiting mean square.** For a radiating Helmholtz solution at nonzero wave number
`k`, the surface integral of `|u|²` tends to the imaginary flux through any exterior sphere
divided by `k`.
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

/-- Against a radiating solution at nonzero wave number, whose mean square on spheres is bounded,
the integral of the Sommerfeld residual of a second radiating field tends to zero. -/
private theorem IsHelmholtzOn.tendsto_integral_mul_radialDeriv_sub
    (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖}) (hur : IsRadiating k u) (hk : k ≠ 0)
    (hv : IsHelmholtzOn k v {x | R₀ < ‖x‖}) (hvr : IsRadiating k v) :
    Tendsto (fun r ↦ ∫ x, u x * (fderiv ℝ v x (‖x‖⁻¹ • x) - Complex.I * k * v x)
      ∂boundaryMeasure (ball 0 r)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hu.exists_bound_integral_norm_sq hur hk (lt_add_one R₀)
  have h := hvr.tendsto_integral_norm_radialDeriv_sub_sq.const_mul C
  rw [mul_zero] at h
  refine tendsto_zero_iff_norm_tendsto_zero.2 (Real.tendsto_sq_nhds_zero_iff.1
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_))
  filter_upwards [eventually_ge_atTop (max (R₀ + 1) 1)] with r hr
  have hr₁ : R₀ + 1 ≤ r := (le_max_left _ _).trans hr
  have hr' : R₀ < r := (lt_add_one R₀).trans_le hr₁
  have hCr := hC r hr₁
  rw [boundaryMeasure_ball _ (one_pos.trans_le ((le_max_right _ _).trans hr)).ne'] at hCr ⊢
  have ha := hu.continuousOn_sphere hr'
  have hw : ContinuousOn (fun x ↦ fderiv ℝ v x (‖x‖⁻¹ • x) - Complex.I * k * v x)
      (sphere 0 r) :=
    (hv.continuousOn_sphere_radialDeriv hr').sub
      (continuousOn_const.mul (hv.continuousOn_sphere hr'))
  have hu₂ := ((memLp_two_iff_integrable_sq_norm
    ha.integrableOn_sphere_euclideanHausdorffMeasure.aestronglyMeasurable).2
      (ha.norm.pow 2).integrableOn_sphere_euclideanHausdorffMeasure).norm
  have hw₂ := ((memLp_two_iff_integrable_sq_norm
    hw.integrableOn_sphere_euclideanHausdorffMeasure.aestronglyMeasurable).2
      (hw.norm.pow 2).integrableOn_sphere_euclideanHausdorffMeasure).norm
  calc ‖∫ x in sphere 0 r, u x * (fderiv ℝ v x (‖x‖⁻¹ • x) - Complex.I * k * v x)
          ∂μHE[finrank ℝ V - 1]‖ ^ 2
      ≤ (∫ x in sphere 0 r, ‖u x‖ * ‖fderiv ℝ v x (‖x‖⁻¹ • x) - Complex.I * k * v x‖
          ∂μHE[finrank ℝ V - 1]) ^ 2 := by
        gcongr
        exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul])
    _ ≤ (∫ x in sphere 0 r, ‖u x‖ ^ 2 ∂μHE[finrank ℝ V - 1]) *
        ∫ x in sphere 0 r, ‖fderiv ℝ v x (‖x‖⁻¹ • x) - Complex.I * k * v x‖ ^ 2
          ∂μHE[finrank ℝ V - 1] := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        sq_integral_mul_le_integral_sq_mul_integral_sq hu₂ hw₂
    _ ≤ _ :=       mul_le_mul_of_nonneg_right hCr (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **The flux of two radiating solutions vanishes.** For two radiating solutions `u`, `v` outside
a ball at nonzero wave number, `∫ (u ∂ᵣv - v ∂ᵣu) = 0` on every exterior sphere: the flux does not
depend on the radius, and the Sommerfeld condition makes it tend to zero. -/
theorem IsHelmholtzOn.integral_mul_radialDeriv_sub_mul_radialDeriv_eq_zero
    (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖}) (hv : IsHelmholtzOn k v {x | R₀ < ‖x‖})
    (hur : IsRadiating k u) (hvr : IsRadiating k v) (hk : k ≠ 0) (hr : R₀ < r) :
    ∫ x, (u x * fderiv ℝ v x (‖x‖⁻¹ • x) - v x * fderiv ℝ u x (‖x‖⁻¹ • x))
      ∂boundaryMeasure (ball 0 r) = 0 := by
  have ht := (hu.tendsto_integral_mul_radialDeriv_sub hur hk hv hvr).sub
    (hv.tendsto_integral_mul_radialDeriv_sub hvr hk hu hur)
  rw [sub_zero] at ht
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
  filter_upwards [eventually_gt_atTop (max R₀ 0)] with s hs
  have hs₀ : R₀ < s := (le_max_left _ _).trans_lt hs
  have hint {f : V → ℂ} (hf : ContinuousOn f (sphere 0 s)) :
      Integrable f (boundaryMeasure (ball 0 s)) := by
    rw [boundaryMeasure_ball _ ((le_max_right _ _).trans_lt hs).ne']
    exact hf.integrableOn_sphere_euclideanHausdorffMeasure
  have hi {u v : V → ℂ} (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖})
      (hv : IsHelmholtzOn k v {x | R₀ < ‖x‖}) :
      Integrable (fun x ↦ u x * (fderiv ℝ v x (‖x‖⁻¹ • x) - Complex.I * k * v x))
        (boundaryMeasure (ball 0 s)) :=
    hint ((hu.continuousOn_sphere hs₀).mul ((hv.continuousOn_sphere_radialDeriv hs₀).sub
      (continuousOn_const.mul (hv.continuousOn_sphere hs₀))))
  rw [hu.integral_mul_radialDeriv_sub_mul_radialDeriv_eq hv hr hs₀,
    ← integral_sub (hi hu hv) (hi hv hu)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

end TauCeti
