/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Boundary.Convergence
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Boundary.Decay
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.EvenReflection
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Liouville

/-!
# Finite-energy pseudoholomorphic half-planes with isotropic boundary, and no bubbling

Let `(V, ω)` be a symplectic vector space whose inner product is a compatible metric
`⟪v, w⟫ = ω(v, J₀ w)`, let `L ⊆ V` be a subspace on which `ω` vanishes, and let
`J : V → (V →L[ℝ] V)` be uniformly tamed by `ω`, with taming constant `c > 0`, and uniformly
bounded, `‖J(u)‖ ≤ M`, along the image of a curve `u` on the closed upper half-plane
`{0 ≤ im z}` solving the Cauchy--Riemann equation `∂ₜu = J(u) ∂ₛu` and mapping the real axis into
`L`. Derivatives are taken within the closed upper half-plane, and the energy is the
real-direction energy `∫ ‖∂ₛu‖²`. About a point `x₀` of the real axis, the energy `E(r)` of the
half-disc of radius `r` obeys the power law `E(r) ≤ E(b) (r / b)^α`, with exponent
`α = 2c / (1 + M)²`, for `r ≤ b`
(`TauCeti.SymplecticForm.integral_norm_fderivWithin_one_sq_inter_ball_le_rpow`), with no extension
of `u` across `x₀` needed. This file draws the two consequences of this power law for Gromov
compactness up to the boundary; they are the boundary counterparts of
`TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Liouville`.

* **Liouville theorem.** If `u` has finite energy on the closed upper half-plane punctured at a
  point `x₀` of the real axis, then letting `b → ∞` in the power law gives `E(r) = 0` for every
  `r`, so `du = 0` off `x₀` and `u` is constant there
  (`TauCeti.SymplecticForm.apply_eq_apply_of_integrableOn`). Since the hypotheses are only
  asked off `x₀`, this covers half-planes regular at every boundary point as well. The closed
  half-plane punctured at the origin is the strip `ℝ × [0, π]` through `z ↦ e^z`, and a conformal
  change of variables `φ` changes the energy by at most the factor `(1 + M)²`, since
  `‖du(φ')‖ ≤ (1 + M) |φ'| ‖∂ₛu‖`, so finite energy is preserved. After this change of variables,
  which is not carried out here, the theorem says that a finite-energy pseudoholomorphic strip
  with both boundary lines in the same isotropic subspace is constant.
* **No bubbling up to the boundary.** If `ω` tames `J` uniformly on a set `K` on which
  `‖J‖ ≤ M`, the power law makes the energy of small half-discs about points of the real axis
  uniformly small among curves with image in `K`, boundary in `L` and bounded energy, as the
  interior power law does for small discs:
  `TauCeti.SymplecticForm.exists_pos_lt_forall_setIntegral_norm_fderivWithin_one_sq_inter_ball_lt`.
  For a sequence of such curves on `{0 ≤ im z} ∩ U`, `U` open, no energy therefore concentrates
  at any point, on the real axis or off it, and the compactness theorem
  `TauCeti.exists_pos_forall_tendstoLocallyUniformlyOn_setOfPred_le_im_inter_subseq_off_finset`
  holds with no bubbling points: a subsequence converges locally uniformly on all of
  `{0 ≤ im z} ∩ U`, with derivatives bounded on its compact subsets and boundary values of the
  limit in `L`
  (`TauCeti.SymplecticForm.exists_tendstoLocallyUniformlyOn_setOfPred_le_im_inter_subseq`).

A boundary bubble of a sequence of discs or strips with Lagrangian boundary conditions is a
finite-energy pseudoholomorphic half-plane, with boundary on the Lagrangian, obtained by rescaling
at a bubbling point on the boundary. In a symplectic vector space with a linear isotropic boundary
condition the Liouville theorem shows that every such bubble is constant, which is the exactness
argument excluding disc bubbles; the compactness theorem shows that in this setting no bubbling
point arises at all.

## Main results

* `TauCeti.SymplecticForm.fderivWithin_eq_zero_of_integrableOn`: a finite-energy pseudoholomorphic
  half-plane with isotropic boundary, punctured at a boundary point, has vanishing derivative.
* `TauCeti.SymplecticForm.apply_eq_apply_of_integrableOn`: such maps are constant off the
  puncture.
* `TauCeti.SymplecticForm.exists_pos_lt_forall_setIntegral_norm_fderivWithin_one_sq_inter_ball_lt`:
  energy does not concentrate at points of the boundary.
* `TauCeti.SymplecticForm.exists_tendstoLocallyUniformlyOn_setOfPred_le_im_inter_subseq`: Gromov
  compactness up to an isotropic boundary without bubbling points.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.5 (energy decay at a boundary puncture) and
  Section 4.6 (the bubbling points of a sequence of curves, including those on the boundary).
-/

public section

namespace TauCeti.SymplecticForm

open Complex Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
  {u : ℂ → V} {J : V → V →L[ℝ] V} {L : Submodule ℝ V} {x₀ : ℂ} {c M : ℝ}

section Liouville

/-- **Finite-energy half-planes have no energy on half-discs about the puncture.** If a
finite-energy solution of `∂ₜu = J(u) ∂ₛu` on the closed upper half-plane punctured at a point
`x₀` of the real axis, with boundary in an isotropic subspace, is uniformly tamed by `ω`, then its
energy vanishes on every half-disc about `x₀`: letting the outer radius `b` tend to infinity in the
power law `E(r) ≤ E(b) (r / b)^α` bounds `E(r)` by a multiple of `b^(-α) → 0`. -/
private theorem setIntegral_norm_fderivWithin_one_sq_inter_ball_eq_zero
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hx₀ : x₀.im = 0) (hc : 0 < c)
    (hu : ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} \ {x₀}))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} \ {x₀},
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} \ {x₀}, ∀ v : V, c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im} \ {x₀}, ‖J (u z)‖ ≤ M)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0) (huL : ∀ z ≠ x₀, z.im = 0 → u z ∈ L)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      {z | 0 ≤ z.im})
    (r : ℝ) :
    ∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2 = 0 := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  have hHm : MeasurableSet H := measurableSet_le measurable_const continuous_im.measurable
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hJ (x₀ + I) ⟨by simp [H, hx₀], by simp⟩)
  set α := 2 * c / (1 + M) ^ 2
  have hα : 0 < α := by positivity
  set E := ∫ z in H, ‖fderivWithin ℝ u H z 1‖ ^ 2
  have hbound : ∀ b, r ≤ b →
      ∫ z in H ∩ ball x₀ r, ‖fderivWithin ℝ u H z 1‖ ^ 2 ≤ E * (r / b) ^ α := by
    intro b hb
    have hsub : H ∩ (ball x₀ (b + 1) \ {x₀}) ⊆ H \ {x₀} := fun z hz ↦ ⟨hz.1, hz.2.2⟩
    refine (ω.integral_norm_fderivWithin_one_sq_inter_ball_le_rpow hg hx₀ (R := b + 1)
      (hu.mono hsub) (fun z hz ↦ hCR z (hsub hz)) (fun z hz ↦ htame z (hsub hz))
      (fun z hz ↦ hJ z (hsub hz)) hLω (fun z hz ↦ huL z hz.2)
      (henergy.mono_set inter_subset_left) hr hb (by linarith)).trans
      (mul_le_mul_of_nonneg_right (setIntegral_mono_set henergy
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall inter_subset_left))
        (Real.rpow_nonneg (div_nonneg hr.le (hr.le.trans hb)) _))
  -- `E (r / b)^α = E r^α b^(-α)` tends to zero as `b → ∞`.
  have hlim : Tendsto (fun b : ℝ ↦ E * (r / b) ^ α) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hα).const_mul (r ^ α)).const_mul E
    rw [mul_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    rw [Real.div_rpow hr.le hb.le, Real.rpow_neg hb.le, div_eq_mul_inv]
  exact le_antisymm (ge_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop r] with b hb using hbound b hb))
    (setIntegral_nonneg (hHm.inter measurableSet_ball) fun _ _ ↦ sq_nonneg _)

/-- **A finite-energy pseudoholomorphic half-plane with isotropic boundary has vanishing
derivative.** Let `u` be a solution of `∂ₜu = J(u) ∂ₛu` on the closed upper half-plane punctured
at a point `x₀` of the real axis, `C²` up to the real axis, mapping the real axis into a subspace
`L` on which `ω` vanishes, uniformly tamed by `ω` with `‖J(u)‖ ≤ M`, and of finite energy. Then
`du = 0` away from `x₀`. Derivatives are taken within the closed upper half-plane. -/
theorem fderivWithin_eq_zero_of_integrableOn
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hx₀ : x₀.im = 0) (hc : 0 < c)
    (hu : ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} \ {x₀}))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} \ {x₀},
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} \ {x₀}, ∀ v : V, c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im} \ {x₀}, ‖J (u z)‖ ≤ M)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0) (huL : ∀ z ≠ x₀, z.im = 0 → u z ∈ L)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      {z | 0 ≤ z.im})
    {z : ℂ} (hz : z ∈ {z : ℂ | 0 ≤ z.im} \ {x₀}) : fderivWithin ℝ u {z | 0 ≤ z.im} z = 0 := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  -- The energy density vanishes almost everywhere on a half-disc about `x₀` containing `z`, and
  -- it is continuous off `x₀` up to the real axis, so it vanishes at `z`.
  set Ω : Set ℂ := ball x₀ (‖z - x₀‖ + 1) \ {x₀}
  have hΩ : IsOpen Ω := isOpen_ball.sdiff isClosed_singleton
  have hzΩ : z ∈ Ω ∩ H := ⟨⟨by simp [dist_eq_norm], hz.2⟩, hz.1⟩
  have hsub : Ω ∩ H ⊆ H ∩ ball x₀ (‖z - x₀‖ + 1) := fun y hy ↦ ⟨hy.2, hy.1.1⟩
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (henergy.mono_set inter_subset_left)).1
    (setIntegral_norm_fderivWithin_one_sq_inter_ball_eq_zero hg hx₀ hc hu hCR htame hJ hLω huL
      henergy (‖z - x₀‖ + 1))
  have hΩH : Ω ∩ H ⊆ H ∩ {x₀}ᶜ := fun y hy ↦ ⟨hy.2, hy.1.2⟩
  have hcont : ContinuousOn (fun y ↦ ‖fderivWithin ℝ u H y 1‖ ^ 2) (Ω ∩ H) :=
    (((continuousOn_fderivWithin_setOfPred_le_im_inter isOpen_compl_singleton
      (by rwa [← sdiff_eq]) one_le_two).clm_apply continuousOn_const).norm.pow 2).mono hΩH
  have h1 : fderivWithin ℝ u H z 1 = 0 := by
    simpa using Measure.eqOn_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub hae) hcont
      continuousOn_const (subset_closure_interior_inter_setOf_im_nonneg hΩ) hzΩ
  exact (ContinuousLinearMap.eq_zero_iff_apply_one_eq_zero_of_apply_I_eq (hCR z hz)).2 h1

/-- **Liouville theorem for finite-energy pseudoholomorphic half-planes with isotropic
boundary.** A solution of `∂ₜu = J(u) ∂ₛu` on the closed upper half-plane punctured at a point
`x₀` of the real axis, `C²` up to the real axis, mapping the real axis into a subspace `L` on which
`ω` vanishes, uniformly tamed by `ω` with `‖J(u)‖ ≤ M`, and of finite energy, is constant off
`x₀`. Derivatives are taken within the closed upper half-plane. The half-plane punctured at the
origin is the strip `ℝ × [0, π]` through `z ↦ e^z`, and a conformal change of variables preserves
finite energy, changing it by at most the factor `(1 + M)²`, so after that change of variables,
which is not carried out here, this is the corresponding statement for finite-energy
pseudoholomorphic strips with both boundary lines in `L`. -/
theorem apply_eq_apply_of_integrableOn
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hx₀ : x₀.im = 0) (hc : 0 < c)
    (hu : ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} \ {x₀}))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} \ {x₀},
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} \ {x₀}, ∀ v : V, c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im} \ {x₀}, ‖J (u z)‖ ≤ M)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0) (huL : ∀ z ≠ x₀, z.im = 0 → u z ∈ L)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      {z | 0 ≤ z.im})
    {z w : ℂ} (hz : z ∈ {z : ℂ | 0 ≤ z.im} \ {x₀}) (hw : w ∈ {z : ℂ | 0 ≤ z.im} \ {x₀}) :
    u z = u w := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  set O : Set ℂ := {z | 0 < z.im}
  have hOopen : IsOpen O := isOpen_lt continuous_const continuous_im
  have hOH : O ⊆ H \ {x₀} := fun y (hy : 0 < y.im) ↦
    ⟨hy.le, fun h ↦ hy.ne' (by rw [mem_singleton_iff.1 h, hx₀])⟩
  -- On the open upper half-plane, where derivatives within `H` are ordinary derivatives, `u` is
  -- constant.
  have hO : ∀ y ∈ O, u y = u (x₀ + I) := by
    intro y hy
    refine (convex_halfSpace_im_gt 0).is_const_of_fderivWithin_eq_zero
      ((hu.differentiableOn two_ne_zero).mono hOH) (fun p hp ↦ ?_) hy (by simp [hx₀])
    rw [fderivWithin_of_isOpen hOopen hp,
      ← fderivWithin_of_mem_nhds (mem_of_superset (hOopen.mem_nhds hp) fun _ h ↦ (hOH h).1)]
    exact fderivWithin_eq_zero_of_integrableOn hg hx₀ hc hu hCR htame hJ hLω huL henergy (hOH hp)
  -- Every point of `H` off `x₀` is a limit of points of `O`, at which `u` is continuous within `O`.
  have hext : ∀ y ∈ H \ {x₀}, u y = u (x₀ + I) := by
    intro y hy
    have hcl : y ∈ closure O := by rw [closure_setOfPred_lt_im]; exact hy.1
    have himg : u '' O ⊆ {u (x₀ + I)} := by
      rintro _ ⟨p, hp, rfl⟩
      exact hO p hp
    simpa using closure_mono himg (((hu.continuousOn y hy).mono hOH).mem_closure_image hcl)
  rw [hext z hz, hext w hw]

end Liouville

section NoBubbling

variable {W K : Set V}

/-- **No energy concentration at the boundary.** Let `ω` tame `J` with constant `c > 0` on a set
`K` on which `‖J‖ ≤ M`, and let `L` be a subspace on which `ω` vanishes. For every radius `ρ > 0`,
energy bound `E` and threshold `δ > 0` there is a radius `0 < r < ρ` such that every `C²` solution
of `∂ₜu = J(u) ∂ₛu` on a half-disc `{0 ≤ im z} ∩ B_ρ(x₀)` about a point `x₀` of the real axis,
mapping the real axis into `L` and the half-disc into `K`, with energy at most `E` on it, has energy
less than `δ` on `{0 ≤ im z} ∩ B_r(x₀)`. Derivatives are taken within the closed upper
half-plane. -/
theorem exists_pos_lt_forall_setIntegral_norm_fderivWithin_one_sq_inter_ball_lt
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hM : ∀ x ∈ K, ‖J x‖ ≤ M) (hc : 0 < c)
    (htame : ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J x v)) (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0)
    {ρ : ℝ} (hρ : 0 < ρ) (E : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r, 0 < r ∧ r < ρ ∧ ∀ ⦃u : ℂ → V⦄ ⦃x₀ : ℂ⦄, x₀.im = 0 →
      ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} ∩ ball x₀ ρ) →
      (∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x₀ ρ,
        fderivWithin ℝ u {z | 0 ≤ z.im} y I = J (u y) (fderivWithin ℝ u {z | 0 ≤ z.im} y 1)) →
      (∀ y ∈ ball x₀ ρ, y.im = 0 → u y ∈ L) → MapsTo u ({z | 0 ≤ z.im} ∩ ball x₀ ρ) K →
      IntegrableOn (fun y ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2)
        ({z | 0 ≤ z.im} ∩ ball x₀ ρ) →
      ∫ y in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ ρ, ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2 ≤ E →
      ∫ y in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2 < δ := by
  have hM' : ∀ x ∈ K, ‖J x‖ ≤ max M 0 := fun x hx ↦ (hM x hx).trans (le_max_left _ _)
  set α := 2 * c / (1 + max M 0) ^ 2
  have hα : 0 < α := by positivity
  -- The power law with outer radius `ρ / 2` bounds the energy of the half-disc of radius `r` by
  -- `max E 0 (2 r / ρ)^α`, which tends to zero with `r`.
  have hlim : Tendsto (fun r : ℝ ↦ max E 0 * (r / (ρ / 2)) ^ α) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun r : ℝ ↦ max E 0 * (r / (ρ / 2)) ^ α) 0 :=
      continuousAt_const.mul ((continuousAt_id.div_const _).rpow_const (Or.inr hα.le))
    simpa [Real.zero_rpow hα.ne'] using h.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨r, hrδ, hr, hrb⟩ :=
    ((hlim.eventually (gt_mem_nhds hδ)).and (Ioc_mem_nhdsGT (half_pos hρ))).exists
  refine ⟨r, hr, hrb.trans_lt (half_lt_self hρ), fun u x₀ hx₀ hu hCR huL huK hint hE ↦ ?_⟩
  set H : Set ℂ := {z | 0 ≤ z.im}
  have hsub : H ∩ (ball x₀ ρ \ {x₀}) ⊆ H ∩ ball x₀ ρ := inter_subset_inter_right _ sdiff_subset
  have hball : ∫ y in H ∩ ball x₀ (ρ / 2), ‖fderivWithin ℝ u H y 1‖ ^ 2 ≤ max E 0 :=
    (setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (inter_subset_inter_right _
        (ball_subset_ball (half_lt_self hρ).le)))).trans (hE.trans (le_max_left _ _))
  exact ((ω.integral_norm_fderivWithin_one_sq_inter_ball_le_rpow hg hx₀ (hu.mono hsub)
    (fun y hy ↦ hCR y (hsub hy)) (fun y hy ↦ htame _ (huK (hsub hy)))
    (fun y hy ↦ hM' _ (huK (hsub hy))) hLω (fun y hy ↦ huL y hy.1) hint hr hrb
    (half_lt_self hρ)).trans (mul_le_mul_of_nonneg_right hball
      (Real.rpow_nonneg (by positivity) _))).trans_lt hrδ

/-- The energy of curves on `{0 ≤ im z} ∩ U` does not concentrate at a point `z₀ ∈ U` of the real
axis: the boundary power law on a half-disc about `z₀` inside `U` makes the energy of small discs
about `z₀` uniformly small. -/
private theorem exists_pos_forall_setIntegral_ball_inter_lt_of_im_eq_zero
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hM : ∀ x ∈ K, ‖J x‖ ≤ M) (hc : 0 < c)
    (htame : ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J x v)) (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0)
    {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hz₀0 : z₀.im = 0) (E : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ r > 0, ∀ ⦃u : ℂ → V⦄, ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} ∩ U) →
      (∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ U,
        fderivWithin ℝ u {z | 0 ≤ z.im} y I = J (u y) (fderivWithin ℝ u {z | 0 ≤ z.im} y 1)) →
      (∀ y ∈ U, y.im = 0 → u y ∈ L) → MapsTo u ({z | 0 ≤ z.im} ∩ U) K →
      IntegrableOn (fun y ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2) ({z | 0 ≤ z.im} ∩ U) →
      ∫ y in {z : ℂ | 0 ≤ z.im} ∩ U, ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2 ≤ E →
      ∫ y in ball z₀ r ∩ ({z : ℂ | 0 ≤ z.im} ∩ U),
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2 < δ := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  obtain ⟨r, hr, hrρ, hsmall⟩ :=
    exists_pos_lt_forall_setIntegral_norm_fderivWithin_one_sq_inter_ball_lt hg hM hc htame hLω
      hρ E hδ
  refine ⟨r, hr, fun u hu hCR huL huK hint hE ↦ ?_⟩
  set H : Set ℂ := {z | 0 ≤ z.im}
  have hsub : H ∩ ball z₀ ρ ⊆ H ∩ U := inter_subset_inter_right _ hρU
  -- Since `B_r(z₀) ⊆ U`, the disc of radius `r` in `H ∩ U` is the half-disc of radius `r`.
  have heq : ball z₀ r ∩ (H ∩ U) = H ∩ ball z₀ r := by
    ext y
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, hρU (ball_subset_ball hrρ.le h.2)⟩⟩
  rw [heq]
  exact hsmall hz₀0 (hu.mono hsub) (fun y hy ↦ hCR y (hsub hy)) (fun y hy ↦ huL y (hρU hy))
    (huK.mono_left hsub) (hint.mono_set hsub)
    ((setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hsub)).trans hE)

/-- The energy of curves on `{0 ≤ im z} ∩ U` does not concentrate at a point `z₀ ∈ U` off the real
axis: on a disc about `z₀` inside the open upper half-plane and `U`, derivatives within the closed
upper half-plane are ordinary derivatives, and the interior power law makes the energy of small
discs about `z₀` uniformly small. -/
private theorem exists_pos_forall_setIntegral_ball_inter_lt_of_pos_im
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hM : ∀ x ∈ K, ‖J x‖ ≤ M) (hc : 0 < c)
    (htame : ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J x v))
    {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hz₀0 : 0 < z₀.im) (E : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ r > 0, ∀ ⦃u : ℂ → V⦄, ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} ∩ U) →
      (∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ U,
        fderivWithin ℝ u {z | 0 ≤ z.im} y I = J (u y) (fderivWithin ℝ u {z | 0 ≤ z.im} y 1)) →
      MapsTo u ({z | 0 ≤ z.im} ∩ U) K →
      IntegrableOn (fun y ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2) ({z | 0 ≤ z.im} ∩ U) →
      ∫ y in {z : ℂ | 0 ≤ z.im} ∩ U, ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2 ≤ E →
      ∫ y in ball z₀ r ∩ ({z : ℂ | 0 ≤ z.im} ∩ U),
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2 < δ := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  obtain ⟨ρ₀, hρ₀, hρ₀U⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  set ρ := min ρ₀ z₀.im
  have hρ : 0 < ρ := lt_min hρ₀ hz₀0
  -- The disc `B_ρ(z₀)` lies in `U` and in the open upper half-plane, so `H` is a neighbourhood of
  -- each of its points.
  have hpos : ∀ y ∈ ball z₀ ρ, 0 < y.im := fun y hy ↦ by
    have h1 : |(y - z₀).im| ≤ ‖y - z₀‖ := abs_im_le_norm _
    have h2 : ‖y - z₀‖ < ρ := by rwa [← dist_eq_norm, ← mem_ball]
    have h3 : ρ ≤ z₀.im := min_le_right _ _
    rw [sub_im] at h1
    linarith [neg_abs_le (y.im - z₀.im)]
  have hB : ball z₀ ρ ⊆ H ∩ U := fun y hy ↦
    ⟨(hpos y hy).le, hρ₀U (ball_subset_ball (min_le_left _ _) hy)⟩
  have hHn : ∀ y ∈ ball z₀ ρ, H ∈ 𝓝 y := fun y hy ↦
    mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds (hpos y hy))
      fun _ h ↦ le_of_lt h
  obtain ⟨r, hr, hrρ, hsmall⟩ :=
    exists_pos_lt_forall_setIntegral_norm_fderiv_one_sq_ball_lt hg hM hc htame hρ E hδ
  refine ⟨r, hr, fun u hu hCR huK hint hE ↦ ?_⟩
  have hfd : EqOn (fun y ↦ ‖fderivWithin ℝ u H y 1‖ ^ 2) (fun y ↦ ‖fderiv ℝ u y 1‖ ^ 2)
      (ball z₀ ρ) := fun y hy ↦ by simp only [fderivWithin_of_mem_nhds (hHn y hy)]
  have hrB : ball z₀ r ⊆ ball z₀ ρ := ball_subset_ball hrρ.le
  rw [inter_eq_left.2 (hrB.trans hB), setIntegral_congr_fun measurableSet_ball (hfd.mono hrB)]
  refine hsmall (hu.mono hB) (fun y hy ↦ ?_) (huK.mono_left hB)
    ((hint.mono_set hB).congr_fun hfd measurableSet_ball) ?_
  · rw [← fderivWithin_of_mem_nhds (hHn y hy)]
    exact hCR y (hB hy)
  · rw [← setIntegral_congr_fun measurableSet_ball hfd]
    exact (setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hB)).trans hE

/-- **Gromov compactness up to an isotropic boundary without bubbling.** Let `J` be `C²` on an
open set `W` containing a compact set `K`, with `J(x)² = -1` on `K`, and let `ω` tame `J` on `K`
with constant `c > 0`. Let `L` be a subspace on which `ω` vanishes and such that `J(p)` maps
`L` into `Lᗮ` for every `p ∈ L ∩ W`. Every sequence of solutions of `∂ₜu = J(u) ∂ₛu` on
`{0 ≤ im z} ∩ U`, `U ⊆ ℂ` open, `C³` up to the real axis, mapping the axis into `L` and
`{0 ≤ im z} ∩ U` into `K`, with integrable energy density and energy `∫ ‖∂ₛu‖² ≤ E` there, has a
subsequence converging locally uniformly on all of `{0 ≤ im z} ∩ U`, with derivatives bounded on
every compact subset of `{0 ≤ im z} ∩ U`. The limit is continuous, takes values in `K`, and has
its values on the real axis in `L`. Derivatives are taken within the closed upper half-plane. The
set of bubbling points of
`TauCeti.exists_pos_forall_tendstoLocallyUniformlyOn_setOfPred_le_im_inter_subseq_off_finset`
is empty. -/
theorem exists_tendstoLocallyUniformlyOn_setOfPred_le_im_inter_subseq
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W)
    (hK : IsCompact K) (hKW : K ⊆ W) (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) (hc : 0 < c)
    (htame : ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J x v))
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p w⟫ = 0)
    {U : Set ℂ} {u : ℕ → ℂ → V} {E : ℝ} (hU : IsOpen U)
    (hu : ∀ k, ContDiffOn ℝ 3 (u k) ({z | 0 ≤ z.im} ∩ U))
    (hCR : ∀ k, ∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ U, fderivWithin ℝ (u k) {z | 0 ≤ z.im} y I =
      J (u k y) (fderivWithin ℝ (u k) {z | 0 ≤ z.im} y 1))
    (huL : ∀ k, ∀ y ∈ U, y.im = 0 → u k y ∈ L)
    (huK : ∀ k, MapsTo (u k) ({z | 0 ≤ z.im} ∩ U) K)
    (hint : ∀ k, IntegrableOn (fun y ↦ ‖fderivWithin ℝ (u k) {z | 0 ≤ z.im} y 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ U))
    (hE : ∀ k, ∫ y in {z : ℂ | 0 ≤ z.im} ∩ U,
      ‖fderivWithin ℝ (u k) {z | 0 ≤ z.im} y 1‖ ^ 2 ≤ E) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → V), StrictMono φ ∧
      (∀ C, IsCompact C → C ⊆ {z | 0 ≤ z.im} ∩ U →
        ∃ M, ∀ n, ∀ y ∈ C, ‖fderivWithin ℝ (u (φ n)) {z | 0 ≤ z.im} y‖ ≤ M) ∧
      ContinuousOn v ({z | 0 ≤ z.im} ∩ U) ∧ MapsTo v ({z | 0 ≤ z.im} ∩ U) K ∧
      (∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ U, y.im = 0 → v y ∈ L) ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop ({z | 0 ≤ z.im} ∩ U) := by
  obtain ⟨δ, hδ, hconv⟩ :=
    TauCeti.exists_pos_forall_tendstoLocallyUniformlyOn_setOfPred_le_im_inter_subseq_off_finset
      hW hJ hK hKW hJsq L.isClosed_of_finiteDimensional hJL
  obtain ⟨φ, Z, v, hφ, hZU, -, hconc, hbound, hv, hvK, hvL, hlim⟩ :=
    hconv hU hu hCR huL huK hint hE
  obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono hKW)
  -- At a bubbling point `z`, energy `δ` would concentrate in every small disc about `z`, but the
  -- energy of small discs about `z` is uniformly smaller than `δ`, on the real axis or off it.
  have hZ : Z = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun z hz ↦ ?_
    obtain ⟨hzH, hzU⟩ := hZU hz
    obtain ⟨r, hr, hsmall⟩ : ∃ r > 0, ∀ n, ∫ y in ball z r ∩ ({z : ℂ | 0 ≤ z.im} ∩ U),
        ‖fderivWithin ℝ (u (φ n)) {z | 0 ≤ z.im} y 1‖ ^ 2 < δ := by
      rcases (show (0 : ℝ) ≤ z.im from hzH).eq_or_lt with hz0 | hz0
      · obtain ⟨r, hr, h⟩ := exists_pos_forall_setIntegral_ball_inter_lt_of_im_eq_zero hg ha hc
          htame hLω hU hzU hz0.symm E hδ
        exact ⟨r, hr, fun n ↦ h ((hu _).of_le (by norm_num)) (hCR _) (huL _) (huK _) (hint _)
          (hE _)⟩
      · obtain ⟨r, hr, h⟩ :=
          exists_pos_forall_setIntegral_ball_inter_lt_of_pos_im hg ha hc htame hU hzU hz0 E hδ
        exact ⟨r, hr, fun n ↦ h ((hu _).of_le (by norm_num)) (hCR _) (huK _) (hint _) (hE _)⟩
    obtain ⟨n, hn⟩ := (hconc z hz r hr).exists
    exact (hsmall n).not_ge hn
  subst hZ
  simp only [Finset.coe_empty, sdiff_empty] at hbound hv hvK hvL hlim
  exact ⟨φ, v, hφ, hbound, hv, hvK, hvL, hlim⟩

end NoBubbling

end TauCeti.SymplecticForm
