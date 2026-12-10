/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.IntervalIntegral
public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import TauCeti.Geometry.Manifold.MFDeriv.Variation
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Chart variations of a curve

Let `γ : ℝ → M` be a curve, `ψ = extChartAt I x₀` the extended chart at a point `x₀`, `e` a
vector of the model space and `φ : ℝ → ℝ` a profile supported in a set `J` of parameters along
which `γ` stays in the chart. The **chart variation**
`TauCeti.Manifold.chartVariation I γ x₀ J φ e` is the two-parameter family
`(s, t) ↦ ψ⁻¹ (ψ (γ t) + (s φ(t)) • e)`, equal to `γ t` outside `J`: it pushes `γ` in the
direction of the coordinate vector `e`, with profile `φ`.

These variations are the test variations of first variation arguments: a curve along which a
functional is stationary for every chart variation satisfies the pointwise Euler–Lagrange
equation. On a manifold without boundary the chart variation is as regular as `γ`, `φ` and the
manifold, wherever the displaced points stay in the chart target, and its variation field is
`φ t` times the tangent vector at `γ t` with coordinates `e` in the tangent-bundle trivialization
at `x₀`.

The displaced points stay in the chart target only for small amplitudes. Variations defined on the
whole plane, as functionals on loops or paths require, use the amplitude `sin s` instead of `s`
(`TauCeti.Manifold.sinChartVariation`): it stays in `[-1, 1]` and has derivative `1` at `s = 0`.
So if the points displaced by amplitudes in `[-1, 1]` stay in the chart target, as they do for a
displacement `φ t • e` small enough along `J`, then the variation is `C^n` on the whole plane for
`C^n` data, and it has the same variation field at `s = 0`.

## Main definitions and results

* `TauCeti.Manifold.chartVariation`: the chart variation of a curve.
* `TauCeti.Manifold.chartVariation_zero`: its central curve is `γ`.
* `TauCeti.Manifold.exists_closedBall_subset_uIoo_inter_preimage_extChartAt_source` and
  `TauCeti.Manifold.eventually_forall_add_smul_mem_extChartAt_target`: a curve stays in a chart
  near an interior parameter, and small displacements of it stay in the chart target.
* `TauCeti.Manifold.eventually_forall_mem_extChartAt_source_and_mdifferentiableAt`: the nearby
  curves of a `C¹` family starting in a chart along a compact set stay in it and are
  differentiable.
* `TauCeti.Manifold.curveVelocityLift_eq_extChartAt_tangent_symm`: the velocity of a curve of a
  `C¹` family, read in a tangent-bundle chart, from the partial derivative of the chart family.
* `TauCeti.Manifold.curveVelocityLift_chartVariation_of_notMem_tsupport` and
  `TauCeti.Manifold.extChartAt_tangent_curveVelocityLift_chartVariation`: the velocity of a chart
  variation, equal to that of `γ` off the support of the profile and, in a tangent-bundle chart,
  given by the displaced chart curve.
* `TauCeti.Manifold.contMDiffAt_chartVariation`: it is `C^n` at `(s, t)` when `γ` is `C^n` at `t`
  and the displaced point lies in the chart target.
* `TauCeti.Manifold.variationField_chartVariation`: its variation field.
* `TauCeti.Manifold.isFixedEndpointVariation_chartVariation`: a profile supported in the open
  parameter interval gives a fixed-endpoint variation.
* `TauCeti.Manifold.eq_zero_of_intervalIntegral_chartBump_mul_eq_zero`: a tangent pairing
  vanishes at an interior point if all its localized chart tests vanish.
* `TauCeti.Manifold.sinChartVariation`: the chart variation with amplitude `sin s`, a map of the
  plane.
* `TauCeti.Manifold.contMDiff_sinChartVariation`: it is `C^n` on the plane for `C^n` data when the
  points displaced by amplitudes in `[-1, 1]` stay in the chart target.
* `TauCeti.Manifold.mfderiv_sinChartVariation_of_mem`: its variation field at `s = 0` is `φ t`
  times the tangent vector of chart coordinates `e`.
* `PartialDiffeomorph.exists_family_curveVelocity_eq`: a vector field along a map of the plane
  whose reading `Ξ` in a partial diffeomorphism `φ` is `C²` is the variation field of a jointly
  `C²` family, equal to `φ⁻¹ (φ ∘ u + a Ξ)` near the base point.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 9, §2, proof of Proposition 2.5
  (variations along a field `f V` supported near a parameter).
-/

public section

open Bundle Filter Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞} {γ : ℝ → M} {x₀ : M} {J : Set ℝ} {φ : ℝ → ℝ} {e : E}

/-- Near an interior parameter, a curve continuous there and passing through the source of an
extended chart stays in that source throughout some closed parameter ball contained in the interval
interior. -/
theorem exists_closedBall_subset_uIoo_inter_preimage_extChartAt_source
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ uIoo a b) (hγ : ContinuousAt γ t₀)
    (hsrc : γ t₀ ∈ (extChartAt I x₀).source) :
    ∃ δ > 0, closedBall t₀ δ ⊆ uIoo a b ∩ γ ⁻¹' (extChartAt I x₀).source := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_Ioo.mem_nhds ht₀)
    (hγ.preimage_mem_nhds ((isOpen_extChartAt_source (I := I) x₀).mem_nhds hsrc)))
  exact ⟨δ / 2, half_pos hδ, (closedBall_subset_ball (half_lt_self hδ)).trans hsub⟩

/-- Near `s₀`, the curves of a `C¹` family `F` whose curve `F s₀` lies in the source of the
extended chart at `x₀` along a compact set `K` stay in that source along `K`, and are
differentiable there. -/
theorem eventually_forall_mem_extChartAt_source_and_mdifferentiableAt [IsManifold I 1 M]
    {F : ℝ → ℝ → M} {s₀ : ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hF : ∀ t ∈ K, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s₀, t))
    (hsrc : ∀ t ∈ K, F s₀ t ∈ (extChartAt I x₀).source) :
    ∀ᶠ s in 𝓝 s₀, ∀ t ∈ K,
      F s t ∈ (extChartAt I x₀).source ∧ MDifferentiableAt 𝓘(ℝ, ℝ) I (F s) t := by
  have hmem : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ K, F s t ∈ (extChartAt I x₀).source :=
    hK.eventually_forall_of_forall_eventually fun t ht ↦
      (hF t ht).continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := I) x₀).mem_nhds (hsrc t ht))
  filter_upwards [hmem, eventually_mdifferentiableAt_slice hK hF] with s hs hs' t ht
  exact ⟨hs t ht, hs' t ht⟩

/-- **The velocity of a curve of a family, read in a chart.** At a point `(s, t)` where a family
`F` of curves is jointly `C¹` and lies in the source of the extended chart `ψ` at `w₀.proj`, the
velocity `(F s)'(t)` is the tangent vector with coordinates `(ψ (F s t), ∂_t (ψ ∘ F)(s, t))` in the
tangent-bundle chart `Φ` at `w₀`. -/
theorem curveVelocityLift_eq_extChartAt_tangent_symm [IsManifold I 1 M] {F : ℝ → ℝ → M}
    {s t : ℝ} (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t))
    (w₀ : TangentBundle I M) (hsrc : F s t ∈ (extChartAt I w₀.proj).source) :
    curveVelocityLift I (F s) t =
      (extChartAt I.tangent w₀).symm (extChartAt I w₀.proj (F s t),
        fderiv ℝ (fun z : ℝ × ℝ ↦ extChartAt I w₀.proj (F z.1 z.2)) (s, t) (0, 1)) := by
  have hQ : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ extChartAt I w₀.proj (F z.1 z.2)) (s, t) :=
    (hF.contDiffAt_extChartAt_comp hsrc).differentiableAt one_ne_zero
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (F s) t := hF.mdifferentiableAt_slice_right one_ne_zero
  have hderiv : deriv (extChartAt I w₀.proj ∘ F s) t =
      fderiv ℝ (fun z : ℝ × ℝ ↦ extChartAt I w₀.proj (F z.1 z.2)) (s, t) (0, 1) :=
    (hasDerivAt_slice_right (a := s) (t := t) hQ).deriv
  have h := extChartAt_tangent_curveVelocityLift hmd w₀ hsrc
  rw [hderiv] at h
  rw [← h, (extChartAt I.tangent w₀).left_inv (by simpa [extChartAt_source] using hsrc)]

/-- Vanishing integral tests against bumps in a chart force a tangent pairing to vanish
on every tangent vector at the chart center. Continuity is needed only for the bump products. -/
theorem eq_zero_of_intervalIntegral_chartBump_mul_eq_zero [IsManifold I 1 M]
    (η : ∀ t, TangentSpace I (γ t) → ℝ) {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ uIoo a b) (hγ : ContinuousAt γ t₀)
    (htest : ∀ {δ : ℝ}, ball t₀ δ ⊆ uIoo a b →
      (∀ t ∈ ball t₀ δ, γ t ∈ (extChartAt I (γ t₀)).source) →
      ∀ {c : ℝ} (φ : ContDiffBump c), tsupport φ ⊆ ball t₀ δ → ∀ e : E,
        let f : ℝ → ℝ := fun t ↦ η t
          ((trivializationAt E (TangentSpace I) (γ t₀)).symmL ℝ (γ t) e)
        (∫ t in a..b, φ t * f t) = 0 ∧
          ContinuousOn (fun t ↦ φ t * f t) (uIcc a b))
    (v : TangentSpace I (γ t₀)) : η t₀ v = 0 := by
  let tr := trivializationAt E (TangentSpace I) (γ t₀)
  let e := tr.continuousLinearMapAt ℝ (γ t₀) v
  let f : ℝ → ℝ := fun t ↦ η t (tr.symmL ℝ (γ t) e)
  obtain ⟨δ, hδ, hsub⟩ :=
    exists_closedBall_subset_uIoo_inter_preimage_extChartAt_source (I := I) ht₀ hγ
      (mem_extChartAt_source _)
  have hball : ball t₀ δ ⊆ uIoo a b ∩ γ ⁻¹' (extChartAt I (γ t₀)).source :=
    ball_subset_closedBall.trans hsub
  have hbump {c : ℝ} (φ : ContDiffBump c) (hφ : tsupport φ ⊆ ball t₀ δ) :
      (∫ t in a..b, φ t * f t) = 0 ∧ ContinuousOn (fun t ↦ φ t * f t) (uIcc a b) :=
    htest (fun _ ht ↦ (hball ht).1) (fun _ ht ↦ (hball ht).2) φ hφ e
  have hz := TauCeti.eq_zero_of_intervalIntegral_contDiffBump_mul_eq_zero
    (g := f) (nonempty_uIoo.mp ⟨t₀, ht₀⟩) (uIoo_subset_uIcc_self ht₀) hδ
    (fun φ hφ ↦ (hbump φ hφ).2) (fun φ hφ ↦ (hbump φ (hφ.trans inter_subset_left)).1)
  simpa only [f, e, tr, Trivialization.symmL_continuousLinearMapAt _
    (FiberBundle.mem_baseSet_trivializationAt' (γ t₀))] using hz

open scoped Classical in
variable (I) in
/-- The variation of `γ` which, at the parameters of `J`, pushes `γ t` in the direction of the
coordinate vector `e` of the extended chart at `x₀`, with profile `φ`:
`(s, t) ↦ ψ⁻¹ (ψ (γ t) + (s φ(t)) • e)` for `ψ = extChartAt I x₀`.  Outside `J` it is `γ`. -/
def chartVariation (γ : ℝ → M) (x₀ : M) (J : Set ℝ) (φ : ℝ → ℝ) (e : E) (s t : ℝ) : M :=
  if t ∈ J then (extChartAt I x₀).symm (extChartAt I x₀ (γ t) + (s * φ t) • e) else γ t

/-- At a parameter of `J`, the chart variation is given by the chart formula. -/
theorem chartVariation_of_mem {t : ℝ} (ht : t ∈ J) (s : ℝ) :
    chartVariation I γ x₀ J φ e s t =
      (extChartAt I x₀).symm (extChartAt I x₀ (γ t) + (s * φ t) • e) := by
  simp [chartVariation, ht]

/-- Outside `J`, the chart variation is `γ`. -/
@[simp]
theorem chartVariation_of_notMem {t : ℝ} (ht : t ∉ J) (s : ℝ) :
    chartVariation I γ x₀ J φ e s t = γ t := by
  simp [chartVariation, ht]

/-- Where the displacement `s φ(t)` vanishes, the chart variation is `γ`. -/
theorem chartVariation_of_mul_eq_zero (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source)
    {s t : ℝ} (h : s * φ t = 0) : chartVariation I γ x₀ J φ e s t = γ t := by
  by_cases htJ : t ∈ J
  · rw [chartVariation_of_mem htJ, h, zero_smul, add_zero]
    exact (extChartAt I x₀).left_inv (hJ t htJ)
  · exact chartVariation_of_notMem htJ s

/-- The central curve of the chart variation is `γ`. -/
theorem chartVariation_zero (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) :
    chartVariation I γ x₀ J φ e 0 = γ :=
  funext fun _ ↦ chartVariation_of_mul_eq_zero hJ (zero_mul _)

/-- Away from the support of its profile, a chart variation has the velocity of the central
curve. -/
theorem curveVelocityLift_chartVariation_of_notMem_tsupport
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) {s t : ℝ} (ht : t ∉ tsupport φ) :
    curveVelocityLift I (chartVariation I γ x₀ J φ e s) t = curveVelocityLift I γ t := by
  have hev : chartVariation I γ x₀ J φ e s =ᶠ[𝓝 t] γ :=
    (notMem_tsupport_iff_eventuallyEq.mp ht).mono fun r hr ↦
      chartVariation_of_mul_eq_zero hJ (by rw [hr, Pi.zero_apply, mul_zero])
  rw [← curveVelocityLiftWithin_univ, ← curveVelocityLiftWithin_univ]
  exact Filter.EventuallyEq.curveVelocityLiftWithin_eq (by rwa [nhdsWithin_univ]) hev.self_of_nhds

section Boundaryless

variable [I.Boundaryless]

/-- On a manifold without boundary, if a curve `γ` stays in the source of the extended chart `ψ`
at `x₀` along a compact set `K` of times, along which `ψ ∘ γ` is continuous, then for `s` near `0`
the displaced points `ψ (γ t) + (s φ(t)) • e` of a continuous profile `φ` stay in the chart target
along `K`. -/
theorem eventually_forall_add_smul_mem_extChartAt_target {K : Set ℝ} (hK : IsCompact K)
    (hq : ∀ t ∈ K, ContinuousAt (extChartAt I x₀ ∘ γ) t)
    (hsrc : ∀ t ∈ K, γ t ∈ (extChartAt I x₀).source) (hφ : Continuous φ) (e : E) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, extChartAt I x₀ (γ t) + (s * φ t) • e ∈ (extChartAt I x₀).target :=
  hK.eventually_forall_of_forall_eventually fun t ht ↦ by
    have hcont :
        ContinuousAt (fun z : ℝ × ℝ ↦ extChartAt I x₀ (γ z.2) + (z.1 * φ z.2) • e) (0, t) :=
      (ContinuousAt.comp (x := (0, t)) (hq t ht) continuousAt_snd).add
        ((continuousAt_fst.mul (hφ.continuousAt.comp continuousAt_snd)).smul continuousAt_const)
    refine hcont.preimage_mem_nhds ((isOpen_extChartAt_target (I := I) x₀).mem_nhds ?_)
    simp only [zero_mul, zero_smul, add_zero]
    exact (extChartAt I x₀).map_source (hsrc t ht)

/-- On a `C^n` manifold without boundary, the chart variation of a curve which is `C^n` at `t`,
for a `C^n` profile supported in the open set `J`, is `C^n` at `(s, t)` provided that, if `t ∈ J`,
the displaced point `ψ (γ t) + (s φ(t)) • e` lies in the chart target. -/
theorem contMDiffAt_chartVariation [IsManifold I n M] (hJo : IsOpen J)
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) (hφ : ContDiff ℝ n φ) (hφJ : tsupport φ ⊆ J)
    {s t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hT : t ∈ J → extChartAt I x₀ (γ t) + (s * φ t) • e ∈ (extChartAt I x₀).target) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ chartVariation I γ x₀ J φ e z.1 z.2) (s, t) := by
  by_cases htJ : t ∈ J
  · -- near `(s, t)` the family is given by the chart formula
    have hc : ContDiffAt ℝ n (extChartAt I x₀ ∘ γ) t :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_extChartAt' (by simpa using hJ t htJ)).comp t hγ)
    have hg : ContDiffAt ℝ n (fun z : ℝ × ℝ ↦ extChartAt I x₀ (γ z.2) + (z.1 * φ z.2) • e)
        (s, t) :=
      (hc.comp (s, t) contDiffAt_snd).add
        ((contDiffAt_fst.mul (hφ.contDiffAt.comp (s, t) contDiffAt_snd)).smul contDiffAt_const)
    have hmem := hT htJ
    have hsymm : ContMDiffAt 𝓘(ℝ, E) I n (extChartAt I x₀).symm
        (extChartAt I x₀ (γ t) + (s * φ t) • e) :=
      (contMDiffOn_extChartAt_symm x₀ _ hmem).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hmem)
    refine (hsymm.comp (s, t) (contMDiffAt_iff_contDiffAt.mpr hg)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hJo.mem_nhds htJ)] with z hz
    exact chartVariation_of_mem hz z.1
  · -- away from the support of `φ` the family is `γ`, which is `C^n` near `t`
    have hev : φ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ htJ (hφJ h)
    refine (hγ.comp (s, t) contDiff_snd.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds hev] with z hz
    exact chartVariation_of_mul_eq_zero hJ (by rw [hz, Pi.zero_apply, mul_zero])

variable [IsManifold I 1 M]

/-- At a parameter of `J`, the variation field of the chart variation is `φ t` times the tangent
vector at `γ t` with coordinates `e` in the tangent-bundle trivialization at `x₀`. -/
theorem variationField_chartVariation (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source)
    {t : ℝ} (htJ : t ∈ J) :
    variationField I (chartVariation I γ x₀ J φ e) t =
      φ t • (trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t) e := by
  have hmem : extChartAt I x₀ (γ t) ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (hJ t htJ)
  have hfun : (fun s ↦ chartVariation I γ x₀ J φ e s t) =
      (extChartAt I x₀).symm ∘ fun s : ℝ ↦ extChartAt I x₀ (γ t) + (s * φ t) • e :=
    funext fun s ↦ chartVariation_of_mem htJ s
  have hderiv : HasDerivAt (fun s : ℝ ↦ extChartAt I x₀ (γ t) + (s * φ t) • e) (φ t • e) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (φ t)).smul_const e).const_add
      (extChartAt I x₀ (γ t))
  have hmd : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ (γ t)) :=
    (mdifferentiableWithinAt_extChartAt_symm hmem).mdifferentiableAt
      (by rw [I.range_eq_univ]; exact univ_mem)
  -- the chain rule, with the base point `ψ (γ t) + (0 * φ t) • e` of the transverse curve
  -- normalized to `ψ (γ t)`
  have hvel : ∀ y, extChartAt I x₀ (γ t) + ((0 : ℝ) * φ t) • e = y →
      curveVelocity I ((extChartAt I x₀).symm ∘ fun s : ℝ ↦ extChartAt I x₀ (γ t) + (s * φ t) • e)
        0 = mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y (φ t • e) := by
    rintro y rfl
    exact MDifferentiableAt.curveVelocity_comp_mfderiv (by simpa using hmd) hderiv
  rw [variationField_apply, hfun, hvel (extChartAt I x₀ (γ t)) (by simp),
    TangentBundle.symmL_trivializationAt (by simpa using hJ t htJ), I.range_eq_univ,
    mfderivWithin_univ]
  exact (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ (γ t))).map_smul (φ t) e

/-- For a profile supported in the chosen chart times, the chart-variation field has its
coordinate formula at every time, including times outside that chart set. -/
theorem variationField_chartVariation_of_support_subset
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) (hφJ : Function.support φ ⊆ J)
    (t : ℝ) :
    variationField I (chartVariation I γ x₀ J φ e) t =
      φ t • (trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t) e := by
  by_cases ht : t ∈ J
  · exact variationField_chartVariation hJ ht
  · have hφ : φ t = 0 := Function.notMem_support.mp fun h ↦ ht (hφJ h)
    rw [variationField_eq_zero (Eventually.of_forall fun s ↦ by
      rw [chartVariation_of_notMem ht, chartVariation_of_notMem ht]), hφ, zero_smul]
    rfl

/-- **The velocity of a chart variation in a tangent-bundle chart.** At a time `t` where the
displaced point `ψ (γ t) + (s φ(t)) • e` lies in the target of the extended chart `ψ` at `w₀.proj`,
the velocity of the chart variation `F s` has, in the tangent-bundle chart at `w₀`, the
coordinates of the displaced chart curve `r ↦ ψ (γ r) + (s φ(r)) • e` and of its velocity. -/
theorem extChartAt_tangent_curveVelocityLift_chartVariation {w₀ : TangentBundle I M}
    (hJo : IsOpen J) (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I w₀.proj).source) (hφ : ContDiff ℝ 1 φ)
    (hφJ : tsupport φ ⊆ J) {s t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hsrc : γ t ∈ (extChartAt I w₀.proj).source)
    (hT : extChartAt I w₀.proj (γ t) + (s * φ t) • e ∈ (extChartAt I w₀.proj).target) :
    extChartAt I.tangent w₀ (curveVelocityLift I (chartVariation I γ w₀.proj J φ e s) t) =
      (extChartAt I w₀.proj (γ t) + (s * φ t) • e,
        deriv (fun r ↦ extChartAt I w₀.proj (γ r) + (s * φ r) • e) t) := by
  set ψ := extChartAt I w₀.proj
  set Q : ℝ → E := fun r ↦ ψ (γ r) + (s * φ r) • e with hQ
  have hqd : DifferentiableAt ℝ (ψ ∘ γ) t :=
    ((mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])).comp t hγ).differentiableAt
  have hQd : DifferentiableAt ℝ Q t :=
    hqd.add (((differentiableAt_const _).mul (hφ.differentiable one_ne_zero t)).smul_const e)
  by_cases htφ : t ∈ tsupport φ
  · -- Near `t` the curve `F s` is `ψ⁻¹ ∘ Q`, and `ψ ∘ ψ⁻¹ ∘ Q` is `Q`.
    have hFc : chartVariation I γ w₀.proj J φ e s =ᶠ[𝓝 t] ψ.symm ∘ Q :=
      eventually_of_mem (hJo.mem_nhds (hφJ htφ)) fun r hr ↦ chartVariation_of_mem hr s
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) I (ψ.symm ∘ Q) t :=
      ((mdifferentiableWithinAt_extChartAt_symm hT).mdifferentiableAt
        (by rw [I.range_eq_univ]; exact univ_mem)).comp t hQd.mdifferentiableAt
    have hψc : ψ ∘ (ψ.symm ∘ Q) =ᶠ[𝓝 t] Q :=
      eventually_of_mem (hQd.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_target (I := I) w₀.proj).mem_nhds hT)) fun r hr ↦ ψ.right_inv hr
    rw [← curveVelocityLiftWithin_univ, Filter.EventuallyEq.curveVelocityLiftWithin_eq
      (by rwa [nhdsWithin_univ]) hFc.self_of_nhds, curveVelocityLiftWithin_univ,
      extChartAt_tangent_curveVelocityLift hcd w₀ (ψ.map_target hT), hψc.deriv_eq]
    exact Prod.ext (ψ.right_inv hT) rfl
  · -- Near `t` the curve `F s` is `γ` and the displaced chart curve is `ψ ∘ γ`.
    have hQq : Q =ᶠ[𝓝 t] ψ ∘ γ := (notMem_tsupport_iff_eventuallyEq.mp htφ).mono fun r hr ↦ by
      simp [hQ, hr]
    rw [curveVelocityLift_chartVariation_of_notMem_tsupport hJ htφ,
      extChartAt_tangent_curveVelocityLift hγ w₀ hsrc, hQq.deriv_eq]
    exact Prod.ext (by rw [image_eq_zero_of_notMem_tsupport htφ, mul_zero, zero_smul, add_zero])
      rfl

omit [IsManifold I 1 M] in
/-- On a `C^n` manifold, the chart variation of a curve which is `C^n` on `[a, b]`, for a `C^n`
profile supported in an open set `J ⊆ uIoo a b`, is a `C^n` variation with fixed endpoints between
`a` and `b`. -/
theorem isFixedEndpointVariation_chartVariation {a b : ℝ} [IsManifold I n M] (hJo : IsOpen J)
    (hJab : J ⊆ uIoo a b) (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) (hφ : ContDiff ℝ n φ)
    (hφJ : tsupport φ ⊆ J) (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) :
    IsFixedEndpointVariation I n (chartVariation I γ x₀ J φ e) a b := by
  have hend : ∀ c ∉ uIoo a b, ∀ᶠ s in 𝓝 (0 : ℝ),
      chartVariation I γ x₀ J φ e s c = chartVariation I γ x₀ J φ e 0 c :=
    fun c hc ↦ .of_forall fun s ↦ by
      rw [chartVariation_of_notMem (fun hcJ ↦ hc (hJab hcJ)),
        chartVariation_of_notMem (fun hcJ ↦ hc (hJab hcJ))]
  exact ⟨fun t ht ↦ contMDiffAt_chartVariation hJo hJ hφ hφJ (hγ t ht)
      fun htJ ↦ by simpa using (extChartAt I x₀).map_source (hJ t htJ),
    hend a left_notMem_uIoo, hend b right_notMem_uIoo⟩

end Boundaryless

/-! ### Chart variations defined on the whole plane -/

section Sin

variable (I) in
/-- The chart variation of `γ` with amplitude `sin s`, as a map of the plane:
`(s, t) ↦ ψ⁻¹ (ψ (γ t) + (sin s * φ t) • e)` at the parameters of `J`, and `γ` outside `J`. As the
amplitude stays in `[-1, 1]`, the displaced points stay in the chart target for every `s` as soon as
those displaced by amplitudes in `[-1, 1]` do, for instance when `φ t • e` is small enough along
`J`. -/
def sinChartVariation (γ : ℝ → M) (x₀ : M) (J : Set ℝ) (φ : ℝ → ℝ) (e : E) (z : ℝ × ℝ) : M :=
  chartVariation I γ x₀ J φ e (Real.sin z.1) z.2

theorem sinChartVariation_apply (z : ℝ × ℝ) :
    sinChartVariation I γ x₀ J φ e z = chartVariation I γ x₀ J φ e (Real.sin z.1) z.2 :=
  (rfl)

/-- Outside `J`, the chart variation with amplitude `sin s` is `γ`. -/
@[simp]
theorem sinChartVariation_of_notMem {t : ℝ} (ht : t ∉ J) (s : ℝ) :
    sinChartVariation I γ x₀ J φ e (s, t) = γ t :=
  chartVariation_of_notMem ht _

/-- The central curve of the chart variation with amplitude `sin s` is `γ`. -/
theorem sinChartVariation_zero (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) (t : ℝ) :
    sinChartVariation I γ x₀ J φ e (0, t) = γ t :=
  chartVariation_of_mul_eq_zero hJ (by rw [Real.sin_zero, zero_mul])

/-- Outside `J`, the variation field of the chart variation with amplitude `sin s` vanishes. -/
theorem mfderiv_sinChartVariation_of_notMem {t : ℝ}
    (hw : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (sinChartVariation I γ x₀ J φ e) (0, t))
    (htJ : t ∉ J) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (sinChartVariation I γ x₀ J φ e) (0, t) (1, 0) = 0 :=
  mfderiv_apply_one_zero_eq_zero_of_apply_eq hw fun s ↦ sinChartVariation_of_notMem htJ s

variable [I.Boundaryless]

/-- On a `C^n` manifold without boundary, the chart variation with amplitude `sin s` of a `C^n`
curve, for a `C^n` profile supported in the open set `J` along which the points displaced by
amplitudes in `[-1, 1]` stay in the chart target, is `C^n` on the plane. -/
theorem contMDiff_sinChartVariation [IsManifold I n M] (hJo : IsOpen J)
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source)
    (hT : ∀ t ∈ J, ∀ c : ℝ, |c| ≤ 1 →
      extChartAt I x₀ (γ t) + (c * φ t) • e ∈ (extChartAt I x₀).target)
    (hφ : ContDiff ℝ n φ) (hφJ : tsupport φ ⊆ J) (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (sinChartVariation I γ x₀ J φ e) := by
  rintro ⟨s, t⟩
  exact (contMDiffAt_chartVariation hJo hJ hφ hφJ (hγ t)
    fun htJ ↦ hT t htJ _ (Real.abs_sin_le_one s)).comp (s, t)
    ((Real.contDiff_sin.prodMap contDiff_id).contMDiff (s, t))

/-- The variation field of the chart variation with amplitude `sin s`: at a parameter `t` of `J`
it is `φ t` times the tangent vector at `γ t` with coordinates `e` in the tangent-bundle
trivialization at `x₀`. -/
theorem mfderiv_sinChartVariation_of_mem [IsManifold I 1 M] (hJo : IsOpen J)
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) (hφ : ContDiff ℝ 1 φ) (hφJ : tsupport φ ⊆ J)
    {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t)
    (hw : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (sinChartVariation I γ x₀ J φ e) (0, t)) (htJ : t ∈ J) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (sinChartVariation I γ x₀ J φ e) (0, t) (1, 0) =
      φ t • (trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t) e := by
  -- the transverse curve of the chart variation at `t` is differentiable at `s = 0`
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ chartVariation I γ x₀ J φ e s t) 0 :=
    ((contMDiffAt_chartVariation (n := 1) (e := e) (s := 0) hJo hJ hφ hφJ hγ
      fun htJ ↦ by simpa using (extChartAt I x₀).map_source (hJ t htJ)).comp 0
      ((contDiff_id.prodMk contDiff_const).contMDiff 0)).mdifferentiableAt one_ne_zero
  -- reparametrizing by `s ↦ sin s`, whose derivative at `0` is `1`, with the base point `sin 0`
  -- normalized to `0`
  have hvel : ∀ y, Real.sin 0 = y →
      MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ chartVariation I γ x₀ J φ e s t) y →
      curveVelocity I (fun s ↦ sinChartVariation I γ x₀ J φ e (s, t)) 0 =
        curveVelocity I (fun s ↦ chartVariation I γ x₀ J φ e s t) y := by
    rintro y rfl hy
    have h := curveVelocity_comp (c := 1) (by simpa using Real.hasDerivAt_sin 0) hy
    rw [one_smul] at h
    exact h
  rw [← curveVelocity_eq_mfderiv_fst (f := fun a b ↦ sinChartVariation I γ x₀ J φ e (a, b)) hw,
    hvel 0 Real.sin_zero hd, ← variationField_apply, variationField_chartVariation hJ htJ]

end Sin

end TauCeti.Manifold

/-! ### Fields along a map as variation fields through a partial diffeomorphism -/

namespace PartialDiffeomorph

open Function TauCeti.Manifold

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- A vector field `ξ` along a `C²` map `u`, read in a partial diffeomorphism `φ` near `z` as a
`C²` map `Ξ`, is the variation field at `a = 0` of a jointly `C²` family `u_a` with `u_0 = u`,
equal to `φ⁻¹ (φ ∘ u + a Ξ)` near `z`, whose reading in `φ` has variation field `Ξ` near `z`. -/
theorem exists_family_curveVelocity_eq (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    {u : ℝ × ℝ → M} {z : ℝ × ℝ} (hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 u z) (hsrc : u z ∈ φ.source)
    {ξ : ∀ w, TangentSpace I (u w)} {Ξ : ℝ × ℝ → V} (hΞ : ContDiffAt ℝ 2 Ξ z)
    (hξ : ∀ᶠ w in 𝓝 z, mvfderiv I φ (u w) (ξ w) = Ξ w) :
    ∃ v : ℝ → ℝ × ℝ → M, v 0 = u ∧ ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry v) (0, z) ∧
      (∀ᶠ w in 𝓝 z, curveVelocity I (fun a ↦ v a w) 0 = ξ w) ∧
      ∀ᶠ w in 𝓝 z, deriv (fun a ↦ φ (v a w)) 0 = Ξ w := by
  classical
  have hsrcn : ∀ᶠ w in 𝓝 z, u w ∈ φ.source :=
    hu.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hsrc)
  -- The straight line through `φ (u w)` in the direction `Ξ w`, and its velocity.
  have hline (w : ℝ × ℝ) : HasDerivAt (fun a : ℝ ↦ φ (u w) + a • Ξ w) (Ξ w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Ξ w)).const_add (φ (u w))
  -- Near `z`, the curve `a ↦ u_a w` is `φ⁻¹` of that line.
  have hfun (w : ℝ × ℝ) (hw : u w ∈ φ.source) :
      (fun a : ℝ ↦ if u w ∈ φ.source then φ.symm (φ (u w) + a • Ξ w) else u w) =
        φ.symm ∘ fun a : ℝ ↦ φ (u w) + a • Ξ w :=
    funext fun _ ↦ by simp [hw]
  refine ⟨fun a w ↦ if u w ∈ φ.source then φ.symm (φ (u w) + a • Ξ w) else u w, ?_, ?_, ?_, ?_⟩
  · funext w
    dsimp only
    split_ifs with h
    · simpa using φ.left_inv h
    · rfl
  · have hφ : ContMDiffAt I 𝓘(ℝ, V) 2 φ (u z) :=
      ((φ.contMDiffOn (u z) hsrc).contMDiffAt (φ.open_source.mem_nhds hsrc)).of_le (by simp)
    have hφs : ContMDiffAt 𝓘(ℝ, V) I 2 φ.symm (φ (u z)) :=
      ((φ.symm.contMDiffOn (φ (u z)) (φ.map_source hsrc)).contMDiffAt
        (φ.symm.open_source.mem_nhds (φ.map_source hsrc))).of_le (by simp)
    have hL : ContDiffAt ℝ 2 (fun p : ℝ × (ℝ × ℝ) ↦ φ (u p.2) + p.1 • Ξ p.2) (0, z) :=
      ((contMDiffAt_iff_contDiffAt.1 (hφ.comp z hu)).comp (0, z) contDiffAt_snd).add
        (contDiffAt_fst.smul (hΞ.comp (0, z) contDiffAt_snd))
    refine (hφs.comp_of_eq (contMDiffAt_iff_contDiffAt.2 hL) (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds hsrcn] with p hp
    have hp' : u p.2 ∈ φ.source := hp
    simp [uncurry, hp']
  · filter_upwards [hsrcn, hξ] with w hw hξw
    have hmem : φ (u w) + (0 : ℝ) • Ξ w ∈ φ.symm.source := by simpa using φ.map_source hw
    -- The velocity is computed for a curve `γ` equal to `φ⁻¹` of the line, since its fibre
    -- `T_(γ 0) M` depends on the curve; all tangent spaces of `M` are the model space `E`.
    have key : ∀ γ : ℝ → M, γ = φ.symm ∘ (fun a : ℝ ↦ φ (u w) + a • Ξ w) →
        (curveVelocity I γ 0 : E) = ξ w := by
      rintro γ rfl
      rw [(φ.symm.mdifferentiableAt (by simp) hmem).curveVelocity_comp_mfderiv (hline w)]
      have h0 : φ (u w) + (0 : ℝ) • Ξ w = φ (u w) := by simp
      rw [h0, ← hξw, mvfderiv_apply_eq_mfderiv_apply]
      exact φ.mfderiv_symm_apply_mfderiv_apply (by simp) hw (ξ w)
    exact key _ (hfun w hw)
  · filter_upwards [hsrcn] with w hw
    have htgt : ∀ᶠ a in 𝓝 (0 : ℝ), φ (u w) + a • Ξ w ∈ φ.target :=
      (hline w).continuousAt.preimage_mem_nhds
        (φ.open_target.mem_nhds (by simpa using φ.map_source hw))
    refine ((hline w).congr_of_eventuallyEq ?_).deriv
    filter_upwards [htgt] with a ha
    simpa [hw] using φ.right_inv ha

end PartialDiffeomorph

end
