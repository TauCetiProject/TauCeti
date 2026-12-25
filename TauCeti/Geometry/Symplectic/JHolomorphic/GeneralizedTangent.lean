/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
public import TauCeti.Analysis.Normed.Operator.LeadingFactor
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
public import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface
import TauCeti.Analysis.Complex.LeadingFactor
import TauCeti.Analysis.Complex.RiemannSurface.Degree
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Symplectic.JHolomorphic.HolomorphicTangentGerm
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.VectorBundle.Pullback

/-!
# The generalized tangent bundle and critical point orders of a pseudoholomorphic curve

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface
to a manifold with a smooth almost complex structure `J`. At a regular point `x` the image of
`du_x` is a `J`-complex line in `T_{u x} N`. At a critical point `du_x = 0`, but in holomorphic
coordinates `z` centred at `x` the derivative factors as `du_z = F z ∘ z ^ k` with `F z` injective
(`TauCeti.exists_fderiv_eq_comp_lsmul_sub_pow_of_nonconstant_cauchyRiemann`), and the range of
the leading value `F 0` is still a `J`-complex line. These lines form the *generalized tangent
bundle* `T_u`, a smooth complex line subbundle of `u*TN` which agrees with `im du` off the critical
points (Wendl, §3.3; Ivashkovich–Shevchishin, §1).

The fibre `TauCeti.generalizedTangentSpace I u x` is the leading range
(`TauCeti.leadingRange`) at the chart image of `x` of the derivative of the coordinate expression
of `u` in the preferred charts at `x` and `u x`. Every factorization of the derivative through a
power of `z - φ x`, with continuous leading factor nonzero at `φ x`, has the same leading value, so
this range does not depend on the factorization used to compute it.

At a regular point the fibre is the range of `du_x`
(`TauCeti.generalizedTangentSpace_eq_range_mfderiv`). Near any point `x₀`, the factor `F` of the
derivative in the charts at `x₀` and `u x₀` gives the fibres at all nearby points: at `x₀` by
definition, and at the other points, which are regular, because `F z` and `du` there have the same
range read in the chart at `u x₀`. The sections with coordinates `F z 1` and `F z i` in the
trivialization of the tangent bundle at `u x₀` are therefore a smooth local frame. So the fibres
are `J`-invariant planes (`TauCeti.toEndomorphism_apply_mem_generalizedTangentSpace`,
`TauCeti.finrank_generalizedTangentSpace`) with smooth local frames of size two
(`TauCeti.hasLocalContMDiffSubbundleFrames_generalizedTangentSpace`). By
`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffVectorBundle` they form a smooth vector bundle,
a subbundle of the pullback `u *ᵖ TangentSpace I` of the tangent bundle.

The exponent `k` of the same factorization is the *order* `ord(du; x)` of `x` as a critical point
(`TauCeti.criticalPointOrder I u x`), the leading order (`TauCeti.leadingOrder`) of the derivative
in the preferred charts. It is `0` at the regular points and positive at the critical points
(`TauCeti.criticalPointOrder_pos_iff`), so it vanishes exactly where `du` is injective
(`TauCeti.criticalPointOrder_eq_zero_iff`). On a compact connected Riemann surface the critical
points are finitely many, and their orders add up to the total order
`Z(du) = Σ_x ord(du; x)` (`TauCeti.totalCriticalPointOrder I u`), which vanishes exactly when `u`
is an immersion (`TauCeti.totalCriticalPointOrder_eq_zero_iff`). In holomorphic coordinates, for a
holomorphic map `f : ℂ → W`, the leading order of `df` at `a` is the classical order of vanishing
of `f'` at `a` (`TauCeti.leadingOrder_fderiv_eq_analyticOrderNatAt_deriv`). These are the integers
in the degree
`χ(Σ) + Z(du)` of `T_u` and in the index `D(u) - 2 Z(du)` of the normal Cauchy–Riemann operator
(Wendl, §3.3).

Composing `u` with a map of Riemann surfaces `φ`, holomorphic near `x`, with local multiplicity `e`
at `x`, gives `ord(d(u ∘ φ); x) = (e - 1) + e * ord(du; φ x)`
(`TauCeti.criticalPointOrder_comp`): in local coordinates `φ` reads `w ↦ a + w ^ e h w` and its
derivative vanishes to order `e - 1`. When `φ` is not constant near `x`, the tangent line is
unchanged, `T_(u ∘ φ)(x) = T_u(φ x)` (`TauCeti.generalizedTangentSpace_comp`), so the generalized
tangent bundle of a branched cover is a pullback. By the formula for the order, the order and the
total order are invariant under biholomorphisms of the source
(`TauCeti.criticalPointOrder_comp_diffeomorph`,
`TauCeti.totalCriticalPointOrder_comp_diffeomorph`).

## Main definitions

* `TauCeti.generalizedTangentSpace I u x`: the fibre of the generalized tangent bundle at `x`.
* `TauCeti.criticalPointOrder I u x`: the order `ord(du; x)` of `x` as a critical point of `u`.
* `TauCeti.totalCriticalPointOrder I u`: the total order `Z(du)` of the critical points of `u`.
* `TauCeti.generalizedTangentSubbundle I u x`: the same fibre, as a subspace of the fibre of the
  pullback `u *ᵖ TangentSpace I`, the form carrying the subbundle structure.
* `TauCeti.generalizedTangentFrame u x₀ F`: the local frame with coordinates `F z 1` and `F z i`
  given by a leading factor `F`.

## Main results

* `TauCeti.generalizedTangentSpace_eq_range_mfderiv`: at a regular point it is the range of the
  derivative.
* `TauCeti.leadingRange_eq_range_of_fderiv_eq`,
  `TauCeti.mem_generalizedTangentSpace_iff_of_fderiv_eq`: at any point it is the range of the
  leading value of a factorization of the derivative in charts.
* `TauCeti.mem_generalizedTangentSpace_iff_trivializationAt`: near a point with such a
  factorization, the generalized tangent spaces, read in the trivialization of the tangent bundle,
  are the ranges of its factor.
* `TauCeti.exists_fderiv_writtenInExtChartAt_eq_comp_lsmul_sub_pow`: such a factorization exists
  for a nonconstant smooth pseudoholomorphic curve on a connected Riemann surface.
* `TauCeti.toEndomorphism_apply_mem_generalizedTangentSpace`,
  `TauCeti.finrank_generalizedTangentSpace`: each fibre is a `J`-invariant real plane, a complex
  line.
* `TauCeti.isSubbundleFrameOn_generalizedTangentFrame`,
  `TauCeti.hasLocalContMDiffSubbundleFrames_generalizedTangentSpace`: the leading factor frames are
  smooth local frames of size two in the pullback of the tangent bundle.
* `TauCeti.criticalPointOrder_eq_of_fderiv_eq`,
  `TauCeti.criticalPointOrder_eq_of_fderiv_eq_of_ball`: the order of a point is the exponent of a
  factorization of the derivative in charts.
* `TauCeti.criticalPointOrder_eq_zero_of_mfderiv_ne_zero`,
  `TauCeti.criticalPointOrder_eq_zero_of_eventuallyConst`: regular points, and points near which
  the curve is constant, have order zero.
* `TauCeti.criticalPointOrder_pos_iff`, `TauCeti.criticalPointOrder_eq_zero_iff`: the points of
  positive order are the critical points, and the points of order zero are the immersed points.
* `TauCeti.finite_support_criticalPointOrder`: on a compact surface finitely many points have
  positive order.
* `TauCeti.totalCriticalPointOrder_eq_zero_iff`: `Z(du) = 0` exactly when `u` is an immersion.
* `TauCeti.generalizedTangentSpace_comp`: the generalized tangent space of `u ∘ φ` at `x` is that of
  `u` at `φ x`, for a holomorphic map `φ` not constant near `x`.
* `TauCeti.generalizedTangentSpace_contMDiffMap_comp`: this holds at every point when `u ∘ φ` is a
  nonconstant curve on a connected surface.
* `TauCeti.criticalPointOrder_comp`: the order of a critical point of a composite `u ∘ φ` with a
  holomorphic map of local multiplicity `e` is `(e - 1) + e * ord(du; φ x)`.
* `TauCeti.criticalPointOrder_comp_diffeomorph`, `TauCeti.totalCriticalPointOrder_comp_diffeomorph`:
  naturality under biholomorphisms of the source.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in
  dimension four*, Comment. Math. Helv. 85 (2010), Section 3.3.
* S. Ivashkovich and V. Shevchishin, *Structure of the moduli space in a neighborhood of a cusp
  curve and meromorphic hulls*, Invent. Math. 136 (1999), Section 1.
-/

public noncomputable section

open Bundle ContinuousLinearMap Filter Function Metric Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

variable (I) in
/-- The fibre at `x` of the **generalized tangent bundle** of a curve `u : S → N` on a Riemann
surface: the leading range at the chart image of `x` of the derivative of the coordinate expression
of `u` in the preferred charts at `x` and `u x` (`TauCeti.generalizedTangentSpace_def`). At a
regular point of a `C¹` curve it is the image of `du_x`
(`TauCeti.generalizedTangentSpace_eq_range_mfderiv`). At a critical point of a nonconstant smooth
pseudoholomorphic curve on a connected Riemann surface it is the range of the leading value of the
derivative (`TauCeti.mem_generalizedTangentSpace_iff_of_fderiv_eq`). Where the derivative has no
leading factorization, for example everywhere along a constant curve, the fibre is `⊥`
(`TauCeti.leadingRange_eq_bot`). -/
def generalizedTangentSpace (u : S → N) (x : S) : Submodule ℝ (TangentSpace I (u x)) :=
  (leadingRange (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x u)) (extChartAt 𝓘(ℝ, ℂ) x x) :
    Submodule ℝ E)

variable (I) in
/-- The generalized tangent space at `x` is the leading range at the chart image of `x` of the
derivative of the coordinate expression of `u` in the preferred charts at `x` and `u x`. The
tangent space `TangentSpace I (u x)` is the model space `E` by definition, so this equation of
submodules of `E` is the unfolding of `TauCeti.generalizedTangentSpace`. -/
theorem generalizedTangentSpace_def (u : S → N) (x : S) :
    generalizedTangentSpace I u x =
      (leadingRange (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x u)) (extChartAt 𝓘(ℝ, ℂ) x x) :
        Submodule ℝ E) :=
  (rfl)

variable (I) in
/-- The fibres of the generalized tangent bundle of `u`, as subspaces of the fibres of the pullback
`u *ᵖ TangentSpace I` of the tangent bundle: the form in which they are a subbundle, with the
topology `TauCeti.subbundleTopology` and the local frames of
`TauCeti.hasLocalContMDiffSubbundleFrames_generalizedTangentSpace`. -/
abbrev generalizedTangentSubbundle (u : S → N) (x : S) :
    Submodule ℝ ((u *ᵖ (TangentSpace I)) x) :=
  generalizedTangentSpace I u x

/-- Membership form of `TauCeti.generalizedTangentSpace_def`: a tangent vector at `u x`, which is a
vector of the model space `E`, lies in the generalized tangent space exactly when it lies in the
leading range. -/
theorem mem_generalizedTangentSpace_iff_mem_leadingRange {u : S → N} {x : S}
    (w : TangentSpace I (u x)) :
    w ∈ generalizedTangentSpace I u x ↔
      w ∈ leadingRange (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x u)) (extChartAt 𝓘(ℝ, ℂ) x x) :=
  Iff.rfl

/-- **The generalized tangent space at a regular point.** At a point where a `C¹` curve has
nonzero derivative, the generalized tangent space is the range of the derivative. -/
theorem generalizedTangentSpace_eq_range_mfderiv {u : S → N} {x : S}
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) I 1 u x) (hx : mfderiv 𝓘(ℝ, ℂ) I u x ≠ 0) :
    generalizedTangentSpace I u x = (mfderiv 𝓘(ℝ, ℂ) I u x).range := by
  have hd := (hu.mdifferentiableAt one_ne_zero).fderiv_writtenInExtChartAt
  have hg : ContDiffAt ℝ 1 (writtenInExtChartAt 𝓘(ℝ, ℂ) I x u) (extChartAt 𝓘(ℝ, ℂ) x x) := by
    have h := (contMDiffAt_iff.1 hu).2
    rwa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
  rw [generalizedTangentSpace_def, leadingRange_eq_range (hg.continuousAt_fderiv one_ne_zero)
    (by rwa [hd]), hd]
  -- Both sides are the range of `du_x`, in `E` and in `TangentSpace I (u x)`, which is `E`.
  rfl

variable (I) in
/-- The **order of `x` as a critical point** of a curve `u : S → N` on a Riemann surface,
`ord(du; x)`: the leading order at the chart image of `x` of the derivative of the coordinate
expression of `u` in the preferred charts at `x` and `u x` (`TauCeti.criticalPointOrder_def`).
It is the exponent `k` of any factorization `dg_z = F z ∘ (z - a) ^ k` of that derivative off
`a`, with `F` continuous and nonzero at the chart image `a` of `x`
(`TauCeti.criticalPointOrder_eq_of_fderiv_eq`). It is `0` at a regular point of a `C¹` curve
(`TauCeti.criticalPointOrder_eq_zero_of_mfderiv_ne_zero`), and positive exactly at the critical
points of a nonconstant smooth pseudoholomorphic curve on a connected Riemann surface
(`TauCeti.criticalPointOrder_pos_iff`). Where the derivative has no leading factorization, for
example along a locally constant curve, it is `0`
(`TauCeti.criticalPointOrder_eq_zero_of_eventuallyConst`). -/
def criticalPointOrder (u : S → N) (x : S) : ℕ :=
  leadingOrder (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x u)) (extChartAt 𝓘(ℝ, ℂ) x x)

variable (I) in
/-- The order of `x` as a critical point is the leading order at the chart image of `x` of the
derivative of the coordinate expression of `u` in the preferred charts at `x` and `u x`. This is
the unfolding of `TauCeti.criticalPointOrder`. -/
theorem criticalPointOrder_def (u : S → N) (x : S) :
    criticalPointOrder I u x =
      leadingOrder (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x u)) (extChartAt 𝓘(ℝ, ℂ) x x) :=
  (rfl)

/-- **A regular point has order zero.** At a point where a `C¹` curve has nonzero derivative, its
order as a critical point is `0`. -/
theorem criticalPointOrder_eq_zero_of_mfderiv_ne_zero {u : S → N} {x : S}
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) I 1 u x) (hx : mfderiv 𝓘(ℝ, ℂ) I u x ≠ 0) :
    criticalPointOrder I u x = 0 := by
  have hd := (hu.mdifferentiableAt one_ne_zero).fderiv_writtenInExtChartAt
  exact leadingOrder_eq_zero (hu.contDiffAt_writtenInExtChartAt.continuousAt_fderiv one_ne_zero)
    (by rwa [hd])

/-- **A locally constant curve has order zero.** A curve constant near `x` has order `0` at `x`:
its derivative vanishes near `x`, and the zero family has no leading factorization. -/
theorem criticalPointOrder_eq_zero_of_eventuallyConst {u : S → N} {x : S}
    (hu : EventuallyConst u (𝓝 x)) : criticalPointOrder I u x = 0 := by
  -- The coordinate expression of `u` is constant near the chart image of `x`.
  have : Nonempty N := ⟨u x⟩
  obtain ⟨y, hy⟩ := eventuallyConst_iff_exists_eventuallyEq.1 hu
  have hb : extChartAt 𝓘(ℝ, ℂ) x x = chartAt ℂ x x := by simp
  have hconst : writtenInExtChartAt 𝓘(ℝ, ℂ) I x u =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)]
      fun _ ↦ extChartAt I (u x) y := by
    rw [hb]
    filter_upwards [((chartAt ℂ x).tendsto_symm (mem_chart_source ℂ x)).eventually hy]
      with z hz
    simp [writtenInExtChartAt, hz]
  rw [criticalPointOrder_def,
    leadingOrder_congr (hconst.fderiv.filter_mono nhdsWithin_le_nhds), fderiv_fun_const]
  exact leadingOrder_zero

section Factor

variable {u : S → N} {x₀ : S} {k : ℕ} {r : ℝ} {F : ℂ → ℂ →L[ℝ] E}

/-- At the centre `x₀`, the generalized tangent space is the range of the leading value of any
factorization `dg_z = F z ∘ (z - a) ^ k` of the derivative of the coordinate expression `g` of `u`
on a ball about the chart image `a` of `x₀`, with `F` continuous and injective there. -/
theorem leadingRange_eq_range_of_fderiv_eq (hr : 0 < r)
    (hF : ContinuousOn F (ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r))
    (hinj : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r, Injective (F z))
    (hfac : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u) z =
        F z ∘L lsmul ℝ ℂ ((z - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k)) :
    leadingRange (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u)) (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) =
      (F (extChartAt 𝓘(ℝ, ℂ) x₀ x₀)).range := by
  have hmem := mem_ball_self (x := extChartAt 𝓘(ℝ, ℂ) x₀ x₀) hr
  exact leadingRange_eq (hF.continuousAt (ball_mem_nhds _ hr))
    (ne_zero_of_injective (hinj _ hmem))
    (eventually_of_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hr)) hfac)

/-- Membership form of `TauCeti.leadingRange_eq_range_of_fderiv_eq`: at the centre `x₀`, a tangent
vector at `u x₀` lies in the generalized tangent space exactly when it lies in the range of the
leading value of the factorization. -/
theorem mem_generalizedTangentSpace_iff_of_fderiv_eq (hr : 0 < r)
    (hF : ContinuousOn F (ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r))
    (hinj : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r, Injective (F z))
    (hfac : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u) z =
        F z ∘L lsmul ℝ ℂ ((z - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k))
    (w : TangentSpace I (u x₀)) :
    w ∈ generalizedTangentSpace I u x₀ ↔ w ∈ (F (extChartAt 𝓘(ℝ, ℂ) x₀ x₀)).range := by
  rw [mem_generalizedTangentSpace_iff_mem_leadingRange,
    leadingRange_eq_range_of_fderiv_eq hr hF hinj hfac]

/-- At the centre `x₀`, the order of `x₀` as a critical point is the exponent `k` of any
factorization `dg_z = F z ∘ (z - a) ^ k`, off the chart image `a` of `x₀`, of the derivative of the
coordinate expression `g` of `u`, with `F` continuous and nonzero at `a`. -/
theorem criticalPointOrder_eq_of_fderiv_eq (hF : ContinuousAt F (extChartAt 𝓘(ℝ, ℂ) x₀ x₀))
    (hF₀ : F (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ≠ 0)
    (hfac : ∀ᶠ z in 𝓝[≠] extChartAt 𝓘(ℝ, ℂ) x₀ x₀,
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u) z =
        F z ∘L lsmul ℝ ℂ ((z - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k)) :
    criticalPointOrder I u x₀ = k :=
  leadingOrder_eq hF hF₀ hfac

/-- Ball form of `TauCeti.criticalPointOrder_eq_of_fderiv_eq`: at the centre `x₀`, the order of
`x₀` as a critical point is the exponent `k` of any factorization `dg_z = F z ∘ (z - a) ^ k` of the
derivative of the coordinate expression `g` of `u` on a ball about the chart image `a` of `x₀`,
with `F` continuous and injective there. -/
theorem criticalPointOrder_eq_of_fderiv_eq_of_ball (hr : 0 < r)
    (hF : ContinuousOn F (ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r))
    (hinj : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r, Injective (F z))
    (hfac : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u) z =
        F z ∘L lsmul ℝ ℂ ((z - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k)) :
    criticalPointOrder I u x₀ = k :=
  criticalPointOrder_eq_of_fderiv_eq (hF.continuousAt (ball_mem_nhds _ hr))
    (ne_zero_of_injective (hinj _ (mem_ball_self hr)))
    (eventually_of_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hr)) hfac)

variable [IsManifold 𝓘(ℝ, ℂ) 1 S] [IsManifold I 1 N]

/-- **The generalized tangent space read in a chart.** Let the derivative of the coordinate
expression `g` of a `C¹` curve `u` in the preferred charts at `x₀` and `u x₀` factor as
`dg_z = F z ∘ (z - a) ^ k` on a ball about the chart image `a` of `x₀` mapped into the target chart,
with `F` continuous and injective there. Then at every point `x` of the chart with chart image in
the ball, a tangent vector lies in the generalized tangent space exactly when its coordinates in
the trivialization of the tangent bundle at `u x₀` lie in the range of `F` at the chart image of
`x`. -/
theorem mem_generalizedTangentSpace_iff_trivializationAt (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hr : 0 < r)
    (hs : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      u ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) ∈ (extChartAt I (u x₀)).source)
    (hF : ContinuousOn F (ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r))
    (hinj : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r, Injective (F z))
    (hfac : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u) z =
        F z ∘L lsmul ℝ ℂ ((z - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k))
    {x : S} (hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source)
    (hxr : extChartAt 𝓘(ℝ, ℂ) x₀ x ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r)
    (w : TangentSpace I (u x)) :
    w ∈ generalizedTangentSpace I u x ↔
      (trivializationAt E (TangentSpace I) (u x₀)).continuousLinearMapAt ℝ (u x) w ∈
        (F (extChartAt 𝓘(ℝ, ℂ) x₀ x)).range := by
  -- At `x₀` this is the definition; at the other points, which are regular, the coordinates of
  -- `du_x` are those of `dg` after the invertible chart derivative.
  rcases eq_or_ne x x₀ with rfl | hxx
  · rw [mem_generalizedTangentSpace_iff_of_fderiv_eq hr hF hinj hfac,
      Manifold.continuousLinearMapAt_trivializationAt_self]
    -- The two sides differ only by the identification `TangentSpace I (u x₀) = E`.
    exact Iff.rfl
  set φ := extChartAt 𝓘(ℝ, ℂ) x₀
  set g := writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u
  set τ := trivializationAt E (TangentSpace I) (u x₀)
  have hux : u x ∈ (chartAt H (u x₀)).source := by
    have h := hs _ hxr
    rwa [φ.left_inv hx, extChartAt_source] at h
  have hpow : (φ x - φ x₀) ^ k ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.2 fun h ↦ hxx (φ.injOn hx (mem_extChartAt_source x₀) h))
  -- The derivative of `g` at `φ x` is nonzero, and has the range of `F (φ x)`.
  have hF₁ : fderiv ℝ g (φ x) ((φ x - φ x₀) ^ k)⁻¹ ≠ 0 := by
    rw [hfac _ hxr, ContinuousLinearMap.comp_apply, lsmul_apply, smul_eq_mul,
      mul_inv_cancel₀ hpow]
    exact fun h ↦ one_ne_zero (hinj _ hxr (h.trans (map_zero _).symm))
  have hdiff : DifferentiableAt ℝ g (φ x) := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at hF₁
    exact hF₁ rfl
  have hrange : (fderiv ℝ g (φ x)).range = (F (φ x)).range := by
    rw [hfac _ hxr]
    exact range_comp_lsmul _ hpow
  -- In the trivialization at `u x₀`, `du_x` reads as `dg` after the invertible chart derivative.
  obtain ⟨P, hP⟩ := isInvertible_mfderiv_extChartAt hx
  have hCA (w' : TangentSpace 𝓘(ℝ, ℂ) x) :
      τ.continuousLinearMapAt ℝ (u x) (mfderiv 𝓘(ℝ, ℂ) I u x w') = fderiv ℝ g (φ x) (P w') := by
    rw [τ.continuousLinearMapAt_apply_of_mem (R := ℝ) hux,
      ((hu x).mdifferentiableAt one_ne_zero).trivializationAt_mfderiv_apply hx hux hdiff]
    exact congrArg (fun c : ℂ ↦ fderiv ℝ g (φ x) c) (congr($hP w')).symm
  have hCinj : Injective (τ.continuousLinearMapAt ℝ (u x)) := fun a b h ↦ by
    simpa only [τ.symmL_continuousLinearMapAt hux] using congrArg (τ.symmL ℝ (u x)) h
  have hne : mfderiv 𝓘(ℝ, ℂ) I u x ≠ 0 := fun h ↦ hF₁ <| by
    rw [← P.apply_symm_apply (((φ x - φ x₀) ^ k)⁻¹ : ℂ), ← hCA, h, zero_apply, map_zero]
  rw [generalizedTangentSpace_eq_range_mfderiv (hu x) hne, ← hrange]
  constructor
  · rintro ⟨w', rfl⟩
    exact ⟨P w', (hCA w').symm⟩
  · rintro ⟨d, hd⟩
    obtain ⟨w', rfl⟩ := P.surjective d
    exact ⟨w', hCinj ((hCA w').trans hd)⟩

end Factor

section LeadingFactorFrame

variable [IsManifold 𝓘(ℂ) ∞ S] [IsManifold I ∞ N] (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) {x₀ : S} {k : ℕ}
  {r : ℝ} {F : ℂ → ℂ →L[ℝ] E}

/-- The family of vectors of the pullback `u *ᵖ TangentSpace I` with coordinates `F z 1` and
`F z i`, `z` the chart image of the point in the chart at `x₀`, in the trivialization of the tangent
bundle at `u x₀`. When `F` is a leading factor of the derivative of `u` in the charts at `x₀` and
`u x₀`, this is a smooth local frame of the generalized tangent bundle
(`TauCeti.isSubbundleFrameOn_generalizedTangentFrame`); when `F` is moreover complex linear for
`J`, the frame is adapted to `J` (`TauCeti.apply_generalizedTangentFrame_zero`). -/
def generalizedTangentFrame (x₀ : S) (F : ℂ → ℂ →L[ℝ] E) (i : Fin 2) (x : S) :
    ((u : S → N) *ᵖ (TangentSpace I)) x :=
  (trivializationAt E (TangentSpace I) (u x₀)).symm (u x)
    (F (extChartAt 𝓘(ℝ, ℂ) x₀ x) (Complex.basisOneI i))

omit [IsManifold 𝓘(ℂ) ∞ S] in
/-- The leading factor frame is read off the trivialization of the tangent bundle at `u x₀`. This
is the unfolding of `TauCeti.generalizedTangentFrame`. -/
theorem generalizedTangentFrame_apply (x₀ : S) (F : ℂ → ℂ →L[ℝ] E) (i : Fin 2) (x : S) :
    generalizedTangentFrame u x₀ F i x = (trivializationAt E (TangentSpace I) (u x₀)).symm (u x)
      (F (extChartAt 𝓘(ℝ, ℂ) x₀ x) (Complex.basisOneI i)) :=
  (rfl)

variable {u}

omit [IsManifold 𝓘(ℂ) ∞ S] [IsManifold I ∞ N] in
/-- If `u` maps the points of the chart at `x₀` with chart image in a ball about the chart image of
`x₀` into the chart at `u x₀`, then it maps each such point `x` into the chart at `u x₀`. -/
theorem apply_mem_extChartAt_source_of_mem_ball
    (hs : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      u ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) ∈ (extChartAt I (u x₀)).source)
    {x : S} (hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
      extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r) :
    u x ∈ (extChartAt I (u x₀)).source := by
  have h := hs _ hx.2
  rwa [(extChartAt 𝓘(ℝ, ℂ) x₀).left_inv hx.1] at h

omit [IsManifold 𝓘(ℂ) ∞ S] in
/-- The form of `TauCeti.apply_mem_extChartAt_source_of_mem_ball` for the base set of the
trivialization of the tangent bundle at `u x₀`. -/
theorem apply_mem_trivializationAt_baseSet_of_mem_ball
    (hs : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      u ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) ∈ (extChartAt I (u x₀)).source)
    {x : S} (hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
      extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r) :
    u x ∈ (trivializationAt E (TangentSpace I) (u x₀)).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  exact apply_mem_extChartAt_source_of_mem_ball hs hx

/-- **The leading factor frame of the generalized tangent bundle.** Let the derivative of the
coordinate expression of a smooth curve `u` in the preferred charts at `x₀` and `u x₀` factor as
`dg_z = F z ∘ (z - a) ^ k` on a ball of radius `r` about the chart image `a` of `x₀` mapped into
the target chart, with `F` smooth and injective there. Then the vectors with coordinates `F z 1`
and `F z i` form a smooth local frame of the generalized tangent bundle over the points of the chart
with chart image in the ball. -/
theorem isSubbundleFrameOn_generalizedTangentFrame (hr : 0 < r)
    (hs : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      u ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) ∈ (extChartAt I (u x₀)).source)
    (hF : ContDiffOn ℝ ∞ F (ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r))
    (hinj : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r, Injective (F z))
    (hfac : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u) z =
        F z ∘L lsmul ℝ ℂ ((z - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k)) :
    IsSubbundleFrameOn E (generalizedTangentSubbundle I u) (generalizedTangentFrame u x₀ F)
        ((extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
          extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r) ∧
      ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
        (fun x ↦ TotalSpace.mk' E (E := (u : S → N) *ᵖ (TangentSpace I)) x
          (generalizedTangentFrame u x₀ F i x))
        ((extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
          extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r) := by
  set φ := extChartAt 𝓘(ℝ, ℂ) x₀
  set τ := trivializationAt E (TangentSpace I) (u x₀)
  let e := trivializationAt E ((u : S → N) *ᵖ (TangentSpace I)) x₀
  let U := φ.source ∩ φ ⁻¹' ball (φ x₀) r
  -- The base set of the pullback trivialization `e` is the preimage under `u` of that of the
  -- trivialization at `u x₀`.
  have hUe : U ⊆ e.baseSet := fun _ hx ↦ apply_mem_trivializationAt_baseSet_of_mem_ball hs hx
  have he (x : S) (hx : x ∈ U) (v : E) : e.symm x v = τ.symm (u x) v :=
    Trivialization.symm_pullback τ u (hUe hx) v
  have hmem (x : S) (hx : x ∈ U) (v : E) :
      v ∈ (F (φ x)).range ↔ e.symm x v ∈ generalizedTangentSpace I u x := by
    have hux : u x ∈ τ.baseSet := hUe hx
    have hC : τ.continuousLinearMapAt ℝ (u x) (τ.symm (u x) v) = v := by
      rw [τ.continuousLinearMapAt_apply_of_mem (R := ℝ) hux, τ.apply_mk_symm hux]
    have key := mem_generalizedTangentSpace_iff_trivializationAt (u.contMDiff.of_le (by simp)) hr
      hs hF.continuousOn hinj hfac hx.1 hx.2 (τ.symm (u x) v)
    rw [hC] at key
    rw [he x hx]
    exact key.symm
  have hFφ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] E) ∞ (fun x ↦ F (φ x)) U :=
    hF.contMDiffOn.comp (contMDiffOn_extChartAt.mono fun y hy ↦ by
      rw [← extChartAt_source 𝓘(ℝ, ℂ)]
      exact hy.1) fun x hx ↦ hx.2
  have hframe : ∀ i, ∀ x ∈ U, generalizedTangentFrame u x₀ F i x =
      e.symm x (F (φ x) (Complex.basisOneI i)) := fun i x hx ↦ (he x hx _).symm
  refine ⟨?_, fun i ↦ ?_⟩
  · have h := e.isSubbundleFrameOn_symm_comp hUe hFφ.continuousOn Complex.basisOneI
      (fun x hx ↦ hinj _ hx.2) hmem
    exact h.congr hframe
  · exact (e.contMDiffOn_section_symm hUe (hFφ.clm_apply contMDiffOn_const)).congr
      fun x hx ↦ congrArg (TotalSpace.mk x) (hframe i x hx)

end LeadingFactorFrame

section Curve

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℂ) ∞ S] [I.Boundaryless] [IsManifold I ∞ N]
  [PreconnectedSpace S] {J : SmoothAlmostComplexStructure I N} {u : S → N}

/-- **The leading factor of a pseudoholomorphic curve in charts.** The derivative of a nonconstant
smooth pseudoholomorphic curve on a connected Riemann surface factors in the preferred charts at
`x₀` and `u x₀`: on a ball about the chart image `a` of `x₀`, mapped by the coordinate expression
`g` into the target chart, `dg_z = F z ∘ (z - a) ^ k` with `F z` injective and complex linear for
the structure read in the chart. -/
theorem exists_fderiv_writtenInExtChartAt_eq_comp_lsmul_sub_pow
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) (x₀ : S) :
    ∃ k : ℕ, ∃ r, 0 < r ∧
      (∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
        u ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) ∈ (extChartAt I (u x₀)).source) ∧
      ∃ F : ℂ → ℂ →L[ℝ] E, ContDiffOn ℝ ∞ F (ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r) ∧
        (∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r, Injective (F z)) ∧
        (∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
          J.inChart (u x₀) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u z) ∘L F z =
            F z ∘L lsmul ℝ ℂ Complex.I) ∧
        ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
          fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u) z =
            F z ∘L lsmul ℝ ℂ ((z - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k) := by
  set φ := extChartAt 𝓘(ℝ, ℂ) x₀
  obtain ⟨hΩ, hxΩ, hcd, hmaps⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt hu x₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ _ hxΩ
  let B : TopologicalSpace.Opens ℂ := ⟨ball (φ x₀) ε, isOpen_ball⟩
  have hBs (z : ℂ) (hz : z ∈ ball (φ x₀) ε) : u (φ.symm z) ∈ (extChartAt I (u x₀)).source :=
    (hball hz).2
  -- The coordinate expression solves the Cauchy–Riemann equation, the charts of `S` being
  -- holomorphic.
  have hhol (z : ℂ) (hz : z ∈ B) : cauchyRiemannOperator (lsmul ℝ ℂ Complex.I)
      (J.inChart (u x₀)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u) z = 0 := by
    have h := (hJu.isPseudoholomorphicAt _).cauchyRiemannOperator_writtenInExtChartAt_eq_zero_of_mem
      (hball hz).1 (hBs z hz)
    rw [inChart_ofComplexManifold (hball hz).1] at h
    exact h
  obtain ⟨z, hz, hzne⟩ := exists_writtenInExtChartAt_ne_of_isPseudoholomorphic
    (hu.of_le (by simp)) hJu hne isOpen_ball (mem_ball_self hε) hBs
  obtain ⟨k, r, hr, hsub, F, hF, hinj, hJF, hfac⟩ :=
    exists_fderiv_eq_comp_lsmul_sub_pow_of_nonconstant_cauchyRiemann (Ω := B)
      (hcd.mono hball) (isOpen_extChartAt_target (u x₀)) (hmaps.mono hball subset_rfl)
      (J.contDiffOn_inChart (u x₀)) (fun z hz v ↦ J.inChart_inChart (u x₀) (hmaps (hball hz)) v)
      hhol (mem_ball_self hε) (convex_ball _ _).isPreconnected
      ⟨z, hz, φ x₀, mem_ball_self hε,
        by rwa [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x₀)]⟩
  exact ⟨k, r, hr, fun w hw ↦ hBs w (hsub hw), F, hF, hinj, hJF, hfac⟩

/-- **The generalized tangent space is a complex line.** The almost complex structure maps each
fibre of the generalized tangent bundle of a nonconstant smooth pseudoholomorphic curve on a
connected Riemann surface into itself. -/
theorem toEndomorphism_apply_mem_generalizedTangentSpace (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {x : S} {w : TangentSpace I (u x)} (hw : w ∈ generalizedTangentSpace I u x) :
    J.toEndomorphism (u x) w ∈ generalizedTangentSpace I u x := by
  obtain ⟨k, r, hr, -, F, hF, hinj, hJF, hfac⟩ :=
    exists_fderiv_writtenInExtChartAt_eq_comp_lsmul_sub_pow hu hJu hne x
  rw [mem_generalizedTangentSpace_iff_of_fderiv_eq hr hF.continuousOn hinj hfac] at hw ⊢
  obtain ⟨c, rfl⟩ := hw
  refine ⟨Complex.I * c, ?_⟩
  have h := congr($(hJF _ (mem_ball_self hr)) c)
  rw [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x),
    inChart_extChartAt_self] at h
  simp only [ContinuousLinearMap.comp_apply, lsmul_apply, smul_eq_mul] at h
  exact h.symm

/-- **The generalized tangent space is a plane.** Each fibre of the generalized tangent bundle of
a nonconstant smooth pseudoholomorphic curve on a connected Riemann surface has real dimension
two. -/
theorem finrank_generalizedTangentSpace (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (x : S) : Module.finrank ℝ (generalizedTangentSpace I u x) = 2 := by
  obtain ⟨k, r, hr, -, F, hF, hinj, -, hfac⟩ :=
    exists_fderiv_writtenInExtChartAt_eq_comp_lsmul_sub_pow hu hJu hne x
  rw [generalizedTangentSpace_def, leadingRange_eq_range_of_fderiv_eq hr hF.continuousOn hinj hfac]
  -- The range of `F` at the centre, as a submodule of `TangentSpace I (u x)`, which is `E`.
  exact (LinearMap.finrank_range_of_inj (hinj _ (mem_ball_self hr))).trans
    Complex.finrank_real_complex

/-- **The generalized tangent bundle is a smooth subbundle.** The generalized tangent spaces of a
nonconstant smooth pseudoholomorphic curve `u` on a connected Riemann surface have smooth local
frames of size two in the pullback `u *ᵖ TangentSpace I` of the tangent bundle. -/
theorem hasLocalContMDiffSubbundleFrames_generalizedTangentSpace
    (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    HasLocalContMDiffSubbundleFrames 𝓘(ℝ, ℂ) ∞ E (Fin 2)
      (E := (u : S → N) *ᵖ (TangentSpace I)) (generalizedTangentSpace I u) := by
  refine hasLocalContMDiffSubbundleFrames_iff.mpr fun x₀ ↦ ?_
  -- Near `x₀` the frame has coordinates `F z 1` and `F z i` in the trivialization at `u x₀`, for
  -- the leading factor `F` of the derivative in the charts at `x₀` and `u x₀`, evaluated at the
  -- chart image `z` of the point.
  obtain ⟨k, r, hr, hs, F, hF, hinj, -, hfac⟩ :=
    exists_fderiv_writtenInExtChartAt_eq_comp_lsmul_sub_pow u.contMDiff hJu hne x₀
  obtain ⟨hY, hYs⟩ := isSubbundleFrameOn_generalizedTangentFrame hr hs hF hinj hfac
  exact ⟨_, isOpen_extChartAt_preimage' x₀ isOpen_ball,
    ⟨mem_extChartAt_source x₀, mem_ball_self hr⟩, generalizedTangentFrame u x₀ F, hY, hYs⟩

/-! ### The order of a critical point -/

/-- **The critical points are the points of positive order.** A point of a nonconstant smooth
pseudoholomorphic curve on a connected Riemann surface has positive order as a critical point
exactly when the derivative of the curve vanishes there. -/
theorem criticalPointOrder_pos_iff (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (x : S) : 0 < criticalPointOrder I u x ↔ mfderiv 𝓘(ℝ, ℂ) I u x = 0 := by
  obtain ⟨k, r, hr, -, F, hF, hinj, -, hfac⟩ :=
    exists_fderiv_writtenInExtChartAt_eq_comp_lsmul_sub_pow hu hJu hne x
  have hF₀ : F (extChartAt 𝓘(ℝ, ℂ) x x) ≠ 0 := ne_zero_of_injective (hinj _ (mem_ball_self hr))
  -- At the centre the derivative is the leading value composed with `0 ^ k`, which vanishes
  -- exactly when `0 < k`.
  have hk : 0 < k ↔ F (extChartAt 𝓘(ℝ, ℂ) x x) ∘L lsmul ℝ ℂ ((0 : ℂ) ^ k) = 0 := by
    rcases k with - | k
    · rw [pow_zero, comp_lsmul_eq_zero_iff _ one_ne_zero]
      exact iff_of_false (lt_irrefl 0) hF₀
    · exact iff_of_true k.succ_pos (by ext; simp)
  rw [criticalPointOrder_eq_of_fderiv_eq_of_ball hr hF.continuousOn hinj hfac,
    ← (hu.mdifferentiableAt (by simp)).fderiv_writtenInExtChartAt, hfac _ (mem_ball_self hr),
    sub_self]
  exact hk

/-- **The points of order zero are the immersed points.** A point of a nonconstant smooth
pseudoholomorphic curve on a connected Riemann surface has order `0` as a critical point exactly
when the derivative of the curve is injective there. -/
theorem criticalPointOrder_eq_zero_iff (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (x : S) : criticalPointOrder I u x = 0 ↔ Injective (mfderiv 𝓘(ℝ, ℂ) I u x) := by
  rw [(hJu.isPseudoholomorphicAt x).injective_mfderiv_iff_ne_zero, Ne,
    ← criticalPointOrder_pos_iff hu hJu hne, Nat.pos_iff_ne_zero, not_not]

/-- The support of the order of the critical points of a nonconstant smooth pseudoholomorphic
curve on a connected Riemann surface is its set of critical points. -/
theorem support_criticalPointOrder (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    support (criticalPointOrder I u) = {x | mfderiv 𝓘(ℝ, ℂ) I u x = 0} := by
  ext x
  rw [mem_support, ← Nat.pos_iff_ne_zero]
  exact criticalPointOrder_pos_iff hu hJu hne x

/-- A nonconstant smooth pseudoholomorphic curve on a compact connected Riemann surface has
finitely many points of positive order. -/
theorem finite_support_criticalPointOrder [CompactSpace S] (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    (support (criticalPointOrder I u)).Finite := by
  rw [support_criticalPointOrder hu hJu hne]
  exact finite_setOf_mfderiv_eq_zero_of_isPseudoholomorphic (hu.of_le (by simp)) hJu hne

/-! ### Composition with holomorphic maps -/

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [IsManifold 𝓘(ℂ) ∞ S']

open RiemannSurface

/-- The chart data of a composite `u ∘ φ` at a point `x` near which the holomorphic map `φ` is not
constant. In the preferred charts at `x`, `φ x` and `u (φ x)`, write `g` and `τ` for the coordinate
expressions of `u` and `φ` and `a` for the chart image of `φ x`. Then `u ∘ φ` reads as `g ∘ τ`, the
derivative of `g` factors near `a` as `F z ∘ (z - a) ^ k` with `F a` nonzero, where `k` is the order
of `φ x` as a critical point of `u` and the range of `F a` is the generalized tangent space there,
and `τ - a` vanishes to the order of the local multiplicity of `φ` at `x`. -/
private theorem exists_leadingFactor_comp (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {φ : S' → S} {x : S'} (hφ : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y)
    (hφc : ¬ EventuallyConst φ (𝓝 x)) :
    ∃ (g : ℂ → E) (τ : ℂ → ℂ) (F : ℂ → ℂ →L[ℝ] E) (a : ℂ),
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x (u ∘ φ)) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)]
        fderiv ℝ (g ∘ τ) ∧
      (∀ᶠ z in 𝓝 a, HasFDerivAt g
        (F z ∘L lsmul ℝ ℂ ((z - a) ^ criticalPointOrder I u (φ x))) z) ∧
      ContinuousAt F a ∧ F a ≠ 0 ∧ generalizedTangentSpace I u (φ x) = (F a).range ∧
      analyticOrderAt (fun w ↦ τ w - a) (extChartAt 𝓘(ℝ, ℂ) x x) = localMultiplicity φ x ∧
      localMultiplicity φ x ≠ 0 := by
  obtain ⟨k, r, hr, -, F, hF, hinj, -, hfac⟩ :=
    exists_fderiv_writtenInExtChartAt_eq_comp_lsmul_sub_pow hu hJu hne (φ x)
  set c := chartAt ℂ x
  set c' := chartAt ℂ (φ x)
  have hx : extChartAt 𝓘(ℝ, ℂ) x x = c x := by simp [c]
  set τ : ℂ → ℂ := fun z ↦ c' (φ (c.symm z))
  refine ⟨writtenInExtChartAt 𝓘(ℝ, ℂ) I (φ x) u, τ, F, extChartAt 𝓘(ℝ, ℂ) (φ x) (φ x), ?_, ?_,
    hF.continuousOn.continuousAt (ball_mem_nhds _ hr),
    ne_zero_of_injective (hinj _ (mem_ball_self hr)), ?_, ?_,
    ((localMultiplicity_pos_iff hφ).2 hφc).ne'⟩
  · have hcont : Tendsto (fun z ↦ φ (c.symm z)) (𝓝 (c x)) (𝓝 (φ x)) :=
      hφ.self_of_nhds.continuousAt.tendsto.comp (c.tendsto_symm (mem_chart_source ℂ x))
    refine Filter.EventuallyEq.fderiv ?_
    rw [hx]
    filter_upwards [hcont.eventually (c'.open_source.mem_nhds (mem_chart_source ℂ (φ x)))]
      with z hz
    simp [τ, c, c', writtenInExtChartAt, c'.left_inv hz]
  · -- On the coordinate domain of `u` the coordinate expression is smooth, so it has the
    -- derivative `F z ∘ (z - a) ^ k` near `a`.
    obtain ⟨hΩ, hxΩ, hcd, -⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt hu (φ x)
    filter_upwards [ball_mem_nhds _ hr, hΩ.mem_nhds hxΩ] with z hz hzΩ
    rw [criticalPointOrder_eq_of_fderiv_eq_of_ball hr hF.continuousOn hinj hfac, ← hfac z hz]
    exact ((hcd.differentiableOn (by simp) z hzΩ).differentiableAt (hΩ.mem_nhds hzΩ)).hasFDerivAt
  · exact (generalizedTangentSpace_def I u (φ x)).trans
      (leadingRange_eq_range_of_fderiv_eq hr hF.continuousOn hinj hfac)
  · rw [hx]
    simpa [c', τ] using (natCast_localMultiplicity hφ.self_of_nhds.continuousAt hφc).symm

/-- **The generalized tangent space of a composite.** Let `u` be a nonconstant smooth
pseudoholomorphic curve on a connected Riemann surface `S`, and `φ : S' → S` a map of Riemann
surfaces, holomorphic near `x` and not constant near `x`. Then the generalized tangent space of
`u ∘ φ` at `x` is that of `u` at `φ x`, also when `x` is a critical point of `φ`. -/
theorem generalizedTangentSpace_comp (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {φ : S' → S} {x : S'} (hφ : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y)
    (hφc : ¬ EventuallyConst φ (𝓝 x)) :
    generalizedTangentSpace I (u ∘ φ) x = generalizedTangentSpace I u (φ x) := by
  obtain ⟨g, τ, F, a, heq, hg, hF, hF₀, hT, he, he₀⟩ :=
    exists_leadingFactor_comp hu hJu hne hφ hφc
  rw [hT]
  refine (generalizedTangentSpace_def I (u ∘ φ) x).trans ?_
  rw [leadingRange_congr (heq.filter_mono nhdsWithin_le_nhds)]
  exact leadingRange_fderiv_comp_of_analyticOrderAt hg hF hF₀ he he₀

/-- **The generalized tangent bundle of a branched cover is the pullback**:
`T_(u ∘ φ)(x) = T_u(φ x)` at every point `x`, for a pseudoholomorphic curve `u` and a holomorphic
map `φ` of connected Riemann surfaces with `u ∘ φ` nonconstant. -/
theorem generalizedTangentSpace_contMDiffMap_comp [PreconnectedSpace S']
    {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} {φ : C^∞⟮𝓘(ℝ, ℂ), S'; 𝓘(ℝ, ℂ), S⟯}
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hφ : IsPseudoholomorphic (ofComplexManifold ℂ S') (ofComplexManifold ℂ S) φ)
    (hne : ∃ x₁ x₂, u.comp φ x₁ ≠ u.comp φ x₂) (x : S') :
    generalizedTangentSpace I (u.comp φ) x = generalizedTangentSpace I u (φ x) := by
  have hφ' := isPseudoholomorphic_ofComplexManifold_iff.1 hφ
  obtain ⟨x₁, x₂, h⟩ := hne
  exact generalizedTangentSpace_comp u.contMDiff hJu ⟨φ x₁, φ x₂, h⟩ (.of_forall hφ')
    (not_eventuallyConst_of_ne hφ' (fun h' ↦ h (congrArg u h')) x)

/-- **The order of a critical point of a composite.** Let `u` be a nonconstant smooth
pseudoholomorphic curve on a connected Riemann surface `S`, and `φ : S' → S` a map of Riemann
surfaces, holomorphic near `x`, with local multiplicity `e` at `x`. Then `x` has order
`(e - 1) + e * ord(du; φ x)` as a critical point of `u ∘ φ`. If `φ` is constant near `x`, then
`e = 0` and both sides vanish. -/
theorem criticalPointOrder_comp (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {φ : S' → S} {x : S'} (hφ : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y) :
    criticalPointOrder I (u ∘ φ) x =
      localMultiplicity φ x - 1 + localMultiplicity φ x * criticalPointOrder I u (φ x) := by
  by_cases hφc : EventuallyConst φ (𝓝 x)
  · simp [criticalPointOrder_eq_zero_of_eventuallyConst (hφc.comp u),
      localMultiplicity_eq_zero_of_eventuallyConst hφc]
  obtain ⟨g, τ, F, a, heq, hg, hF, hF₀, -, he, he₀⟩ :=
    exists_leadingFactor_comp hu hJu hne hφ hφc
  rw [criticalPointOrder_def, leadingOrder_congr (heq.filter_mono nhdsWithin_le_nhds),
    leadingOrder_fderiv_comp_of_analyticOrderAt hg hF hF₀ he he₀]

/-- **Invariance of the order under reparametrization.** Composing a nonconstant smooth
pseudoholomorphic curve on a connected Riemann surface with a map of Riemann surfaces that is
holomorphic near `x` and has local multiplicity one at `x` does not change the order. -/
theorem criticalPointOrder_comp_of_localMultiplicity_eq_one (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {φ : S' → S} {x : S'} (hφ : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y)
    (hφ₁ : localMultiplicity φ x = 1) :
    criticalPointOrder I (u ∘ φ) x = criticalPointOrder I u (φ x) := by
  rw [criticalPointOrder_comp hu hJu hne hφ, hφ₁, Nat.sub_self, zero_add, one_mul]

/-- **Naturality of the order under biholomorphisms.** For a nonconstant smooth pseudoholomorphic
curve `u` on a connected Riemann surface `S` and a biholomorphism `ψ : S' → S`, a point `x` has the
same order as a critical point of `u ∘ ψ` as `ψ x` has for `u`. -/
theorem criticalPointOrder_comp_diffeomorph (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (ψ : S' ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) (x : S') :
    criticalPointOrder I (u ∘ ψ) x = criticalPointOrder I u (ψ x) :=
  criticalPointOrder_comp_of_localMultiplicity_eq_one hu hJu hne
    (.of_forall fun y ↦ ψ.contMDiff.mdifferentiable (by simp) y)
    (ψ.localMultiplicity_eq_one (by simp) x)

end Curve

variable (I) in
/-- The **total order of the critical points** of a curve `u : S → N` on a Riemann surface,
`Z(du) = Σ_x ord(du; x)`. For a nonconstant smooth pseudoholomorphic curve on a compact connected
Riemann surface the sum is finite (`TauCeti.finite_support_criticalPointOrder`), and it vanishes
exactly when the curve is an immersion (`TauCeti.totalCriticalPointOrder_eq_zero_iff`). -/
def totalCriticalPointOrder (u : S → N) : ℕ :=
  ∑ᶠ x, criticalPointOrder I u x

variable (I) in
/-- The total order of the critical points is the sum of the orders of all points. This is the
unfolding of `TauCeti.totalCriticalPointOrder`. -/
theorem totalCriticalPointOrder_def (u : S → N) :
    totalCriticalPointOrder I u = ∑ᶠ x, criticalPointOrder I u x :=
  (rfl)

section Curve

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℂ) ∞ S] [I.Boundaryless] [IsManifold I ∞ N]
  [PreconnectedSpace S] [CompactSpace S] {J : SmoothAlmostComplexStructure I N} {u : S → N}

/-- The order of each point as a critical point of a nonconstant smooth pseudoholomorphic curve on
a compact connected Riemann surface is at most the total order of the critical points. -/
theorem criticalPointOrder_le_totalCriticalPointOrder (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (x : S) : criticalPointOrder I u x ≤ totalCriticalPointOrder I u :=
  single_le_finsum x (finite_support_criticalPointOrder hu hJu hne) fun _ ↦ Nat.zero_le _

/-- **The total order vanishes exactly for immersions.** A nonconstant smooth pseudoholomorphic
curve on a compact connected Riemann surface has total critical order `Z(du) = 0` exactly when its
derivative is injective at every point. -/
theorem totalCriticalPointOrder_eq_zero_iff (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    totalCriticalPointOrder I u = 0 ↔ ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I u x) := by
  simp_rw [← criticalPointOrder_eq_zero_iff hu hJu hne]
  refine ⟨fun h x ↦ Nat.eq_zero_of_le_zero
    (h ▸ criticalPointOrder_le_totalCriticalPointOrder hu hJu hne x), fun h ↦ ?_⟩
  rw [totalCriticalPointOrder_def, finsum_congr h, finsum_zero]

omit [CompactSpace S] in
/-- **Naturality of the total order under biholomorphisms.** Reparametrizing a nonconstant smooth
pseudoholomorphic curve on a connected Riemann surface by a biholomorphism does not change the
total order of its critical points. -/
theorem totalCriticalPointOrder_comp_diffeomorph {S' : Type*} [TopologicalSpace S']
    [ChartedSpace ℂ S'] [IsManifold 𝓘(ℂ) ∞ S'] (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (ψ : S' ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) :
    totalCriticalPointOrder I (u ∘ ψ) = totalCriticalPointOrder I u := by
  simp only [totalCriticalPointOrder_def, criticalPointOrder_comp_diffeomorph hu hJu hne ψ]
  exact finsum_comp_equiv ψ.toEquiv

end Curve

end TauCeti
