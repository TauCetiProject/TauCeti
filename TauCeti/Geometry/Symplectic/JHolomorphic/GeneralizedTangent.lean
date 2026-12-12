/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LeadingFactor
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
public import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface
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
import TauCeti.Topology.VectorBundle.Pullback

/-!
# The generalized tangent bundle of a pseudoholomorphic curve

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

## Main definitions

* `TauCeti.generalizedTangentSpace I u x`: the fibre of the generalized tangent bundle at `x`.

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
* `TauCeti.hasLocalContMDiffSubbundleFrames_generalizedTangentSpace`: the fibres have smooth local
  frames of size two in the pullback of the tangent bundle.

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
  have h₀ : F (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ≠ 0 := fun h ↦
    one_ne_zero (hinj _ hmem (by rw [h, zero_apply, zero_apply]))
  exact leadingRange_eq (hF.continuousAt (ball_mem_nhds _ hr)) h₀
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
  have hxa : φ x ≠ φ x₀ := fun h ↦ hxx (φ.injOn hx (mem_extChartAt_source x₀) h)
  have hpow : (φ x - φ x₀) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hxa)
  -- The derivative of `g` at `φ x` is nonzero, and has the range of `F (φ x)`.
  have hF₁ : fderiv ℝ g (φ x) ((φ x - φ x₀) ^ k)⁻¹ ≠ 0 := by
    rw [hfac _ hxr, ContinuousLinearMap.comp_apply, lsmul_apply, smul_eq_mul,
      mul_inv_cancel₀ hpow]
    exact fun h ↦ one_ne_zero (hinj _ hxr (h.trans (map_zero _).symm))
  have hdiff : DifferentiableAt ℝ g (φ x) := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at hF₁
    exact hF₁ rfl
  have hrange : (fderiv ℝ g (φ x)).range = (F (φ x)).range :=
    (injective_iff_and_range_eq_of_eq_comp_lsmul_sub_pow (hfac _ hxr) hxa).2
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
  set φ := extChartAt 𝓘(ℝ, ℂ) x₀
  set τ := trivializationAt E (TangentSpace I) (u x₀)
  let e := trivializationAt E ((u : S → N) *ᵖ (TangentSpace I)) x₀
  let U := φ.source ∩ φ ⁻¹' ball (φ x₀) r
  have hUe : U ⊆ e.baseSet := fun x hx ↦ by
    have h := hs _ hx.2
    rwa [φ.left_inv hx.1, extChartAt_source] at h
  have hmem (x : S) (hx : x ∈ U) (v : E) :
      v ∈ (F (φ x)).range ↔ e.symm x v ∈ generalizedTangentSpace I u x := by
    have hux : u x ∈ τ.baseSet := hUe hx
    have he : e.symm x v = τ.symm (u x) v := Trivialization.symm_pullback τ u hux v
    have hC : τ.continuousLinearMapAt ℝ (u x) (τ.symm (u x) v) = v := by
      rw [τ.continuousLinearMapAt_apply_of_mem (R := ℝ) hux, τ.apply_mk_symm hux]
    have key := mem_generalizedTangentSpace_iff_trivializationAt (u.contMDiff.of_le (by simp)) hr
      hs hF.continuousOn hinj hfac hx.1 hx.2 (τ.symm (u x) v)
    rw [hC] at key
    rw [he]
    exact key.symm
  have hFφ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] E) ∞ (fun x ↦ F (φ x)) U :=
    hF.contMDiffOn.comp (contMDiffOn_extChartAt.mono fun y hy ↦ by
      rw [← extChartAt_source 𝓘(ℝ, ℂ)]
      exact hy.1) fun x hx ↦ hx.2
  refine ⟨U, isOpen_extChartAt_preimage' x₀ isOpen_ball,
    ⟨mem_extChartAt_source x₀, mem_ball_self hr⟩,
    fun i x ↦ e.symm x (F (φ x) (Complex.basisOneI i)), ?_, fun i ↦ ?_⟩
  · exact e.isSubbundleFrameOn_symm_comp hUe hFφ.continuousOn Complex.basisOneI
      (fun x hx ↦ hinj _ hx.2) hmem
  · exact e.contMDiffOn_section_symm hUe (hFφ.clm_apply contMDiffOn_const)

end Curve

end TauCeti
