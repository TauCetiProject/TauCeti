/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Diffeomorph.Extend
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Complex.Determinant
import TauCeti.Analysis.InnerProductSpace.Radial.Rescale
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Chart

/-!
# Collapsing a coordinate disc of a Riemann surface

Let `N` be a Riemann surface, `x₀ ∈ N`, and read `N` near `x₀` in the chart at `x₀`, with centre
`c`, the image of `x₀`. For radii `0 < δ < R` such that the closed disc of radius `δ` about `c`
lies in the chart, this file constructs a smooth family `ρ t`, `t ∈ [0, 1]`, of self-maps of `N`
(`TauCeti.exists_contMDiff_family_collapse_disc`) such that, writing `D` and `U` for the discs of
radii `δ` and `R` about `x₀` in the chart:

* `ρ 0` is the identity, and every `ρ t` maps `U` into itself and fixes every point outside a
  compact subset of `U`; so `ρ` is an isotopy from the identity, supported in `U`;
* `ρ 1` is constant on `D`, with value `x₀`;
* `ρ 1` has nonnegative Jacobian: it pulls every two-form taming the complex structure back to a
  form which is nonnegative on positively oriented pairs, although it is not injective.

In the chart, `ρ 1` is the radial rescaling `ζ ↦ c + b (|ζ - c|) (ζ - c)` of
`TauCeti.exists_radialRescale`, for a smooth nondecreasing profile `b` vanishing on `[0, δ]` and
equal to `1` beyond some radius smaller than `R`, and `ρ t` is the straight-line interpolation
`ζ ↦ ζ + t (ρ 1 ζ - ζ)`, which stays in every disc about `c` by convexity. The family is
transplanted from the chart to `N` by `TauCeti.chartExtend`, which keeps the joint smoothness in
`(t, x)`.

On the Riemann sphere `OnePoint ℂ` at `x₀ = ∞` the chart is `z ↦ 1 / z` onto all of `ℂ`, so every
pair of radii `0 < δ < R` is allowed. There `ρ 1` collapses a small round cap about `∞` to `∞`
without leaving a larger cap and without reversing orientation anywhere, and `t ↦ ρ t` is the
radial interpolation joining it to the identity. These are the maps by which the strip
reparametrization `TauCeti.stripReparam` straightens the diffeomorphism of `S² × S²` built from
two families of holomorphic spheres near the two cap spheres, in Gromov's recognition of the
standard symplectic `ℝ⁴` among symplectic four-manifolds standard at infinity: the family is the
input of `TauCeti.Diffeotopy.stripReparam`, and the sign of the Jacobian is the hypothesis on `ρ`
of `TauCeti.SmoothTwoForm.eval₂_mpullback_prod_stripReparam_pos_of_mem_right`.

The Jacobian is controlled through the chart. Holomorphic maps between Riemann surfaces have real
derivatives commuting with multiplication by `i`, hence of nonnegative determinant
(`MDifferentiableAt.det_mfderiv_nonneg`). Near a point `w` of the chart, `ρ 1` reads as a plane map
`φ` of nonnegative Jacobian between the chart and its inverse, so its derivative at `w` has
nonnegative determinant (`TauCeti.det_mfderiv_nonneg_of_eventuallyEq_extChartAt_symm_comp`); away
from the chart it is the identity near `w` (`TauCeti.det_mfderiv_chartExtend_nonneg`). A real-linear
map of nonnegative determinant between tangent planes of a Riemann surface keeps nonnegative every
two-form taming the complex structure on the images of positively oriented pairs
(`TauCeti.SmoothTwoForm.Tames.eval₂_map_nonneg_of_det_nonneg`).

## Main results

* `MDifferentiableAt.det_mfderiv_nonneg`: holomorphic maps between Riemann surfaces have
  nonnegative real Jacobian.
* `TauCeti.det_mfderiv_nonneg_of_eventuallyEq_extChartAt_symm_comp`: a self-map of a Riemann
  surface reading in a chart as a plane map of nonnegative Jacobian has nonnegative Jacobian.
* `TauCeti.det_mfderiv_chartExtend_nonneg`: so does the extension through a chart of a compactly
  supported plane map of nonnegative Jacobian.
* `TauCeti.SmoothTwoForm.Tames.eval₂_map_nonneg_of_det_nonneg`: a map of nonnegative determinant
  between tangent planes keeps a taming two-form nonnegative on positively oriented pairs.
* `TauCeti.exists_contMDiff_family_collapse_disc`: the radial collapse of a coordinate disc and
  its radial interpolation with the identity.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  American Mathematical Society Colloquium Publications **52** (2012), proof of Theorem 9.4.7 (ii)
  (the radial cutoff `ρ(ζ) = b(|ζ|) ζ` in a disc coordinate centred at `∞`, and the isotopy
  through radial interpolations).
-/

public section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ∞ N]

open SmoothAlmostComplexStructure

/-! ### Orientation of derivatives on a Riemann surface -/

/-- **Holomorphic maps preserve orientation.** The real derivative of a map between Riemann
surfaces which is holomorphic at `x`, read on the tangent planes `ℂ`, commutes with multiplication
by `i`, so has nonnegative determinant. -/
theorem _root_.MDifferentiableAt.det_mfderiv_nonneg {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [TopologicalSpace M'] [ChartedSpace ℂ M']
    [IsManifold 𝓘(ℂ) ∞ M'] {f : M → M'} {x : M} (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    0 ≤ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det := by
  refine le_of_le_of_eq (by positivity)
    (ContinuousLinearMap.det_eq_norm_sq_of_apply_I_smul _ fun v ↦ ?_).symm
  -- `ofComplexManifold_apply`, read at the points `x` and `f x` with the coercion beta-reduced.
  have hJ (y : M) : (ofComplexManifold ℂ M).toEndomorphism y v = Complex.I • v :=
    ofComplexManifold_apply y v
  have hJ' (y : M') (u : ℂ) : (ofComplexManifold ℂ M').toEndomorphism y u = Complex.I • u :=
    ofComplexManifold_apply y u
  have h := hf.mfderiv_ofComplexManifold_apply v
  beta_reduce at h
  rw [hJ] at h
  exact h.trans (hJ' _ _)

/-- **Jacobians on a Riemann surface are read in charts.** Let `f` be a self-map of a Riemann
surface which, near a point `w` of the chart at `x₀`, reads through the chart as a plane map `φ`
taking the image of `w` into the chart target. If `φ` is differentiable there with nonnegative
Jacobian determinant, then the real derivative of `f` at `w`, read on the tangent planes `ℂ`, has
nonnegative determinant. -/
theorem det_mfderiv_nonneg_of_eventuallyEq_extChartAt_symm_comp {f : N → N} {φ : ℂ → ℂ}
    {x₀ w : N} (hw : w ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source)
    (hφw : φ (extChartAt 𝓘(ℝ, ℂ) x₀ w) ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).target)
    (hf : f =ᶠ[𝓝 w] (extChartAt 𝓘(ℝ, ℂ) x₀).symm ∘ φ ∘ extChartAt 𝓘(ℝ, ℂ) x₀)
    (hφ : DifferentiableAt ℝ φ (extChartAt 𝓘(ℝ, ℂ) x₀ w))
    (hdet : 0 ≤ (fderiv ℝ φ (extChartAt 𝓘(ℝ, ℂ) x₀ w)).det) :
    0 ≤ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f w : ℂ →L[ℝ] ℂ).det := by
  -- The chart for the real model is the chart for the complex model.
  have hκℂ : extChartAt 𝓘(ℝ, ℂ) x₀ = extChartAt 𝓘(ℂ) x₀ := by
    rw [← modelWithCornersSelf_restrictScalars ℝ (𝕜' := ℂ),
      ModelWithCorners.extChartAt_restrictScalars]
  set κ := extChartAt 𝓘(ℝ, ℂ) x₀
  have hw' : w ∈ (chartAt ℂ x₀).source := by rwa [← extChartAt_source 𝓘(ℝ, ℂ)]
  have hκd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) κ w := hκℂ ▸ mdifferentiableAt_extChartAt hw'
  have hκsd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) κ.symm (φ (κ w)) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℂ)) (x := x₀) (hκℂ ▸ hφw)
    rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have hκr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ w :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, ℂ)) hw'
  have hκsr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ.symm (φ (κ w)) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (x := x₀) hφw
    rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h
  -- By the chain rule, the derivative of `f` is that of `φ` between those of `κ` and `κ⁻¹`.
  have hder := (hκsr.hasMFDerivAt.comp w
    (hφ.hasFDerivAt.hasMFDerivAt.comp w hκr.hasMFDerivAt)).congr_of_eventuallyEq_abuse hf
  -- Read on the tangent planes, which are all `ℂ`, the three derivatives compose.
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ.symm (φ (κ w))
  let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ w
  have hcomp : (A ∘L fderiv ℝ φ (κ w) ∘L B).det = A.det * ((fderiv ℝ φ (κ w)).det * B.det) := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, LinearMap.det_comp]
  rw [hder.mfderiv]
  exact le_of_le_of_eq (mul_nonneg hκsd.det_mfderiv_nonneg
    (mul_nonneg hdet hκd.det_mfderiv_nonneg)) hcomp.symm

/-- **Extensions through a chart keep nonnegative Jacobians.** Let `g` be a map of the plane
fixing every point outside a compact subset `K` of the target of the chart at `x₀` and mapping `K`
into itself, differentiable with nonnegative Jacobian determinant at the points of `K`. Then its
extension `TauCeti.chartExtend` through the chart, `κ⁻¹ ∘ g ∘ κ` on the chart and the identity
elsewhere, has nonnegative Jacobian at every point of the Riemann surface. -/
theorem det_mfderiv_chartExtend_nonneg [T2Space N] {g : ℂ → ℂ} {x₀ : N} {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, ℂ) x₀).target) (hgK : MapsTo g K K)
    (hg' : ∀ ζ ∉ K, g ζ = ζ) (hg : ∀ ζ ∈ K, DifferentiableAt ℝ g ζ)
    (hdet : ∀ ζ ∈ K, 0 ≤ (fderiv ℝ g ζ).det) (w : N) :
    0 ≤ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartExtend 𝓘(ℝ, ℂ) g x₀) w : ℂ →L[ℝ] ℂ).det := by
  set κ := extChartAt 𝓘(ℝ, ℂ) x₀
  by_cases hw : w ∈ κ.symm '' K
  · -- Near the moving points, the extension reads in the chart as `g`.
    obtain ⟨ζ, hζ, rfl⟩ := hw
    have hs : κ.symm ζ ∈ κ.source := κ.map_target (hKt hζ)
    refine det_mfderiv_nonneg_of_eventuallyEq_extChartAt_symm_comp (φ := g) hs ?_ ?_ ?_ ?_
    · rw [κ.right_inv (hKt hζ)]
      exact hKt (hgK hζ)
    · filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hs] with x hx
      rw [chartExtend_of_mem hx, comp_apply, comp_apply]
    · rw [κ.right_inv (hKt hζ)]
      exact hg ζ hζ
    · rw [κ.right_inv (hKt hζ)]
      exact hdet ζ hζ
  · -- Away from them, the extension is the identity near `w`.
    have hL : IsClosed (κ.symm '' K) :=
      (hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKt)).isClosed
    have hid : chartExtend 𝓘(ℝ, ℂ) g x₀ =ᶠ[𝓝 w] id := by
      filter_upwards [hL.isOpen_compl.mem_nhds hw] with x hx
      exact chartExtend_eq_self hg' hx
    rw [((hasMFDerivAt_id w).congr_of_eventuallyEq_abuse hid).mfderiv]
    exact le_of_le_of_eq zero_le_one LinearMap.det_id.symm

/-- **Maps of nonnegative Jacobian and taming forms.** Let `σ` be a two-form taming the complex
structure of a Riemann surface. A real-linear map `T` between tangent planes `T_x N` and `T_y N`,
both the plane `ℂ`, of nonnegative determinant sends every pair `(v, v')` with
`σ_x(v, v') > 0` to a pair with `σ_y(T v, T v') ≥ 0`. -/
theorem SmoothTwoForm.Tames.eval₂_map_nonneg_of_det_nonneg {σ : SmoothTwoForm 𝓘(ℝ, ℂ) N}
    (hσ : σ.Tames (ofComplexManifold ℂ N)) {x y : N} {T : ℂ →L[ℝ] ℂ} (hT : 0 ≤ T.det)
    {v v' : TangentSpace 𝓘(ℝ, ℂ) x} (h : 0 < σ.eval₂ x v v') :
    0 ≤ σ.eval₂ y (T v) (T v') := by
  -- Taming, read on the tangent planes `ℂ`, where the complex structure is multiplication by `i`.
  have hI (z : N) (u : ℂ) : (ofComplexManifold ℂ N).toEndomorphism z u = Complex.I • u :=
    ofComplexManifold_apply z u
  have hJ' (z : N) (u : ℂ) (hu : u ≠ 0) : 0 < σ.val z ![u, Complex.I • u] := by
    have h := SmoothTwoForm.tames_iff.1 hσ z u hu
    beta_reduce at h
    rw [hI] at h
    exact h.trans_eq (SmoothBundleForm.eval₂_apply σ z u _)
  have hJ (z : N) : 0 < σ.val z ![(1 : ℂ), Complex.I] := by
    simpa only [smul_eq_mul, mul_one] using hJ' z 1 one_ne_zero
  exact (ContinuousAlternatingMap.apply_map_nonneg_of_det_nonneg _ _ (hJ x) (hJ y).le hT
    (h.trans_eq (SmoothBundleForm.eval₂_apply σ x v v'))).trans_eq
      (SmoothBundleForm.eval₂_apply σ y _ _).symm

/-! ### The radial collapse in the plane -/

/-- A radial collapse of the plane about `c`: a smooth map sending the closed disc of radius `δ`
about `c` to `c`, fixing every point outside the open disc of radius `R`, mapping every open and
every closed disc about `c` into itself, and of nonnegative Jacobian. It is the radial rescaling
of `TauCeti.exists_radialRescale`, translated to `c`. -/
private theorem exists_collapse_plane (c : ℂ) {δ R : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ (∀ ζ ∈ closedBall c δ, g ζ = c) ∧
      (∀ ζ ∉ ball c R, g ζ = ζ) ∧ (∀ r, MapsTo g (ball c r) (ball c r)) ∧
      (∀ r, MapsTo g (closedBall c r) (closedBall c r)) ∧ ∀ ζ, 0 ≤ (fderiv ℝ g ζ).det := by
  obtain ⟨b, hρ, hρ0, hρ1, hρU, hρdet⟩ := exists_radialRescale (E := ℂ) hδ hδR
  set ρ := radialRescale (E := ℂ) b
  have hball (r : ℝ) : MapsTo (fun ζ ↦ c + ρ (ζ - c)) (ball c r) (ball c r) := fun ζ hζ ↦ by
    have h := hρU r (mem_ball_zero_iff.2 (mem_ball_iff_norm.1 hζ))
    rwa [mem_ball_zero_iff, ← add_sub_cancel_left c (ρ (ζ - c)), ← mem_ball_iff_norm] at h
  refine ⟨fun ζ ↦ c + ρ (ζ - c), contDiff_const.add (hρ.comp (contDiff_id.sub contDiff_const)),
    fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_, hball, fun r ζ hζ ↦ ?_, fun ζ ↦ ?_⟩
  · simp only [hρ0 (mem_closedBall_zero_iff.2 (mem_closedBall_iff_norm.1 hζ)), Pi.zero_apply,
      add_zero]
  · have h : ζ - c ∉ ball (0 : ℂ) R := by rwa [mem_ball_zero_iff, ← mem_ball_iff_norm]
    simp only [hρ1 h, id, add_sub_cancel]
  · -- A closed disc is the intersection of the larger open discs.
    refine mem_closedBall.2 (le_of_forall_gt fun s hs ↦ mem_ball.1 (hball s ?_))
    exact mem_ball.2 ((mem_closedBall.1 hζ).trans_lt hs)
  · rw [fderiv_const_add, fderiv_comp_sub]
    exact hρdet _

/-- The straight-line interpolation `Φ t ζ = ζ + t (g ζ - ζ)`, `t ∈ [0, 1]`, between the identity
and the radial collapse `g` of the plane about `c`: it is jointly smooth, fixes every point outside
the closed disc of radius `R`, maps every open and every closed disc about `c` into itself by
convexity, starts at the identity and ends at `g`. -/
private theorem exists_family_collapse_plane (c : ℂ) {δ R : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    ∃ Φ : unitInterval → ℂ → ℂ,
      ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun q : unitInterval × ℂ ↦ Φ q.1 q.2) ∧
      (∀ t, ∀ ζ ∉ closedBall c R, Φ t ζ = ζ) ∧ (∀ t r, MapsTo (Φ t) (ball c r) (ball c r)) ∧
      (∀ t r, MapsTo (Φ t) (closedBall c r) (closedBall c r)) ∧ Φ 0 = id ∧
      (∀ ζ ∈ closedBall c δ, Φ 1 ζ = c) ∧ ContDiff ℝ ∞ (Φ 1) ∧
      ∀ ζ, 0 ≤ (fderiv ℝ (Φ 1) ζ).det := by
  obtain ⟨g, hg, hgD, hgK, hgU, hgB, hgdet⟩ := exists_collapse_plane c hδ hδR
  have hΦ1 : (fun ζ ↦ ζ + ((1 : unitInterval) : ℝ) • (g ζ - ζ)) = g := by
    simp only [Set.Icc.coe_one, one_smul, add_sub_cancel]
  have hconvex {s : Set ℂ} (hs : Convex ℝ s) (hgs : MapsTo g s s) (t : unitInterval) :
      MapsTo (fun ζ ↦ ζ + (t : ℝ) • (g ζ - ζ)) s s := fun ζ hζ ↦
    hs.add_smul_sub_mem hζ (hgs hζ) t.property
  refine ⟨fun t ζ ↦ ζ + (t : ℝ) • (g ζ - ζ), contMDiff_snd.add
    ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).smul
      ((hg.contMDiff.comp contMDiff_snd).sub contMDiff_snd)), fun t ζ hζ ↦ ?_,
    fun t r ↦ hconvex (convex_ball c r) (hgU r) t,
    fun t r ↦ hconvex (convex_closedBall c r) (hgB r) t, funext fun ζ ↦ by simp, ?_, ?_, ?_⟩
  · simp only [hgK ζ fun h ↦ hζ (ball_subset_closedBall h), sub_self, smul_zero, add_zero]
  · simpa only [Set.Icc.coe_one, one_smul, add_sub_cancel] using hgD
  · beta_reduce
    rwa [hΦ1]
  · beta_reduce
    rwa [hΦ1]

/-! ### The radial collapse of a coordinate disc -/

/-- **The radial collapse of a coordinate disc and its isotopy to the identity.** Let `x₀` be a
point of a Riemann surface `N`, with image `c` under the chart `κ` at `x₀`, and let `0 < δ < R` be
radii such that the closed disc of radius `δ` about `c` lies in the chart target. Write
`U` for the part of the chart source sent into the open disc of radius `R` about `c`, and `D` for
the part sent into the closed disc of radius `δ`.
There is a family `ρ t`, `t ∈ [0, 1]`, of self-maps of `N`, jointly smooth in `t` and the point,
and a compact subset `K ⊆ U`, such that

* every `ρ t` fixes every point outside `K` and maps `U` into itself, and `ρ 0` is the identity;
* `ρ 1` sends every point of `D` to `x₀`;
* `ρ 1` has nonnegative Jacobian: for every two-form `σ` taming the complex structure of `N`, its
  derivative sends pairs `(v, v')` with `σ_w(v, v') > 0` to pairs on which `σ` is nonnegative.

In the chart, `ρ 1` is a radial rescaling about `c` and `ρ t` the straight-line interpolation
between the identity and `ρ 1`. -/
theorem exists_contMDiff_family_collapse_disc [T2Space N] (x₀ : N) {δ R : ℝ} (hδ : 0 < δ)
    (hδR : δ < R)
    (hδt : closedBall (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) δ ⊆ (extChartAt 𝓘(ℝ, ℂ) x₀).target) :
    ∃ (ρ : unitInterval → N → N) (K : Set N),
      ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun q : unitInterval × N ↦ ρ q.1 q.2) ∧
      IsCompact K ∧
      K ⊆ (extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
        extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) R ∧
      (∀ t, ∀ x ∉ K, ρ t x = x) ∧
      (∀ t, MapsTo (ρ t)
        ((extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
          extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) R)
        ((extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
          extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) R)) ∧
      ρ 0 = id ∧
      (∀ x ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
          extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' closedBall (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) δ, ρ 1 x = x₀) ∧
      ∀ σ : SmoothTwoForm 𝓘(ℝ, ℂ) N, σ.Tames (ofComplexManifold ℂ N) →
        ∀ (w : N) (v v' : TangentSpace 𝓘(ℝ, ℂ) w), 0 < σ.eval₂ w v v' →
          0 ≤ σ.eval₂ (ρ 1 w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ρ 1) w v)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ρ 1) w v') := by
  set κ := extChartAt 𝓘(ℝ, ℂ) x₀
  set c := κ x₀
  -- Some open disc of radius `min R (ε + δ)` lies in the chart target, and the moving points lie
  -- in the closed disc of an intermediate radius `R'`.
  obtain ⟨ε, hε, hεt⟩ := (isCompact_closedBall c δ).exists_cthickening_subset_open
    (isOpen_extChartAt_target x₀) hδt
  rw [cthickening_closedBall hε.le hδ.le] at hεt
  have hR : ball c (min R (ε + δ)) ⊆ κ.target :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_right _ _))).trans hεt
  obtain ⟨R', hδR', hR'R⟩ := exists_between (lt_min hδR (lt_add_of_pos_left δ hε))
  obtain ⟨Φ, hΦ, hΦK, hΦU, hΦB, hΦ0, hΦD, hΦ1, hΦdet⟩ := exists_family_collapse_plane c hδ hδR'
  have hKt : closedBall c R' ⊆ κ.target := (closedBall_subset_ball hR'R).trans hR
  have hKt' : closedBall c R' ⊆ interior κ.target := by
    rwa [(isOpen_extChartAt_target x₀).interior_eq]
  let ρ : unitInterval → N → N := fun t ↦ chartExtend 𝓘(ℝ, ℂ) (Φ t) x₀
  refine ⟨ρ, κ.symm '' closedBall c R', contMDiff_chartExtend hΦ (isCompact_closedBall c R') hKt'
    (fun t ↦ hΦB t R') hΦK, (isCompact_closedBall c R').image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono hKt), ?_, fun t x hx ↦ chartExtend_eq_self (hΦK t) hx,
    fun t ↦ ?_, by simp only [ρ, hΦ0, chartExtend_id], fun x hx ↦ ?_, fun σ hσ w v v' h ↦
      hσ.eval₂_map_nonneg_of_det_nonneg (det_mfderiv_chartExtend_nonneg (isCompact_closedBall c R')
        hKt (hΦB 1 R') (hΦK 1) (fun ζ _ ↦ hΦ1.differentiable (by simp) ζ) (fun ζ _ ↦ hΦdet ζ) w) h⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    refine ⟨κ.map_target (hKt hζ), ?_⟩
    rw [mem_preimage, κ.right_inv (hKt hζ)]
    exact ball_subset_ball (min_le_left _ _) (closedBall_subset_ball hR'R hζ)
  · -- On `U`, `ρ t` reads in the chart as `Φ t`, which maps the disc of radius `min R (ε + δ)` into
    -- itself and fixes the points outside it.
    rintro x ⟨hx, hxB⟩
    have hΦx : Φ t (κ x) ∈ ball c R ∩ κ.target := by
      by_cases hxR : κ x ∈ ball c (min R (ε + δ))
      · exact ⟨ball_subset_ball (min_le_left _ _) (hΦU t _ hxR), hR (hΦU t _ hxR)⟩
      · rw [hΦK t _ fun h ↦ hxR (closedBall_subset_ball hR'R h)]
        exact ⟨hxB, κ.map_source hx⟩
    simp only [ρ]
    rw [chartExtend_of_mem hx]
    exact ⟨κ.map_target hΦx.2, by rw [mem_preimage, κ.right_inv hΦx.2]; exact hΦx.1⟩
  · simp only [ρ]
    rw [chartExtend_of_mem hx.1, hΦD _ hx.2, κ.left_inv (mem_extChartAt_source x₀)]

end TauCeti
