/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PiecewisePath.Velocity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Moving the endpoint of a curve with velocities in an open set

Let `C` be an open set of tangent vectors of a manifold without boundary. If `γ` is a piecewise
`C¹` curve on `[a, b]` whose one-sided velocities lie in `C`, then every point `q` close enough to
`γ b` is the endpoint of another such curve on `[a, b]` starting at `γ a`: follow `γ` up to a
parameter `s₀` close to `b`, then run along a straight segment, read in the chart at `γ b`, from
`γ s₀` to `q`. For `s₀` close to `b` and `q` close to `γ b`, the velocity of that segment is close
to the left velocity of `γ` at `b`, so it stays in `C`.

Consequently, the endpoints of the curves from a fixed point with velocities in `C` form an open
set. Applied to the future-directed timelike vectors of a time orientation, this is the openness of
the chronological future of a point in a spacetime with a continuous metric.

## Main results

* `TauCeti.Manifold.exists_isPiecewiseC1CurveWithVelocityIn_of_mem`: every point with a tangent
  vector in an open set `C` is the endpoint of a curve with velocities in `C`.
* `TauCeti.Manifold.IsPiecewiseC1CurveWithVelocityIn.eventually_exists_endpoint_eq`: the points
  near `γ b` are endpoints of curves on `[a, b]` from `γ a` with velocities in `C`.
* `TauCeti.Manifold.isOpen_setOf_exists_isPiecewiseC1CurveWithVelocityIn`: the endpoints of the
  curves from a point with velocities in an open set `C` form an open set.

## References

* J. Sbierski, *The `C⁰`-inextendibility of the Schwarzschild spacetime and the spacelike diameter
  in Lorentzian geometry*, J. Differential Geom. **108** (2018), Proposition 2.6.
-/

public section

open Bundle Filter Metric Set
open scoped Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {C : Set (TangentBundle I M)} {γ : ℝ → M} {a b : ℝ}

/-- The pairs `(y, w)` of a point `y` of the target of the extended chart at `x` and a chart
vector `w` such that the tangent vector at `(extChartAt I x).symm y` represented by `w` lies in
`C`. -/
private def chartPairs (C : Set (TangentBundle I M)) (x : M) : Set (E × E) :=
  {z | z.1 ∈ (extChartAt I x).target ∧ TotalSpace.mk' E ((extChartAt I x).symm z.1)
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm z.1 z.2) ∈ C}

/-- Read in the extended chart at `x`, the tangent vectors lying in an open set `C` form an open set
of pairs of a chart point and a chart vector. -/
private theorem isOpen_chartPairs (hC : IsOpen C) (x : M) : IsOpen (chartPairs C x) := by
  have hV : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  have he : Continuous fun z : E × E ↦ (⟨z.1, z.2⟩ : TangentBundle 𝓘(ℝ, E) E) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous
  have hT := (((contMDiffOn_extChartAt_symm (n := 1) x).continuousOn_tangentMapWithin le_rfl
    hV.uniqueMDiffOn).comp he.continuousOn
      fun z (hz : z ∈ (extChartAt I x).target ×ˢ univ) ↦ hz.1).isOpen_inter_preimage
      (hV.prod isOpen_univ) hC
  convert hT using 1
  ext z
  simp only [chartPairs, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true,
    mem_preimage, Function.comp_apply]
  refine and_congr_right fun hz ↦ ?_
  simp only [tangentMapWithin, mfderivWithin_of_mem_nhds (hV.mem_nhds hz)]

/-- Read in the chart at `x`, a tangent vector at `x` that lies in `C` gives a pair of
`chartPairs C x`. -/
private theorem mk_mem_chartPairs {x : M} {v : TangentSpace I x} (hv : TotalSpace.mk' E x v ∈ C) :
    (⟨extChartAt I x x, v⟩ : E × E) ∈ chartPairs C x := by
  refine ⟨mem_extChartAt_target _, ?_⟩
  have hid : mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x) =
      ContinuousLinearMap.id ℝ _ := by
    simpa only [mfderivWithin_univ, I.range_eq_univ] using
      mfderivWithin_range_extChartAt_symm (I := I) (x := x)
  convert hv using 1
  dsimp only
  rw [hid]
  exact congrArg (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) y v) (extChartAt_to_inv _)

/-- Read in the chart at `γ b`, the left velocity at `b` of a curve on `[a, b]` with velocities in
`C` gives a pair of `chartPairs C (γ b)`. -/
private theorem mk_curveVelocityWithin_mem_chartPairs
    (h : IsPiecewiseC1CurveWithVelocityIn C γ a b) :
    (⟨extChartAt I (γ b) (γ b), curveVelocityWithin I γ (Iic b) b⟩ : E × E) ∈
      chartPairs C (γ b) := by
  have hmem := h.left_mem b ⟨h.lt, le_rfl⟩
  rw [curveVelocityLiftWithin_apply] at hmem
  exact mk_mem_chartPairs hmem

/-- A straight segment `t ↦ y + (t - s₀) • w`, read in the extended chart at `x`, is a curve on
`[s₀, b]` with velocities in `C` as soon as each pair `(y + (t - s₀) • w, w)` is in
`chartPairs C x`. -/
private theorem isPiecewiseC1CurveWithVelocityIn_extChartAt_symm_segment {x : M} {y w : E}
    {s₀ : ℝ} (hs : s₀ < b) (hseg : ∀ t ∈ Icc s₀ b, (y + (t - s₀) • w, w) ∈ chartPairs C x) :
    IsPiecewiseC1CurveWithVelocityIn C (fun t ↦ (extChartAt I x).symm (y + (t - s₀) • w))
      s₀ b := by
  have hℓ (t : ℝ) : HasDerivAt (fun t ↦ y + (t - s₀) • w) w t := by
    simpa using (((hasDerivAt_id t).sub_const s₀).smul_const w).const_add y
  refine .of_contMDiffOn hs ((contMDiffOn_extChartAt_symm x).comp
    (by fun_prop : ContDiff ℝ 1 fun t ↦ y + (t - s₀) • w).contMDiff.contMDiffOn
      fun t ht ↦ (hseg t ht).1) fun t ht ↦ ?_
  have hu := uniqueDiffOn_Icc hs t ht
  have hv := curveVelocityWithin_map (γ := fun t ↦ y + (t - s₀) • w) (s := Icc s₀ b)
    (((contMDiffOn_extChartAt_symm (n := 1) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (hseg t ht).1)).mdifferentiableAt one_ne_zero) hu
    (hℓ t).differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  rw [curveVelocityWithin_eq_derivWithin, (hℓ t).hasDerivWithinAt.derivWithin hu] at hv
  rw [curveVelocityLiftWithin_apply]
  exact hv ▸ (hseg t ht).2

/-- **Points with a tangent vector in an open set `C` are endpoints of curves with velocities in
`C`.** On a manifold without boundary, if a tangent vector at `x` lies in an open set `C` of tangent
vectors, then `x` is the endpoint of a piecewise `C¹` curve with one-sided velocities in `C`, on an
interval `[a, b]` with any given `b`. -/
theorem exists_isPiecewiseC1CurveWithVelocityIn_of_mem (hC : IsOpen C) {x : M}
    {v : TangentSpace I x} (hv : TotalSpace.mk' E x v ∈ C) (b : ℝ) :
    ∃ γ a, IsPiecewiseC1CurveWithVelocityIn C γ a b ∧ γ b = x := by
  let w : E := v
  have hcont : Continuous fun t : ℝ ↦ (extChartAt I x x - (b - t) • w, w) := by fun_prop
  have hev : ∀ᶠ t in 𝓝[≤] b, (extChartAt I x x - (b - t) • w, w) ∈ chartPairs C x :=
    nhdsWithin_le_nhds <| hcont.continuousAt.preimage_mem_nhds <|
      (isOpen_chartPairs hC x).mem_nhds (by simpa using mk_mem_chartPairs hv)
  obtain ⟨a, hab, ha⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 hev
  refine ⟨_, a, isPiecewiseC1CurveWithVelocityIn_extChartAt_symm_segment
    (x := x) (y := extChartAt I x x - (b - a) • w) (w := w) hab fun t ht ↦ ?_, ?_⟩
  · have hpt : extChartAt I x x - (b - a) • w + (t - a) • w = extChartAt I x x - (b - t) • w := by
      module
    rw [hpt]
    exact ha ht
  · simp

/-- Let `ball (φ x) ρ ×ˢ ball v ρ ⊆ chartPairs C x`, where `φ` is the extended chart at `x`. If a
curve with velocities in `C` on `[a, s₀]` ends at a point whose chart image lies in `ball (φ x) ρ`,
and `q` is a point of the chart with `φ q ∈ ball (φ x) ρ` such that the constant velocity
`(b - s₀)⁻¹ • (φ q - φ (γ s₀))` of the chart segment from `γ s₀` to `q` on `[s₀, b]` lies in
`ball v ρ`, then appending that segment gives a curve with velocities in `C` on `[a, b]` from
`γ a` to `q`. -/
private theorem exists_if_le_extChartAt_symm_segment {x q : M} {v : E} {ρ s₀ : ℝ}
    (hρ : ball (extChartAt I x x) ρ ×ˢ ball v ρ ⊆ chartPairs C x)
    (h : IsPiecewiseC1CurveWithVelocityIn C γ a s₀) (hs₀ : s₀ < b)
    (hsrc : γ s₀ ∈ (extChartAt I x).source)
    (hnear : extChartAt I x (γ s₀) ∈ ball (extChartAt I x x) ρ)
    (hq : q ∈ (extChartAt I x).source) (hqnear : extChartAt I x q ∈ ball (extChartAt I x x) ρ)
    (hw : (b - s₀)⁻¹ • (extChartAt I x q - extChartAt I x (γ s₀)) ∈ ball v ρ) :
    ∃ δ, IsPiecewiseC1CurveWithVelocityIn C δ a b ∧ δ a = γ a ∧ δ b = q := by
  set φ := extChartAt I x
  set w := (b - s₀)⁻¹ • (φ q - φ (γ s₀))
  have hε : 0 < b - s₀ := sub_pos.2 hs₀
  -- The points of the segment lie in the convex set `ball (φ x) ρ`.
  have hσ := isPiecewiseC1CurveWithVelocityIn_extChartAt_symm_segment (C := C) (x := x)
    (y := φ (γ s₀)) (w := w) hs₀ fun t ht ↦ by
      refine hρ (mk_mem_prod ?_ hw)
      have hlam : (t - s₀) * (b - s₀)⁻¹ ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (sub_nonneg.2 ht.1) (inv_nonneg.2 hε.le),
          (inv_mul_le_one₀ hε).2 (sub_le_sub_right ht.2 s₀) |>.trans_eq' (mul_comm _ _)⟩
      simpa only [w, smul_smul] using (convex_ball (φ x) ρ).add_smul_sub_mem hnear hqnear hlam
  have hσ₀ : φ.symm (φ (γ s₀) + (s₀ - s₀) • w) = γ s₀ := by
    rw [sub_self, zero_smul, add_zero]
    exact φ.left_inv hsrc
  have hσb : φ.symm (φ (γ s₀) + (b - s₀) • w) = q := by
    rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_sub_cancel]
    exact φ.left_inv hq
  refine ⟨fun t ↦ if t ≤ s₀ then γ t else φ.symm (φ (γ s₀) + (t - s₀) • w),
    h.if_le hσ hσ₀.symm, ite_eq_left h.lt.le, ?_⟩
  simp only [ite_eq_right (not_le.2 hs₀), hσb]

/-- **Moving the endpoint of a curve with velocities in an open set.** On a manifold without
boundary, if `γ` is a piecewise `C¹` curve on `[a, b]` with one-sided velocities in an open set `C`
of tangent vectors, then every point near `γ b` is the endpoint of a piecewise `C¹` curve on
`[a, b]` from `γ a` with velocities in `C`. -/
theorem IsPiecewiseC1CurveWithVelocityIn.eventually_exists_endpoint_eq (hC : IsOpen C)
    (h : IsPiecewiseC1CurveWithVelocityIn C γ a b) :
    ∀ᶠ q in 𝓝 (γ b), ∃ δ, IsPiecewiseC1CurveWithVelocityIn C δ a b ∧ δ a = γ a ∧ δ b = q := by
  set x := γ b
  set φ := extChartAt I x
  have hb : b ∈ Ioc a b := ⟨h.lt, le_rfl⟩
  -- The left velocity `v` of `γ` at `b` is the derivative of the chart reading `φ ∘ γ` there, and
  -- a ball around `(φ x, v)` lies in the open set `chartPairs C x`.
  obtain ⟨u, hub, hau, -⟩ := h.isPiecewiseContMDiffOn.exists_contMDiffOn_Icc_left hb
  have hγ := h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Iic one_ne_zero hb
  set v : E := curveVelocityWithin I γ (Iic b) b
  have hd : HasDerivWithinAt (φ ∘ γ) v (Iic b) b :=
    hasDerivWithinAt_extChartAt_comp_curve (hasMFDerivWithinAt_curveVelocityWithin hγ)
  obtain ⟨ρ, hρ, hρO⟩ : ∃ ρ > 0, ball (φ x) ρ ×ˢ ball v ρ ⊆ chartPairs C x := by
    obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 (isOpen_chartPairs hC x) _
      (mk_curveVelocityWithin_mem_chartPairs h)
    exact ⟨ρ, hρ, by rwa [ball_prod_same]⟩
  -- Choose `s₀ < b` close to `b`: `γ s₀` lies in the chart, close to `γ b`, and the difference
  -- quotient of `φ ∘ γ` between `s₀` and `b` is close to `v`.
  have hle : 𝓝[<] b ≤ 𝓝[≤] b := nhdsWithin_mono b Iio_subset_Iic_self
  have h₁ : ∀ᶠ s in 𝓝[<] b, s ∈ Ioo u b := Ioo_mem_nhdsLT hub
  have h₂ : ∀ᶠ s in 𝓝[<] b, γ s ∈ φ.source :=
    hle <| hγ.continuousWithinAt.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds x)
  have h₃ : ∀ᶠ s in 𝓝[<] b, φ (γ s) ∈ ball (φ x) (ρ / 2) :=
    hle <| hd.continuousWithinAt.preimage_mem_nhdsWithin (ball_mem_nhds _ (half_pos hρ))
  have h₄ : ∀ᶠ s in 𝓝[<] b, slope (φ ∘ γ) b s ∈ ball v (ρ / 2) :=
    ((hasDerivWithinAt_iff_tendsto_slope.1 hd).mono_left (by rw [Iic_sdiff_right])).eventually
      (ball_mem_nhds v (half_pos hρ))
  obtain ⟨s₀, ⟨hs₀u, hs₀b⟩, hs₀src, hs₀near, hs₀slope⟩ := (h₁.and (h₂.and (h₃.and h₄))).exists
  have hε : 0 < b - s₀ := sub_pos.2 hs₀b
  have hr : 0 < min (ρ / 2) ((b - s₀) * (ρ / 2)) :=
    lt_min (half_pos hρ) (mul_pos hε (half_pos hρ))
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    (continuousAt_extChartAt (I := I) x).preimage_mem_nhds (ball_mem_nhds (φ x) hr)]
    with q hq hqφ
  rw [mem_preimage, mem_ball] at hqφ
  refine exists_if_le_extChartAt_symm_segment hρO (h.mono le_rfl (hau.trans_lt hs₀u) hs₀b.le)
    hs₀b hs₀src (ball_subset_ball (half_le_self hρ.le) hs₀near) hq
    (ball_subset_ball ((min_le_left _ _).trans (half_le_self hρ.le)) hqφ) ?_
  -- The velocity of the segment differs from the difference quotient by `(b - s₀)⁻¹ • (φ q - φ x)`.
  rw [mem_ball, ← add_halves ρ, dist_eq_norm]
  have hsplit : (b - s₀)⁻¹ • (φ q - φ (γ s₀)) - v =
      (slope (φ ∘ γ) b s₀ - v) + (b - s₀)⁻¹ • (φ q - φ x) := by
    rw [slope_comm, slope_def_module]
    simp only [Function.comp_apply, smul_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans_lt (add_lt_add (by rwa [← dist_eq_norm]) ?_)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_lt_iff₀ hε, ← dist_eq_norm]
  exact hqφ.trans_le (min_le_right _ _)

/-- **The endpoints of the curves with velocities in an open set form an open set.** On a manifold
without boundary, for an open set `C` of tangent vectors and a point `p`, the endpoints of the
piecewise `C¹` curves from `p` with one-sided velocities in `C` form an open set. -/
theorem isOpen_setOf_exists_isPiecewiseC1CurveWithVelocityIn (hC : IsOpen C) (p : M) :
    IsOpen {q | ∃ γ a b, γ a = p ∧ γ b = q ∧ IsPiecewiseC1CurveWithVelocityIn C γ a b} := by
  refine isOpen_iff_mem_nhds.2 fun q ⟨γ, a, b, hγa, hγb, h⟩ ↦ ?_
  subst hγa hγb
  filter_upwards [h.eventually_exists_endpoint_eq hC] with q ⟨δ, hδ, hδa, hδb⟩
  exact ⟨δ, a, b, hδa, hδb, hδ⟩

end TauCeti.Manifold
