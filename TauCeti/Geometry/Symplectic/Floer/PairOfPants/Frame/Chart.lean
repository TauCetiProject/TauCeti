/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Frame.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Frame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Compact
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Charts along a map of the pair of pants into a closed manifold

Let `u : S → M` be a map of the pair of pants `S = ℂ ∖ {0, 1}` into a closed manifold and let
`F z : W ≃ T_{u z} M` be a frame along `u` which converges along the cylindrical ends to frames
along the asymptotic loops (`TauCeti.Floer.IsPairOfPantsFrame`). Maps near `u` are written as
`v z = Φ z (ξ z)` in a chart `Φ z : W → M` centred at `u z` with derivative `F z` at `0`. In these
coordinates the Floer equation for `v` is an equation for the vector-valued function `ξ`, to which
the theory of nonlinear operators between Banach spaces applies.

Since `S` is not compact, it matters that the size of the charts does not shrink along the ends.
This file proves that it does not: there is one radius `r > 0` for all `z ∈ S`. The chart is the
exponential chart of a Riemannian metric in the frame `F`, and the radius is uniform because the
values of a frame with asymptotic frames, together with its limits, form a compact set, so that the
frame is bounded above and below for every metric.

## Main results

* `TauCeti.Floer.IsPairOfPantsFrame.exists_pos_forall_norm_bounds`: a frame with asymptotic frames
  is bounded above and below on the whole pair of pants, for every continuous Riemannian metric.
* `TauCeti.Floer.IsPairOfPantsFrame.exists_pos_forall_injOn_riemannianExpChart`: for a given
  metric on a closed manifold, the exponential chart along `u` in the frame has a uniform radius,
  uniform derivative bounds, and values covering a uniform neighbourhood of `u z`.
* `TauCeti.Floer.IsPairOfPantsFrame.exists_contMDiffOn_chart`: the resulting existence of a `C^n`
  chart along `u`, with no reference to a metric.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  (2012), Section 3.1 (the nonlinear operator near `u` in the coordinates `exp_u ξ`).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, thesis, ETH Zürich
  (1995), Section 2.1 (the manifold of maps on a surface with cylindrical ends).
-/

public section

noncomputable section

open Bundle Filter Function Manifold Set TauCeti.Manifold TauCeti.ThricePuncturedSphere
open scoped ContDiff Manifold Topology

namespace TauCeti.Floer.IsPairOfPantsFrame

open SmoothTwoForm

local notation "𝕀" => unitInterval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ω₀ : SymplecticForm W}
  {u : ℝ × ℝ → M} {y : Puncture → M} {γ : ∀ q, Path (y q) (y q)}
  {F : ∀ z, W ≃L[ℝ] TangentSpace I (u z)} {ρ : ∀ q t, W ≃L[ℝ] TangentSpace I (γ q t)}

omit [FiniteDimensional ℝ E] in
/-- Convergence of a frame with asymptotic frames, in the positive end chart of an end and at an
angular coordinate `t ∈ [0, 1]`: the limit is the asymptotic frame at `t` on an input end and at
`1 - t` on the output end, whose angular coordinate is reversed. -/
private theorem tendsto_positiveEndChart_Icc (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) (q : Puncture)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : W) :
    let t' : 𝕀 := projIcc 0 1 zero_le_one (if q = .inf then 1 - t else t)
    Tendsto (fun z ↦ (⟨u (positiveEndChart q z), F (positiveEndChart q z) v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 t) (𝓝 ⟨γ q t', ρ q t' v⟩) := by
  intro t'
  have h := hF.tendsto_positiveEndChart q t' v
  by_cases hq : q = .inf
  · subst hq
    have ht' : ((t' : 𝕀) : ℝ) = 1 - t := by
      simp only [t', ite_true]
      exact congrArg Subtype.val
        (projIcc_of_mem zero_le_one ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    -- Shift the angular coordinate by the period.
    have hs : Tendsto (fun z : ℝ × ℝ ↦ (z.1, z.2 - 1)) (atTop ×ˢ 𝓝 t)
        (atTop ×ˢ 𝓝 (Puncture.inf.endSign * (t' : ℝ))) :=
      tendsto_id.prodMap ((continuous_id.sub continuous_const).tendsto' _ _ (by
        rw [ht', Puncture.endSign_inf]; simp))
    refine (h.comp hs).congr fun z ↦ ?_
    have hz : positiveEndChart .inf (z.1, z.2 - 1) = positiveEndChart .inf z := by
      simpa using (positiveEndChart_add_one .inf z.1 (z.2 - 1)).symm
    exact congrArg (fun w ↦ (⟨u w, F w v⟩ : TangentBundle I M)) hz
  · have ht' : ((t' : 𝕀) : ℝ) = t := by
      simp only [t', hq, ite_false]
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    rwa [Puncture.endSign_eq_one hq, one_mul, ht'] at h

omit [FiniteDimensional ℝ E] in
/-- The frames `F z`, `z ∈ S`, of a frame with asymptotic frames lie in a compact set of symplectic
frames of `M`. -/
private theorem exists_isCompact_forall_exists_eq (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) :
    ∃ C : Set (SymplecticFrameSpace σ ω₀), IsCompact C ∧ ∀ z ∈ thricePuncturedSphereReal,
      ∃ p ∈ C, ∀ v, (⟨u z, F z v⟩ : TangentBundle I M) = ⟨p.point, p.frame v⟩ := by
  classical
  let P (q : Puncture) (t : 𝕀) : SymplecticFrameSpace σ ω₀ :=
    ⟨γ q t, ρ q t, (hF.isSymplecticFrame q).apply_apply t⟩
  have hP (q : Puncture) : Continuous (P q) := (hF.isSymplecticFrame q).continuous_mk
  let g (z : ℝ × ℝ) : SymplecticFrameSpace σ ω₀ :=
    if h : z ∈ thricePuncturedSphereReal then ⟨u z, F z, hF.apply_apply z h⟩ else P .inf 0
  have hg {z : ℝ × ℝ} (h : z ∈ thricePuncturedSphereReal) (v : W) :
      (⟨u z, F z v⟩ : TangentBundle I M) = ⟨(g z).point, (g z).frame v⟩ := by
    rw [show g z = ⟨u z, F z, hF.apply_apply z h⟩ from dite_eq_left h]
  refine ⟨_, isCompact_image_union_iUnion_image_of_tendsto_positiveEndChart (g := g)
    (R := fun q t ↦ P q (projIcc 0 1 zero_le_one (if q = .inf then 1 - t else t)))
    (hF.continuousOn_symplecticFrameSpace_lift fun _ hz ↦ hg hz) (fun q ↦ ?_)
    (fun q t ht ↦ SymplecticFrameSpace.tendsto_nhds_iff.2 fun v ↦ ?_),
    fun z hz ↦ ⟨g z, Or.inl (mem_image_of_mem g hz), hg hz⟩⟩
  · refine ((hP q).comp (continuous_projIcc.comp ?_)).continuousOn
    split_ifs <;> fun_prop
  · refine (hF.tendsto_positiveEndChart_Icc q ht v).congr' ?_
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 t)] with z hz
    exact hg (positiveEndChart_mem_thricePuncturedSphereReal hz) v

/-- **A frame with asymptotic frames is bounded above and below.** For a frame along a map of the
pair of pants which converges to frames along the asymptotic loops, and a continuous Riemannian
metric on `M`, there are constants `a > 0` and `b` with `a ‖v‖ ≤ ‖F z v‖ ≤ b ‖v‖` on the whole pair
of pants. -/
theorem exists_pos_forall_norm_bounds [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) :
    ∃ a > 0, ∃ b, ∀ z ∈ thricePuncturedSphereReal, ∀ v,
      a * ‖v‖ ≤ ‖F z v‖ ∧ ‖F z v‖ ≤ b * ‖v‖ := by
  have : FiniteDimensional ℝ W := (ρ .inf 0).symm.toLinearEquiv.finiteDimensional
  obtain ⟨C, hC, hFC⟩ := hF.exists_isCompact_forall_exists_eq
  -- The norm of `p v` is positive and continuous in the frame `p ∈ C` and the unit vector `v`.
  have hcont : Continuous fun q : SymplecticFrameSpace σ ω₀ × W ↦ ‖q.1.frame q.2‖ :=
    (TauCeti.continuous_norm_bundle E (TangentSpace I : M → Type _)).comp
      SymplecticFrameSpace.continuous_totalSpaceMk_frame_apply
  have hCS := hC.prod (isCompact_sphere (0 : W) 1)
  obtain ⟨a, ha, hle⟩ := hCS.exists_forall_le' hcont.continuousOn (a := 0) fun q hq ↦
    norm_pos_iff.2 fun h ↦ by
      have h0 := q.1.frame.map_eq_zero_iff.1 h
      simpa [h0] using hq.2
  obtain ⟨b, hb⟩ := hCS.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨a, ha, b, fun z hz v ↦ ?_⟩
  obtain ⟨p, hp, hpF⟩ := hFC z hz
  have hv : ‖F z v‖ = ‖p.frame v‖ :=
    congrArg (fun x : TangentBundle I M ↦ ‖x.snd‖) (hpF v)
  rw [hv]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hmem : (p, ‖v‖⁻¹ • v) ∈ C ×ˢ Metric.sphere (0 : W) 1 := ⟨hp, by simp [norm_smul, hn.ne']⟩
  have h1 := hle _ hmem
  have h2 := (Real.le_norm_self _).trans (hb _ hmem)
  simp only [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul] at h1 h2
  exact ⟨(le_div_iff₀ hn).1 h1, (div_le_iff₀ hn).1 h2⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- **Uniform exponential charts along a pair of pants.** Let `F` be a frame with asymptotic frames
along a map `u` of the pair of pants `S` into a closed Riemannian manifold. There are a radius
`r > 0`, constants `a > 0` and `b`, and an open neighbourhood `D` of the diagonal of `M` such that
for every `z ∈ S`, the exponential chart `Φ z y = exp_{u z} (F z y)` has the following properties
on the ball of radius `r`:

* the vectors `F z y` lie in the domain of the exponential map, and `Φ z` is injective;
* the derivative of `Φ z` is invertible, bounded by `a` from below and by `b` from above;
* the values of `Φ z` include every `x` with `(u z, x) ∈ D`. -/
theorem exists_pos_forall_injOn_riemannianExpChart
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) :
    let Φ := riemannianExpChart I u fun z ↦ (F z : W →L[ℝ] TangentSpace I (u z))
    ∃ r > 0, ∃ a > 0, ∃ b, ∃ D : Set (M × M), IsOpen D ∧ (∀ x, (x, x) ∈ D) ∧
      ∀ z ∈ thricePuncturedSphereReal, InjOn (Φ z) (Metric.ball 0 r) ∧
        (∀ y ∈ Metric.ball 0 r, F z y ∈ expDomain I M (u z) ∧
          (mfderiv 𝓘(ℝ, W) I (Φ z) y).IsInvertible ∧
          ∀ v : W, a * ‖v‖ ≤ ‖mfderiv 𝓘(ℝ, W) I (Φ z) y v‖ ∧
            ‖mfderiv 𝓘(ℝ, W) I (Φ z) y v‖ ≤ b * ‖v‖) ∧
        ∀ x, (u z, x) ∈ D → ∃ y ∈ Metric.ball 0 r, Φ z y = x := by
  intro Φ
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨a, ha, b, hab⟩ := hF.exists_pos_forall_norm_bounds
  obtain ⟨r, hr, D, hD, hdiag, h⟩ :=
    (isCompact_univ (X := M)).exists_pos_forall_injOn_riemannianExp_frame (I := I) W ha b
  refine ⟨r, hr, a / 2, half_pos ha, 2 * b, D, hD, fun x ↦ hdiag x (mem_univ x), fun z hz ↦ ?_⟩
  have hΦ : Φ z = fun y ↦ riemannianExp I M (u z) (F z y) := funext (riemannianExpChart_def z)
  rw [hΦ]
  obtain ⟨h1, h2, h3⟩ := h (u z) (mem_univ _) (F z) (hab z hz)
  exact ⟨h1, fun y hy ↦ h2 y (Metric.ball_subset_closedBall hy), h3⟩

/-- **Charts of uniform size along a pair of pants.** Let `F` be a `C^n` frame with asymptotic
frames along a map `u` of the pair of pants `S` into a closed manifold `M`. There are a radius
`r > 0`, an open neighbourhood `D` of the diagonal of `M` and a family of maps `Φ z : W → M` such
that `Φ` is jointly `C^n` on `S × B(0, r)` and, for every `z ∈ S`:

* `Φ z 0 = u z`, and the derivative of `Φ z` at `0` is the frame `F z`;
* `Φ z` is injective on `B(0, r)`, with invertible derivative;
* every `x` with `(u z, x) ∈ D` is a value of `Φ z` on `B(0, r)`.

So every map `v` with `(u z, v z) ∈ D` for `z ∈ S` is `v z = Φ z (ξ z)` for exactly one
`ξ : S → B(0, r)`. -/
theorem exists_contMDiffOn_chart (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) {n : ℕ∞}
    (hFn : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, W)) I.tangent n
      (fun p : (ℝ × ℝ) × W ↦ (⟨u p.1, F p.1 p.2⟩ : TangentBundle I M))
      (thricePuncturedSphereReal ×ˢ univ)) :
    ∃ r > 0, ∃ D : Set (M × M), IsOpen D ∧ (∀ x, (x, x) ∈ D) ∧ ∃ Φ : ℝ × ℝ → W → M,
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, W)) I n (uncurry Φ)
        (thricePuncturedSphereReal ×ˢ Metric.ball 0 r) ∧
      ∀ z ∈ thricePuncturedSphereReal, Φ z 0 = u z ∧
        (∀ v : W, (⟨Φ z 0, mfderiv 𝓘(ℝ, W) I (Φ z) 0 v⟩ : TangentBundle I M) = ⟨u z, F z v⟩) ∧
        InjOn (Φ z) (Metric.ball 0 r) ∧
        (∀ y ∈ Metric.ball 0 r, (mfderiv 𝓘(ℝ, W) I (Φ z) y).IsInvertible) ∧
        ∀ x, (u z, x) ∈ D → ∃ y ∈ Metric.ball 0 r, Φ z y = x := by
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨r, hr, a, -, b, D, hD, hdiag, h⟩ := hF.exists_pos_forall_injOn_riemannianExpChart
  refine ⟨r, hr, D, hD, hdiag, _, contMDiffOn_riemannianExpChart
    (hFn.mono (prod_mono_right (subset_univ _))) fun p hp ↦ ((h p.1 hp.1).2.1 p.2 hp.2).1,
    fun z hz ↦ ⟨riemannianExpChart_zero z, totalSpaceMk_mfderiv_riemannianExpChart_zero z,
      (h z hz).1, fun y hy ↦ ((h z hz).2.1 y hy).2.1, (h z hz).2.2⟩⟩

end TauCeti.Floer.IsPairOfPantsFrame
