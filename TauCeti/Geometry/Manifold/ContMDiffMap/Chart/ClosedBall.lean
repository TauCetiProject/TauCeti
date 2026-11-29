/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Ambient
public import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
public import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Gluing maps on the closed ball to maps of the ambient space

Let `u` be a vector-valued `C^m` map on the closed unit ball `Dⁿ` of `E`, with its structure of
manifold with boundary, and `e` a `C^m` map on `E` with which `u` agrees near the boundary sphere.
The map of `E` equal to `u` on `Dⁿ` and to `e` outside, `Function.extend Subtype.val u e`, is then
`C^m` (`ContMDiffMap.contDiff_extend_closedBall`), and it depends continuously on `u` for the weak
Whitney topologies (`ContMDiffMap.continuous_extend_closedBall`). For `e = 0` this is extension by
zero; for maps into `E` and `e = id` it is the extension by the identity of a map equal to the
identity near the boundary.

The key step is that the derivatives of `u` within `Dⁿ`, read in the ambient coordinates of `E`,
depend continuously on `u` and the point jointly, up to the boundary sphere
(`ContMDiffMap.tendsto_iteratedFDerivWithin_extend_closedBall`). The charts of `Dⁿ` are
restrictions of inversions of `E`, which are analytic near the ball, so the ambient reading of `u`
near a point is its reading in a chart, composed with an analytic map, and the Faà di Bruno formula
applies.

The topology convention follows M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1.
-/

public section

open Set Metric Filter Topology Function EuclideanGeometry
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} [NeZero n]
  [Fact (Module.finrank ℝ E = n)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ∞ω}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Near each point of the closed unit ball, the ambient reading of a map on the ball is its
reading in a chart of the ball composed with a map of `E` which is analytic near the point and
sends the nearby points of the ball into the chart target. -/
private theorem exists_extend_eq_comp_extChartAt (y₀ : closedBall (0 : E) 1) :
    ∃ O : Set E, IsOpen O ∧ (y₀ : E) ∈ O ∧ ∃ κ : E → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ ω κ O ∧ ∀ y ∈ closedBall (0 : E) 1 ∩ O,
        κ y ∈ (extChartAt (𝓡∂ n) y₀).target ∧ ∀ (u : closedBall (0 : E) 1 → F) (e : E → F),
          extend Subtype.val u e y = (u ∘ (extChartAt (𝓡∂ n) y₀).symm) (κ y) := by
  obtain ⟨φ, hφ, hchart⟩ := TauCeti.exists_chartAt_closedBall_eq (n := n) y₀
  refine ⟨{z | φ z ≠ -EuclideanSpace.single 0 1}, isOpen_ne_fun φ.continuous continuous_const,
    hφ, fun z ↦ inversion (-EuclideanSpace.single 0 1) √2 (φ z),
    fun z hz ↦ ((contDiffAt_inversion hz).comp z φ.contDiff.contDiffAt).contDiffWithinAt,
    fun y ⟨hy, hyO⟩ ↦ ?_⟩
  -- The point `⟨y, hy⟩` lies in the chart source, and the chart reads it as `κ y`.
  have hs : (⟨y, hy⟩ : closedBall (0 : E) 1) ∈ (extChartAt (𝓡∂ n) y₀).source := by
    rw [extChartAt_source, hchart, TauCeti.closedBallChart_source]
    exact hyO
  have hκ : extChartAt (𝓡∂ n) y₀ ⟨y, hy⟩ = inversion (-EuclideanSpace.single 0 1) √2 (φ y) := by
    rw [extChartAt_coe, hchart, Function.comp_apply, modelWithCornersEuclideanHalfSpace_apply,
      TauCeti.closedBallChart_apply_val φ hyO]
  refine ⟨?_, fun u e ↦ ?_⟩ <;> beta_reduce
  · rw [← hκ]
    exact (extChartAt (𝓡∂ n) y₀).map_source hs
  rw [← hκ, Function.comp_apply, (extChartAt (𝓡∂ n) y₀).left_inv hs]
  exact Subtype.val_injective.extend_apply u e ⟨y, hy⟩

/-- Near a point `y₀` of the closed unit ball, the ambient derivatives of a map `u` on the ball are
the Faà di Bruno compositions of its chart derivatives with the derivatives of the map `κ` of
`exists_extend_eq_comp_extChartAt` through which the chart reads the ambient points. -/
private theorem iteratedFDerivWithin_extend_closedBall_eq {O : Set E} (hO : IsOpen O)
    {κ : E → EuclideanSpace ℝ (Fin n)} (hκ : ContDiffOn ℝ ω κ O) {y₀ : closedBall (0 : E) 1}
    (hrep : ∀ y ∈ closedBall (0 : E) 1 ∩ O, κ y ∈ (extChartAt (𝓡∂ n) y₀).target ∧
      ∀ (u : closedBall (0 : E) 1 → F) (e : E → F),
        extend Subtype.val u e y = (u ∘ (extChartAt (𝓡∂ n) y₀).symm) (κ y))
    (u : C^m⟮𝓡∂ n, closedBall (0 : E) 1; 𝓘(ℝ, F), F⟯) (e : E → F) {y : E}
    (hy : y ∈ closedBall (0 : E) 1 ∩ O) {k : ℕ} (hk : k ≤ m) :
    iteratedFDerivWithin ℝ k (extend Subtype.val u e) (closedBall (0 : E) 1) y =
      (ftaylorSeriesWithin ℝ (u ∘ (extChartAt (𝓡∂ n) y₀).symm) (extChartAt (𝓡∂ n) y₀).target
        (κ y)).taylorComp (ftaylorSeriesWithin ℝ κ (closedBall (0 : E) 1) y) k := by
  have hnhds : closedBall (0 : E) 1 ∩ O ∈ 𝓝[closedBall (0 : E) 1] y :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hy.2))
  have hev : extend Subtype.val u e =ᶠ[𝓝[closedBall (0 : E) 1] y]
      (u ∘ (extChartAt (𝓡∂ n) y₀).symm) ∘ κ :=
    mem_of_superset hnhds fun z hz ↦ (hrep z hz).2 u e
  rw [hev.iteratedFDerivWithin_eq ((hrep y hy).2 u e)]
  have hu := u.contDiffWithinAt_extChartAt (y := (0 : F)) (hrep y hy).1 (by simp)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at hu
  exact iteratedFDerivWithin_comp_of_eventually_mem hu ((hκ y hy.2).of_le le_top
    |>.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hy.2)))
    (uniqueDiffOn_extChartAt_target _) (TauCeti.uniqueDiffOn_closedBall 0 one_pos) hy.1
    (mem_of_superset hnhds fun z hz ↦ (hrep z hz).1) hk

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Off the open unit ball, the map of `E` equal to `u` on the closed unit ball and to `e` outside
agrees with `e` near every point, provided `u` agrees with `e` near the boundary sphere. -/
theorem _root_.TauCeti.extend_closedBall_eventuallyEq_of_one_le_norm
    {u : closedBall (0 : E) 1 → F} {e : E → F}
    (hu : ∀ᶠ x in 𝓝ˢ ((𝓡∂ n).boundary (closedBall (0 : E) 1)), u x = e x) {y : E}
    (hy : 1 ≤ ‖y‖) : extend Subtype.val u e =ᶠ[𝓝 y] e := by
  have hout (z : E) (hz : z ∉ closedBall (0 : E) 1) : extend Subtype.val u e z = e z :=
    extend_apply' u e z fun ⟨a, ha⟩ ↦ hz (ha ▸ a.property)
  rcases hy.lt_or_eq with hy | hy
  · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
      (mem_compl (by rw [mem_closedBall_zero_iff]; exact not_le.mpr hy))] with z hz
    exact hout z hz
  -- At a point of the boundary sphere, `u` agrees with `e` on a neighbourhood in the ball.
  have hy' : y ∈ closedBall (0 : E) 1 := by simp [hy.symm]
  have hb : (⟨y, hy'⟩ : closedBall (0 : E) 1) ∈ (𝓡∂ n).boundary (closedBall (0 : E) 1) := by
    rw [TauCeti.boundary_closedBall]
    simp [hy.symm]
  have h := eventually_nhdsWithin_iff.mp ((eventually_nhds_subtype_iff _ _ (fun z ↦
    ∀ hz : z ∈ closedBall (0 : E) 1, u ⟨z, hz⟩ = e z)).mp
      ((hu.filter_mono (nhds_le_nhdsSet hb)).mono fun x hx _ ↦ hx))
  filter_upwards [h] with z hz
  by_cases hzB : z ∈ closedBall (0 : E) 1
  · exact (Subtype.val_injective.extend_apply u e ⟨z, hzB⟩).trans (hz hzB hzB)
  · exact hout z hzB

/-- **Ambient derivatives of maps on the closed ball are continuous up to the boundary.** The
derivatives within the closed unit ball of the ambient reading `Function.extend Subtype.val u e` of
a vector-valued `C^m` map `u` on the ball depend continuously on `u`, for the weak Whitney topology,
and on the point of the ball jointly, also at points of the boundary sphere. -/
theorem tendsto_iteratedFDerivWithin_extend_closedBall
    {u₀ : C^m⟮𝓡∂ n, closedBall (0 : E) 1; 𝓘(ℝ, F), F⟯} (e : E → F) {y₀ : E}
    (hy₀ : y₀ ∈ closedBall (0 : E) 1) {k : ℕ} (hk : k ≤ m) :
    Tendsto (fun q : C^m⟮𝓡∂ n, closedBall (0 : E) 1; 𝓘(ℝ, F), F⟯ × E ↦
        iteratedFDerivWithin ℝ k (extend Subtype.val q.1 e) (closedBall 0 1) q.2)
      (𝓝 u₀ ×ˢ 𝓝[closedBall 0 1] y₀)
      (𝓝 (iteratedFDerivWithin ℝ k (extend Subtype.val u₀ e) (closedBall 0 1) y₀)) := by
  obtain ⟨O, hO, hy₀O, κ, hκ, hrep⟩ :=
    exists_extend_eq_comp_extChartAt (n := n) (F := F) ⟨y₀, hy₀⟩
  set φ := extChartAt (𝓡∂ n) (⟨y₀, hy₀⟩ : closedBall (0 : E) 1)
  set l := 𝓝 u₀ ×ˢ 𝓝[closedBall (0 : E) 1] y₀
  have hB : UniqueDiffOn ℝ (closedBall (0 : E) 1) := TauCeti.uniqueDiffOn_closedBall 0 one_pos
  have hBO : ∀ᶠ y in 𝓝[closedBall (0 : E) 1] y₀, y ∈ closedBall (0 : E) 1 ∩ O :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hy₀O))
  have hfdb (u : C^m⟮𝓡∂ n, closedBall (0 : E) 1; 𝓘(ℝ, F), F⟯) {y : E}
      (hy : y ∈ closedBall (0 : E) 1 ∩ O) :=
    iteratedFDerivWithin_extend_closedBall_eq hO hκ hrep u e hy hk
  -- The point read through `κ` converges within the chart target.
  have hκt : Tendsto κ (𝓝[closedBall (0 : E) 1] y₀) (𝓝[φ.target] (κ y₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((hκ y₀ hy₀O).continuousWithinAt.continuousAt
      (hO.mem_nhds hy₀O)).tendsto.mono_left nhdsWithin_le_nhds, hBO.mono fun y hy ↦ (hrep y hy).1⟩
  have hju (j : ℕ) (hj : j ≤ k) :
      Tendsto (fun q : C^m⟮𝓡∂ n, closedBall (0 : E) 1; 𝓘(ℝ, F), F⟯ × E ↦
      ftaylorSeriesWithin ℝ (q.1 ∘ φ.symm) φ.target (κ q.2) j) l
      (𝓝 (ftaylorSeriesWithin ℝ (u₀ ∘ φ.symm) φ.target (κ y₀) j)) := by
    have h := (tendsto_iteratedFDerivWithin_extChartAt (f₀ := u₀) (y := (0 : F))
      (hrep y₀ ⟨hy₀, hy₀O⟩).1 (by simp) ((Nat.cast_le.mpr hj).trans hk)).comp
        (tendsto_id.prodMap hκt)
    simpa only [ftaylorSeriesWithin, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] using h
  -- The derivatives of `κ` within the ball are its derivatives, which are continuous on `O`.
  have hjκ (j : ℕ) : Tendsto (fun q : C^m⟮𝓡∂ n, closedBall (0 : E) 1; 𝓘(ℝ, F), F⟯ × E ↦
      ftaylorSeriesWithin ℝ κ (closedBall (0 : E) 1) q.2 j) l
      (𝓝 (ftaylorSeriesWithin ℝ κ (closedBall (0 : E) 1) y₀ j)) := by
    have heq {y : E} (hy : y ∈ closedBall (0 : E) 1 ∩ O) :
        ftaylorSeriesWithin ℝ κ (closedBall (0 : E) 1) y j = iteratedFDeriv ℝ j κ y :=
      iteratedFDerivWithin_eq_iteratedFDeriv hB
        ((hκ y hy.2).contDiffAt (hO.mem_nhds hy.2) |>.of_le le_top) hy.1
    rw [heq ⟨hy₀, hy₀O⟩]
    refine ((((hκ y₀ hy₀O).contDiffAt (hO.mem_nhds hy₀O)).continuousAt_iteratedFDeriv
      le_top).tendsto.comp (tendsto_snd.mono_right nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [tendsto_snd.eventually hBO] with q hq
    exact (heq hq).symm
  have h := (Filter.Tendsto.taylorComp hju fun j _ _ ↦ hjκ j).congr' <| by
    filter_upwards [tendsto_snd.eventually hBO] with q hq
    exact (hfdb q.1 hq).symm
  rwa [← hfdb u₀ ⟨hy₀, hy₀O⟩] at h

/-- **Gluing along the boundary sphere.** A vector-valued `C^m` map `u` on the closed unit ball
which agrees near the boundary sphere with a `C^m` map `e` of `E` glues with `e` to the `C^m` map
`Function.extend Subtype.val u e` of `E`, equal to `u` on the ball and to `e` outside. -/
theorem contDiff_extend_closedBall (u : C^m⟮𝓡∂ n, closedBall (0 : E) 1; 𝓘(ℝ, F), F⟯) {e : E → F}
    (he : ContDiff ℝ m e)
    (hu : ∀ᶠ x in 𝓝ˢ ((𝓡∂ n).boundary (closedBall (0 : E) 1)), u x = e x) :
    ContDiff ℝ m (extend Subtype.val u e) := by
  refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · -- On the open ball, the ambient reading is `u` composed with the inclusion of the open ball.
    let U : TopologicalSpace.Opens E := ⟨ball 0 1, isOpen_ball⟩
    let ι : C^m⟮𝓘(ℝ, E), U; 𝓡∂ n, closedBall (0 : E) 1⟯ :=
      ⟨fun z ↦ ⟨z, ball_subset_closedBall z.property⟩,
        TauCeti.contMDiff_iff_comp_subtypeVal_closedBall.mpr contMDiff_subtypeVal⟩
    have hon : ContDiffOn ℝ m (extend Subtype.val (u.comp ι) e) (ball 0 1) :=
      contMDiffOn_iff_contDiffOn.mp (contMDiffOn_extend U (u.comp ι) e)
    refine (hon.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy))).congr_of_eventuallyEq
      ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with z hz
    exact (Subtype.val_injective.extend_apply u e ⟨z, ball_subset_closedBall hz⟩).trans
      (Subtype.val_injective.extend_apply (u.comp ι) e ⟨z, hz⟩).symm
  · exact he.contDiffAt.congr_of_eventuallyEq
      (TauCeti.extend_closedBall_eventuallyEq_of_one_le_norm hu hy)

/-- The ambient derivatives of the glued maps `Function.extend Subtype.val (u p) e` depend jointly
continuously on the parameter `p` and the point of `E`, for a continuous family `u`. -/
private theorem continuous_iteratedFDeriv_extend_closedBall {X : Type*} [TopologicalSpace X]
    {u : X → C^m⟮𝓡∂ n, closedBall (0 : E) 1; 𝓘(ℝ, F), F⟯} (hu : Continuous u) {e : E → F}
    (he : ContDiff ℝ m e)
    (hue : ∀ p, ∀ᶠ x in 𝓝ˢ ((𝓡∂ n).boundary (closedBall (0 : E) 1)), u p x = e x) {k : ℕ}
    (hk : k ≤ m) :
    Continuous fun q : X × E ↦ iteratedFDeriv ℝ k (extend Subtype.val (u q.1) e) q.2 := by
  have hB : UniqueDiffOn ℝ (closedBall (0 : E) 1) := TauCeti.uniqueDiffOn_closedBall 0 one_pos
  have hin (p : X) {y : E} (hy : y ∈ closedBall (0 : E) 1) :
      iteratedFDeriv ℝ k (extend Subtype.val (u p) e) y =
        iteratedFDerivWithin ℝ k (extend Subtype.val (u p) e) (closedBall 0 1) y :=
    (iteratedFDerivWithin_eq_iteratedFDeriv hB
      ((contDiff_extend_closedBall (u p) he (hue p)).contDiffAt.of_le hk) hy).symm
  have hout (p : X) {y : E} (hy : 1 ≤ ‖y‖) :
      iteratedFDeriv ℝ k (extend Subtype.val (u p) e) y = iteratedFDeriv ℝ k e y :=
    ((TauCeti.extend_closedBall_eventuallyEq_of_one_le_norm (hue p) hy).iteratedFDeriv ℝ
      k).self_of_nhds
  have he' := (he.continuous_iteratedFDeriv hk).tendsto
  -- Within the ball, the ambient derivatives converge by the continuity up to the boundary.
  have hball {p₀ : X} {y₀ : E} (hy₀ : y₀ ∈ closedBall (0 : E) 1) :
      Tendsto (fun q : X × E ↦ iteratedFDeriv ℝ k (extend Subtype.val (u q.1) e) q.2)
        (𝓝 p₀ ×ˢ 𝓝[closedBall 0 1] y₀)
        (𝓝 (iteratedFDeriv ℝ k (extend Subtype.val (u p₀) e) y₀)) := by
    rw [hin p₀ hy₀]
    refine ((tendsto_iteratedFDerivWithin_extend_closedBall e hy₀ hk).comp
      ((hu.tendsto p₀).prodMap tendsto_id)).congr' ?_
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with q hq
    exact (hin q.1 hq).symm
  refine continuous_iff_continuousAt.mpr fun ⟨p₀, y₀⟩ ↦ ?_
  rw [ContinuousAt, nhds_prod_eq]
  rcases lt_trichotomy ‖y₀‖ 1 with hy | hy | hy
  · -- Inside the open ball, the closed ball is a neighbourhood.
    rw [← nhdsWithin_eq_nhds.mpr (mem_of_superset (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr hy)) ball_subset_closedBall)]
    exact hball (mem_closedBall_zero_iff.mpr hy.le)
  · -- On the boundary sphere, glue the convergence within the ball and outside it.
    rw [← nhdsWithin_univ y₀, ← union_compl_self (closedBall (0 : E) 1), nhdsWithin_union,
      prod_sup, tendsto_sup]
    refine ⟨hball (mem_closedBall_zero_iff.mpr hy.le), ?_⟩
    rw [hout p₀ hy.ge]
    refine ((he' y₀).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with q hq
    exact (hout q.1 (by simpa using (le_of_lt (not_le.mp (by simpa using hq))))).symm
  · -- Outside the closed ball, the glued maps agree with `e`.
    rw [hout p₀ hy.le]
    refine ((he' y₀).comp tendsto_snd).congr' ?_
    filter_upwards [tendsto_snd.eventually ((isOpen_lt continuous_const continuous_norm).mem_nhds
      hy)] with q hq
    exact (hout q.1 hq.le).symm

/-- **Gluing along the boundary sphere is continuous.** For a continuous family `u` of vector-valued
`C^m` maps on the closed unit ball, each agreeing near the boundary sphere with a fixed `C^m` map
`e` of `E`, the glued maps `Function.extend Subtype.val (u p) e` form a continuous family in the
weak Whitney topology on the `C^m` maps of `E`. -/
theorem continuous_extend_closedBall {X : Type*} [TopologicalSpace X]
    {u : X → C^m⟮𝓡∂ n, closedBall (0 : E) 1; 𝓘(ℝ, F), F⟯} (hu : Continuous u) {e : E → F}
    (he : ContDiff ℝ m e)
    (hue : ∀ p, ∀ᶠ x in 𝓝ˢ ((𝓡∂ n).boundary (closedBall (0 : E) 1)), u p x = e x)
    {g : X → C^m⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯} (hg : ∀ p, ⇑(g p) = extend Subtype.val (u p) e) :
    Continuous g := by
  refine continuous_manifoldWeakWhitney_iff_chartIteratedFDeriv.mpr fun x k hk ↦ ?_
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h := (continuous_iteratedFDeriv_extend_closedBall hu he hue hk).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd) :
      Continuous fun q : X × (extChartAt 𝓘(ℝ, E) x).target ↦ (q.1, (q.2 : E)))
  refine h.congr fun q ↦ ?_
  simp only [Function.comp_apply, uncurry_def, chartIteratedFDeriv_self_target_apply,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, PartialEquiv.refl_target, iteratedFDerivWithin_univ, hg]

end ContMDiffMap
