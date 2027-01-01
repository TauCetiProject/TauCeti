/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Geometry.Symplectic.JHolomorphic.InvariantGraph.Lipschitz
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.Multiplicity
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.Regularity
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
import TauCeti.Topology.Maps.DomRestrict

/-!
# Lipschitz sheets of the support of a positive cohomology assignment are regular

Let `A` be a positive cohomology assignment (`TauCeti.PositiveCohomologyAssignment`) to a set `Z` in
an almost complex four-manifold `(Y, J)`, and suppose that near a point `y` the set `Z` is the graph
of a Lipschitz function, in coordinates of `Y` which are complex at `y`. This file shows that `Z` is
then, near `y`, a smoothly embedded `J`-holomorphic disc: see
`TauCeti.PositiveCohomologyAssignment.exists_isEmbedding_isPseudoholomorphicOn_of_lipschitzOnWith`.
Unlike in `TauCeti.PositiveCohomologyAssignment.exists_isEmbedding_isPseudoholomorphicOn`, which
needs `Z` to be a regular zero set of a `C²` function, no differentiability is assumed. In Taubes's
reconstruction of a pseudoholomorphic curve from the large-parameter limits of Seiberg–Witten
solutions, `Z` is a closed set of finite area on which no derivative is available beforehand.

Let `φ` be the chart at `y`, and let `Z = {b = F a}` in the coordinates
`(a, b) ↦ φ⁻¹ (φ y + P (a, b))`, where the real-linear isomorphism `P` carries `i` to `J y`.

**The tangent planes.** The map `(a, b) ↦ φ⁻¹ (φ y + P (a, b + F a))` is a product chart of `Y`,
only Lipschitz, in which `Z` is the first factor. So `A` gives the discs near a point of `Z` a fixed
multiple of the zero charge of the height `b - F a`
(`TauCeti.PositiveCohomologyAssignment.charge_eq_zeroCharge_mul_of_source_eq_prod`). At a point
where `F` is differentiable, so is the height, and the positivity of `A` makes the kernel of its
derivative, the tangent plane of the graph, invariant under `J`
(`TauCeti.PositiveCohomologyAssignment.fderiv_inChart_apply_eq_zero_of_charge_eq`).

**Regularity.** A Lipschitz function is differentiable almost everywhere, and a Lipschitz graph
whose tangent planes are `J`-invariant almost everywhere is an immersed `J`-holomorphic disc
(`TauCeti.exists_openPartialHomeomorph_of_ae_graph_invariant`). It is embedded since it is a graph.

## Main results

* If the support is a Lipschitz graph near `y`, it is a smoothly embedded `J`-holomorphic disc near
  `y`; see
  `TauCeti.PositiveCohomologyAssignment.exists_isEmbedding_isPseudoholomorphicOn_of_lipschitzOnWith`

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Complex Filter Function Metric MeasureTheory Set Topology
open scoped Complex.UnitDisc ContDiff Manifold NNReal

namespace TauCeti

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Y]
  [ChartedSpace H Y] {y : Y}

/-- The height above the graph of `G` in the coordinates `(a, b) ↦ y₀ + P (a, b)` of `E`. -/
private noncomputable def graphHeight (P : (ℂ × ℂ) ≃L[ℝ] E) (G : ℂ → ℂ) (y₀ x : E) : ℂ :=
  (P.symm (x - y₀)).2 - G (P.symm (x - y₀)).1

private theorem graphHeight_add_apply (P : (ℂ × ℂ) ≃L[ℝ] E) (G : ℂ → ℂ) (y₀ : E) (q : ℂ × ℂ) :
    graphHeight P G y₀ (y₀ + P q) = q.2 - G q.1 := by
  simp [graphHeight]

/-- The derivative of the height at a point over which `G` is differentiable. -/
private theorem hasFDerivAt_graphHeight (P : (ℂ × ℂ) ≃L[ℝ] E) {G : ℂ → ℂ} (y₀ : E) {q : ℂ × ℂ}
    (hG : DifferentiableAt ℝ G q.1) :
    HasFDerivAt (graphHeight P G y₀)
      ((ContinuousLinearMap.snd ℝ ℂ ℂ - fderiv ℝ G q.1 ∘L .fst ℝ ℂ ℂ) ∘L
        (P.symm : E →L[ℝ] ℂ × ℂ)) (y₀ + P q) := by
  have h1 : HasFDerivAt (fun x ↦ P.symm (x - y₀)) (P.symm : E →L[ℝ] ℂ × ℂ) (y₀ + P q) :=
    P.symm.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const y₀)
  have h2 : HasFDerivAt (fun q : ℂ × ℂ ↦ q.2 - G q.1)
      (ContinuousLinearMap.snd ℝ ℂ ℂ - fderiv ℝ G q.1 ∘L .fst ℝ ℂ ℂ) (P.symm (y₀ + P q - y₀)) := by
    rw [add_sub_cancel_left, P.symm_apply_apply]
    exact hasFDerivAt_snd.sub (hG.hasFDerivAt.comp q hasFDerivAt_fst)
  exact HasFDerivAt.comp (g := fun q : ℂ × ℂ ↦ q.2 - G q.1) (y₀ + P q) h2 h1

/-- The chart `(a, b) ↦ φ⁻¹ (φ y + P (a, b + G a))` of `Y`, where `φ` is the chart at `y`, which
straightens the graph of a continuous function `G` with `G 0 = 0`, on a product of small balls. -/
private theorem exists_chart_graph (P : (ℂ × ℂ) ≃L[ℝ] E) {G : ℂ → ℂ} (hG : Continuous G)
    (hG0 : G 0 = 0) {s : Set (ℂ × ℂ)} (hs : s ∈ 𝓝 0) :
    ∃ (e : OpenPartialHomeomorph (ℂ × ℂ) Y) (δ : ℝ), 0 < δ ∧
      e.source = ball 0 δ ×ˢ ball 0 δ ∧
      (∀ q ∈ e.source, (q.1, q.2 + G q.1) ∈ s ∧
        extChartAt I y y + P (q.1, q.2 + G q.1) ∈ (extChartAt I y).target ∧
        e q = (extChartAt I y).symm (extChartAt I y y + P (q.1, q.2 + G q.1))) ∧
      ∀ x ∈ e.target, x ∈ (extChartAt I y).source ∧
        (e.symm x).2 = graphHeight P G (extChartAt I y y) (extChartAt I y x) := by
  set φ := extChartAt I y
  let φ' : OpenPartialHomeomorph Y E := (chartAt H y).transHomeomorph I.toHomeomorph
  have hφt : φ'.target = φ.target := by
    simp only [φ', φ, extChartAt_target, I.range_eq_univ, inter_univ]
    rfl
  have hφs : φ'.source = φ.source := by simp [φ', φ]
  let S : (ℂ × ℂ) ≃ₜ ℂ × ℂ :=
    { toFun q := (q.1, q.2 + G q.1)
      invFun q := (q.1, q.2 - G q.1)
      left_inv q := by simp
      right_inv q := by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let B : (ℂ × ℂ) ≃ₜ E := (S.trans P.toHomeomorph).trans (Homeomorph.addLeft (φ y))
  have hB (q : ℂ × ℂ) : B q = φ y + P (q.1, q.2 + G q.1) := rfl
  have hBs (x : E) : (B.symm x).2 = graphHeight P G (φ y) x := by
    have h : B.symm x = S.symm (P.symm (-φ y + x)) := rfl
    rw [h, neg_add_eq_sub]
    rfl
  let e₀ : OpenPartialHomeomorph (ℂ × ℂ) Y := B.toOpenPartialHomeomorph.trans φ'.symm
  have he₀s (q : ℂ × ℂ) : q ∈ e₀.source ↔ B q ∈ φ.target := by simp [e₀, hφt]
  -- Cut the chart down to a small product of balls.
  have hB0 : B 0 = φ y := by simp [hB, hG0]
  have hN : ∀ᶠ q in 𝓝 (0 : ℂ × ℂ), S q ∈ s ∧ q ∈ e₀.source := by
    refine (S.continuous.continuousAt.eventually_mem ?_).and
      (e₀.open_source.mem_nhds ((he₀s 0).2 (hB0 ▸ mem_extChartAt_target y)))
    have hS0 : S 0 = 0 := by simp [S, hG0]
    rwa [hS0]
  obtain ⟨δ, hδ, hδN⟩ := Metric.eventually_nhds_iff_ball.1 hN
  rw [← Prod.mk_zero_zero] at hδN
  have ho : IsOpen (ball (0 : ℂ) δ ×ˢ ball (0 : ℂ) δ) := isOpen_ball.prod isOpen_ball
  have hsrc : (e₀.restrOpen _ ho).source = ball 0 δ ×ˢ ball 0 δ := by
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right]
    exact fun q hq ↦ (hδN q (ball_prod_same (0 : ℂ) (0 : ℂ) δ ▸ hq)).2
  refine ⟨e₀.restrOpen _ ho, δ, hδ, hsrc, fun q hq ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hsrc, ball_prod_same] at hq
    exact ⟨(hδN q hq).1, (he₀s q).1 (hδN q hq).2, rfl⟩
  · have hx' : x ∈ e₀.target := by
      simp only [OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target] at hx
      exact hx.1
    have hxs : x ∈ φ'.source := by
      rw [OpenPartialHomeomorph.trans_target] at hx'
      exact hx'.1
    exact ⟨hφs ▸ hxs, hBs (φ x)⟩

/-- A graph over the source of a chart of `ℂ`, parametrized by the target of the chart, is
embedded. -/
private theorem isEmbedding_graph_comp_symm (P : (ℂ × ℂ) ≃L[ℝ] E) {G : ℂ → ℂ} (hG : Continuous G)
    (y₀ : E) {e : OpenPartialHomeomorph ℂ ℂ} {t : Set ℂ} (ht : e.target = t) :
    IsEmbedding (fun w : t ↦ y₀ + P (e.symm w, G (e.symm w))) := by
  subst ht
  refine isEmbedding_domRestrict_of_comp (f := fun w ↦ y₀ + P (e.symm w, G (e.symm w)))
    (t := {x | (P.symm (x - y₀)).1 ∈ e.source}) (g := fun x ↦ e (P.symm (x - y₀)).1) ?_
    (fun w hw ↦ by simpa using e.map_target hw)
    (e.continuousOn.comp (by fun_prop) fun x hx ↦ hx) ?_
  · have h : Continuous fun a ↦ y₀ + P (a, G a) := by fun_prop
    exact h.comp_continuousOn e.continuousOn_symm
  · have h : e.target.domRestrict ((fun x ↦ e (P.symm (x - y₀)).1) ∘
        fun w ↦ y₀ + P (e.symm w, G (e.symm w))) = Subtype.val :=
      funext fun w ↦ by simp
    exact h ▸ .subtypeVal

/-- A Lipschitz graph with `J`-invariant tangent planes, in complex coordinates of the chart at `y`,
is parametrized near `y` by a smooth embedded pseudoholomorphic disc. -/
private theorem exists_isPseudoholomorphicOn_graph [FiniteDimensional ℝ E] [IsManifold I ∞ Y]
    {J : SmoothAlmostComplexStructure I Y} {P : (ℂ × ℂ) ≃L[ℝ] E}
    (hP : ∀ q, J.inChart y (extChartAt I y y) (P q) = P (Complex.I • q)) {G : ℂ → ℂ} {K : ℝ≥0}
    (hG : LipschitzWith K G) (hG0 : G 0 = 0) {δ : ℝ} (hδ : 0 < δ)
    (hgr : ∀ a ∈ ball (0 : ℂ) δ, extChartAt I y y + P (a, G a) ∈ (extChartAt I y).target)
    (hinv : ∀ a ∈ ball (0 : ℂ) δ, DifferentiableAt ℝ G a → ∀ v, ∃ w,
      J.inChart y (extChartAt I y y + P (a, G a)) (P (v, fderiv ℝ G a v)) =
        P (w, fderiv ℝ G a w)) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.symm 0 = 0 ∧ e.source ⊆ ball 0 δ ∧ e.target = ball 0 1 ∧
      let u : ℂ → Y := fun w ↦
        (extChartAt I y).symm (extChartAt I y y + P (e.symm w, G (e.symm w)))
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u (ball 0 1) ∧ IsEmbedding (fun z : ball (0 : ℂ) 1 ↦ u z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) I u z) := by
  set φ := extChartAt I y
  -- The structure read in the complex coordinates, and a pseudoholomorphic chart of the graph.
  set J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun q ↦
    (P.symm : E →L[ℝ] ℂ × ℂ) ∘L J.inChart y (φ y + P q) ∘L (P : ℂ × ℂ →L[ℝ] E)
  have hJ' (q v : ℂ × ℂ) : J' q v = P.symm (J.inChart y (φ y + P q) (P v)) := rfl
  have hτ : ContDiff ℝ 1 fun q ↦ φ y + P q := contDiff_const.add P.contDiff
  obtain ⟨e', he'0, he's, he't, hu, huJ⟩ := exists_openPartialHomeomorph_of_ae_graph_invariant
    (J := J') (f := G) (c := 0) (n := 1) le_rfl
    ((isOpen_extChartAt_target (I := I) y).preimage hτ.continuous)
    (by
      rw [mem_preimage, hG0, Prod.mk_zero_zero, map_zero, add_zero]
      exact mem_extChartAt_target y)
    (fun q hq ↦ (contDiffAt_const.clm_comp ((((J.contDiffAt_inChart y hq).of_le (by simp)).comp q
      hτ.contDiffAt).clm_comp contDiffAt_const)).contDiffWithinAt)
    (fun q hq v ↦ by rw [hJ', hJ', P.apply_symm_apply, J.inChart_inChart y hq]; simp)
    (fun v ↦ by rw [hJ', hG0, Prod.mk_zero_zero, map_zero, add_zero, hP, P.symm_apply_apply])
    (ball_mem_nhds 0 hδ) hG.lipschitzOnWith
    (ae_of_all _ fun a ha hGa v ↦ by
      obtain ⟨w, hw⟩ := hinv a ha hGa v
      exact ⟨w, by rw [hJ', hw, P.symm_apply_apply]⟩) (ball_mem_nhds 0 hδ)
  have he'b {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : e'.symm w ∈ ball (0 : ℂ) δ :=
    he's (e'.map_target (he't ▸ hw))
  -- The disc in the chart at `y`.
  set g : ℂ → ℂ × ℂ := (fun a ↦ (a, G a)) ∘ e'.symm
  set u : ℂ → E := fun w ↦ φ y + P (g w)
  have hut : MapsTo u (ball 0 1) φ.target := fun w hw ↦ hgr _ (he'b hw)
  have hdu (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) (v : ℂ) : fderiv ℝ u w v = P (fderiv ℝ g w v) := by
    have hgd : HasFDerivAt g (fderiv ℝ g w) w :=
      ((hu.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hw)).hasFDerivAt
    have h : HasFDerivAt u _ w := (P.hasFDerivAt.comp w hgd).const_add (φ y)
    rw [h.fderiv]
    rfl
  exact ⟨e', he'0, he's, he't, isPseudoholomorphicOn_and_isEmbedding_extChartAt_symm_comp
    (J := J) (u := u) hut (hτ.comp_contDiffOn hu)
      (isEmbedding_graph_comp_symm P hG.continuous (φ y) he't) fun w hw ↦
      ⟨fun v v' h ↦ (huJ w hw).1 (P.injective (by rwa [hdu w hw, hdu w hw] at h)), fun v ↦ by
        rw [hdu w hw, hdu w hw, (huJ w hw).2, hJ', P.apply_symm_apply]
        rfl⟩⟩

namespace PositiveCohomologyAssignment

variable [FiniteDimensional ℝ E] [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y}
  {Z : Set Y} (A : PositiveCohomologyAssignment J Z)

include A

/-- The tangent planes of a graph contained in the support are `J`-invariant at the points of
differentiability. Here `e` is the chart of `TauCeti.exists_chart_graph`. -/
private theorem exists_inChart_apply_eq {P : (ℂ × ℂ) ≃L[ℝ] E} {G : ℂ → ℂ} (hG : Continuous G)
    {e : OpenPartialHomeomorph (ℂ × ℂ) Y} {δ : ℝ} (hδ : 0 < δ)
    (hsrc : e.source = ball 0 δ ×ˢ ball 0 δ)
    (he : ∀ q ∈ e.source, extChartAt I y y + P (q.1, q.2 + G q.1) ∈ (extChartAt I y).target ∧
      e q = (extChartAt I y).symm (extChartAt I y y + P (q.1, q.2 + G q.1)))
    (hes : ∀ x ∈ e.target, x ∈ (extChartAt I y).source ∧
      (e.symm x).2 = graphHeight P G (extChartAt I y y) (extChartAt I y x))
    (hZ : ∀ x ∈ e.target, x ∈ Z ↔ (e.symm x).2 = 0) {a : ℂ} (ha : a ∈ ball (0 : ℂ) δ)
    (hGa : DifferentiableAt ℝ G a) (v : ℂ) :
    ∃ w, J.inChart y (extChartAt I y y + P (a, G a)) (P (v, fderiv ℝ G a v)) =
      P (w, fderiv ℝ G a w) := by
  set φ := extChartAt I y
  set x := φ y + P (a, G a)
  have ha0 : (a, (0 : ℂ)) ∈ e.source := hsrc ▸ ⟨ha, mem_ball_self hδ⟩
  obtain ⟨hxt, hex⟩ := he _ ha0
  simp only [zero_add] at hxt hex
  have hxe : φ.symm x ∈ e.target := hex ▸ e.map_source ha0
  have het : e.target ∈ 𝓝 (φ.symm x) := e.open_target.mem_nhds hxe
  set f : Y → ℂ := fun x ↦ graphHeight P G (φ y) (φ x) with hf
  -- The integers near `φ⁻¹ x` are a fixed multiple of the zero charges for `f`.
  let ℓ : C(𝔻, Y) := ⟨fun w ↦ e (0, δ * w), e.continuousOn.comp_continuous (by fun_prop)
    fun w ↦ mk_mul_mem_source_of_source_eq_prod hsrc (mem_ball_self hδ) hδ le_rfl w⟩
  have hℓZ : ℓ ⁻¹' Z = {0} := by
    ext w
    have hw := mk_mul_mem_source_of_source_eq_prod hsrc (mem_ball_self hδ) hδ le_rfl w
    change e (0, δ * w) ∈ Z ↔ _
    rw [hZ _ (e.map_source hw), e.left_inv hw]
    simp [hδ.ne']
  have hℓc : IsCompact (ℓ ⁻¹' Z) := hℓZ ▸ isCompact_singleton
  -- The derivative of `f` in the chart.
  set D := fderiv ℝ G a
  have hfd : HasFDerivAt (f ∘ φ.symm) ((ContinuousLinearMap.snd ℝ ℂ ℂ - D ∘L .fst ℝ ℂ ℂ) ∘L
      (P.symm : E →L[ℝ] ℂ × ℂ)) x := by
    refine (hasFDerivAt_graphHeight P (φ y) (q := (a, G a)) hGa).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_target (I := I) y).mem_nhds hxt] with x' hx'
    simp only [hf, comp_apply]
    rw [φ.right_inv hx']
  have hker (u : E) : fderiv ℝ (f ∘ φ.symm) x u = (P.symm u).2 - D (P.symm u).1 := by
    rw [hfd.fderiv]
    simp
  have hf0 : f (φ.symm x) = 0 := by
    simp only [hf]
    rw [φ.right_inv hxt, graphHeight_add_apply, sub_self]
  have hfc : ∀ᶠ x' in 𝓝 (φ.symm x), ContinuousAt f x' := by
    filter_upwards [het] with x' hx'
    have h : Continuous (graphHeight P G (φ y)) := by
      unfold graphHeight
      fun_prop
    exact h.continuousAt.comp (continuousAt_extChartAt' ((extChartAt_source I y) ▸ (hes x' hx').1))
  have h0 := A.fderiv_inChart_apply_eq_zero_of_charge_eq hxt hfc hfd.differentiableAt
    (fun c ↦ ⟨P (0, c), (hker _).trans (by simp)⟩) hf0
    (by filter_upwards [het] with x' hx' using (hZ x' hx').trans (by rw [(hes x' hx').2]))
    het (fun σ h b hσ hb ↦ A.charge_eq_zeroCharge_mul_of_source_eq_prod hδ hδ hsrc hZ
      (fun _ ↦ rfl) hℓc hσ h fun z ↦ by rw [hb, (hes _ (hσ z)).2])
    (v := P (v, D v)) ((hker _).trans (by simp))
  rw [hker, sub_eq_zero] at h0
  exact ⟨_, by rw [← h0, Prod.mk.eta, P.apply_symm_apply]⟩

/-- **A Lipschitz sheet of the support of a positive cohomology assignment is a `J`-holomorphic
disc.** Let `(Y, J)` be an almost complex four-manifold without boundary, let `φ` be the chart at
`y`, and let `P : ℂ × ℂ → E` be a real-linear isomorphism which carries multiplication by `i` to
`J y`, read in the chart. Suppose that near `y` the set `Z` is a Lipschitz graph in the complex
coordinates `(a, b) ↦ φ⁻¹ (φ y + P (a, b))`, that is, `Z = {b = F a}` for a function `F : ℂ → ℂ`,
Lipschitz near `0` with some constant, with `F 0 = 0`. If `Z` carries a positive cohomology
assignment, then for some neighbourhood `U` of `y` the set `Z ∩ U` is the image of the unit disc
under a smooth embedding `u` with `u 0 = y` which is immersive and pseudoholomorphic. -/
theorem exists_isEmbedding_isPseudoholomorphicOn_of_lipschitzOnWith {P : (ℂ × ℂ) ≃L[ℝ] E}
    (hP : ∀ q, J.inChart y (extChartAt I y y) (P q) = P (Complex.I • q)) {F : ℂ → ℂ} {V : Set ℂ}
    {L : ℝ≥0} (hV : V ∈ 𝓝 0) (hF : LipschitzOnWith L F V) (hF0 : F 0 = 0)
    (hZ : ∀ᶠ q : ℂ × ℂ in 𝓝 0,
      (extChartAt I y).symm (extChartAt I y y + P q) ∈ Z ↔ q.2 = F q.1) :
    ∃ (u : ℂ → Y) (U : Set Y), IsOpen U ∧ u 0 = y ∧ u '' ball 0 1 = Z ∩ U ∧
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u (ball 0 1) ∧ IsEmbedding (fun z : ball (0 : ℂ) 1 ↦ u z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) I u z) := by
  set φ := extChartAt I y
  obtain ⟨G, hG, hFG⟩ := hF.extend_finite_dimension
  have hG0 : G 0 = 0 := by rw [← hFG (mem_of_mem_nhds hV), hF0]
  -- The chart straightening the graph.
  have hs : {q : ℂ × ℂ | φ.symm (φ y + P q) ∈ Z ↔ q.2 = G q.1} ∈ 𝓝 0 := by
    filter_upwards [hZ, continuous_fst.continuousAt.preimage_mem_nhds hV] with q hq hqV
    exact hq.trans (by rw [hFG hqV])
  obtain ⟨e, δ, hδ, hsrc, he, hes⟩ := exists_chart_graph (I := I) (y := y) P hG.continuous hG0 hs
  have hZe (x : Y) (hx : x ∈ e.target) : x ∈ Z ↔ (e.symm x).2 = 0 := by
    obtain ⟨h1, -, h2⟩ := he _ (e.map_target hx)
    rw [e.right_inv hx] at h2
    have h3 : φ.symm (φ y + P ((e.symm x).1, (e.symm x).2 + G (e.symm x).1)) ∈ Z ↔
        (e.symm x).2 = 0 := (mem_ofPred.1 h1).trans add_eq_right
    rwa [← h2] at h3
  have hmem {a : ℂ} (ha : a ∈ ball (0 : ℂ) δ) : (a, (0 : ℂ)) ∈ e.source :=
    hsrc ▸ ⟨ha, mem_ball_self hδ⟩
  have hgr {a : ℂ} (ha : a ∈ ball (0 : ℂ) δ) : φ y + P (a, G a) ∈ φ.target ∧
      e (a, 0) = φ.symm (φ y + P (a, G a)) := by
    simpa only [zero_add] using (he _ (hmem ha)).2
  -- A pseudoholomorphic parametrization of the graph.
  obtain ⟨e', he'0, he's, he't, hhol, hsm, hemb, hinj⟩ := exists_isPseudoholomorphicOn_graph hP hG
    hG0 hδ (fun a ha ↦ (hgr ha).1) fun a ha hGa v ↦
      A.exists_inChart_apply_eq hG.continuous hδ hsrc (fun q hq ↦ (he q hq).2) hes hZe ha hGa v
  set u : ℂ → Y := fun w ↦ φ.symm (φ y + P (e'.symm w, G (e'.symm w))) with hu
  have he'b {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : e'.symm w ∈ ball (0 : ℂ) δ :=
    he's (e'.map_target (he't ▸ hw))
  have hue {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : u w = e (e'.symm w, 0) :=
    (hgr (he'b hw)).2.symm
  refine ⟨u, e.target ∩ e.symm ⁻¹' (e'.source ×ˢ univ),
    e.symm.continuousOn.isOpen_inter_preimage e.open_target (e'.open_source.prod isOpen_univ),
    ?_, ?_, hhol, hsm, hemb, hinj⟩
  · simp only [hu]
    rw [he'0, hG0, Prod.mk_zero_zero, map_zero, add_zero]
    exact extChartAt_to_inv y
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h := hmem (he'b hw)
    rw [hue hw]
    refine ⟨(hZe _ (e.map_source h)).2 (by rw [e.left_inv h]), e.map_source h, ?_⟩
    rw [mem_preimage, e.left_inv h]
    exact ⟨e'.map_target (he't ▸ hw), mem_univ _⟩
  · rintro ⟨hxZ, hx, hxe⟩
    have hx0 : e.symm x = ((e.symm x).1, 0) := Prod.ext rfl ((hZe x hx).1 hxZ)
    have hw : e' (e.symm x).1 ∈ ball (0 : ℂ) 1 := he't ▸ e'.map_source hxe.1
    exact ⟨_, hw, by rw [hue hw, e'.left_inv hxe.1, ← hx0, e.right_inv hx]⟩

end PositiveCohomologyAssignment

end TauCeti
