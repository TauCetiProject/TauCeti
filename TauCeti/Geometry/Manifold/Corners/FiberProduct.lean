/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import TauCeti.Geometry.Manifold.Corners.CornerBall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Analysis.Calculus.ImplicitFunction.Parameter
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Transverse fibre products of corner charts

Let `L₀` and `L₁` be spaces locally modelled on corner balls `[0, δ)^ι × B(0, δ)`
(`TauCeti.cornerBall`), with maps `g₀` and `g₁` to a manifold `B`. This file charts the fibre
product `L₀ ×_B L₁ = {(w₀, w₁) | g₀ w₀ = g₁ w₁}` at the points where `g₀` and `g₁` are transverse
along the strata.

The spaces `L₀` and `L₁` carry no smooth structure: they are compactified moduli spaces, charted by
gluing parameters. What is needed is that in the charts the maps `g₀` and `g₁` are restrictions of
maps to `B` which are defined near the centre `0` in `(ι → ℝ) × F`, also at negative depth
coordinates, and of class `C¹` at `0` (`TauCeti.IsCornerChartAt`). The stratum of the centre
consists of the points whose depth coordinates all vanish, so the maps are transverse along the
strata when the derivatives of the two extensions in the directions of `F₀` and `F₁` together span
the tangent space of `B`.

Under this condition the fibre product is a corner ball near the point `(w₀, w₁)`, of codimension
the sum of the codimensions of the two charts and of dimension `dim L₀ + dim L₁ - dim B`, and its
depth coordinates are those of the two factors
(`TauCeti.IsCornerChartAt.exists_homeomorph_cornerBall_fiberProduct`). The proof solves the equation
`G₀ (t₀, v₀) = G₁ (t₁, v₁)` for small `v₀` and `v₁` by the implicit function theorem with parameters
`(t₀, t₁)`, `HasStrictFDerivAt.exists_openPartialHomeomorph_fst_prodMk`. Since the parameters stay
among the coordinates, the solutions with nonnegative parameters are those in the fibre product.

## Main definitions

* `TauCeti.IsCornerChartAt`: a corner-ball chart centred at a point, in which a map to a manifold
  extends to a map of class `C¹` at the centre.

## Main results

* `TauCeti.IsCornerChartAt.trans_cornerBallCongr`, `TauCeti.IsCornerChartAt.comp`: the depth
  coordinates of a corner chart may be reindexed, and the map composed with a `C¹` map of manifolds;
  `TauCeti.IsCornerChartAt.range_mfderiv_reindex_comp_inr` and
  `TauCeti.IsCornerChartAt.range_mfderiv_comp_comp_inr` follow the derivative along the stratum.
* `TauCeti.IsCornerChartAt.exists_homeomorph_cornerBall_fiberProduct`: the fibre product of two maps
  transverse along the strata of corner charts is a corner ball.

## References

* D. Joyce, *On manifolds with corners*, in Advances in Geometric Analysis, Adv. Lect. Math. 21,
  International Press, 2012, 225–258, §6 (transverse fibre products of manifolds with corners).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the spaces of
  continuation trajectories as fibre products).
-/

public section

open Function Set Topology Filter Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

/-! ### Coordinates in the closed orthant -/

/-- **Solving the equation.** Let the parameters and the values of `D` be coordinates of the chart
`Ψ`. For all small `s` there is a zero of `D` with the parameters `s.1` and the further coordinate
`s.2`, which tends to `0` as `s` tends to `0`. -/
private theorem exists_tendsto_eventually_eq_zero {P V F : Type*} [NormedAddCommGroup P]
    [NormedAddCommGroup V] [NormedAddCommGroup F] {D : P × V → E}
    {Ψ : OpenPartialHomeomorph (P × V) ((P × E) × F)} (hΨ : 0 ∈ Ψ.source) (hΨ0 : Ψ 0 = 0)
    (hΨ1 : ∀ q, (Ψ q).1 = (q.1, D q)) :
    ∃ q : P × F → P × V, Tendsto q (𝓝 0) (𝓝 0) ∧
      ∀ᶠ s in 𝓝 0, (q s).1 = s.1 ∧ D (q s) = 0 ∧ (Ψ (q s)).2 = s.2 := by
  have hj : Tendsto (fun s : P × F ↦ ((s.1, (0 : E)), s.2)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have h0 : 0 ∈ Ψ.target := hΨ0 ▸ Ψ.map_source hΨ
  have hsymm : Ψ.symm 0 = 0 := by rw [← hΨ0, Ψ.left_inv hΨ]
  refine ⟨fun s ↦ Ψ.symm ((s.1, 0), s.2), ?_, ?_⟩
  · have := (Ψ.continuousAt_symm h0).tendsto
    rw [hsymm] at this
    exact this.comp hj
  · filter_upwards [hj.eventually (Ψ.open_target.mem_nhds h0)] with s hs
    have hr : Ψ (Ψ.symm ((s.1, 0), s.2)) = ((s.1, 0), s.2) := Ψ.right_inv hs
    have h1 := (hΨ1 _).symm.trans (congrArg Prod.fst hr)
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.snd hr⟩

/-- Coordinates of a space near `w` in the closed orthant `{s | ∀ i, 0 ≤ s.1 i}` of `(ι → ℝ) × V`:
a map `C`, continuous and injective on the neighbourhood `O` of `w`, and a map `Λ` which is its
inverse near `0`. -/
private structure IsCoordinates {L ι V : Type*} [TopologicalSpace L] [NormedAddCommGroup V]
    (O : Set L) (w : L) (C : L → (ι → ℝ) × V) (Λ : (ι → ℝ) × V → L) : Prop where
  mem_nhds : O ∈ 𝓝 w
  exists_isCompact : ∀ U ∈ 𝓝 w, ∃ K ∈ 𝓝 w, IsCompact K ∧ K ⊆ U
  continuousOn : ContinuousOn C O
  injOn : InjOn C O
  apply_self : C w = 0
  nonneg : ∀ p ∈ O, ∀ i, 0 ≤ (C p).1 i
  tendsto : Tendsto Λ (𝓝[{s | ∀ i, 0 ≤ s.1 i}] 0) (𝓝 w)
  eventually : ∀ᶠ s in 𝓝[{s | ∀ i, 0 ≤ s.1 i}] 0, Λ s ∈ O ∧ C (Λ s) = s

namespace IsCoordinates

variable {L ι V F : Type*} [TopologicalSpace L] [NormedAddCommGroup V] [NormedAddCommGroup F]
  {O : Set L} {C : L → (ι → ℝ) × V} {Λ : (ι → ℝ) × V → L}

/-- **The zero set of a function in coordinates.** Let the closed set `S` be given near `w`, in the
coordinates `C`, by the equation `D = 0`, and let the depth coordinates and the values of `D` be
coordinates of a chart `Ψ` of `(ι → ℝ) × V` at `0`. Then `S` is a corner ball near `w`, with the
same depth coordinates. -/
private theorem exists_homeomorph_cornerBall [Finite ι] {S : Set L} {w : S}
    (h : IsCoordinates O w.val C Λ) (hS : IsClosed S) {D : (ι → ℝ) × V → E}
    (hSD : ∀ᶠ p in 𝓝 w.val, p ∈ S ↔ D (C p) = 0)
    {Ψ : OpenPartialHomeomorph ((ι → ℝ) × V) (((ι → ℝ) × E) × F)} (hΨ : 0 ∈ Ψ.source)
    (hΨ0 : Ψ 0 = 0) (hΨ1 : ∀ q, (Ψ q).1 = (q.1, D q)) :
    ∃ (O' : Set S) (δ : ℝ) (χ : O' ≃ₜ cornerBall ι F δ), IsOpen O' ∧ w ∈ O' ∧ 0 < δ ∧
      ∀ p : O', p.val.val ∈ O ∧ (χ p).val.1 = (C p).1 := by
  cases nonempty_fintype ι
  -- A compact neighbourhood on which `S` is given by the equation, in the source of `Ψ`.
  obtain ⟨K, hK, hKc, hKs⟩ := h.exists_isCompact _ (inter_mem h.mem_nhds (inter_mem hSD
    ((h.continuousOn.continuousAt h.mem_nhds).preimage_mem_nhds
      (Ψ.open_source.mem_nhds (h.apply_self ▸ hΨ)))))
  have hΨC (p : S) (hp : p.val ∈ K) : (Ψ (C p)).1 = ((C p).1, 0) := by
    rw [hΨ1, (hKs hp).2.1.1 p.property]
  have hCc : ContinuousOn (fun p : S ↦ C p) (Subtype.val ⁻¹' K) :=
    h.continuousOn.comp continuous_subtypeVal.continuousOn fun p hp ↦ (hKs hp).1
  -- The points of `S` with given small coordinates.
  obtain ⟨q, hq, hqs⟩ := exists_tendsto_eventually_eq_zero hΨ hΨ0 hΨ1
  have hq' : Tendsto q (𝓝[{s | ∀ i, 0 < s.1 i}] 0) (𝓝[{s | ∀ i, 0 ≤ s.1 i}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hq.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hqs] with s hs hqs i
    rw [hqs.1]
    exact (hs i).le
  have hΛq := h.tendsto.comp hq'
  have : Nonempty S := ⟨w⟩
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : (ι → ℝ) × F → S,
      ∀ᶠ s in 𝓝[{s | ∀ i, 0 < s.1 i}] 0, (Λ' s).val = Λ (q s) := by
    refine (skolem (P := fun (s : (ι → ℝ) × F) (p : S) ↦ p.val = Λ (q s))).1 ?_
    filter_upwards [hΛq.eventually hSD, hq'.eventually h.eventually, nhdsWithin_le_nhds hqs]
      with s hs hs' hqs
    exact ⟨⟨_, hs.2 (by rw [comp_apply, hs'.2, hqs.2.1])⟩, rfl⟩
  obtain ⟨O', δ, χ, hO', hwO', hON, hδ, hχ⟩ := exists_homeomorph_cornerBall_of_injOn
    (Ξ := fun p : S ↦ ((C p).1, (Ψ (C p)).2)) (Λ := Λ')
    (continuous_subtypeVal.continuousAt.preimage_mem_nhds hK)
    (hS.isClosedEmbedding_subtypeVal.isCompact_preimage hKc)
    ((continuous_fst.comp_continuousOn hCc).prodMk (continuous_snd.comp_continuousOn
      (Ψ.continuousOn.comp hCc fun p hp ↦ (hKs hp).2.2)))
    (fun p hp p' hp' heq ↦ Subtype.ext (h.injOn (hKs hp).1 (hKs hp').1
      (Ψ.injOn (hKs hp).2.2 (hKs hp').2.2 (Prod.ext ((hΨC p hp).trans
        ((congrArg (·, (0 : E)) (Prod.ext_iff.1 heq).1).trans (hΨC p' hp').symm))
          (Prod.ext_iff.1 heq).2))))
    (fun p hp ↦ h.nonneg _ (hKs hp).1)
    (tendsto_subtype_rng.2 (hΛq.congr' (hΛ'.mono fun s hs ↦ hs.symm))) (by
      filter_upwards [hΛ', hq'.eventually h.eventually, nhdsWithin_le_nhds hqs] with s hs hs' hqs
      rw [hs, hs'.2]
      exact Prod.ext hqs.1 hqs.2.2)
  exact ⟨O', δ, χ, hO', hwO', hδ, fun p ↦ ⟨(hKs (hON p.property)).1, by rw [hχ]⟩⟩

end IsCoordinates

/-! ### Corner charts in which a map is `C¹` -/

variable [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

section Defs

variable {L ι F : Type*} [TopologicalSpace L] [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (I) in
/-- **A corner chart in which a map is `C¹`.** The homeomorphism `χ` from the open neighbourhood `O`
of `w` onto the corner ball `[0, δ)^ι × B(0, δ)` takes `w` to `0`, and in this chart the map
`g : L → B` to a manifold is the restriction of a map `G`, defined on all of `(ι → ℝ) × F` and of
class `C¹` at `0`. -/
structure IsCornerChartAt {O : Set L} {δ : ℝ} (χ : O ≃ₜ cornerBall ι F δ) (w : L) (g : L → B)
    (G : (ι → ℝ) × F → B) : Prop where
  /-- The chart is defined on an open set. -/
  isOpen : IsOpen O
  /-- The chart is defined at `w`. -/
  mem : w ∈ O
  /-- The chart is centred at `w`. -/
  apply_self : (χ ⟨w, mem⟩ : (ι → ℝ) × F) = 0
  /-- The extension of the map is `C¹` at the centre. -/
  contMDiffAt : ContMDiffAt 𝓘(ℝ, (ι → ℝ) × F) I 1 G 0
  /-- In the chart the map is the restriction of its extension. -/
  apply_eq : ∀ w' : O, g w' = G (χ w')

private theorem contDiff_reindex {κ : Type*} [Fintype κ] (e : ι ≃ κ) {m : WithTop ℕ∞} :
    ContDiff ℝ m fun s : (κ → ℝ) × F ↦ ((s.1 ∘ e, s.2) : (ι → ℝ) × F) := by
  refine ContDiff.prodMk (contDiff_pi.2 fun i ↦ ?_) contDiff_snd
  exact (contDiff_apply ℝ (fun _ ↦ ℝ) (e i)).comp contDiff_fst

namespace IsCornerChartAt

variable {O : Set L} {δ : ℝ} {χ : O ≃ₜ cornerBall ι F δ} {w : L} {g : L → B}
  {G : (ι → ℝ) × F → B}

/-- The extension takes the centre to the value at `w`. -/
theorem extension_zero (h : IsCornerChartAt I χ w g G) : G 0 = g w := by
  rw [← h.apply_self]
  exact (h.apply_eq ⟨w, h.mem⟩).symm

/-- The radius of the corner ball is positive. -/
theorem radius_pos (h : IsCornerChartAt I χ w g G) : 0 < δ :=
  dist_nonneg.trans_lt (mem_cornerBall.1 (χ ⟨w, h.mem⟩).property).2

/-- **Reindexing the depth coordinates** of a corner chart in which a map is `C¹`. -/
theorem trans_cornerBallCongr {κ : Type*} [Fintype κ] (h : IsCornerChartAt I χ w g G) (e : ι ≃ κ) :
    IsCornerChartAt I (χ.trans (cornerBallCongr e δ)) w g
      fun s : (κ → ℝ) × F ↦ G (s.1 ∘ e, s.2) where
  isOpen := h.isOpen
  mem := h.mem
  apply_self := by
    rw [Homeomorph.trans_apply, coe_cornerBallCongr_apply, h.apply_self]
    rfl
  contMDiffAt := ContMDiffAt.comp (g := G) (f := fun s : (κ → ℝ) × F ↦ (s.1 ∘ e, s.2)) 0
    h.contMDiffAt (contDiff_reindex e).contMDiff.contMDiffAt
  apply_eq w' := by
    rw [h.apply_eq, Homeomorph.trans_apply, coe_cornerBallCongr_apply]
    exact congrArg G (Prod.ext (funext fun i ↦ (congrArg _ (e.symm_apply_apply i)).symm) rfl)

/-- Reindexing the depth coordinates does not change the range of the derivative along the
stratum. -/
theorem range_mfderiv_reindex_comp_inr {κ : Type*} [Fintype κ] (h : IsCornerChartAt I χ w g G)
    (e : ι ≃ κ) :
    LinearMap.range (((mfderiv 𝓘(ℝ, (κ → ℝ) × F) I
        (fun s : (κ → ℝ) × F ↦ G (s.1 ∘ e, s.2)) 0).toLinearMap :
          (κ → ℝ) × F →ₗ[ℝ] E).comp (.inr ℝ (κ → ℝ) F)) =
      LinearMap.range (((mfderiv 𝓘(ℝ, (ι → ℝ) × F) I G 0).toLinearMap :
        (ι → ℝ) × F →ₗ[ℝ] E).comp (.inr ℝ (ι → ℝ) F)) := by
  let r : (κ → ℝ) × F →L[ℝ] (ι → ℝ) × F :=
    (ContinuousLinearMap.pi fun i ↦ .proj (e i)).prodMap (.id ℝ F)
  have hG : HasMFDerivAt 𝓘(ℝ, (ι → ℝ) × F) I G (r 0) (mfderiv 𝓘(ℝ, (ι → ℝ) × F) I G 0) :=
    (h.contMDiffAt.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hr := (hG.comp 0 r.hasMFDerivAt).mfderiv
  refine congrArg LinearMap.range (LinearMap.ext fun v ↦ ?_)
  exact congrArg (fun A : (κ → ℝ) × F →L[ℝ] E ↦ A (0, v)) hr

section Comp

variable {E' H' B' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace B'] [ChartedSpace H' B'] {φ : B → B'}

/-- Composing the map with a `C¹` map of manifolds. -/
theorem comp (h : IsCornerChartAt I χ w g G) (hφ : ContMDiffAt I I' 1 φ (g w)) :
    IsCornerChartAt I' χ w (φ ∘ g) (φ ∘ G) where
  isOpen := h.isOpen
  mem := h.mem
  apply_self := h.apply_self
  contMDiffAt := ContMDiffAt.comp 0 (h.extension_zero ▸ hφ) h.contMDiffAt
  apply_eq w' := congrArg φ (h.apply_eq w')

/-- The derivative of a composite along the stratum reaches the image under the derivative of the
second map of what that of the first reaches. -/
theorem range_mfderiv_comp_comp_inr (h : IsCornerChartAt I χ w g G)
    (hφ : MDifferentiableAt I I' φ (g w)) :
    LinearMap.range (((mfderiv 𝓘(ℝ, (ι → ℝ) × F) I' (φ ∘ G) 0).toLinearMap :
        (ι → ℝ) × F →ₗ[ℝ] E').comp (.inr ℝ (ι → ℝ) F)) =
      (LinearMap.range (((mfderiv 𝓘(ℝ, (ι → ℝ) × F) I G 0).toLinearMap :
        (ι → ℝ) × F →ₗ[ℝ] E).comp (.inr ℝ (ι → ℝ) F))).map
          ((mfderiv I I' φ (g w)).toLinearMap : E →ₗ[ℝ] E') := by
  have hG := (h.contMDiffAt.mdifferentiableAt one_ne_zero).hasMFDerivAt
  rw [← h.extension_zero] at hφ ⊢
  rw [← LinearMap.range_comp]
  refine congrArg LinearMap.range (LinearMap.ext fun v ↦ ?_)
  exact congrArg (fun A : (ι → ℝ) × F →L[ℝ] E' ↦ A (0, v)) (hφ.hasMFDerivAt.comp 0 hG).mfderiv

end Comp

/-- The point `w` has small compact neighbourhoods. -/
private theorem exists_isCompact [FiniteDimensional ℝ F] (h : IsCornerChartAt I χ w g G) {U : Set L}
    (hU : U ∈ 𝓝 w) : ∃ K ∈ 𝓝 w, IsCompact K ∧ K ⊆ U := by
  have : ProperSpace F := FiniteDimensional.proper_real F
  have hlc : IsLocallyClosed (cornerBall ι F δ) := by
    have : cornerBall ι F δ = {s | ∀ i, 0 ≤ s.1 i} ∩ {s | (∀ i, s.1 i < δ) ∧ dist s.2 0 < δ} := by
      ext s
      simp only [mem_cornerBall, forall_and, mem_inter_iff, mem_ofPred_eq, and_assoc]
    rw [this]
    refine IsClosed.isLocallyClosed ?_ |>.inter (IsOpen.isLocallyClosed ?_)
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (by fun_prop)
    · simp only [ofPred_and, ofPred_forall]
      exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const)
  have := hlc.locallyCompactSpace
  have := χ.isOpenEmbedding.locallyCompactSpace
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds (x := (⟨w, h.mem⟩ : O))
    (continuous_subtypeVal.continuousAt.preimage_mem_nhds hU)
  refine ⟨Subtype.val '' K, h.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hK,
    hKc.image continuous_subtypeVal, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hKU hv

/-- The chart and its inverse as maps of the whole spaces. -/
private theorem exists_isCoordinates [FiniteDimensional ℝ F] (h : IsCornerChartAt I χ w g G) :
    ∃ (C : L → (ι → ℝ) × F) (Λ : (ι → ℝ) × F → L),
      IsCoordinates O w C Λ ∧ ∀ w' : O, C w' = χ w' := by
  classical
  have hc (w' : O) : extend Subtype.val (fun w' : O ↦ (χ w').val) 0 w'.val = χ w' :=
    Subtype.val_injective.extend_apply _ _ w'
  have hΛ (s : cornerBall ι F δ) :
      extend Subtype.val (fun s ↦ (χ.symm s).val) (fun _ ↦ w) s.val = χ.symm s :=
    Subtype.val_injective.extend_apply _ _ s
  -- The corner ball is a neighbourhood of `0` in the closed orthant.
  have hball : cornerBall ι F δ ∈ 𝓝[{s : (ι → ℝ) × F | ∀ i, 0 ≤ s.1 i}] 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds _ h.radius_pos)]
      with s hs hsδ
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hsδ
    refine mem_cornerBall.2 ⟨fun i ↦ ⟨hs i, ?_⟩, hsδ.2⟩
    refine (le_abs_self _).trans_lt ((dist_le_pi_dist s.1 0 i).trans_lt hsδ.1 |> fun h ↦ ?_)
    simpa using h
  refine ⟨extend Subtype.val (fun w' : O ↦ (χ w').val) 0,
    extend Subtype.val (fun s ↦ (χ.symm s).val) fun _ ↦ w,
    ⟨h.isOpen.mem_nhds h.mem, fun _ ↦ h.exists_isCompact, ?_, fun v hv v' hv' heq ↦ ?_,
      (hc ⟨w, h.mem⟩).trans h.apply_self, fun v hv ↦ ?_, ?_, ?_⟩, hc⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact (continuous_subtypeVal.comp χ.continuous).congr fun w' ↦ (hc w').symm
  · rw [hc ⟨v, hv⟩, hc ⟨v', hv'⟩] at heq
    exact congrArg Subtype.val (χ.injective (Subtype.ext heq))
  · rw [hc ⟨v, hv⟩]
    exact fun i ↦ ((mem_cornerBall.1 (χ ⟨v, hv⟩).property).1 i).1
  · have h0 : (0 : (ι → ℝ) × F) ∈ cornerBall ι F δ := h.apply_self ▸ (χ ⟨w, h.mem⟩).property
    have hw : χ.symm ⟨0, h0⟩ = ⟨w, h.mem⟩ :=
      χ.symm_apply_eq.2 (Subtype.ext h.apply_self.symm)
    have hcont : ContinuousWithinAt (extend Subtype.val (fun s ↦ (χ.symm s).val) fun _ ↦ w)
        (cornerBall ι F δ) 0 := by
      refine continuousOn_iff_continuous_domRestrict.2 ?_ 0 h0
      exact (continuous_subtypeVal.comp χ.symm.continuous).congr fun s ↦ (hΛ s).symm
    have := hcont.tendsto
    rw [hΛ ⟨0, h0⟩, hw] at this
    exact this.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hball))
  · filter_upwards [hball] with s hs
    rw [hΛ ⟨s, hs⟩, hc]
    exact ⟨(χ.symm ⟨s, hs⟩).property, by rw [χ.apply_symm_apply]⟩

end IsCornerChartAt

end Defs

/-! ### The fibre product -/

section FiberProduct

variable {L₀ L₁ ι₀ ι₁ F₀ F₁ : Type*} [TopologicalSpace L₀] [TopologicalSpace L₁]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {O₀ : Set L₀} {O₁ : Set L₁} {δ₀ δ₁ : ℝ} {w₀ : L₀} {w₁ : L₁}

variable (ι₀ ι₁ F₀ F₁) in
/-- The coordinates of the first factor among those of a pair. -/
private noncomputable def pairFst : (ι₀ ⊕ ι₁ → ℝ) × (F₀ × F₁) →L[ℝ] (ι₀ → ℝ) × F₀ :=
  ((ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Sum.inl i)).comp
    (ContinuousLinearMap.fst ℝ _ _)).prod
      ((ContinuousLinearMap.fst ℝ F₀ F₁).comp (ContinuousLinearMap.snd ℝ _ _))

variable (ι₀ ι₁ F₀ F₁) in
/-- The coordinates of the second factor among those of a pair. -/
private noncomputable def pairSnd : (ι₀ ⊕ ι₁ → ℝ) × (F₀ × F₁) →L[ℝ] (ι₁ → ℝ) × F₁ :=
  ((ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Sum.inr i)).comp
    (ContinuousLinearMap.fst ℝ _ _)).prod
      ((ContinuousLinearMap.snd ℝ F₀ F₁).comp (ContinuousLinearMap.snd ℝ _ _))

private theorem pairFst_apply (q : (ι₀ ⊕ ι₁ → ℝ) × (F₀ × F₁)) :
    pairFst ι₀ ι₁ F₀ F₁ q = (q.1 ∘ Sum.inl, q.2.1) := (rfl)

private theorem pairSnd_apply (q : (ι₀ ⊕ ι₁ → ℝ) × (F₀ × F₁)) :
    pairSnd ι₀ ι₁ F₀ F₁ q = (q.1 ∘ Sum.inr, q.2.2) := (rfl)

/-- The pair of two coordinate tuples. -/
private def pairMk (a : (ι₀ → ℝ) × F₀) (b : (ι₁ → ℝ) × F₁) : (ι₀ ⊕ ι₁ → ℝ) × (F₀ × F₁) :=
  (Sum.elim a.1 b.1, a.2, b.2)

private theorem pairFst_pairMk (a : (ι₀ → ℝ) × F₀) (b : (ι₁ → ℝ) × F₁) :
    pairFst ι₀ ι₁ F₀ F₁ (pairMk a b) = a := (rfl)

private theorem pairSnd_pairMk (a : (ι₀ → ℝ) × F₀) (b : (ι₁ → ℝ) × F₁) :
    pairSnd ι₀ ι₁ F₀ F₁ (pairMk a b) = b := (rfl)

private theorem pairMk_pairFst_pairSnd (q : (ι₀ ⊕ ι₁ → ℝ) × (F₀ × F₁)) :
    pairMk (pairFst ι₀ ι₁ F₀ F₁ q) (pairSnd ι₀ ι₁ F₀ F₁ q) = q :=
  Prod.ext (Sum.elim_comp_inl_inr q.1) rfl

omit [NormedSpace ℝ F₀] [NormedSpace ℝ F₁] in
private theorem continuous_pairMk :
    Continuous fun p : ((ι₀ → ℝ) × F₀) × ((ι₁ → ℝ) × F₁) ↦ pairMk p.1 p.2 := by
  refine (continuous_pi fun i ↦ ?_).prodMk (by fun_prop)
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- **Coordinates of a product.** The pairs of coordinates of the two factors are coordinates of the
product. -/
private theorem IsCoordinates.prod {C₀ : L₀ → (ι₀ → ℝ) × F₀} {Λ₀ : (ι₀ → ℝ) × F₀ → L₀}
    {C₁ : L₁ → (ι₁ → ℝ) × F₁} {Λ₁ : (ι₁ → ℝ) × F₁ → L₁} (h₀ : IsCoordinates O₀ w₀ C₀ Λ₀)
    (h₁ : IsCoordinates O₁ w₁ C₁ Λ₁) :
    IsCoordinates (O₀ ×ˢ O₁) (w₀, w₁) (fun p ↦ pairMk (C₀ p.1) (C₁ p.2))
      fun q ↦ (Λ₀ (pairFst ι₀ ι₁ F₀ F₁ q), Λ₁ (pairSnd ι₀ ι₁ F₀ F₁ q)) := by
  have hq₀ : Tendsto (pairFst ι₀ ι₁ F₀ F₁) (𝓝[{s | ∀ i, 0 ≤ s.1 i}] 0)
      (𝓝[{s | ∀ i, 0 ≤ s.1 i}] 0) :=
    ((pairFst ι₀ ι₁ F₀ F₁).continuous.tendsto' 0 0 (map_zero _)).inf
      (tendsto_principal_principal.2 fun q hq i ↦ hq (Sum.inl i))
  have hq₁ : Tendsto (pairSnd ι₀ ι₁ F₀ F₁) (𝓝[{s | ∀ i, 0 ≤ s.1 i}] 0)
      (𝓝[{s | ∀ i, 0 ≤ s.1 i}] 0) :=
    ((pairSnd ι₀ ι₁ F₀ F₁).continuous.tendsto' 0 0 (map_zero _)).inf
      (tendsto_principal_principal.2 fun q hq i ↦ hq (Sum.inr i))
  refine ⟨prod_mem_nhds h₀.mem_nhds h₁.mem_nhds, fun U hU ↦ ?_, continuous_pairMk.comp_continuousOn
      ((h₀.continuousOn.comp continuousOn_fst mapsTo_fst_prod).prodMk
        (h₁.continuousOn.comp continuousOn_snd mapsTo_snd_prod)), fun p hp p' hp' heq ↦ ?_, ?_,
      fun p hp i ↦ ?_, (h₀.tendsto.comp hq₀).prodMk_nhds (h₁.tendsto.comp hq₁), ?_⟩
  · obtain ⟨U₀, hU₀, U₁, hU₁, hU⟩ := mem_nhds_prod_iff.1 hU
    obtain ⟨K₀, hK₀, hKc₀, hKU₀⟩ := h₀.exists_isCompact _ hU₀
    obtain ⟨K₁, hK₁, hKc₁, hKU₁⟩ := h₁.exists_isCompact _ hU₁
    exact ⟨_, prod_mem_nhds hK₀ hK₁, hKc₀.prod hKc₁, (prod_mono hKU₀ hKU₁).trans hU⟩
  · exact Prod.ext (h₀.injOn hp.1 hp'.1 (congrArg (pairFst ι₀ ι₁ F₀ F₁) heq))
      (h₁.injOn hp.2 hp'.2 (congrArg (pairSnd ι₀ ι₁ F₀ F₁) heq))
  · simp only [h₀.apply_self, h₁.apply_self]
    exact pairMk_pairFst_pairSnd 0
  · cases i with
    | inl i => exact h₀.nonneg _ hp.1 i
    | inr i => exact h₁.nonneg _ hp.2 i
  · filter_upwards [hq₀.eventually h₀.eventually, hq₁.eventually h₁.eventually] with q hq₀ hq₁
    exact ⟨⟨hq₀.1, hq₁.1⟩, by rw [hq₀.2, hq₁.2, pairMk_pairFst_pairSnd]⟩

variable [Fintype ι₀] [Fintype ι₁] {χ₀ : O₀ ≃ₜ cornerBall ι₀ F₀ δ₀}
  {χ₁ : O₁ ≃ₜ cornerBall ι₁ F₁ δ₁} {g₀ : L₀ → B} {g₁ : L₁ → B} {G₀ : (ι₀ → ℝ) × F₀ → B}
  {G₁ : (ι₁ → ℝ) × F₁ → B}

/-- **The equation of the fibre product.** Read in a chart of the target, the difference of two
extensions which agree at `0` is of class `C¹` at `0`, and if they are transverse along the strata,
then its derivative in the further coordinates is onto. -/
private theorem contDiffAt_and_surjective_fderiv [IsManifold I 1 B] {b : B}
    (hG₀ : ContMDiffAt 𝓘(ℝ, (ι₀ → ℝ) × F₀) I 1 G₀ 0)
    (hG₁ : ContMDiffAt 𝓘(ℝ, (ι₁ → ℝ) × F₁) I 1 G₁ 0) (hb₀ : G₀ 0 = b) (hb₁ : G₁ 0 = b)
    (htrans : LinearMap.range (((mfderiv 𝓘(ℝ, (ι₀ → ℝ) × F₀) I G₀ 0).toLinearMap :
        (ι₀ → ℝ) × F₀ →ₗ[ℝ] E).comp (.inr ℝ (ι₀ → ℝ) F₀)) ⊔
      LinearMap.range (((mfderiv 𝓘(ℝ, (ι₁ → ℝ) × F₁) I G₁ 0).toLinearMap :
        (ι₁ → ℝ) × F₁ →ₗ[ℝ] E).comp (.inr ℝ (ι₁ → ℝ) F₁)) = ⊤) :
    ContDiffAt ℝ 1 (fun q : (ι₀ ⊕ ι₁ → ℝ) × (F₀ × F₁) ↦
      extChartAt I b (G₀ (pairFst ι₀ ι₁ F₀ F₁ q)) - extChartAt I b (G₁ (pairSnd ι₀ ι₁ F₀ F₁ q))) 0 ∧
    Surjective fun v : F₀ × F₁ ↦ fderiv ℝ (fun q : (ι₀ ⊕ ι₁ → ℝ) × (F₀ × F₁) ↦
      extChartAt I b (G₀ (pairFst ι₀ ι₁ F₀ F₁ q)) -
        extChartAt I b (G₁ (pairSnd ι₀ ι₁ F₀ F₁ q))) 0 (0, v) := by
  have hs₀ : G₀ 0 ∈ (extChartAt I b).source := hb₀ ▸ mem_extChartAt_source _
  have hs₁ : G₁ 0 ∈ (extChartAt I b).source := hb₁ ▸ mem_extChartAt_source _
  have h₀ := hG₀.contDiffAt_extChartAt_comp hs₀
  have h₁ := hG₁.contDiffAt_extChartAt_comp hs₁
  have hd₀ := hG₀.continuousAt.fderiv_extChartAt_comp_apply hs₀
  have hd₁ := hG₁.continuousAt.fderiv_extChartAt_comp_apply hs₁
  rw [hb₀] at hd₀
  rw [hb₁] at hd₁
  have hf₀ := (pairFst ι₀ ι₁ F₀ F₁).map_zero
  have hf₁ := (pairSnd ι₀ ι₁ F₀ F₁).map_zero
  have hc₀ : ContDiffAt ℝ 1 (fun v ↦ extChartAt I b (G₀ v)) (pairFst ι₀ ι₁ F₀ F₁ 0) := by
    rwa [hf₀]
  have hc₁ : ContDiffAt ℝ 1 (fun v ↦ extChartAt I b (G₁ v)) (pairSnd ι₀ ι₁ F₀ F₁ 0) := by
    rwa [hf₁]
  refine ⟨(hc₀.comp 0 (pairFst ι₀ ι₁ F₀ F₁).contDiff.contDiffAt).sub
    (hc₁.comp 0 (pairSnd ι₀ ι₁ F₀ F₁).contDiff.contDiffAt), fun z ↦ ?_⟩
  have hinv : (mfderiv I 𝓘(ℝ, E) (extChartAt I b) b).IsInvertible :=
    isInvertible_mfderiv_extChartAt (mem_extChartAt_source b)
  obtain ⟨y, hy⟩ := hinv.surjective z
  obtain ⟨_, ⟨v₀, rfl⟩, _, ⟨v₁, rfl⟩, hv⟩ :=
    Submodule.mem_sup.1 (htrans.ge (Submodule.mem_top (x := y)))
  have hder := ((hc₀.differentiableAt one_ne_zero).hasFDerivAt.comp 0
    (pairFst ι₀ ι₁ F₀ F₁).hasFDerivAt).sub ((hc₁.differentiableAt one_ne_zero).hasFDerivAt.comp 0
      (pairSnd ι₀ ι₁ F₀ F₁).hasFDerivAt)
  refine ⟨(v₀, -v₁), (DFunLike.congr_fun hder.fderiv (0, v₀, -v₁)).trans ?_⟩
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hf₀, hf₁, pairFst_apply, pairSnd_apply]
  have hneg : ((0 : ι₁ → ℝ), -v₁) = -((0 : ι₁ → ℝ), v₁) := by simp
  refine (congrArg₂ (· - ·) (hd₀ (0, v₀)) ((congrArg _ hneg).trans
    ((map_neg _ _).trans (congrArg Neg.neg (hd₁ (0, v₁)))))).trans ?_
  refine (sub_neg_eq_add _ _).trans (Eq.trans ?_ hy)
  rw [← hv]
  exact (map_add (mfderiv I 𝓘(ℝ, E) (extChartAt I b) b) _ _).symm

/-- **Transverse fibre products of corner charts are corner balls.** Let `χ₀` and `χ₁` be corner
charts of `L₀` and `L₁` at the components of a point `w` of the fibre product `S = L₀ ×_B L₁`, in
which the continuous maps `g₀` and `g₁` to a Hausdorff manifold `B` extend to maps `G₀` and `G₁` of
class `C¹` at `0`. Let the maps be transverse along the strata: the derivatives of `G₀` and `G₁` at
`0`, in the directions of `F₀` and `F₁`, together span the tangent space of `B`. If
`dim F + dim B = dim F₀ + dim F₁`, then near `w` the fibre product is homeomorphic to a corner ball
`[0, δ)^(ι₀ ⊕ ι₁) × B(0, δ)` in `(ι₀ ⊕ ι₁ → ℝ) × F`, and the depth coordinates of a pair are those
of its components in `χ₀` and `χ₁`. -/
theorem IsCornerChartAt.exists_homeomorph_cornerBall_fiberProduct [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F₀] [FiniteDimensional ℝ F₁] [IsManifold I 1 B] [T2Space B]
    {S : Set (L₀ × L₁)} (hS : ∀ p, p ∈ S ↔ g₀ p.1 = g₁ p.2) {w : S}
    (h₀ : IsCornerChartAt I χ₀ w.val.1 g₀ G₀) (h₁ : IsCornerChartAt I χ₁ w.val.2 g₁ G₁)
    (hg₀ : Continuous g₀) (hg₁ : Continuous g₁)
    (htrans : LinearMap.range (((mfderiv 𝓘(ℝ, (ι₀ → ℝ) × F₀) I G₀ 0).toLinearMap :
        (ι₀ → ℝ) × F₀ →ₗ[ℝ] E).comp (.inr ℝ (ι₀ → ℝ) F₀)) ⊔
      LinearMap.range (((mfderiv 𝓘(ℝ, (ι₁ → ℝ) × F₁) I G₁ 0).toLinearMap :
        (ι₁ → ℝ) × F₁ →ₗ[ℝ] E).comp (.inr ℝ (ι₁ → ℝ) F₁)) = ⊤)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F + finrank ℝ E = finrank ℝ F₀ + finrank ℝ F₁) :
    ∃ (O : Set S) (δ : ℝ) (χ : O ≃ₜ cornerBall (ι₀ ⊕ ι₁) F δ), IsOpen O ∧ w ∈ O ∧ 0 < δ ∧
        ∀ p : O, ∃ (hp₀ : p.val.val.1 ∈ O₀) (hp₁ : p.val.val.2 ∈ O₁),
          (∀ i, (χ p).val.1 (Sum.inl i) = (χ₀ ⟨_, hp₀⟩).val.1 i) ∧
            ∀ i, (χ p).val.1 (Sum.inr i) = (χ₁ ⟨_, hp₁⟩).val.1 i := by
  have hw : g₀ w.val.1 = g₁ w.val.2 := (hS _).1 w.property
  have hSc : IsClosed S := by
    have : S = {p | g₀ p.1 = g₁ p.2} := Set.ext hS
    exact this ▸ isClosed_eq (hg₀.comp continuous_fst) (hg₁.comp continuous_snd)
  obtain ⟨C₀, Λ₀, hC₀, hχ₀⟩ := h₀.exists_isCoordinates
  obtain ⟨C₁, Λ₁, hC₁, hχ₁⟩ := h₁.exists_isCoordinates
  -- The equation of the fibre product, and the chart it is part of.
  obtain ⟨hD, hsurj⟩ := contDiffAt_and_surjective_fderiv h₀.contMDiffAt h₁.contMDiffAt
    h₀.extension_zero (h₁.extension_zero.trans hw.symm) htrans
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, -⟩ := (hD.hasStrictFDerivAt_fderiv one_ne_zero)
    |>.exists_openPartialHomeomorph_fst_prodMk (F := F) hsurj (by rw [finrank_prod]; omega)
  have hC := hC₀.prod hC₁
  have hs₀ : ∀ᶠ p : L₀ × L₁ in 𝓝 w.val, g₀ p.1 ∈ (extChartAt I (g₀ w.val.1)).source :=
    (hg₀.comp continuous_fst).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  have hs₁ : ∀ᶠ p : L₀ × L₁ in 𝓝 w.val, g₁ p.2 ∈ (extChartAt I (g₀ w.val.1)).source :=
    (hg₁.comp continuous_snd).continuousAt.preimage_mem_nhds
      (hw ▸ extChartAt_source_mem_nhds (I := I) (g₁ w.val.2))
  obtain ⟨O, δ, χ, hO, hwO, hδ, hχ⟩ := hC.exists_homeomorph_cornerBall
    (w := w) hSc (by
      filter_upwards [hs₀, hs₁, hC.mem_nhds] with p hp₀ hp₁ hpO
      rw [hS, pairFst_pairMk, pairSnd_pairMk, hχ₀ ⟨_, hpO.1⟩, hχ₁ ⟨_, hpO.2⟩, ← h₀.apply_eq,
        ← h₁.apply_eq, sub_eq_zero]
      exact ((extChartAt I (g₀ w.val.1)).injOn.eq_iff hp₀ hp₁).symm) hΨ
    (hΨ0.trans (Prod.ext (Prod.ext rfl (by
      simp only [map_zero, h₀.extension_zero, h₁.extension_zero, hw, sub_self]; rfl)) rfl)) hΨ1
  refine ⟨O, δ, χ, hO, hwO, hδ, fun p ↦ ⟨(hχ p).1.1, (hχ p).1.2, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · exact (congrFun (hχ p).2 (Sum.inl i)).trans
      (congrFun (congrArg Prod.fst (hχ₀ ⟨_, (hχ p).1.1⟩)) i)
  · exact (congrFun (hχ p).2 (Sum.inr i)).trans
      (congrFun (congrArg Prod.fst (hχ₁ ⟨_, (hχ p).1.2⟩)) i)

end FiberProduct

end TauCeti
