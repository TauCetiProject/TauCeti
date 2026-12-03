/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Unstable frames and normal coordinates near a broken trajectory

Let `X` be a pseudo-gradient adapted to a Morse function `f` on a compact manifold, linear in
Morse charts `φp` at a critical point `p` and `φr` at a critical point `r`. Write `F_p` and `F_r`
for the unstable frames of `W^u(p)` and `W^u(r)`, and `N_r` for the normal coordinates of
`W^s(r)` (`TauCeti.Geometry.Manifold.Morse.Stable.Frame`).

Consider a point `y₀` of `W^s(r)`, and a point `z₀` of `W^u(r)`, on a trajectory `v` leaving `r`.
Points `yₙ` converging to `y₀` whose orbits pass close to `r` and arrive, at times `Tₙ → ∞`, at
points `zₙ = Φ_{Tₙ} yₙ` converging to `z₀` follow the broken trajectory through `y₀`, `r` and `z₀`.
This file shows that the derivatives of the flow along such orbits, rescaled by `e^{-Tₙ}`,
converge to the passage through the normal coordinates of `W^s(r)` onto the unstable frame of `r`.
For frames `Lₙ` at `yₙ` converging to a frame `L₀` at `y₀`, tested against any function `g` that is
`C¹` at `z₀`,

`e^{-Tₙ} d(g ∘ Φ_{Tₙ})_{yₙ} ∘ Lₙ → dg_{z₀} ∘ F_r(z₀) ∘ N_r(y₀) ∘ L₀`

(`TauCeti.IsAdaptedPseudoGradient.tendsto_exp_smul_mvfderiv_comp_flow_comp`). The composites with
`dg` are maps between fixed spaces, so the statement does not depend on charts of `M`. This is the
`C¹` λ-lemma at `r` read on frames: the directions transverse to `W^s(r)` are carried by the
passage near `r` onto `W^u(r)`, through their normal coordinates `N_r`, while those along `W^s(r)`
are crushed. The λ-lemma for discs in the split model of the flow near `r`, whose forward images
become graphs over the unstable set converging in `C^n`, is
`TauCeti.exists_splitQuadraticFlow_graph_tendstoUniformlyOn_iteratedFDeriv`; the statement here
concerns instead the derivative of the flow of `X` along single orbits on `M`, read directly from
the linear flow in the Morse chart. Two cases are used.

* **Unstable frames.** For `y₀ ∈ W^u(p) ∩ W^s(r)`, on a trajectory `u` from `p` to `r`, and
  `yₙ ∈ W^u(p)`, the unstable frame of `p` is carried by the flow onto itself up to the factor
  `e^{-Tₙ}`, so

  `dg_{zₙ} ∘ F_p(zₙ) → dg_{z₀} ∘ F_r(z₀) ∘ N_r(y₀) ∘ F_p(y₀)`

  (`TauCeti.IsAdaptedPseudoGradient.tendsto_mvfderiv_comp_unstableFrame_flow`): the tangent spaces
  of `W^u(p)` along such orbits converge to the image of a tangent space of `W^u(r)`.
* **Normal coordinates.** For `z₀ ∈ W^s(q)`, on a trajectory `v` from `r` to `q`, and
  `yₙ ∈ W^s(q)`, the normal coordinates of `W^s(q)` at `yₙ` are those at `zₙ` after the derivative
  of the flow, up to the factor `e^{-Tₙ}`, so

  `N_q(yₙ) ∘ Lₙ → N_q(z₀) ∘ F_r(z₀) ∘ N_r(y₀) ∘ L₀`

  (`TauCeti.IsAdaptedPseudoGradient.tendsto_stableNormal_comp_of_broken`): near `y₀`, the stable
  manifold of `q` accumulates on that of `r`. This dual statement is the one needed where the frame
  `Lₙ` is not carried by the flow onto itself, as for the unstable frame of a second
  pseudo-gradient.

The orbits must cross the Morse chart of `r` along its linear flow: for times `a` of linear
forward flow of `y₀` and `b` of linear backward flow of `z₀`, the linear orbit of the point
`Φ_a yₙ`, read in the coordinates of `φr`, stays in the chart for the times between `0` and
`Tₙ - a - b`. This is how trajectories near a broken trajectory cross a Morse box
(`TauCeti.IsAdaptedPseudoGradient.splitPassage_splitEntryTime_eq_splitExitTime`).

## Proof

Read the passage through `r` in the chart `φr`. At time `a` the orbit of `yₙ` has entered the
chart and at time `Tₙ - b` it is about to leave it towards `zₙ`. In between, the flow is linear,
so the derivative of `g ∘ Φ_{Tₙ}` at `yₙ` factors as the derivative of `g ∘ Φ_b ∘ φr⁻¹`, the
linear flow `Λ_s` for the time `s = Tₙ - a - b` and the derivative of `φr ∘ Φ_a`
(`TauCeti.IsAdaptedPseudoGradient.mvfderiv_comp_flow_eq`). The linear flow multiplies the
coordinates of negative weight by `e^{s}` and those of positive weight by `e^{-s}`, so
`e^{-s} Λ_s = P + e^{-2s} (1 - P)`, where `P` keeps the coordinates of negative weight
(`TauCeti.MorseChart.exp_neg_smul_coord_symm_linearFlow`). As `s → ∞` this tends to `P`. The outer
derivatives and the frames converge by continuity. Finally `P` composed with the derivative of
`φr ∘ Φ_a` at `y₀` is `e^{a}` times `N_r(y₀)`, and the derivative of `g ∘ Φ_b ∘ φr⁻¹` on the
coordinates of negative weight is `e^{b}` times `dg_{z₀} ∘ F_r(z₀)`, and the three exponentials
cancel. For unstable frames, the unstable frame of `p` at `zₙ` is `e^{-Tₙ}` times the derivative
of `Φ_{Tₙ}` applied to the frame at `yₙ`, and it converges along `W^u(p)`
(`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_mvfderiv_comp_unstableFrame`). For normal
coordinates, those of `W^s(q)` at `yₙ` are read at a time `c + Tₙ` of linear forward flow in a
Morse chart `φq` of `q`, through `g = φq ∘ Φ_c`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.mvfderiv_comp_flow_eq`: after a linear crossing of the chart
  of `r`, the derivative of `g ∘ Φ_T` is read off the linear flow.
* `TauCeti.IsAdaptedPseudoGradient.tendsto_exp_smul_mvfderiv_comp_flow_comp`: the λ-lemma on
  frames along orbits near a broken trajectory through `r`.
* `TauCeti.IsAdaptedPseudoGradient.tendsto_mvfderiv_comp_unstableFrame_flow`: the unstable
  frames of `p` along such orbits converge to `F_r(z₀) ∘ N_r(y₀) ∘ F_p(y₀)`.
* `TauCeti.IsAdaptedPseudoGradient.tendsto_mvfderiv_toChart_comp_flow_comp_unstableFrame`: the
  unstable frames of a pseudo-gradient, read in the chart of `r` through the flow, converge along
  its unstable manifold, as the λ-lemmas require of their frames.
* `TauCeti.IsAdaptedPseudoGradient.tendsto_stableNormal_comp_of_broken`: the normal coordinates
  of `W^s(q)` along frames `Lₙ → L₀` at points of such orbits converge to
  `N_q(z₀) ∘ F_r(z₀) ∘ N_r(y₀) ∘ L₀`.

## References

* J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*, Springer, 1982, Chapter 2,
  §7 (the λ-lemma).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations near broken trajectories).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {p r : M} {φp : MorseChart E f p}
  {φr : MorseChart E f r}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφr

omit hφp in
/-- **The derivative of the flow after a linear crossing.** Let the orbit of `y` lie in the Morse
chart `φr` at time `a` and cross it along the linear flow for the time `s = T - a - b ≥ 0`. Then the
derivative of `g ∘ Φ_T` at `y` is read off the linear flow: it is the derivative of `g ∘ e⁻¹`, for
the chart `e = φr ∘ Φ_{-b}`, applied to the vector of the model space whose coordinates are those of
the derivative of `φr ∘ Φ_a` at `y`, moved by the linear flow for the time `s`. -/
theorem mvfderiv_comp_flow_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : M → F} {y : M} {a b T : ℝ} (hya : hX.flow a y ∈ φr.toChart.source) (hT : a + b ≤ T)
    (hcross : ∀ t ∈ Icc 0 (T - a - b),
      φr.coord.symm (φr.linearFlow t (φr.coord (φr.toChart (hX.flow a y)))) ∈ φr.toChart.target)
    (hg : DifferentiableAt ℝ
      (g ∘ ((hX.flowDiffeomorph (-b)).toHomeomorph.transOpenPartialHomeomorph φr.toChart).symm)
      (((hX.flowDiffeomorph (-b)).toHomeomorph.transOpenPartialHomeomorph φr.toChart)
        (hX.flow T y)))
    (v : TangentSpace 𝓘(ℝ, E) y) :
    mvfderiv 𝓘(ℝ, E) (g ∘ hX.flow T) y v =
      fderiv ℝ
        (g ∘ ((hX.flowDiffeomorph (-b)).toHomeomorph.transOpenPartialHomeomorph φr.toChart).symm)
        (((hX.flowDiffeomorph (-b)).toHomeomorph.transOpenPartialHomeomorph φr.toChart)
          (hX.flow T y))
        (φr.coord.symm (φr.linearFlow (T - a - b)
          (φr.coord (mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX.flow a) y v)))) := by
  -- Near `y` write `g ∘ Φ_T = (g ∘ e⁻¹) ∘ (e ∘ Φ_T)`; then `e ∘ Φ_T = φr ∘ Φ_{s + a}`, and the
  -- derivative of `φr ∘ Φ_{s + a}` is the linear flow applied to that of `φr ∘ Φ_a`
  -- (`coord_mfderiv_toChart_comp_flow_add`).
  set e := (hX.flowDiffeomorph (-b)).toHomeomorph.transOpenPartialHomeomorph φr.toChart
  set s := T - a - b
  have hs : 0 ≤ s := by simp only [s]; linarith
  have huIcc : ∀ t ∈ uIcc 0 s,
      φr.coord.symm (φr.linearFlow t (φr.coord (φr.toChart (hX.flow a y)))) ∈ φr.toChart.target :=
    fun t ht ↦ hcross t (by rwa [uIcc_of_le hs] at ht)
  have hcompT : e ∘ hX.flow T = φr.toChart ∘ hX.flow (s + a) := by
    funext w
    simp only [e, comp_apply, Homeomorph.transOpenPartialHomeomorph_apply,
      Diffeomorph.coe_toHomeomorph, flowDiffeomorph_apply, ← Flow.map_add]
    congr 2
    simp only [s]
    ring
  -- At time `s` the linear orbit is the orbit of the flow, so `Φ_T y` lies in the chart `e`.
  have hTe : hX.flow T y ∈ e.source := by
    have hsrc := flow_add_mem_source_of_forall_mem_uIcc hφr hya huIcc
    have hsT : hX.flow (s + a) y = hX.flow (-b) (hX.flow T y) := by
      rw [← Flow.map_add]
      congr 1
      simp only [s]
      ring
    simpa [e, hsT] using hsrc
  have hloc : g ∘ hX.flow T =ᶠ[𝓝 y] (g ∘ e.symm) ∘ (φr.toChart ∘ hX.flow (s + a)) := by
    filter_upwards [(hX.flow.continuous continuous_const continuous_id).continuousAt
      |>.preimage_mem_nhds (e.open_source.mem_nhds hTe)] with w hw
    rw [← hcompT]
    exact (congrArg g (e.left_inv hw)).symm
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φr.toChart ∘ hX.flow (s + a)) y :=
    (contMDiffAt_toChart_comp_flow (flow_add_mem_source_of_forall_mem_uIcc hφr hya
      huIcc)).mdifferentiableAt (by simp)
  have hey : (φr.toChart ∘ hX.flow (s + a)) y = e (hX.flow T y) := by rw [← hcompT, comp_apply]
  rw [hloc.mvfderiv_eq, mvfderiv_comp_apply_of_differentiableAt (hey ▸ hg) hd, hey]
  congr 1
  apply φr.coord.injective
  rw [LinearEquiv.apply_symm_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply, hX.coord_mfderiv_toChart_comp_flow_add hφr hya huIcc,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]

omit hφp in
/-- The limit in the λ-lemma, read in the charts: the derivative of `g ∘ e⁻¹`, for the chart
`e = φr ∘ Φ_{-b}`, on the coordinates of negative weight of the derivative of `φr ∘ Φ_a` along a
vector `w` at `y₀`, rescaled by `e^{-(a + b)}`. -/
private theorem exp_smul_fderiv_negativeExtend_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : M → F} {y₀ z₀ : M} {a b : ℝ} (ha : a ∈ hX.linearForwardTimes φr y₀)
    (hb : b ∈ hX.linearBackwardTimes φr z₀)
    (hg : DifferentiableAt ℝ
      (g ∘ ((hX.flowDiffeomorph (-b)).toHomeomorph.transOpenPartialHomeomorph φr.toChart).symm)
      (((hX.flowDiffeomorph (-b)).toHomeomorph.transOpenPartialHomeomorph φr.toChart) z₀))
    (w : TangentSpace 𝓘(ℝ, E) y₀) :
    Real.exp (-(a + b)) • fderiv ℝ
        (g ∘ ((hX.flowDiffeomorph (-b)).toHomeomorph.transOpenPartialHomeomorph φr.toChart).symm)
        (((hX.flowDiffeomorph (-b)).toHomeomorph.transOpenPartialHomeomorph φr.toChart) z₀)
        (φr.negativeExtend (φr.negativeCoord
          (mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX.flow a) y₀ w))) =
      mvfderiv 𝓘(ℝ, E) g z₀ (hX.unstableFrame φr z₀ (hX.stableNormal φr y₀ w)) := by
  set e := (hX.flowDiffeomorph (-b)).toHomeomorph.transOpenPartialHomeomorph φr.toChart
  have hecoe : e z₀ = φr.toChart (hX.flow (-b) z₀) := by simp [e]
  have hFr := congrArg (fun A ↦ A (hX.stableNormal φr y₀ w))
    (hX.mvfderiv_comp_unstableFrame_eq hφr hb (hecoe ▸ hg))
  have hN : φr.negativeCoord (mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX.flow a) y₀ w) =
      Real.exp a • hX.stableNormal φr y₀ w := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, stableNormal_apply hφr ha, smul_smul,
      ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_smul, NormedSpace.fromTangentSpace_apply]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, LinearMap.coe_toContinuousLinearMap']
    at hFr
  rw [hFr, ← hecoe, hN, map_smul, map_smul, smul_smul, ← Real.exp_add,
    show -(a + b) + a = -b by ring]

omit hφp in
/-- **The λ-lemma on frames along the flow.** Let `y₀` have a time `a` of linear forward flow in
the Morse chart `φr` of `r`, so that `y₀ ∈ W^s(r)`, and `z₀` a time `b` of linear backward flow in
`φr`, so that `z₀ ∈ W^u(r)`. Let `yₙ` tend to `y₀`, and `Tₙ → ∞` with `Φ_{Tₙ} yₙ → z₀`, the orbits
crossing the chart of `r` linearly between the times `a` and `Tₙ - b`. Let `Lₙ` be frames at `yₙ`
converging to a frame `L₀` at `y₀`, in the sense that their images under the derivative of
`φr ∘ Φ_a` converge. Then for every function `g` which is `C¹` at `z₀`,

`e^{-Tₙ} d(g ∘ Φ_{Tₙ})_{yₙ} ∘ Lₙ → dg_{z₀} ∘ F_r(z₀) ∘ N_r(y₀) ∘ L₀`:

the passage near `r` carries the directions transverse to `W^s(r)` onto `W^u(r)` through their
normal coordinates `N_r`, stretched by `e^{Tₙ}`, and crushes those along `W^s(r)`. -/
theorem tendsto_exp_smul_mvfderiv_comp_flow_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : M → F} {y₀ z₀ : M} {a b : ℝ} (ha : a ∈ hX.linearForwardTimes φr y₀)
    (hb : b ∈ hX.linearBackwardTimes φr z₀) (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 g z₀)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} {l : Filter ι} {y : ι → M}
    {T : ι → ℝ} (hy : Tendsto y l (𝓝 y₀)) {L : (n : ι) → V →L[ℝ] TangentSpace 𝓘(ℝ, E) (y n)}
    {L₀ : V →L[ℝ] TangentSpace 𝓘(ℝ, E) y₀}
    (hL : Tendsto (fun n ↦ (mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX.flow a) (y n)).comp (L n)) l
      (𝓝 ((mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX.flow a) y₀).comp L₀)))
    (hT : Tendsto T l atTop)
    (hcross : ∀ᶠ n in l, ∀ t ∈ Icc 0 (T n - a - b),
      φr.coord.symm (φr.linearFlow t (φr.coord (φr.toChart (hX.flow a (y n))))) ∈
        φr.toChart.target)
    (hz : Tendsto (fun n ↦ hX.flow (T n) (y n)) l (𝓝 z₀)) :
    Tendsto (fun n ↦ Real.exp (-T n) • (mvfderiv 𝓘(ℝ, E) (g ∘ hX.flow (T n)) (y n)).comp (L n)) l
      (𝓝 ((mvfderiv 𝓘(ℝ, E) g z₀).comp ((hX.unstableFrame φr z₀).comp
        ((hX.stableNormal φr y₀).comp L₀)))) := by
  -- In the chart `e = φr ∘ Φ_{-b}` near `z₀`, `g` is the function `h = g ∘ e⁻¹` of the model space,
  -- `C¹` near `e z₀`. By `mvfderiv_comp_flow_eq`, `e^{-Tₙ} d(g ∘ Φ_{Tₙ})` along `Lₙ` is
  -- `e^{-(a + b)}` times the derivative of `h` at `e zₙ` after the rescaled linear flow
  -- `e^{-sₙ} Λ_{sₙ} = P + e^{-2sₙ} Q` applied to the derivative of `φr ∘ Φ_a` along `Lₙ`. Each
  -- factor converges, and the limit is identified by `exp_smul_fderiv_negativeExtend_eq`.
  set e := (hX.flowDiffeomorph (-b)).toHomeomorph.transOpenPartialHomeomorph φr.toChart
  have hz₀r := ((hX.mem_linearBackwardTimes φr).1 hb).1
  set h : E → F := g ∘ e.symm
  have hh : ContDiffAt ℝ 1 h (e z₀) := contDiffAt_comp_symm_transOpenPartialHomeomorph hz₀r hg
  set P : E →L[ℝ] E := LinearMap.toContinuousLinearMap (φr.negativeExtend ∘ₗ φr.negativeCoord)
  set Q : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - P
  have hez : Tendsto (fun n ↦ e (hX.flow (T n) (y n))) l (𝓝 (e z₀)) :=
    (e.continuousAt (by simpa [e] using hz₀r)).tendsto.comp hz
  have hPQ : Tendsto (fun n ↦ P + Real.exp (-(2 * (T n - a - b))) • Q) l (𝓝 P) := by
    simpa [sub_eq_add_neg] using tendsto_const_nhds.add ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ hT)).const_mul_atTop
        two_pos)).smul_const Q)
  have hK := ((isBoundedBilinearMap_comp.continuous.tendsto _).comp
    (((hh.continuousAt_fderiv one_ne_zero).tendsto.comp hez).prodMk_nhds
      ((isBoundedBilinearMap_comp.continuous.tendsto _).comp (hPQ.prodMk_nhds hL)))).const_smul
        (Real.exp (-(a + b)))
  have hlim : Real.exp (-(a + b)) • (fderiv ℝ h (e z₀)).comp
      (P.comp ((mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX.flow a) y₀).comp L₀)) =
      (mvfderiv 𝓘(ℝ, E) g z₀).comp ((hX.unstableFrame φr z₀).comp
        ((hX.stableNormal φr y₀).comp L₀)) := by
    ext c : 1
    exact exp_smul_fderiv_negativeExtend_eq hφr ha hb (hh.differentiableAt one_ne_zero) (L₀ c)
  rw [← hlim]
  refine hK.congr' ?_
  have hya : ∀ᶠ n in l, hX.flow a (y n) ∈ φr.toChart.source :=
    ((hX.flow.continuous continuous_const continuous_id).continuousAt.tendsto.comp hy).eventually
      (φr.toChart.open_source.mem_nhds ((hX.mem_linearForwardTimes φr).1 ha).1)
  have hhd : ∀ᶠ n in l, DifferentiableAt ℝ h (e (hX.flow (T n) (y n))) :=
    hez.eventually ((hh.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt one_ne_zero)
  filter_upwards [hya, hhd, hcross, hT.eventually_ge_atTop (a + b)] with n hyan hhdn hcrossn hTn
  ext c : 1
  set w := mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX.flow a) (y n) (L n c)
  have hPQn : (P + Real.exp (-(2 * (T n - a - b))) • Q) w =
      Real.exp (-(T n - a - b)) • φr.coord.symm (φr.linearFlow (T n - a - b) (φr.coord w)) := by
    simp only [P, Q, add_apply, smul_apply, sub_apply, LinearMap.coe_toContinuousLinearMap',
      ContinuousLinearMap.id_apply, LinearMap.comp_apply, φr.exp_neg_smul_coord_symm_linearFlow]
  simp only [comp_apply, ContinuousLinearMap.comp_apply, smul_apply]
  rw [mvfderiv_comp_flow_eq hφr hyan hTn hcrossn hhdn (L n c), hPQn, (fderiv ℝ h _).map_smul,
    smul_smul, ← Real.exp_add]
  congr 2
  ring

omit hφp hφr in
/-- **Unstable frames read through the flow converge.** Let `Y` be a pseudo-gradient adapted to a
Morse function `f'`, linear in a Morse chart `φ` at a critical point `x`, and `y₀` a point of
`W^u_Y(x)` whose orbit under the flow `Φ` of `X` lies in the Morse chart `φr` at time `a`. Then
along points `yₙ ∈ W^u_Y(x)` tending to `y₀`, the unstable frames of `W^u_Y(x)` read through the
derivative of `φr ∘ Φ_a` converge. This is the convergence of frames that the λ-lemmas
`TauCeti.IsAdaptedPseudoGradient.tendsto_exp_smul_mvfderiv_comp_flow_comp` and
`TauCeti.IsAdaptedPseudoGradient.tendsto_stableNormal_comp_of_broken` take as hypothesis. -/
theorem tendsto_mvfderiv_toChart_comp_flow_comp_unstableFrame {f' : M → ℝ}
    {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hY : IsAdaptedPseudoGradient f' Y} {x : M}
    {φ : MorseChart E f' x}
    (hφ : ∀ y ∈ φ.toChart.source,
      φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (Y y)) =
        fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    (hf' : IsMorse 𝓘(ℝ, E) f') {y₀ : M} {a : ℝ} (hy₀ : y₀ ∈ hY.flow.unstableSet x)
    (ha : hX.flow a y₀ ∈ φr.toChart.source) {ι : Type*} {l : Filter ι} {y : ι → M}
    (hy : Tendsto y l (𝓝 y₀)) (hyu : ∀ᶠ n in l, y n ∈ hY.flow.unstableSet x) :
    Tendsto (fun n ↦ (mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX.flow a) (y n)).comp
        (hY.unstableFrame φ (y n))) l
      (𝓝 ((mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX.flow a) y₀).comp (hY.unstableFrame φ y₀))) :=
  (hY.continuousWithinAt_mvfderiv_comp_unstableFrame hφ hf'
    ((contMDiffAt_toChart_comp_flow ha).of_le (by norm_cast)) hy₀).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hy, hyu⟩)

/-- **Unstable frames near a broken trajectory (the λ-lemma on frames).** Let `y₀` be a point of
`W^u(p)` with a time `a` of linear forward flow in the Morse chart `φr` of `r`, so that
`y₀ ∈ W^s(r)`, and `z₀` a point with a time `b` of linear backward flow in `φr`, so that
`z₀ ∈ W^u(r)`. Let `yₙ ∈ W^u(p)` tend to `y₀`, and `Tₙ → ∞` with `zₙ = Φ_{Tₙ} yₙ → z₀`, the orbits
crossing the chart of `r` linearly between the times `a` and `Tₙ - b`. Then for every function `g`
which is `C¹` at `z₀`, the derivative of `g` along the unstable frame of `p` at `zₙ` tends to

`dg_{z₀} ∘ F_r(z₀) ∘ N_r(y₀) ∘ F_p(y₀)`,

the derivative of `g` along the unstable frame of `r` at `z₀`, applied to the normal coordinates of
`W^s(r)` at `y₀` of the unstable frame of `p` at `y₀`. -/
theorem tendsto_mvfderiv_comp_unstableFrame_flow (hf : IsMorse 𝓘(ℝ, E) f) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : M → F} {y₀ z₀ : M} {a b : ℝ}
    (hy₀ : y₀ ∈ hX.flow.unstableSet p) (ha : a ∈ hX.linearForwardTimes φr y₀)
    (hb : b ∈ hX.linearBackwardTimes φr z₀) (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 g z₀)
    {ι : Type*} {l : Filter ι} {y : ι → M} {T : ι → ℝ} (hy : Tendsto y l (𝓝 y₀))
    (hyu : ∀ᶠ n in l, y n ∈ hX.flow.unstableSet p) (hT : Tendsto T l atTop)
    (hcross : ∀ᶠ n in l, ∀ t ∈ Icc 0 (T n - a - b),
      φr.coord.symm (φr.linearFlow t (φr.coord (φr.toChart (hX.flow a (y n))))) ∈
        φr.toChart.target)
    (hz : Tendsto (fun n ↦ hX.flow (T n) (y n)) l (𝓝 z₀)) :
    Tendsto (fun n ↦ (mvfderiv 𝓘(ℝ, E) g (hX.flow (T n) (y n))).comp
        (hX.unstableFrame φp (hX.flow (T n) (y n)))) l
      (𝓝 ((mvfderiv 𝓘(ℝ, E) g z₀).comp ((hX.unstableFrame φr z₀).comp
        ((hX.stableNormal φr y₀).comp (hX.unstableFrame φp y₀))))) := by
  -- The unstable frame of `p` at `Φ_T y` is `e^{-T}` times the derivative of `Φ_T` applied to the
  -- frame at `y` (`unstableFrame_flow`), and the frames at `yₙ` converge along `W^u(p)`.
  have hL := tendsto_mvfderiv_toChart_comp_flow_comp_unstableFrame hφp hf hy₀
    ((hX.mem_linearForwardTimes φr).1 ha).1 hy hyu
  refine (tendsto_exp_smul_mvfderiv_comp_flow_comp hφr ha hb hg hy hL hT hcross hz).congr' ?_
  obtain ⟨Tp, hTp⟩ := hX.exists_eventually_mem_linearBackwardTimes hφp hf hy₀
  have hgd : ∀ᶠ n in l, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) g (hX.flow (T n) (y n)) :=
    hz.eventually (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hg).mono fun _ hz ↦
      hz.mdifferentiableAt one_ne_zero)
  filter_upwards [hy.eventually hTp, hyu, hgd] with n hTpn hyun hgdn
  ext c : 1
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.flow (T n)) (y n) :=
    (hX.contMDiff_flow_apply (T n)).mdifferentiable (by simp) (y n)
  simp only [ContinuousLinearMap.comp_apply, smul_apply]
  rw [mvfderiv_comp_apply (y n) hgdn hd, unstableFrame_flow hφp (hTpn hyun) (T n) c, map_smul]

/-! ### Normal coordinates near a broken trajectory -/

section StableNormal

variable {q : M} {φq : MorseChart E f q}
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
include hφq

omit hφp in
/-- **Normal coordinates near a broken trajectory (the dual λ-lemma).** Let `y₀` be a point with a
time `a` of linear forward flow in the Morse chart `φr` of `r`, so that `y₀ ∈ W^s(r)`, and `z₀` a
point of `W^s(q)` with a time `b` of linear backward flow in `φr`, so that `z₀ ∈ W^u(r)`. Let
`yₙ ∈ W^s(q)` tend to `y₀`, and `Tₙ → ∞` with `Φ_{Tₙ} yₙ → z₀`, the orbits crossing the chart of
`r` linearly between the times `a` and `Tₙ - b`. Let `Lₙ` be frames at `yₙ` converging to a frame
`L₀` at `y₀`, in the sense that their images under the derivative of `φr ∘ Φ_a` converge. Then the
normal coordinates of `W^s(q)` along `Lₙ` tend to

`N_q(z₀) ∘ F_r(z₀) ∘ N_r(y₀) ∘ L₀`:

near `y₀`, the stable manifold of `q` accumulates on the stable manifold of `r`, and its normal
coordinates are those of `W^s(r)` followed by the normal coordinates at `z₀` of the corresponding
directions of `W^u(r)`. -/
theorem tendsto_stableNormal_comp_of_broken {y₀ z₀ : M} {a b : ℝ}
    (ha : a ∈ hX.linearForwardTimes φr y₀) (hb : b ∈ hX.linearBackwardTimes φr z₀)
    (hz₀ : z₀ ∈ hX.flow.stableSet q) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {l : Filter ι} {y : ι → M} {T : ι → ℝ} (hy : Tendsto y l (𝓝 y₀))
    (hyq : ∀ᶠ n in l, y n ∈ hX.flow.stableSet q)
    {L : (n : ι) → V →L[ℝ] TangentSpace 𝓘(ℝ, E) (y n)} {L₀ : V →L[ℝ] TangentSpace 𝓘(ℝ, E) y₀}
    (hL : Tendsto (fun n ↦ (mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX.flow a) (y n)).comp (L n)) l
      (𝓝 ((mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX.flow a) y₀).comp L₀)))
    (hT : Tendsto T l atTop)
    (hcross : ∀ᶠ n in l, ∀ t ∈ Icc 0 (T n - a - b),
      φr.coord.symm (φr.linearFlow t (φr.coord (φr.toChart (hX.flow a (y n))))) ∈
        φr.toChart.target)
    (hz : Tendsto (fun n ↦ hX.flow (T n) (y n)) l (𝓝 z₀)) :
    Tendsto (fun n ↦ (hX.stableNormal φq (y n)).comp (L n)) l
      (𝓝 ((hX.stableNormal φq z₀).comp ((hX.unstableFrame φr z₀).comp
        ((hX.stableNormal φr y₀).comp L₀)))) := by
  -- Near `z₀` the normal coordinates of `W^s(q)` are read at one time `c` of linear forward flow,
  -- through `g = φq ∘ Φ_c`. At `yₙ` they are read at the time `c + Tₙ`, through `g ∘ Φ_{Tₙ}`, and
  -- the λ-lemma `tendsto_exp_smul_mvfderiv_comp_flow_comp` applies to `g`.
  obtain ⟨c, hc⟩ := hX.exists_eventually_mem_linearForwardTimes hφq hz₀
  have hc₀ : c ∈ hX.linearForwardTimes φq z₀ := hc.self_of_nhds hz₀
  set N : E →L[ℝ] ({i // φq.weight i < 0} → ℝ) :=
    Real.exp (-c) • LinearMap.toContinuousLinearMap φq.negativeCoord
  have hlim := (isBoundedBilinearMap_comp.continuous.tendsto _).comp
    (tendsto_const_nhds (x := N) |>.prodMk_nhds
      (tendsto_exp_smul_mvfderiv_comp_flow_comp hφr ha hb
        ((contMDiffAt_toChart_comp_flow ((hX.mem_linearForwardTimes φq).1 hc₀).1).of_le
          (by norm_cast)) hy hL hT hcross hz))
  rw [stableNormal_eq_comp_mvfderiv hφq hc₀, ContinuousLinearMap.comp_assoc]
  refine hlim.congr' ?_
  filter_upwards [hyq, hz.eventually hc] with n hyn hcn
  have hcT : c + T n ∈ hX.linearForwardTimes φq (y n) :=
    mem_linearForwardTimes_flow.1 (hcn ((Flow.apply_mem_stableSet_iff _ _).2 hyn))
  have hfun : (φq.toChart ∘ hX.flow c) ∘ hX.flow (T n) = φq.toChart ∘ hX.flow (c + T n) := by
    funext w
    simp [Flow.map_add]
  ext v : 1
  simp only [comp_apply, ContinuousLinearMap.comp_apply, smul_apply, N, hfun,
    LinearMap.coe_toContinuousLinearMap', map_smul, smul_smul, ← Real.exp_add]
  rw [stableNormal_apply hφq hcT, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply]
  congr 2
  ring

end StableNormal

end IsAdaptedPseudoGradient

end TauCeti
