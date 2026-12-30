/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# Linearized extended charts on a manifold

Given a `C¹` manifold `M`, a base chart centre `p : M`, and a point `x` in the source of
`extChartAt I p`, the linearized chart `TauCeti.tangentChart I p x : TangentSpace I x → M` maps
`0` to `x` and has derivative the identity at `0`. Its local inverse
`TauCeti.tangentChartInv I p x : M → TangentSpace I x` reads points near `x` in `T_x M`, maps `x`
to `0`, and also has derivative the identity at `x`.

## Main definitions

* `TauCeti.tangentChart`: the linearized extended chart `TangentSpace I x → M`.
* `TauCeti.tangentChartInv`: its local inverse `M → TangentSpace I x`.

## Main results

* `TauCeti.tangentChartInv_tangentChart`, `TauCeti.tangentChart_tangentChartInv`: inverse laws.
* `TauCeti.contMDiffOn_tangentChart`, `TauCeti.contMDiffAt_tangentChart`,
  `TauCeti.hasMFDerivAt_tangentChart`, `TauCeti.mfderiv_tangentChart_zero`,
  `TauCeti.mfderiv_tangentChart_injective`: regularity and derivative of `tangentChart`.
* `TauCeti.contMDiffOn_tangentChartInv`, `TauCeti.contMDiffAt_tangentChartInv`,
  `TauCeti.hasMFDerivAt_tangentChartInv`, `TauCeti.mfderiv_tangentChartInv_self`: regularity and
  derivative of `tangentChartInv`.
* `ContMDiffAt.contDiffAt_tangentChartInv_comp_comp_tangentChart`,
  `MDifferentiableAt.fderiv_tangentChartInv_comp_comp_tangentChart_zero`: regularity and derivative
  at `0` of a map read in linearized charts.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The linearized extended chart `T_x M → M` centred at `x`, induced by the extended chart at `p`:
`v ↦ (extChartAt I p).symm (extChartAt I p x + A v)`, where `A` is the tangent-bundle
trivialization at `p` evaluated at `x`. -/
def tangentChart (p x : M) (v : TangentSpace I x) : M :=
  (extChartAt I p).symm
    (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v)

/-- The local inverse `M → T_x M` of `TauCeti.tangentChart I p x`. -/
def tangentChartInv (p x y : M) : TangentSpace I x :=
  (trivializationAt E (TangentSpace I) p).symmL ℝ x (extChartAt I p y - extChartAt I p x)

variable {I}

/-- Definitional unfolding of `TauCeti.tangentChart`. -/
theorem tangentChart_def (p x : M) (v : TangentSpace I x) :
    tangentChart I p x v = (extChartAt I p).symm
      (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v) :=
  (rfl)

/-- Definitional unfolding of `TauCeti.tangentChartInv`. -/
theorem tangentChartInv_def (p x y : M) :
    tangentChartInv I p x y =
      (trivializationAt E (TangentSpace I) p).symmL ℝ x (extChartAt I p y - extChartAt I p x) :=
  (rfl)

/-- In linearized charts, a map `g` equals the affine pre- and post-composition of its coordinate
representation `extChartAt I q ∘ g ∘ (extChartAt I p).symm`. -/
theorem tangentChartInv_comp_comp_tangentChart_eq (p q : M) (g : M → M) (x : M) :
    tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x =
      fun v ↦ (trivializationAt E (TangentSpace I) q).symmL ℝ (g x)
        ((extChartAt I q ∘ g ∘ (extChartAt I p).symm)
            (extChartAt I p x +
              (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v) -
          extChartAt I q (g x)) :=
  (rfl)

/-- The linearized chart sends `0` to its centre `x` when `x` lies in the chart source. -/
@[simp]
theorem tangentChart_zero {p x : M} (hx : x ∈ (chartAt H p).source) :
    tangentChart I p x 0 = x := by
  have hx' : x ∈ (extChartAt I p).source := by rwa [extChartAt_source I]
  simp only [tangentChart_def, map_zero, add_zero, (extChartAt I p).left_inv hx']

/-- The inverse linearized chart sends its centre `x` to `0`. -/
@[simp]
theorem tangentChartInv_self (p x : M) : tangentChartInv I p x x = 0 := by
  simp only [tangentChartInv_def, sub_self, map_zero]

/-- Left inverse law for `TauCeti.tangentChart` on admissible displacements when `x` lies in the
extended chart source. (Not marked `@[simp]` because the `hv` hypothesis is not in `simp`-normal
form under `extChartAt`.) -/
theorem tangentChartInv_tangentChart {p x : M} {v : TangentSpace I x}
    (hx : x ∈ (extChartAt I p).source)
    (hv : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
      (extChartAt I p).target) :
    tangentChartInv I p x (tangentChart I p x v) = v := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  rw [tangentChartInv_def, tangentChart_def, (extChartAt I p).right_inv hv, add_sub_cancel_left]
  exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt hx' v

/-- Right inverse law for `TauCeti.tangentChart` when both `x` and `y` lie in the chart source. -/
@[simp]
theorem tangentChart_tangentChartInv {p x y : M}
    (hx : x ∈ (chartAt H p).source) (hy : y ∈ (chartAt H p).source) :
    tangentChart I p x (tangentChartInv I p x y) = y := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have hy' : y ∈ (extChartAt I p).source := by rwa [extChartAt_source I]
  rw [tangentChart_def, tangentChartInv_def,
    (trivializationAt E (TangentSpace I) p).continuousLinearMapAt_symmL hx', add_sub_cancel,
    (extChartAt I p).left_inv hy']

/-- Explicit derivative formula for `tangentChartInv I p x ∘ g ∘ tangentChart I p x` at a
displacement `v` where the coordinate representation of `g` is differentiable. -/
theorem fderiv_tangentChartInv_comp_comp_tangentChart_of_differentiableAt
    (p q x : M) {g : M → M} {v : TangentSpace I x}
    (hG : DifferentiableAt ℝ (extChartAt I q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v)) :
    fderiv ℝ (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) v =
      (trivializationAt E (TangentSpace I) q).symmL ℝ (g x) ∘L
        fderiv ℝ (extChartAt I q ∘ g ∘ (extChartAt I p).symm)
          (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v)
        ∘L (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x := by
  let Ap := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  let Bq := (trivializationAt E (TangentSpace I) q).symmL ℝ (g x)
  have haff : HasFDerivAt (fun w : TangentSpace I x ↦ extChartAt I p x + Ap w) Ap v :=
    Ap.hasFDerivAt.const_add (extChartAt I p x)
  rw [tangentChartInv_comp_comp_tangentChart_eq]
  exact (Bq.hasFDerivAt.comp v ((hG.hasFDerivAt.comp v haff).sub_const _)).fderiv

section Regularity

variable [I.Boundaryless] [RiemannianBundle (TangentSpace I : M → Type _)]

omit [I.Boundaryless] in
/-- `TauCeti.tangentChart I p x` is `Cⁿ` on any set of displacements mapping into the target of
`extChartAt I p`. -/
theorem contMDiffOn_tangentChart {n : WithTop ℕ∞} [IsManifold I n M]
    {p x : M} {s : Set (TangentSpace I x)}
    (hs : ∀ v ∈ s,
      extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
        (extChartAt I p).target) :
    ContMDiffOn 𝓘(ℝ, TangentSpace I x) I n (tangentChart I p x) s := by
  let A := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  have haff : ContMDiff 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E) n (fun v ↦ extChartAt I p x + A v) :=
    contMDiff_iff_contDiff.2 (contDiff_const.add A.contDiff)
  exact (contMDiffOn_extChartAt_symm p).comp haff.contMDiffOn hs

/-- `TauCeti.tangentChart I p x` is `Cⁿ` at every displacement mapping into the target of
`extChartAt I p`. -/
theorem contMDiffAt_tangentChart {n : WithTop ℕ∞} [IsManifold I n M]
    {p x : M} {v : TangentSpace I x}
    (hv : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
      (extChartAt I p).target) :
    ContMDiffAt 𝓘(ℝ, TangentSpace I x) I n (tangentChart I p x) v := by
  let A := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  have hopen : IsOpen ((fun w ↦ extChartAt I p x + A w) ⁻¹' (extChartAt I p).target) :=
    (isOpen_extChartAt_target p).preimage (continuous_const.add A.continuous)
  exact (contMDiffOn_tangentChart (fun _ hw ↦ hw)).contMDiffAt (hopen.mem_nhds hv)

omit [I.Boundaryless] in
/-- `TauCeti.tangentChartInv I p x` is `Cⁿ` on the source of `extChartAt I p`. -/
theorem contMDiffOn_tangentChartInv {n : WithTop ℕ∞} [IsManifold I n M] (p x : M) :
    ContMDiffOn I 𝓘(ℝ, TangentSpace I x) n (tangentChartInv I p x) (extChartAt I p).source := by
  let B := (trivializationAt E (TangentSpace I) p).symmL ℝ x
  have haff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x) n (fun w ↦ B (w - extChartAt I p x)) :=
    contMDiff_iff_contDiff.2 (B.contDiff.comp (contDiff_id.sub contDiff_const))
  exact haff.comp_contMDiffOn (by rw [extChartAt_source I]; exact contMDiffOn_extChartAt)

omit [I.Boundaryless] in
/-- `TauCeti.tangentChartInv I p x` is `Cⁿ` at every point of the source of `extChartAt I p`. -/
theorem contMDiffAt_tangentChartInv {n : WithTop ℕ∞} [IsManifold I n M] {p x y : M}
    (hy : y ∈ (extChartAt I p).source) :
    ContMDiffAt I 𝓘(ℝ, TangentSpace I x) n (tangentChartInv I p x) y :=
  (contMDiffOn_tangentChartInv p x).contMDiffAt (extChartAt_source_mem_nhds' hy)

omit [I.Boundaryless] in
/-- The manifold derivative of `TauCeti.tangentChartInv I p x` at any point of the extended chart
source. -/
theorem hasMFDerivAt_tangentChartInv {p x y : M} (hy : y ∈ (extChartAt I p).source) :
    HasMFDerivAt I 𝓘(ℝ, TangentSpace I x) (tangentChartInv I p x) y
      ((trivializationAt E (TangentSpace I) p).symmL ℝ x ∘L
        mfderiv I 𝓘(ℝ, E) (extChartAt I p) y) := by
  let B : E →L[ℝ] TangentSpace I x := (trivializationAt E (TangentSpace I) p).symmL ℝ x
  have hsub : HasFDerivAt (fun w : E ↦ w - extChartAt I p x) (ContinuousLinearMap.id ℝ E)
      (extChartAt I p y) := (hasFDerivAt_id _).sub_const _
  have haff : HasFDerivAt (fun w : E ↦ B (w - extChartAt I p x)) B (extChartAt I p y) := by
    have hcomp := B.hasFDerivAt.comp (extChartAt I p y) hsub
    rwa [ContinuousLinearMap.comp_id] at hcomp
  have haff' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x)
      (fun w : E ↦ B (w - extChartAt I p x)) (extChartAt I p y) B :=
    hasMFDerivAt_iff_hasFDerivAt.2 haff
  have hchart := (mdifferentiableAt_extChartAt (I := I) (extChartAt_source I p ▸ hy)).hasMFDerivAt
  exact haff'.comp y hchart

omit [I.Boundaryless] in
/-- The derivative of `TauCeti.tangentChartInv I p x` at its centre `x` is the identity when `x`
lies in the chart source. -/
@[simp]
theorem mfderiv_tangentChartInv_self {p x : M} (hx : x ∈ (chartAt H p).source) :
    mfderiv I 𝓘(ℝ, TangentSpace I x) (tangentChartInv I p x) x =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have hx' : x ∈ (extChartAt I p).source := by rwa [extChartAt_source I]
  have hbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  rw [(hasMFDerivAt_tangentChartInv hx').mfderiv,
    ← TangentBundle.continuousLinearMapAt_trivializationAt hx]
  ext v
  exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt hbase v

/-- The manifold derivative of `TauCeti.tangentChart I p x` at an admissible displacement `v`. -/
theorem hasMFDerivAt_tangentChart {p x : M} {v : TangentSpace I x}
    (hv : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
      (extChartAt I p).target) :
    HasMFDerivAt 𝓘(ℝ, TangentSpace I x) I (tangentChart I p x) v
      (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm
          (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v)
        ∘L (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x) := by
  let A := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  have haff : HasFDerivAt (fun w : TangentSpace I x ↦ extChartAt I p x + A w) A v :=
    A.hasFDerivAt.const_add (extChartAt I p x)
  have hnhds : (extChartAt I p).target ∈ 𝓝 (extChartAt I p x + A v) :=
    (isOpen_extChartAt_target p).mem_nhds hv
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p x + A v) :=
    ((contMDiffOn_extChartAt_symm p).contMDiffAt hnhds).mdifferentiableAt one_ne_zero
  exact hsymm.hasMFDerivAt.comp v (hasMFDerivAt_iff_hasFDerivAt.2 haff)

/-- The derivative of `TauCeti.tangentChart I p x` at `0` is the identity when `x` lies in the
chart source. -/
@[simp]
theorem mfderiv_tangentChart_zero {p x : M} (hx : x ∈ (chartAt H p).source) :
    mfderiv 𝓘(ℝ, TangentSpace I x) I (tangentChart I p x) 0 =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have hx' : x ∈ (extChartAt I p).source := by rwa [extChartAt_source I]
  have hv : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x 0 ∈
      (extChartAt I p).target := by
    simpa only [map_zero, add_zero] using (extChartAt I p).map_source hx'
  rw [(hasMFDerivAt_tangentChart hv).mfderiv, map_zero, add_zero, ← mfderivWithin_univ,
    ← I.range_eq_univ, TangentBundle.continuousLinearMapAt_trivializationAt hx]
  exact mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx'

/-- The derivative of `TauCeti.tangentChart I p x` is injective at every admissible displacement
when `x` lies in the extended chart source. -/
theorem mfderiv_tangentChart_injective {p x : M} {v : TangentSpace I x}
    (hx : x ∈ (extChartAt I p).source)
    (hv : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
      (extChartAt I p).target) :
    Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I x) I (tangentChart I p x) v) := by
  rw [(hasMFDerivAt_tangentChart hv).mfderiv,
    TangentBundle.continuousLinearMapAt_trivializationAt (extChartAt_source I p ▸ hx)]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (extChartAt_source I p ▸ hx)] at hv
  exact (isInvertible_mfderiv_extChartAt_symm hv).injective.comp
    (isInvertible_mfderiv_extChartAt hx).injective

end Regularity

end Basic

end TauCeti

section DotNotation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Regularity of a `Cⁿ` map read in linearized charts at `0`. -/
theorem ContMDiffAt.contDiffAt_tangentChartInv_comp_comp_tangentChart
    {n : WithTop ℕ∞} [IsManifold I n M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {p q x : M} {g : M → M}
    (hg : ContMDiffAt I I n g x) (hx : x ∈ (extChartAt I p).source)
    (hgx : g x ∈ (extChartAt I q).source) :
    ContDiffAt ℝ n (TauCeti.tangentChartInv I q (g x) ∘ g ∘ TauCeti.tangentChart I p x) 0 := by
  let Ap := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  let Bq := (trivializationAt E (TangentSpace I) q).symmL ℝ (g x)
  have hcoord : ContDiffAt ℝ n (extChartAt I q ∘ g ∘ (extChartAt I p).symm) (extChartAt I p x) :=
    ContMDiffAt.contDiffAt_extChartAt_comp_extChartAt_symm
      (by rwa [(extChartAt I p).left_inv hx])
      (by rw [(isOpen_extChartAt_target p).interior_eq]; exact (extChartAt I p).map_source hx)
      (by rwa [(extChartAt I p).left_inv hx])
  have haff : ContDiffAt ℝ n (fun v : TangentSpace I x ↦ extChartAt I p x + Ap v) 0 :=
    (contDiff_const.add Ap.contDiff).contDiffAt
  have hcoord0 : ContDiffAt ℝ n (extChartAt I q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x + Ap 0) := by simpa only [map_zero, add_zero] using hcoord
  rw [TauCeti.tangentChartInv_comp_comp_tangentChart_eq]
  exact Bq.contDiff.contDiffAt.comp 0 ((hcoord0.comp 0 haff).sub contDiffAt_const)

/-- The derivative at `0` of a map differentiable at `x`, read in linearized charts, is
`mfderiv I I g x`. -/
theorem MDifferentiableAt.fderiv_tangentChartInv_comp_comp_tangentChart_zero
    {p q x : M} {g : M → M}
    (hg : MDifferentiableAt I I g x) (hx : x ∈ (extChartAt I p).source)
    (hgx : g x ∈ (extChartAt I q).source) :
    fderiv ℝ (TauCeti.tangentChartInv I q (g x) ∘ g ∘ TauCeti.tangentChart I p x) 0 =
      mfderiv I I g x := by
  have hx' : x ∈ (chartAt H p).source := extChartAt_source I p ▸ hx
  have hgx' : g x ∈ (chartAt H q).source := extChartAt_source I q ▸ hgx
  have hcoord : DifferentiableAt ℝ (extChartAt I q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x) := by
    have hfw := hg.hasMFDerivAt.hasFDerivWithinAt_of_mem_source hx' hgx'
    rw [I.range_eq_univ, hasFDerivWithinAt_univ] at hfw
    exact hfw.differentiableAt
  have hG : DifferentiableAt ℝ (extChartAt I q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x 0) := by
    simpa only [map_zero, add_zero] using hcoord
  rw [TauCeti.fderiv_tangentChartInv_comp_comp_tangentChart_of_differentiableAt p q x hG]
  simp only [map_zero, add_zero]
  have h := hg.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm hx hgx
  rw [I.range_eq_univ, fderivWithin_univ] at h
  rw [h, TangentBundle.symmL_trivializationAt_eq_core hgx',
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx']
  ext v
  exact (congrArg (fun u ↦ tangentCoordChange I q (g x) (g x)
      (tangentCoordChange I (g x) q (g x) (mfderiv I I g x u)))
      (TauCeti.tangentCoordChange_tangentCoordChange (mem_extChartAt_source x) hx v)).trans
    (TauCeti.tangentCoordChange_tangentCoordChange (mem_extChartAt_source (g x)) hgx _)

end DotNotation
