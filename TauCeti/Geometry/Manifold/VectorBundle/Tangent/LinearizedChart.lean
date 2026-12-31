/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Linearized extended charts on a manifold

Given a `C¹` manifold `M` over a nontrivially normed field `𝕜`, a base chart centre `p : M`, and a
point `x : M`, the linearized chart `I.tangentChart p x : TangentSpace I x → M` maps `0` to `x`
when `x ∈ (chartAt H p).source`, and its inverse chart
`I.tangentChartInv p x : M → TangentSpace I x` sends `x` to `0`.

On an arbitrary `C¹` manifold (possibly with boundary), when `x ∈ (chartAt H p).source`
(equivalently `x ∈ (extChartAt I p).source`), `0 ∈ I.tangentChartDomain p x` and
`I.tangentChart p x` and `I.tangentChartInv p x` are mutual inverses between the admissible
displacement set `I.tangentChartDomain p x` and `(extChartAt I p).source`. Over `ℝ` with a
Riemannian bundle, if `[IsManifold I n M]` (in addition to `[IsManifold I 1 M]`), then
`I.tangentChartInv p x` is `Cⁿ` on `(extChartAt I p).source` and `I.tangentChart p x` is `Cⁿ` on
any subset of `I.tangentChartDomain p x`; moreover, when `x ∈ (chartAt H p).source`, the manifold
derivative of `I.tangentChartInv p x` at `x` is the identity.

When the translated chart coordinate lies in `interior (extChartAt I p).target`,
`I.tangentChart p x` is `Cⁿ` at `v` under `[IsManifold I n M]` and its manifold derivative is given
by the chain rule (and is invertible when `x ∈ (extChartAt I p).source`). At an interior point
`x : M` (`I.IsInteriorPoint x`) in the chart source, the manifold derivative of `I.tangentChart p x`
at `0` is the identity; a map `g : M → M'` read in linearized charts is `Cⁿ` at `0` when `g` is
`Cⁿ` at `x`, and when `g` is continuous at `x`, `fderiv` of the chart expression at `0` equals
`mfderiv I I' g x` (with both sides equal to `0` when `g` is not differentiable at `x`). When the
source manifold `M` is **boundaryless** (`[BoundarylessManifold I M]`), `I.tangentChartDomain p x`
is open.

## Main definitions

* `ModelWithCorners.tangentChart`: the linearized extended chart `TangentSpace I x → M`.
* `ModelWithCorners.tangentChartInv`: its local inverse `M → TangentSpace I x`.
* `ModelWithCorners.tangentChartDomain`: the set of admissible displacements mapping into the
  target of `extChartAt I p`.

## Main results

* `ModelWithCorners.zero_mem_tangentChartDomain`: `@[simp]` membership of `0` when
  `x ∈ (chartAt H p).source`.
* `ModelWithCorners.mapsTo_tangentChart`, `ModelWithCorners.mapsTo_tangentChartInv`: domain-mapping
  laws between `I.tangentChartDomain p x` and `(extChartAt I p).source`.
* `ModelWithCorners.tangentChartInv_tangentChart`,
  `ModelWithCorners.tangentChart_tangentChartInv`: `@[simp]` mutual inverse laws.
* `TauCeti.tangentChartInv_comp_comp_tangentChart_eq`,
  `TauCeti.fderiv_tangentChartInv_comp_comp_tangentChart`,
  `ContinuousAt.fderiv_tangentChartInv_comp_comp_tangentChart_zero`: coordinate formula and
  `fderiv` formulas for a map `g : M → M'` read in linearized charts.
* `ModelWithCorners.contMDiffOn_tangentChart`, `ModelWithCorners.contMDiffAt_tangentChart`,
  `ModelWithCorners.hasMFDerivAt_tangentChart`, `ModelWithCorners.mfderiv_tangentChart_zero`,
  `ModelWithCorners.isInvertible_mfderiv_tangentChart`: regularity and derivatives of
  `I.tangentChart` over `ℝ` (pointwise and derivative results assume interior target membership or
  `I.IsInteriorPoint x`).
* `ModelWithCorners.contMDiffOn_tangentChartInv`, `ModelWithCorners.contMDiffAt_tangentChartInv`,
  `ModelWithCorners.hasMFDerivAt_tangentChartInv`, `ModelWithCorners.mfderiv_tangentChartInv_self`:
  regularity and derivatives of `I.tangentChartInv` over `ℝ` (no boundarylessness needed).
* `ContMDiffAt.contDiffAt_tangentChartInv_comp_comp_tangentChart`: `Cⁿ` regularity at `0` of a map
  `g : M → M'` read in linearized charts (assuming `I.IsInteriorPoint x`).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace ModelWithCorners

section Basic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The linearized extended chart `T_x M → M` centred at `x`, induced by the extended chart at `p`:
`v ↦ (extChartAt I p).symm (extChartAt I p x + A v)`, where `A` is the tangent-bundle
trivialization at `p` evaluated at `x`. -/
def tangentChart (p x : M) (v : TangentSpace I x) : M :=
  (extChartAt I p).symm
    (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x v)

/-- The local inverse `M → T_x M` of `ModelWithCorners.tangentChart I p x`. -/
def tangentChartInv (p x y : M) : TangentSpace I x :=
  (trivializationAt E (TangentSpace I) p).symmL 𝕜 x (extChartAt I p y - extChartAt I p x)

/-- The set of admissible tangent displacements at `x` whose affine image in model coordinates
lies in `(extChartAt I p).target`. -/
def tangentChartDomain (p x : M) : Set (TangentSpace I x) :=
  {v | extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x v ∈
    (extChartAt I p).target}

/-- Definitional unfolding of `ModelWithCorners.tangentChart`. -/
theorem tangentChart_def (p x : M) (v : TangentSpace I x) :
    I.tangentChart p x v = (extChartAt I p).symm
      (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x v) :=
  (rfl)

/-- Definitional unfolding of `ModelWithCorners.tangentChartInv`. -/
theorem tangentChartInv_def (p x y : M) :
    I.tangentChartInv p x y =
      (trivializationAt E (TangentSpace I) p).symmL 𝕜 x (extChartAt I p y - extChartAt I p x) :=
  (rfl)

/-- Membership characterization for `ModelWithCorners.tangentChartDomain`. -/
theorem mem_tangentChartDomain {p x : M} {v : TangentSpace I x} :
    v ∈ I.tangentChartDomain p x ↔
      extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x v ∈
        (extChartAt I p).target :=
  Iff.rfl

/-- Zero is an admissible displacement whenever `x` lies in the chart source at `p`. -/
@[simp]
theorem zero_mem_tangentChartDomain {p x : M} (hx : x ∈ (chartAt H p).source) :
    (0 : TangentSpace I x) ∈ I.tangentChartDomain p x := by
  have hx' : x ∈ (extChartAt I p).source := by rwa [extChartAt_source I]
  simpa only [mem_tangentChartDomain, map_zero, add_zero] using (extChartAt I p).map_source hx'

/-- On a boundaryless manifold, the admissible displacement set `I.tangentChartDomain p x` is
open. -/
theorem isOpen_tangentChartDomain [BoundarylessManifold I M] (p x : M) :
    IsOpen (I.tangentChartDomain p x) :=
  ((chartAt H p).isOpen_extend_target_of_mem_atlas (chart_mem_atlas H p)).preimage <|
    continuous_const.add
      ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x).continuous

/-- The linearized chart sends `0` to its centre `x` when `x` lies in the chart source. -/
@[simp]
theorem tangentChart_zero {p x : M} (hx : x ∈ (chartAt H p).source) :
    I.tangentChart p x 0 = x := by
  have hx' : x ∈ (extChartAt I p).source := by rwa [extChartAt_source I]
  simp only [tangentChart_def, map_zero, add_zero, (extChartAt I p).left_inv hx']

/-- The inverse linearized chart sends its centre `x` to `0`. -/
@[simp]
theorem tangentChartInv_self (p x : M) : I.tangentChartInv p x x = 0 := by
  simp only [tangentChartInv_def, sub_self, map_zero]

/-- `I.tangentChart p x` maps `I.tangentChartDomain p x` into `(extChartAt I p).source`. -/
theorem mapsTo_tangentChart (p x : M) :
    MapsTo (I.tangentChart p x) (I.tangentChartDomain p x) (extChartAt I p).source :=
  fun _ hv ↦ (extChartAt I p).map_target hv

/-- `I.tangentChartInv p x` maps `(extChartAt I p).source` into `I.tangentChartDomain p x` when
`x ∈ (extChartAt I p).source`. -/
theorem mapsTo_tangentChartInv {p x : M} (hx : x ∈ (extChartAt I p).source) :
    MapsTo (I.tangentChartInv p x) (extChartAt I p).source (I.tangentChartDomain p x) := by
  intro y hy
  have hx' : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  rw [mem_tangentChartDomain, tangentChartInv_def,
    (trivializationAt E (TangentSpace I) p).continuousLinearMapAt_symmL hx', add_sub_cancel]
  exact (extChartAt I p).map_source hy

/-- Left inverse law for `I.tangentChart` on admissible displacements when `x` lies in the chart
source. -/
@[simp]
theorem tangentChartInv_tangentChart {p x : M} {v : TangentSpace I x}
    (hx : x ∈ (chartAt H p).source) (hv : v ∈ I.tangentChartDomain p x) :
    I.tangentChartInv p x (I.tangentChart p x v) = v := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  rw [tangentChartInv_def, tangentChart_def, (extChartAt I p).right_inv hv, add_sub_cancel_left]
  exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt hx' v

/-- Right inverse law for `I.tangentChart` when both `x` and `y` lie in the chart source. -/
@[simp]
theorem tangentChart_tangentChartInv {p x y : M}
    (hx : x ∈ (chartAt H p).source) (hy : y ∈ (chartAt H p).source) :
    I.tangentChart p x (I.tangentChartInv p x y) = y := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have hy' : y ∈ (extChartAt I p).source := by rwa [extChartAt_source I]
  rw [tangentChart_def, tangentChartInv_def,
    (trivializationAt E (TangentSpace I) p).continuousLinearMapAt_symmL hx', add_sub_cancel,
    (extChartAt I p).left_inv hy']

end Basic

end ModelWithCorners

namespace TauCeti

section TwoManifolds

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- In linearized charts, a map `g : M → M'` equals the affine pre- and post-composition of its
coordinate representation `extChartAt I' q ∘ g ∘ (extChartAt I p).symm`. -/
theorem tangentChartInv_comp_comp_tangentChart_eq (p : M) (q : M') (g : M → M') (x : M) :
    I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x =
      fun v ↦ (trivializationAt E' (TangentSpace I') q).symmL 𝕜 (g x)
        ((extChartAt I' q ∘ g ∘ (extChartAt I p).symm)
            (extChartAt I p x +
              (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x v) -
          extChartAt I' q (g x)) :=
  (rfl)

/-- Explicit derivative formula for `I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x` for any
map `g : M → M'` and displacement `v` (both sides vanish if either base point lies outside its
trivialization base set or if the coordinate representation is not differentiable there). -/
theorem fderiv_tangentChartInv_comp_comp_tangentChart
    (p : M) (q : M') (x : M) (g : M → M') (v : TangentSpace I x) :
    fderiv 𝕜 (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) v =
      (trivializationAt E' (TangentSpace I') q).symmL 𝕜 (g x) ∘L
        fderiv 𝕜 (extChartAt I' q ∘ g ∘ (extChartAt I p).symm)
          (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x v)
        ∘L (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x := by
  by_cases hxbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet
  · by_cases hgxbase : g x ∈ (trivializationAt E' (TangentSpace I') q).baseSet
    · let eAp : E ≃L[𝕜] E :=
        (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt 𝕜 x hxbase
      let eBq : E' ≃L[𝕜] E' :=
        ((trivializationAt E' (TangentSpace I') q).continuousLinearEquivAt 𝕜 (g x) hgxbase).symm
      let φ : E → E' := fun w ↦
        (extChartAt I' q ∘ g ∘ (extChartAt I p).symm) (extChartAt I p x + w) - extChartAt I' q (g x)
      -- Identify `TangentSpace I x` with `E` and `TangentSpace I' (g x)` with `E'` so that
      -- `ContinuousLinearEquiv.comp_fderiv` and `comp_right_fderiv` apply using the model norms.
      have hfun : I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x = eBq ∘ φ ∘ eAp := by
        rw [tangentChartInv_comp_comp_tangentChart_eq]
        ext w
        change (trivializationAt E' (TangentSpace I') q).symmL 𝕜 (g x)
            ((extChartAt I' q ∘ g ∘ (extChartAt I p).symm)
              (extChartAt I p x +
                (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x w) -
              extChartAt I' q (g x)) = eBq (φ (eAp w))
        rw [show (eAp w : E) =
              (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x w from
              congrFun (Trivialization.coe_continuousLinearEquivAt_eq _ hxbase) w,
          show ∀ u : E', eBq u = (trivializationAt E' (TangentSpace I') q).symmL 𝕜 (g x) u from
              congrFun (Trivialization.symm_continuousLinearEquivAt_eq _ hgxbase)]
      rw [hfun]
      have hfd : fderiv 𝕜 (eBq ∘ φ ∘ eAp) (show E from v) =
          (eBq : E' →L[𝕜] E') ∘L
            fderiv 𝕜 (extChartAt I' q ∘ g ∘ (extChartAt I p).symm)
              (extChartAt I p x + eAp (show E from v)) ∘L
            (eAp : E →L[𝕜] E) := by
        rw [eBq.comp_fderiv, eAp.comp_right_fderiv]
        simp only [φ, fderiv_sub_const, fderiv_comp_add_left (extChartAt I p x)]
      refine hfd.trans ?_
      rw [show (eBq : E' →L[𝕜] E') =
            (trivializationAt E' (TangentSpace I') q).symmL 𝕜 (g x) from
            Trivialization.symm_continuousLinearEquivAt_eq' _ hgxbase,
        show (eAp : E →L[𝕜] E) =
            (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x from
            Trivialization.coe_continuousLinearEquivAt_eq' _ hxbase,
        show eAp (show E from v) =
            (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x v from
            congrFun (Trivialization.coe_continuousLinearEquivAt_eq _ hxbase) v]
      rfl
    · have hBq : (trivializationAt E' (TangentSpace I') q).symmL 𝕜 (g x) = 0 := by
        ext w; exact Trivialization.symmL_apply_of_notMem _ hgxbase w
      rw [tangentChartInv_comp_comp_tangentChart_eq, hBq]
      simp only [zero_apply, ContinuousLinearMap.zero_comp, fderiv_const_apply]
  · have hAp : (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x = 0 := by
      ext w
      simp [Trivialization.continuousLinearMapAt_apply,
        Trivialization.linearMapAt_def_of_notMem _ hxbase]
    rw [tangentChartInv_comp_comp_tangentChart_eq, hAp]
    simp only [zero_apply, add_zero, ContinuousLinearMap.comp_zero, fderiv_const_apply]

end TwoManifolds

end TauCeti

section RealRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

namespace ModelWithCorners

/-- `I.tangentChart p x` is `Cⁿ` on any subset of `I.tangentChartDomain p x`. This holds on
arbitrary `Cⁿ` manifolds, including manifolds with boundary. -/
theorem contMDiffOn_tangentChart {n : WithTop ℕ∞} [IsManifold I n M]
    {p x : M} {s : Set (TangentSpace I x)}
    (hs : s ⊆ I.tangentChartDomain p x) :
    ContMDiffOn 𝓘(ℝ, TangentSpace I x) I n (I.tangentChart p x) s := by
  let A := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  have haff : ContMDiff 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E) n (fun v ↦ extChartAt I p x + A v) :=
    contMDiff_iff_contDiff.2 (contDiff_const.add A.contDiff)
  exact (contMDiffOn_extChartAt_symm p).comp haff.contMDiffOn hs

/-- `I.tangentChart p x` is `Cⁿ` at `v` whenever its translated model coordinate lies in
`interior (extChartAt I p).target`. -/
theorem contMDiffAt_tangentChart {n : WithTop ℕ∞} [IsManifold I n M]
    {p x : M} {v : TangentSpace I x}
    (hv : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
      interior (extChartAt I p).target) :
    ContMDiffAt 𝓘(ℝ, TangentSpace I x) I n (I.tangentChart p x) v := by
  let A := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  have haff : ContMDiffAt 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E) n
      (fun w ↦ extChartAt I p x + A w) v :=
    (contMDiff_iff_contDiff.2 (contDiff_const.add A.contDiff)).contMDiffAt
  exact ((contMDiffOn_extChartAt_symm p).contMDiffAt (mem_interior_iff_mem_nhds.1 hv)).comp v haff

/-- `I.tangentChartInv p x` is `Cⁿ` on `(extChartAt I p).source`. This holds on arbitrary `Cⁿ`
manifolds, including manifolds with boundary. -/
theorem contMDiffOn_tangentChartInv {n : WithTop ℕ∞} [IsManifold I n M] (p x : M) :
    ContMDiffOn I 𝓘(ℝ, TangentSpace I x) n (I.tangentChartInv p x) (extChartAt I p).source := by
  let B := (trivializationAt E (TangentSpace I) p).symmL ℝ x
  have haff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x) n (fun w ↦ B (w - extChartAt I p x)) :=
    contMDiff_iff_contDiff.2 (B.contDiff.comp (contDiff_id.sub contDiff_const))
  exact haff.comp_contMDiffOn (by rw [extChartAt_source I]; exact contMDiffOn_extChartAt)

/-- `I.tangentChartInv p x` is `Cⁿ` at every point of `(extChartAt I p).source`. This holds on
arbitrary `Cⁿ` manifolds, including manifolds with boundary. -/
theorem contMDiffAt_tangentChartInv {n : WithTop ℕ∞} [IsManifold I n M] {p x y : M}
    (hy : y ∈ (extChartAt I p).source) :
    ContMDiffAt I 𝓘(ℝ, TangentSpace I x) n (I.tangentChartInv p x) y :=
  (I.contMDiffOn_tangentChartInv p x).contMDiffAt (extChartAt_source_mem_nhds' hy)

/-- The manifold derivative of `I.tangentChartInv p x` at any point of `(extChartAt I p).source`.
This holds on arbitrary `C¹` manifolds, including manifolds with boundary. -/
theorem hasMFDerivAt_tangentChartInv {p x y : M} (hy : y ∈ (extChartAt I p).source) :
    HasMFDerivAt I 𝓘(ℝ, TangentSpace I x) (I.tangentChartInv p x) y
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

/-- The manifold derivative of `I.tangentChartInv p x` at its centre `x` is the identity when `x`
lies in the chart source. This holds on arbitrary `C¹` manifolds, including manifolds with
boundary. -/
@[simp]
theorem mfderiv_tangentChartInv_self {p x : M} (hx : x ∈ (chartAt H p).source) :
    mfderiv I 𝓘(ℝ, TangentSpace I x) (I.tangentChartInv p x) x =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have hx' : x ∈ (extChartAt I p).source := by rwa [extChartAt_source I]
  have hbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  rw [(I.hasMFDerivAt_tangentChartInv hx').mfderiv,
    ← TangentBundle.continuousLinearMapAt_trivializationAt hx]
  ext v
  exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt hbase v

/-- The manifold derivative of `I.tangentChart p x` at a displacement `v` whose translated model
coordinate lies in `interior (extChartAt I p).target`. -/
theorem hasMFDerivAt_tangentChart {p x : M} {v : TangentSpace I x}
    (hv : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
      interior (extChartAt I p).target) :
    HasMFDerivAt 𝓘(ℝ, TangentSpace I x) I (I.tangentChart p x) v
      (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm
          (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v)
        ∘L (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x) := by
  let A := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  have haff : HasFDerivAt (fun w : TangentSpace I x ↦ extChartAt I p x + A w) A v :=
    A.hasFDerivAt.const_add (extChartAt I p x)
  have hnhds : (extChartAt I p).target ∈ 𝓝 (extChartAt I p x + A v) :=
    mem_interior_iff_mem_nhds.1 hv
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p x + A v) :=
    ((contMDiffOn_extChartAt_symm p).contMDiffAt hnhds).mdifferentiableAt one_ne_zero
  exact hsymm.hasMFDerivAt.comp v (hasMFDerivAt_iff_hasFDerivAt.2 haff)

/-- At an interior point `x` (`I.IsInteriorPoint x`) in the chart source at `p`, the manifold
derivative of `I.tangentChart p x` at `0` is the identity. -/
@[simp]
theorem mfderiv_tangentChart_zero {p x : M}
    (hx : x ∈ (chartAt H p).source) (hxint : I.IsInteriorPoint x) :
    mfderiv 𝓘(ℝ, TangentSpace I x) I (I.tangentChart p x) 0 =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have hx' : x ∈ (extChartAt I p).source := by rwa [extChartAt_source I]
  have hmem : extChartAt I p x ∈ interior (extChartAt I p).target :=
    (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H p) hx).1 hxint
  have hrange : range I ∈ 𝓝 (extChartAt I p x) :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hmem) (extChartAt_target_subset_range p)
  have hv : extChartAt I p x +
      (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x 0 ∈
        interior (extChartAt I p).target := by
    simpa only [map_zero, add_zero] using hmem
  rw [(I.hasMFDerivAt_tangentChart hv).mfderiv,
    map_zero, add_zero, ← mfderivWithin_of_mem_nhds hrange,
    TangentBundle.continuousLinearMapAt_trivializationAt hx]
  exact mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx'

/-- The manifold derivative of `I.tangentChart p x` is invertible at a displacement `v` whose
translated model coordinate lies in `interior (extChartAt I p).target`, when `x` lies in the
extended chart source. -/
theorem isInvertible_mfderiv_tangentChart {p x : M} {v : TangentSpace I x}
    (hx : x ∈ (extChartAt I p).source)
    (hv : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
      interior (extChartAt I p).target) :
    (mfderiv 𝓘(ℝ, TangentSpace I x) I (I.tangentChart p x) v).IsInvertible := by
  rw [(I.hasMFDerivAt_tangentChart hv).mfderiv,
    TangentBundle.continuousLinearMapAt_trivializationAt (extChartAt_source I p ▸ hx)]
  have hv' := hv
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (extChartAt_source I p ▸ hx)] at hv'
  have hinv := isInvertible_mfderivWithin_extChartAt_symm (interior_subset hv')
  have hrange : range I ∈ 𝓝 _ :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hv') (extChartAt_target_subset_range p)
  rw [mfderivWithin_of_mem_nhds hrange] at hinv
  exact hinv.comp (isInvertible_mfderiv_extChartAt hx)

end ModelWithCorners

end RealRegularity

section DotNotation

/-- At an interior point `x` (`I.IsInteriorPoint x`) of the source manifold, a `Cⁿ` map `g : M → M'`
read in linearized charts is `Cⁿ` at `0`. -/
theorem ContMDiffAt.contDiffAt_tangentChartInv_comp_comp_tangentChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {n : WithTop ℕ∞} [IsManifold I 1 M] [IsManifold I n M]
    [IsManifold I' 1 M'] [IsManifold I' n M']
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [RiemannianBundle (TangentSpace I' : M' → Type _)]
    {p : M} {q : M'} {x : M} {g : M → M'}
    (hg : ContMDiffAt I I' n g x) (hx : x ∈ (extChartAt I p).source)
    (hxint : I.IsInteriorPoint x) (hgx : g x ∈ (extChartAt I' q).source) :
    ContDiffAt ℝ n (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) 0 := by
  have hx' : x ∈ (chartAt H p).source := extChartAt_source I p ▸ hx
  have hv : extChartAt I p x +
      (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x 0 ∈
        interior (extChartAt I p).target := by
    rw [map_zero, add_zero]
    exact (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
      (chart_mem_atlas H p) hx').1 hxint
  exact contMDiffAt_iff_contDiffAt.1 <|
    ((I'.contMDiffAt_tangentChartInv hgx).comp x hg).comp_of_eq
      (I.contMDiffAt_tangentChart hv) (I.tangentChart_zero hx')

/-- At an interior point `x` (`I.IsInteriorPoint x`) of the source manifold, for a map `g : M → M'`
continuous at `x`, `fderiv 𝕜` at `0` of `g` read in linearized charts equals `mfderiv I I' g x`
(both sides are `0` when `g` is not differentiable at `x`). -/
theorem ContinuousAt.fderiv_tangentChartInv_comp_comp_tangentChart_zero
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {p : M} {q : M'} {x : M} {g : M → M'}
    (hg : ContinuousAt g x) (hx : x ∈ (extChartAt I p).source)
    (hxint : I.IsInteriorPoint x) (hgx : g x ∈ (extChartAt I' q).source) :
    fderiv 𝕜 (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) 0 =
      mfderiv I I' g x := by
  have hx' : x ∈ (chartAt H p).source := extChartAt_source I p ▸ hx
  have hgx' : g x ∈ (chartAt H' q).source := extChartAt_source I' q ▸ hgx
  have hrange : range I ∈ 𝓝 (extChartAt I p x) :=
    Filter.mem_of_superset
      (mem_interior_iff_mem_nhds.1 <|
        (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H p) hx').1 hxint)
      (extChartAt_target_subset_range p)
  have h := hg.fderivWithin_extChartAt_comp_extChartAt_symm hx hgx
  rw [fderivWithin_of_mem_nhds hrange] at h
  rw [TauCeti.fderiv_tangentChartInv_comp_comp_tangentChart, map_zero, add_zero, h,
    TangentBundle.symmL_trivializationAt_eq_core hgx',
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx']
  -- `symmL_trivializationAt_eq_core` and `continuousLinearMapAt_trivializationAt_eq_core`
  -- identify `TangentSpace I x` with `E` and `TangentSpace I' (g x)` with `E'` definitionally.
  ext v
  exact (congrArg (fun u ↦ tangentCoordChange I' q (g x) (g x)
      (tangentCoordChange I' (g x) q (g x) (mfderiv I I' g x u)))
      (TauCeti.tangentCoordChange_tangentCoordChange (mem_extChartAt_source x) hx v)).trans
    (TauCeti.tangentCoordChange_tangentCoordChange (mem_extChartAt_source (g x)) hgx _)

end DotNotation
