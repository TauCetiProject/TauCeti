/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# Linearized extended charts on a manifold

Given a `C¹` manifold `M` over a nontrivially normed field `𝕜`, a base chart centre `p : M`, and a
point `x : M`, the linearized chart `I.tangentChart p x : TangentSpace I x → M` maps `0` to `x`
when `x ∈ (chartAt H p).source`, and its inverse chart
`I.tangentChartInv p x : M → TangentSpace I x` sends `x` to `0`.

On an arbitrary `C¹` manifold (possibly with boundary), `I.tangentChart p x` and
`I.tangentChartInv p x` are mutual inverses between the admissible displacement set
`I.tangentChartDomain p x` and `(extChartAt I p).source`. Over `ℝ` with a Riemannian bundle,
`I.tangentChartInv p x` is `Cⁿ` on `(extChartAt I p).source` with manifold derivative the
identity at `x`, and `I.tangentChart p x` is `Cⁿ` on any subset of `I.tangentChartDomain p x`.

When the source model `I` is **boundaryless** (`[I.Boundaryless]`), `I.tangentChartDomain p x` is
an open neighbourhood of `0`, so `I.tangentChart p x` is locally invertible near `0`, `Cⁿ` and
differentiable at every admissible displacement, has identity manifold derivative at `0`, and has
injective manifold derivative on `I.tangentChartDomain p x`.

## Main definitions

* `ModelWithCorners.tangentChart`: the linearized extended chart `TangentSpace I x → M`.
* `ModelWithCorners.tangentChartInv`: its local inverse `M → TangentSpace I x`.
* `ModelWithCorners.tangentChartDomain`: the set of admissible displacements mapping into the
  target of `extChartAt I p`.

## Main results

* `ModelWithCorners.mapsTo_tangentChart`, `ModelWithCorners.mapsTo_tangentChartInv`: domain-mapping
  laws between `I.tangentChartDomain p x` and `(extChartAt I p).source`.
* `ModelWithCorners.tangentChartInv_tangentChart`,
  `ModelWithCorners.tangentChart_tangentChartInv`: `@[simp]` mutual inverse laws.
* `TauCeti.tangentChartInv_comp_comp_tangentChart_eq`,
  `TauCeti.fderiv_tangentChartInv_comp_comp_tangentChart_of_differentiableAt`,
  `MDifferentiableAt.fderiv_tangentChartInv_comp_comp_tangentChart_zero`: coordinate formula and
  derivatives of a map `g : M → M'` read in linearized charts.
* `ModelWithCorners.contMDiffOn_tangentChart`, `ModelWithCorners.contMDiffAt_tangentChart`,
  `ModelWithCorners.hasMFDerivAt_tangentChart`, `ModelWithCorners.mfderiv_tangentChart_zero`,
  `ModelWithCorners.mfderiv_tangentChart_injective`: regularity and derivatives of
  `I.tangentChart` over `ℝ` (pointwise and derivative results assume `[I.Boundaryless]`).
* `ModelWithCorners.contMDiffOn_tangentChartInv`, `ModelWithCorners.contMDiffAt_tangentChartInv`,
  `ModelWithCorners.hasMFDerivAt_tangentChartInv`, `ModelWithCorners.mfderiv_tangentChartInv_self`:
  regularity and derivatives of `I.tangentChartInv` over `ℝ` (no boundarylessness needed).
* `ContMDiffAt.contDiffAt_tangentChartInv_comp_comp_tangentChart`: `Cⁿ` regularity at `0` of a map
  `g : M → M'` read in linearized charts (assuming `[I.Boundaryless]` on the source).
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
theorem zero_mem_tangentChartDomain {p x : M} (hx : x ∈ (chartAt H p).source) :
    (0 : TangentSpace I x) ∈ I.tangentChartDomain p x := by
  have hx' : x ∈ (extChartAt I p).source := by rwa [extChartAt_source I]
  simpa only [mem_tangentChartDomain, map_zero, add_zero] using (extChartAt I p).map_source hx'

/-- On a boundaryless manifold, the admissible displacement set `I.tangentChartDomain p x` is
open. -/
theorem isOpen_tangentChartDomain [I.Boundaryless] (p x : M) :
    IsOpen (I.tangentChartDomain p x) :=
  (isOpen_extChartAt_target p).preimage <| continuous_const.add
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

/-- Admissible displacements are mapped by `I.tangentChart p x` into `(extChartAt I p).source`. -/
theorem tangentChart_mem_source {p x : M} {v : TangentSpace I x}
    (hv : v ∈ I.tangentChartDomain p x) :
    I.tangentChart p x v ∈ (extChartAt I p).source :=
  (extChartAt I p).map_target hv

/-- `I.tangentChart p x` maps `I.tangentChartDomain p x` into `(extChartAt I p).source`. -/
theorem mapsTo_tangentChart (p x : M) :
    MapsTo (I.tangentChart p x) (I.tangentChartDomain p x) (extChartAt I p).source :=
  fun _ hv ↦ I.tangentChart_mem_source hv

/-- Points of `(extChartAt I p).source` are mapped by `I.tangentChartInv p x` into
`I.tangentChartDomain p x` when `x ∈ (extChartAt I p).source`. -/
theorem tangentChartInv_mem_tangentChartDomain {p x y : M}
    (hx : x ∈ (extChartAt I p).source) (hy : y ∈ (extChartAt I p).source) :
    I.tangentChartInv p x y ∈ I.tangentChartDomain p x := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  rw [mem_tangentChartDomain, tangentChartInv_def,
    (trivializationAt E (TangentSpace I) p).continuousLinearMapAt_symmL hx', add_sub_cancel]
  exact (extChartAt I p).map_source hy

/-- `I.tangentChartInv p x` maps `(extChartAt I p).source` into `I.tangentChartDomain p x` when
`x ∈ (extChartAt I p).source`. -/
theorem mapsTo_tangentChartInv {p x : M} (hx : x ∈ (extChartAt I p).source) :
    MapsTo (I.tangentChartInv p x) (extChartAt I p).source (I.tangentChartDomain p x) :=
  fun _ hy ↦ I.tangentChartInv_mem_tangentChartDomain hx hy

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

/-- Explicit derivative formula for `I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x` at a
displacement `v` where the coordinate representation of `g` is differentiable. -/
theorem fderiv_tangentChartInv_comp_comp_tangentChart_of_differentiableAt
    (p : M) (q : M') (x : M) {g : M → M'} {v : TangentSpace I x}
    (hG : DifferentiableAt 𝕜 (extChartAt I' q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x v)) :
    fderiv 𝕜 (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) v =
      (trivializationAt E' (TangentSpace I') q).symmL 𝕜 (g x) ∘L
        fderiv 𝕜 (extChartAt I' q ∘ g ∘ (extChartAt I p).symm)
          (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x v)
        ∘L (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x := by
  let Ap := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x
  let Bq := (trivializationAt E' (TangentSpace I') q).symmL 𝕜 (g x)
  have haff : HasFDerivAt (fun w : TangentSpace I x ↦ extChartAt I p x + Ap w) Ap v :=
    Ap.hasFDerivAt.const_add (extChartAt I p x)
  rw [tangentChartInv_comp_comp_tangentChart_eq]
  exact (Bq.hasFDerivAt.comp v ((hG.hasFDerivAt.comp v haff).sub_const _)).fderiv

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

/-- On a boundaryless `Cⁿ` manifold (`[I.Boundaryless]`), `I.tangentChart p x` is `Cⁿ` at every
admissible displacement `v ∈ I.tangentChartDomain p x`. -/
theorem contMDiffAt_tangentChart [I.Boundaryless] {n : WithTop ℕ∞} [IsManifold I n M]
    {p x : M} {v : TangentSpace I x} (hv : v ∈ I.tangentChartDomain p x) :
    ContMDiffAt 𝓘(ℝ, TangentSpace I x) I n (I.tangentChart p x) v :=
  (I.contMDiffOn_tangentChart Subset.rfl).contMDiffAt
    ((I.isOpen_tangentChartDomain p x).mem_nhds hv)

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

/-- On a boundaryless `C¹` manifold (`[I.Boundaryless]`), the manifold derivative of
`I.tangentChart p x` at an admissible displacement `v ∈ I.tangentChartDomain p x`. -/
theorem hasMFDerivAt_tangentChart [I.Boundaryless] {p x : M} {v : TangentSpace I x}
    (hv : v ∈ I.tangentChartDomain p x) :
    HasMFDerivAt 𝓘(ℝ, TangentSpace I x) I (I.tangentChart p x) v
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

/-- On a boundaryless `C¹` manifold (`[I.Boundaryless]`), the manifold derivative of
`I.tangentChart p x` at `0` is the identity when `x` lies in the chart source. -/
@[simp]
theorem mfderiv_tangentChart_zero [I.Boundaryless] {p x : M} (hx : x ∈ (chartAt H p).source) :
    mfderiv 𝓘(ℝ, TangentSpace I x) I (I.tangentChart p x) 0 =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have hx' : x ∈ (extChartAt I p).source := by rwa [extChartAt_source I]
  rw [(I.hasMFDerivAt_tangentChart (I.zero_mem_tangentChartDomain hx)).mfderiv,
    map_zero, add_zero, ← mfderivWithin_univ, ← I.range_eq_univ,
    TangentBundle.continuousLinearMapAt_trivializationAt hx]
  exact mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx'

/-- On a boundaryless `C¹` manifold (`[I.Boundaryless]`), the manifold derivative of
`I.tangentChart p x` is injective at every admissible displacement when `x` lies in the extended
chart source. -/
theorem mfderiv_tangentChart_injective [I.Boundaryless] {p x : M} {v : TangentSpace I x}
    (hx : x ∈ (extChartAt I p).source) (hv : v ∈ I.tangentChartDomain p x) :
    Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I x) I (I.tangentChart p x) v) := by
  rw [(I.hasMFDerivAt_tangentChart hv).mfderiv,
    TangentBundle.continuousLinearMapAt_trivializationAt (extChartAt_source I p ▸ hx)]
  have hv' := hv
  rw [mem_tangentChartDomain,
    TangentBundle.continuousLinearMapAt_trivializationAt (extChartAt_source I p ▸ hx)] at hv'
  exact (TauCeti.isInvertible_mfderiv_extChartAt_symm hv').injective.comp
    (isInvertible_mfderiv_extChartAt hx).injective

end ModelWithCorners

end RealRegularity

section DotNotation

/-- On a boundaryless source manifold (`[I.Boundaryless]`), a `Cⁿ` map `g : M → M'` read in
linearized charts is `Cⁿ` at `0`. -/
theorem ContMDiffAt.contDiffAt_tangentChartInv_comp_comp_tangentChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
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
    (hgx : g x ∈ (extChartAt I' q).source) :
    ContDiffAt ℝ n (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) 0 := by
  let Ap := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  let Bq := (trivializationAt E' (TangentSpace I') q).symmL ℝ (g x)
  have hcoord : ContDiffAt ℝ n (extChartAt I' q ∘ g ∘ (extChartAt I p).symm) (extChartAt I p x) :=
    ContMDiffAt.contDiffAt_extChartAt_comp_extChartAt_symm
      (by rwa [(extChartAt I p).left_inv hx])
      (by rw [(isOpen_extChartAt_target p).interior_eq]; exact (extChartAt I p).map_source hx)
      (by rwa [(extChartAt I p).left_inv hx])
  have haff : ContDiffAt ℝ n (fun v : TangentSpace I x ↦ extChartAt I p x + Ap v) 0 :=
    (contDiff_const.add Ap.contDiff).contDiffAt
  have hcoord0 : ContDiffAt ℝ n (extChartAt I' q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x + Ap 0) := by simpa only [map_zero, add_zero] using hcoord
  rw [TauCeti.tangentChartInv_comp_comp_tangentChart_eq]
  exact Bq.contDiff.contDiffAt.comp 0 ((hcoord0.comp 0 haff).sub contDiffAt_const)

/-- On a boundaryless source manifold (`[I.Boundaryless]`), the derivative at `0` of a map
`g : M → M'` differentiable at `x`, read in linearized charts, is `mfderiv I I' g x`. -/
theorem MDifferentiableAt.fderiv_tangentChartInv_comp_comp_tangentChart_zero
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {p : M} {q : M'} {x : M} {g : M → M'}
    (hg : MDifferentiableAt I I' g x) (hx : x ∈ (extChartAt I p).source)
    (hgx : g x ∈ (extChartAt I' q).source) :
    fderiv 𝕜 (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) 0 =
      mfderiv I I' g x := by
  have hx' : x ∈ (chartAt H p).source := extChartAt_source I p ▸ hx
  have hgx' : g x ∈ (chartAt H' q).source := extChartAt_source I' q ▸ hgx
  have hcoord : DifferentiableAt 𝕜 (extChartAt I' q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x) := by
    have hfw := hg.hasMFDerivAt.hasFDerivWithinAt_of_mem_source hx' hgx'
    rw [I.range_eq_univ, hasFDerivWithinAt_univ] at hfw
    exact hfw.differentiableAt
  have hG : DifferentiableAt 𝕜 (extChartAt I' q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt 𝕜 x 0) := by
    simpa only [map_zero, add_zero] using hcoord
  rw [TauCeti.fderiv_tangentChartInv_comp_comp_tangentChart_of_differentiableAt p q x hG]
  simp only [map_zero, add_zero]
  have h := hg.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm hx hgx
  rw [I.range_eq_univ, fderivWithin_univ] at h
  rw [h, TangentBundle.symmL_trivializationAt_eq_core hgx',
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx']
  ext v
  exact (congrArg (fun u ↦ tangentCoordChange I' q (g x) (g x)
      (tangentCoordChange I' (g x) q (g x) (mfderiv I I' g x u)))
      (TauCeti.tangentCoordChange_tangentCoordChange (mem_extChartAt_source x) hx v)).trans
    (TauCeti.tangentCoordChange_tangentCoordChange (mem_extChartAt_source (g x)) hgx _)

end DotNotation
