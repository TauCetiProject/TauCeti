/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Chart
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Within
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Levi-Civita connection of a strong metric on a Banach manifold

Let `g` be a symmetric nondegenerate metric of class `C^k`, `k ≥ 1`, of any signature, on a
manifold modelled on a real Banach space, possibly with boundary or corners, and suppose that `g`
is strong: each flat map `g x : T_x M →L[ℝ] (T_x M →L[ℝ] ℝ)` is a continuous linear isomorphism.
This file constructs a torsion-free covariant derivative on `TM` compatible with `g`, and shows
that on a Banach model it is of class `C^l` when `g` is of class `C^(l+1)`, `l ≤ ∞`. Together with
`TauCeti.Manifold.ContMDiffNondegenerateMetric.leviCivitaConnection_unique` this is the
fundamental theorem of semi-Riemannian geometry on Banach manifolds. The construction itself never
uses completeness of the model, so torsion-freeness and compatibility hold on any real normed model
space; the regularity uses it, through the smoothness of operator inversion.

The finite-dimensional construction of
`TauCeti.Manifold.ContMDiffNondegenerateMetric.leviCivitaConnection` raises an index of the Koszul
expression through Mathlib's tensoriality criterion, which needs local frames. Here the connection
is instead written down in coordinates. At each point `x`, read `g` in the chart at `x` as the
chart metric `G = g.chartMetric x`, and let `D` be its derivative within `range I` at the chart
image of `x`. The Christoffel formula `g.chartChristoffel x` raises the index of
`(D(u)(v, ·) + D(v)(u, ·) - D(·)(u, v)) / 2` with the continuous inverse of `g x`, and the
connection is

`∇_v Y = D Yₓ(v) + Γ(v, Y x)`,

the derivative of the chart representative `Yₓ` of `Y` in the chart at `x` corrected by the
Christoffel map: `TauCeti.Manifold.chartCovariantDerivative` plus a one-form. Every condition on a
covariant derivative only concerns the base point, so no change of chart and no extension of
local data is needed. Torsion-freeness reduces to the symmetry of `Γ`, and metric compatibility to
the identity `D(u)(v, w) = g(Γ(u, v), w) + g(v, Γ(u, w))` at an invertible metric value
(`TauCeti.Manifold.snd_apply_eq_apply_christoffelSecondKindOfJet_add`), via the product rule for
`G(Yₓ, Zₓ)` in the chart.

Since the connection is built in a different chart at each point, its regularity is not visible
from its definition. Near a point `a` it is identified with the same formula read in the single
chart at `a` (`continuousLinearMapAt_chartLeviCivitaConnection`): at each `x` near `a`, the formula
in the chart at `a` is torsion free, because the Lie bracket may be computed in any chart, and
compatible with `g`, by the product rule in that chart, so the Koszul formula identifies it with
the connection. In the chart at `a` the connection is the derivative of the representative of the
field plus the Christoffel symbols of the chart metric, which depend smoothly on the first jet of
the metric where its value is invertible; this gives the regularity.

On a finite-dimensional model, where every nondegenerate metric is strong, the construction
agrees with `TauCeti.Manifold.ContMDiffNondegenerateMetric.leviCivitaConnection` on vector fields
differentiable at the base point.

## Main definitions and results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `chartChristoffel`: the Christoffel map of `g` in the chart at a point, at that point.
* `apply_chartChristoffel`: lowering its index where `g` is strong.
* `chartChristoffel_comm`: it is symmetric.
* `fderivWithin_chartMetric_apply_eq_chartChristoffel_add`: at a point where `g` is strong, the
  derivative of the chart metric is `D(u)(v, w) = g(Γ(u, v), w) + g(v, Γ(u, w))`.
* `chartLeviCivitaConnection`: the connection `∇_v Y = D Yₓ(v) + Γ(v, Y x)`.
* `isTorsionFree_chartLeviCivitaConnection`: it is torsion free.
* `isMetricCompatible_chartLeviCivitaConnection`: it is compatible with a strong metric of class
  `C^k`, `k ≥ 1`.
* `exists_isMetricCompatible_and_isTorsionFree`: a strong metric of class `C^k`, `k ≥ 1`, on a
  manifold modelled on a normed space has a torsion-free compatible connection.
* `continuousLinearMapAt_chartLeviCivitaConnection`: on a Banach model, the connection of a strong
  metric read in the chart at any point `a`, near `a`.
* `contMDiffCovariantDerivative_chartLeviCivitaConnection`: on a Banach model, the connection of a
  strong metric of class `C^(l+1)` is of class `C^l`, for `l ≤ ∞`.
* `exists_leviCivitaConnection`: a strong metric of class `C^(l+1)` on a manifold modelled on a
  Banach space has a torsion-free compatible connection of class `C^l`.
* `exists_holderOnWith_christoffelSecondKindWithin_chartMetric` and
  `locallyLipschitzOn_christoffelSecondKindWithin_chartMetric`: in a chart, the Christoffel symbols
  of a strong metric of class `C^{1,α}` are `α`-Hölder, and those of a strong metric of class
  `C^{1,1}` are locally Lipschitz.
* `chartLeviCivitaConnection_apply_eq_leviCivitaConnection`: on a finite-dimensional model it
  agrees with the Levi-Civita connection constructed from the Koszul formula.

## References

* M. Bruveris, *Riemannian geometry for shape analysis and computational anatomy*,
  arXiv:1807.11290, §2.3, formula (1): the Levi-Civita connection of a strong metric on a Banach
  manifold, written in a chart with the inverse of the flat map.
* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Ch. 3: the Levi-Civita connection and its Christoffel symbols for metrics of any signature.
-/

public section

open Bundle Filter Set VectorField
open scoped ContDiff Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
  {Y Z : Π x : M, TangentSpace I x} {x : M}

/-! ### The Christoffel map in the chart at a point -/

/-- The Christoffel map of `g` in the chart at `x`, at `x`: the Christoffel symbols
`christoffelSecondKindWithin` of the chart metric `g.chartMetric x`, with its derivative taken
within `range I`, at the chart image of `x`, where the chart metric is `g x`. Its value
`Γ(u, v)` satisfies `g(Γ(u, v), w) = (D(u)(v, w) + D(v)(u, w) - D(w)(u, v)) / 2` when `g x` is
invertible, and it is zero otherwise. -/
def chartChristoffel (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  christoffelSecondKindWithin (E := E) (g.chartMetric x) (range I) (extChartAt I x x)

/-- The Christoffel map in the chart at `x` is given by the Christoffel symbols within `range I`
of the chart metric at the chart image of `x`. -/
theorem chartChristoffel_def (x : M) :
    g.chartChristoffel x = christoffelSecondKindWithin (E := E) (g.chartMetric x) (range I)
      (extChartAt I x x) :=
  (rfl)

/-- Lowering the index of the Christoffel map in the chart at `x`, where `g x` is invertible:
`g(Γ(u, v), w) = (D(u)(v, w) + D(v)(u, w) - D(w)(u, v)) / 2`, for the derivative `D` within
`range I` of the chart metric at the chart image of `x`. -/
theorem apply_chartChristoffel (hx : (g x).IsInvertible) (u v w : E) :
    g x (g.chartChristoffel x u v) w =
      (fderivWithin ℝ (g.chartMetric x) (range I) (extChartAt I x x) u v w +
        fderivWithin ℝ (g.chartMetric x) (range I) (extChartAt I x x) v u w -
        fderivWithin ℝ (g.chartMetric x) (range I) (extChartAt I x x) w u v) / 2 := by
  have h := apply_christoffelSecondKindWithin (s := range I)
    (g.chartMetric_extChartAt_self x ▸ hx) u v w
  rwa [g.chartMetric_extChartAt_self x] at h

/-- The Christoffel map of a metric in the chart at a point is symmetric. -/
theorem chartChristoffel_comm (x : M) (u v : E) :
    g.chartChristoffel x u v = g.chartChristoffel x v u :=
  christoffelSecondKindWithin_comm I.uniqueDiffWithinAt_image
    (g.eventually_isSymm_chartMetric (mem_extChartAt_source x)) u v

/-- **Metric compatibility of the Christoffel map in the chart at a point.** Where `g x` is
invertible, the derivative `D` within `range I` of the chart metric at the chart image of `x`
satisfies `D(u)(v, w) = g(Γ(u, v), w) + g(v, Γ(u, w))` for the Christoffel map `Γ` in the chart at
`x`. -/
theorem fderivWithin_chartMetric_apply_eq_chartChristoffel_add (hx : (g x).IsInvertible)
    (u v w : E) :
    fderivWithin ℝ (g.chartMetric x) (range I) (extChartAt I x x) u v w =
      g x (g.chartChristoffel x u v) w + g x v (g.chartChristoffel x u w) := by
  have h := fderivWithin_apply_eq_christoffelSecondKindWithin_add (x := extChartAt I x x)
    I.uniqueDiffWithinAt_image (mem_range_self _)
    (g.eventually_isSymm_chartMetric (mem_extChartAt_source x))
    (g.chartMetric_extChartAt_self x ▸ hx) u v w
  rwa [g.chartMetric_extChartAt_self x] at h

/-- Near a point `x` of the domain of the extended chart at `a`, the pairing of two vector fields
with `g` is the chart metric at `a` evaluated on their representatives in that chart, composed with
the chart. -/
theorem apply_eventuallyEq_chartMetric (Y Z : Π x : M, TangentSpace I x) {a : M}
    (hx : x ∈ (extChartAt I a).source) :
    (fun y ↦ g y (Y y) (Z y)) =ᶠ[𝓝 x] (fun z ↦ g.chartMetric a z
      (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm Y (range I) z)
      (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm Z (range I) z)) ∘ extChartAt I a := by
  filter_upwards [(isOpen_extChartAt_source (I := I) a).mem_nhds hx] with y hy
  have hbase : y ∈ (trivializationAt E (TangentSpace I) a).baseSet := by simpa using hy
  -- The chart representative at the image of `y` is the trivialization coordinate of the field.
  have hrep (W : Π x : M, TangentSpace I x) :
      (trivializationAt E (TangentSpace I) a).symm y
        (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm W (range I) (extChartAt I a y)) =
        W y := by
    rw [mpullbackWithin_extChartAt_symm_apply W hy, Trivialization.symm_apply_apply_mk _ hbase]
  rw [Function.comp_apply]
  exact ((g.chartMetric_extChartAt_apply hy _ _).trans
    (congrArg₂ (fun a b ↦ g y a b) (hrep Y) (hrep Z))).symm

/-- **The product rule in the chart at `a`.** At a point `x` of the domain of the extended chart
at `a`, let `T` be the trivialization of the tangent bundle at `a` over `x`, `G` the chart metric
at `a`, and `Vₐ`, `Wₐ` the representatives of `V`, `W` in the chart, differentiable within
`range I` at the chart image of `x`. Then the derivative of `g(V, W)` along `v` is
`G(Vₐ, D Wₐ(T v)) + G(D Vₐ(T v), Wₐ) + D G(T v)(Vₐ, Wₐ)`, for `g` of class `C^k`, `k ≥ 1`. -/
private theorem mvfderiv_apply_eq_chartMetric (hk : 1 ≤ k) {a : M}
    (hx : x ∈ (extChartAt I a).source) {V W : Π y : M, TangentSpace I y}
    (hV : DifferentiableWithinAt ℝ (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm V (range I))
      (range I) (extChartAt I a x))
    (hW : DifferentiableWithinAt ℝ (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm W (range I))
      (range I) (extChartAt I a x))
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ g y (V y) (W y)) x v =
      g.chartMetric a (extChartAt I a x)
          (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm V (range I) (extChartAt I a x))
          (fderivWithin ℝ (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm W (range I))
            (range I) (extChartAt I a x)
            ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ x v)) +
        (g.chartMetric a (extChartAt I a x)
          (fderivWithin ℝ (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm V (range I))
            (range I) (extChartAt I a x)
            ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ x v))
          (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm W (range I) (extChartAt I a x)) +
        fderivWithin ℝ (g.chartMetric a) (range I) (extChartAt I a x)
          ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ x v)
          (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm V (range I) (extChartAt I a x))
          (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm W (range I) (extChartAt I a x))) := by
  have hG := (g.contDiffWithinAt_chartMetric hk hx).differentiableWithinAt one_ne_zero
  -- The product rule for `z ↦ G z (Vₐ z) (Wₐ z)` within `range I`, composed with the chart.
  have hderiv := ((((hG.hasFDerivWithinAt.clm_apply hV.hasFDerivWithinAt).clm_apply
      hW.hasFDerivWithinAt).hasMFDerivWithinAt.comp x
      (mdifferentiableAt_extChartAt (by simpa using hx)).hasMFDerivAt.hasMFDerivWithinAt
      (fun _ hz ↦ extChartAt_target_subset_range a ((extChartAt I a).map_source hz))).hasMFDerivAt
        ((isOpen_extChartAt_source a).mem_nhds hx)
      |>.congr_of_eventuallyEq (g.apply_eventuallyEq_chartMetric V W hx)).mfderiv
  rw [mvfderiv, hderiv, ← TangentBundle.continuousLinearMapAt_trivializationAt
    (by simpa using hx)]
  -- The identifications of the tangent spaces of `ℝ` with `ℝ` in `mvfderiv` are definitionally
  -- identities, so the derivative is the sum of the three terms of the product rule.
  rfl

/-! ### The connection -/

/-- The covariant derivative `∇_v Y = D Yₓ(v) + Γ(v, Y x)` of the metric `g`: the derivative of
the representative `Yₓ` of `Y` in the chart at `x` (`TauCeti.Manifold.chartCovariantDerivative`),
corrected by the Christoffel map `Γ = g.chartChristoffel x`, which is symmetric. When `g` is strong
and of class `C^k`, `k ≥ 1`, it is a Levi-Civita connection of `g`. -/
def chartLeviCivitaConnection : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  (chartCovariantDerivative I M).addOneForm g.chartChristoffel

/-- The connection `chartLeviCivitaConnection` is the derivative of the chart representative of
the field plus the Christoffel map applied to the direction and the value of the field. -/
theorem chartLeviCivitaConnection_apply (Y : Π x : M, TangentSpace I x) (x : M)
    (v : TangentSpace I x) :
    g.chartLeviCivitaConnection Y x v =
      chartCovariantDerivative I M Y x v + g.chartChristoffel x v (Y x) := by
  rw [chartLeviCivitaConnection, CovariantDerivative.addOneForm_apply, add_apply,
    g.chartChristoffel_comm x (Y x) v]

/-- The connection `chartLeviCivitaConnection` is torsion free, since the Christoffel map is
symmetric. -/
theorem isTorsionFree_chartLeviCivitaConnection : g.chartLeviCivitaConnection.IsTorsionFree :=
  CovariantDerivative.isTorsionFree_addOneForm isTorsionFree_chartCovariantDerivative
    g.chartChristoffel_comm

variable {g}

/-- **The connection `chartLeviCivitaConnection` is compatible with a strong metric** of class
`C^k`, `k ≥ 1`, on a manifold modelled on a normed space: in the chart at `x`, the derivative of
`g(Y, Z)` is `D(Yₓ, Zₓ) + G(D Yₓ, Zₓ) + G(Yₓ, D Zₓ)` for the chart representatives `Yₓ` and
`Zₓ`, and the derivative `D` of the chart metric `G` is absorbed by the Christoffel map. -/
theorem isMetricCompatible_chartLeviCivitaConnection (hk : 1 ≤ k) (hg : g.IsStrong) :
    g.IsMetricCompatible g.chartLeviCivitaConnection := by
  refine (isMetricCompatible_def g).2 fun x Y Z hY hZ v ↦ ?_
  have hcomp := g.fderivWithin_chartMetric_apply_eq_chartChristoffel_add
    (hg.isInvertible x) v (Y x) (Z x)
  -- In the chart at `x` itself, the trivialization at `x` is the identity over `x`.
  have hT : (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x v = v := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H x),
      mfderiv_extChartAt_self]
    rfl
  rw [g.mvfderiv_apply_eq_chartMetric hk (mem_extChartAt_source x)
      hY.differentiableWithinAt_mpullbackWithin_extChartAt_symm
      hZ.differentiableWithinAt_mpullbackWithin_extChartAt_symm, hT,
    g.chartLeviCivitaConnection_apply, g.chartLeviCivitaConnection_apply,
    chartCovariantDerivative_apply, chartCovariantDerivative_apply]
  simp only [g.chartMetric_extChartAt_self, mpullbackWithin_extChartAt_symm_self]
  -- The identification of `T_x M` with the model space is definitionally the identity, so the
  -- vectors read in the chart are the vectors themselves.
  change g x (Y x) (fderivWithin ℝ
        (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm Z (range I) : E → E)
        (range I) (extChartAt I x x) v) +
      (g x (fderivWithin ℝ (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm Y (range I) : E → E)
        (range I) (extChartAt I x x) v) (Z x) +
      fderivWithin ℝ (g.chartMetric x) (range I) (extChartAt I x x) v (Y x) (Z x)) = _
  rw [hcomp, map_add, map_add, add_apply]
  ac_rfl

/-- **Existence of the Levi-Civita connection** of a strong symmetric nondegenerate metric of
class `C^k`, `k ≥ 1`, of any signature, on a manifold modelled on a real normed space, such as a
Banach space, possibly with boundary or corners: there is a covariant derivative on `TM` which is
compatible with `g` and torsion free, `∇_X Y - ∇_Y X = [X, Y]`. By
`TauCeti.Manifold.ContMDiffNondegenerateMetric.leviCivitaConnection_unique` it is unique on
vector fields differentiable at the base point. -/
theorem exists_isMetricCompatible_and_isTorsionFree (hk : 1 ≤ k) (hg : g.IsStrong) :
    ∃ cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x),
      g.IsMetricCompatible cov ∧ cov.IsTorsionFree :=
  ⟨g.chartLeviCivitaConnection, isMetricCompatible_chartLeviCivitaConnection hk hg,
    g.isTorsionFree_chartLeviCivitaConnection⟩

/-! ### The connection read in a fixed chart, and its regularity -/

section Regularity

variable {a : M}

/-- The Christoffel formula of `g` in the chart at `a`, at a point `x` of its domain, carried to
`T_x M` by the trivialization of the tangent bundle at `a`: `∇_v V = D Vₐ(v) + Γₐ(Vₐ, v)` read in
the chart at `a`, for the representative `Vₐ` of `V` and the Christoffel symbols `Γₐ` within
`range I` of the chart metric at `a`. -/
private def chartFormula (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (a x : M)
    (V : Π y : M, TangentSpace I y) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (trivializationAt E (TangentSpace I) a).symmL ℝ x ∘L
    (fderivWithin ℝ (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm V (range I)) (range I)
      (extChartAt I a x) +
      christoffelSecondKindWithin (g.chartMetric a) (range I) (extChartAt I a x)
        (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm V (range I) (extChartAt I a x))) ∘L
    (trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ x

private theorem continuousLinearMapAt_chartFormula (hx : x ∈ (extChartAt I a).source)
    (V : Π y : M, TangentSpace I y) (u : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ x (chartFormula g a x V u) =
      fderivWithin ℝ (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm V (range I)) (range I)
          (extChartAt I a x) ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ x u) +
        christoffelSecondKindWithin (g.chartMetric a) (range I) (extChartAt I a x)
          (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm V (range I) (extChartAt I a x))
          ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ x u) := by
  have hxb : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by simpa using hx
  simp only [chartFormula, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_symmL _ hxb, add_apply]

private theorem christoffelSecondKindWithin_chartMetric_comm (hx : x ∈ (extChartAt I a).source)
    (u w : E) :
    christoffelSecondKindWithin (g.chartMetric a) (range I) (extChartAt I a x) u w =
      christoffelSecondKindWithin (g.chartMetric a) (range I) (extChartAt I a x) w u :=
  christoffelSecondKindWithin_comm (I.uniqueDiffOn _ (extChartAt_target_subset_range a
    ((extChartAt I a).map_source hx))) (g.eventually_isSymm_chartMetric hx) u w

/-- The chart formula is torsion free at `x`: its antisymmetrization is the Lie bracket of the
representatives in the chart at `a`. -/
private theorem chartFormula_sub [CompleteSpace E] (hx : x ∈ (extChartAt I a).source)
    {U V : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) :
    chartFormula g a x V (U x) - chartFormula g a x U (V x) = mlieBracket I U V x := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have hb := lieBracketWithin_mpullbackWithin_extChartAt_symm_eq_mfderiv hx hU hV
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hx)] at hb
  apply Function.LeftInverse.injective
    (Trivialization.symmL_continuousLinearMapAt (R := ℝ) _ (by simpa using hx : x ∈
      (trivializationAt E (TangentSpace I) a).baseSet))
  refine Eq.trans ?_ hb
  -- The symmetric Christoffel terms cancel, leaving the Lie bracket of the representatives.
  have key (u w : E) (A B : E →L[ℝ] E) :
      A u + christoffelSecondKindWithin (g.chartMetric a) (range I) (extChartAt I a x) w u -
        (B w + christoffelSecondKindWithin (g.chartMetric a) (range I) (extChartAt I a x) u w) =
        A u - B w := by
    rw [christoffelSecondKindWithin_chartMetric_comm hx w u]
    abel
  rw [map_sub, continuousLinearMapAt_chartFormula hx, continuousLinearMapAt_chartFormula hx,
    continuousLinearMapAt_trivializationAt_eq_mpullbackWithin_extChartAt_symm _ hx,
    continuousLinearMapAt_trivializationAt_eq_mpullbackWithin_extChartAt_symm _ hx]
  exact key _ _ _ _

/-- The chart formula is compatible with a strong metric of class `C^k`, `k ≥ 1`, at `x`: the
product rule for `g(V, W)` in the chart at `a`, with the derivative of the chart metric absorbed by
the Christoffel symbols. -/
private theorem mvfderiv_apply_eq_chartFormula (hk : 1 ≤ k) (hg : g.IsStrong)
    (hx : x ∈ (extChartAt I a).source) {V W : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x)
    (hW : MDiffAt (T% W) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ g y (V y) (W y)) x v =
      g x (chartFormula g a x V v) (W x) + g x (V x) (chartFormula g a x W v) := by
  have hzt : extChartAt I a x ∈ (extChartAt I a).target := (extChartAt I a).map_source hx
  set Γ := christoffelSecondKindWithin (g.chartMetric a) (range I) (extChartAt I a x)
  have hprod := g.mvfderiv_apply_eq_chartMetric hk hx
    (hV.differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mem hx)
    (hW.differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mem hx) v
  -- The derivative of the chart metric is absorbed by the Christoffel symbols.
  have key (u p q dp dq : E) :
      g.chartMetric a (extChartAt I a x) p dq +
          (g.chartMetric a (extChartAt I a x) dp q +
            fderivWithin ℝ (g.chartMetric a) (range I) (extChartAt I a x) u p q) =
        g.chartMetric a (extChartAt I a x) (dp + Γ p u) q +
          g.chartMetric a (extChartAt I a x) p (dq + Γ q u) := by
    have hzr := extChartAt_target_subset_range a hzt
    rw [fderivWithin_apply_eq_christoffelSecondKindWithin_add (I.uniqueDiffOn _ hzr) hzr
      (g.eventually_isSymm_chartMetric hx) (g.isInvertible_chartMetric hzt (hg.isInvertible _)),
      map_add, map_add, add_apply, christoffelSecondKindWithin_chartMetric_comm hx p u,
      christoffelSecondKindWithin_chartMetric_comm hx q u]
    ring
  rw [hprod, g.apply_eq_chartMetric_continuousLinearMapAt hx,
    g.apply_eq_chartMetric_continuousLinearMapAt hx,
    continuousLinearMapAt_chartFormula hx, continuousLinearMapAt_chartFormula hx,
    continuousLinearMapAt_trivializationAt_eq_mpullbackWithin_extChartAt_symm _ hx,
    continuousLinearMapAt_trivializationAt_eq_mpullbackWithin_extChartAt_symm _ hx]
  exact key _ _ _ _ _

/-- **The Levi-Civita connection of a strong metric in a fixed chart.** Let `x` lie in the domain
of the extended chart `φ` at `a`, and let `T` be the trivialization of the tangent bundle at `a`
over `x`. For `Y` differentiable at `x`, the connection reads in this chart as
`T (∇_v Y) = D Yₐ(T v) + Γₐ(Yₐ, T v)` at `φ x`, where `Yₐ` is the representative of `Y` in the
chart and `Γₐ` the Christoffel symbols within `range I` of the chart metric at `a`. -/
theorem continuousLinearMapAt_chartLeviCivitaConnection [CompleteSpace E] (hk : 1 ≤ k)
    (hg : g.IsStrong) (hx : x ∈ (extChartAt I a).source) (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ x
        (g.chartLeviCivitaConnection Y x v) =
      fderivWithin ℝ (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm Y (range I)) (range I)
          (extChartAt I a x) ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ x v) +
        christoffelSecondKindWithin (g.chartMetric a) (range I) (extChartAt I a x)
          (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm Y (range I) (extChartAt I a x))
          ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ x v) := by
  rw [← continuousLinearMapAt_chartFormula hx]
  congr 1
  -- The connection is built at each point in the chart at that point. The formula in the single
  -- chart at `a` is also torsion free and compatible with `g` at `x`, so both satisfy the Koszul
  -- formula at `x` and agree.
  refine g.injective_apply_mdifferentiableAt_vectorField x ?_
  ext Z hZ
  have hv := FiberBundle.mdifferentiableAt_extend I E v
  have h₁ := (isMetricCompatible_chartLeviCivitaConnection hk hg).two_apply_eq_koszul
    g.isTorsionFree_chartLeviCivitaConnection hv hY hZ
  have h₂ := two_apply_eq_koszulBilinear_of_apply_sub_apply_eq_mlieBracket (b := fun y ↦ g y)
    (D := chartFormula g a x) (fun _ _ hU hV ↦ chartFormula_sub hx hU hV) g.apply_comm
    (fun U _ _ _ hV hW ↦ mvfderiv_apply_eq_chartFormula hk hg hx hV hW (U x)) hv hY hZ
  rw [FiberBundle.extend_apply_self] at h₁ h₂
  rw [g.koszul_apply] at h₁
  rw [koszulBilinear_apply] at h₂
  linarith

/-- **Regularity of the Levi-Civita connection of a strong metric.** On a manifold modelled on a
Banach space, possibly with boundary or corners, the connection `chartLeviCivitaConnection` of a
strong metric of class `C^k` is of class `C^l` whenever `l + 1 ≤ k` and `l ≤ ∞`: it sends a
`C^(l+1)` vector field to a `C^l` section of `Hom(TM, TM)`. -/
theorem contMDiffCovariantDerivative_chartLeviCivitaConnection [CompleteSpace E] {l : ℕ∞ω}
    (hl : l ≤ ∞)
    (hlk : l + 1 ≤ k) (hg : g.IsStrong) :
    CovariantDerivative.ContMDiffCovariantDerivative g.chartLeviCivitaConnection l := by
  have hk : 1 ≤ k := le_add_self.trans hlk
  have : ENat.LEInfty (l + 1) := ⟨by simpa using ne_top_of_le_ne_top (by simp) hl⟩
  refine ⟨⟨fun {σ} hσ x₀ _ ↦ ContMDiffAt.contMDiffWithinAt ?_⟩⟩
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hz₀ : extChartAt I x₀ x₀ ∈ range I :=
    extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)
  -- The representative of `σ` in the chart at `x₀` is `C^(l+1)` within `range I`.
  have hrep : ContDiffWithinAt ℝ (l + 1)
      (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm σ (range I)) (range I)
      (extChartAt I x₀ x₀) := by
    simpa using (hσ x₀ (mem_univ _)).contDiffWithinAt_mpullbackWithin_extChartAt_symm
  have hG := g.contDiffWithinAt_chartMetric hlk (mem_extChartAt_source x₀)
  -- The connection read in the chart at `x₀` (`continuousLinearMapAt_chartLeviCivitaConnection`)
  -- is the derivative of the representative of `σ` plus the Christoffel symbols of the chart
  -- metric, which are `C^l` within `range I` by the smoothness of operator inversion.
  have hF : ContDiffWithinAt ℝ l (fun z ↦
      fderivWithin ℝ (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm σ (range I)) (range I) z +
        christoffelSecondKindWithin (g.chartMetric x₀) (range I) z
          (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm σ (range I) z))
      (range I) (extChartAt I x₀ x₀) :=
    (hrep.fderivWithin_right I.uniqueDiffOn le_rfl hz₀).add
      ((hG.christoffelSecondKindWithin I.uniqueDiffOn hz₀ le_rfl
        (g.isInvertible_chartMetric (mem_extChartAt_target x₀) (hg.isInvertible _))).clm_apply
        (hrep.of_le le_self_add))
  refine ((hF.contMDiffWithinAt.comp x₀ contMDiffAt_extChartAt.contMDiffWithinAt
    (fun y _ ↦ mem_range_self (chartAt H x₀ y) : MapsTo (extChartAt I x₀) univ (range I))
    ).contMDiffAt univ_mem).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source (I := I) x₀).mem_nhds (mem_extChartAt_source x₀)]
    with x hx
  have hxb : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have hσx : MDiffAt (T% σ) x := ((hσ x (mem_univ _)).contMDiffAt univ_mem).mdifferentiableAt
    (by simp)
  ext u
  rw [ContinuousLinearMap.inCoordinates_eq hxb hxb]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Trivialization.coe_continuousLinearEquivAt_eq, Trivialization.symm_continuousLinearEquivAt_eq]
  rw [continuousLinearMapAt_chartLeviCivitaConnection hk hg hx hσx,
    Trivialization.continuousLinearMapAt_symmL _ hxb]
  simp only [Function.comp_apply, add_apply]

variable (g) in
/-- **The Levi-Civita theorem with regularity on a Banach manifold.** A strong symmetric
nondegenerate metric of class `C^(l+1)`, `l ≤ ∞`, of any signature, on a manifold modelled on a
Banach space, possibly with boundary or corners, has a covariant derivative on `TM` of class `C^l`
which is torsion free, `∇_X Y - ∇_Y X = [X, Y]`, and compatible with `g`. By
`TauCeti.Manifold.ContMDiffNondegenerateMetric.leviCivitaConnection_unique` it is unique on vector
fields differentiable at the base point. -/
theorem exists_leviCivitaConnection [CompleteSpace E] {l : ℕ∞ω} (hl : l ≤ ∞) (hlk : l + 1 ≤ k)
    (hg : g.IsStrong) :
    ∃ cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x),
      CovariantDerivative.ContMDiffCovariantDerivative cov l ∧
        g.IsMetricCompatible cov ∧ cov.IsTorsionFree :=
  ⟨g.chartLeviCivitaConnection, contMDiffCovariantDerivative_chartLeviCivitaConnection hl hlk hg,
    isMetricCompatible_chartLeviCivitaConnection (le_add_self.trans hlk) hg,
    g.isTorsionFree_chartLeviCivitaConnection⟩

/-! ### Hölder and Lipschitz Christoffel symbols in a chart -/

section Holder

-- Use the canonical bilinear-space instances cached for jet regularity: synthesizing the metric on
-- the operator space where the derivative of the chart metric lives fails otherwise.
attribute [local instance] christoffelBilinearNormedAddCommGroup christoffelBilinearNormedSpace

/-- **The Christoffel symbols of a strong `C^{1,α}` metric in a chart are `α`-Hölder.** Let `g` be
a strong metric of class `C^k`, `k ≥ 1`, on a manifold modelled on a Banach space, and let `z` lie
in the target of the extended chart at `a`. If the derivative within `range I` of the chart metric
at `a` is `α`-Hölder on a neighbourhood of `z` within `range I`, for `0 < α ≤ 1`, then so are the
Christoffel symbols within `range I` of the chart metric. These are the coefficients of the
Levi-Civita connection of `g` in the chart at `a`
(`continuousLinearMapAt_chartLeviCivitaConnection`). -/
theorem exists_holderOnWith_christoffelSecondKindWithin_chartMetric [CompleteSpace E]
    (hk : 1 ≤ k) (hg : g.IsStrong) {z : E} (hz : z ∈ (extChartAt I a).target) {t : Set E}
    {C α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (ht : t ∈ 𝓝[range I] z)
    (hDg : HolderOnWith C α (fderivWithin ℝ (g.chartMetric a) (range I)) t) :
    ∃ C' : ℝ≥0, ∃ u ∈ 𝓝[range I] z,
      HolderOnWith C' α (christoffelSecondKindWithin (g.chartMetric a) (range I)) u := by
  have hG : ContDiffWithinAt ℝ 1 (g.chartMetric a) (range I) z := by
    simpa only [(extChartAt I a).right_inv hz] using
      g.contDiffWithinAt_chartMetric (n := 1) hk ((extChartAt I a).map_target hz)
  exact exists_holderOnWith_christoffelSecondKindWithin I.convex_range
    (extChartAt_target_subset_range a hz) hG (g.isInvertible_chartMetric hz (hg.isInvertible _))
    hα₀ hα₁ ht hDg

/-- **The Christoffel symbols of a strong `C^{1,1}` metric in a chart are locally Lipschitz.** Let
`g` be a strong metric of class `C^k`, `k ≥ 1`, on a manifold modelled on a Banach space. If the
derivative within `range I` of the chart metric at `a` is locally Lipschitz on the target of the
extended chart at `a`, then so are the Christoffel symbols within `range I` of the chart metric,
the coefficients of the Levi-Civita connection of `g` in the chart at `a`
(`continuousLinearMapAt_chartLeviCivitaConnection`). -/
theorem locallyLipschitzOn_christoffelSecondKindWithin_chartMetric [CompleteSpace E]
    (hk : 1 ≤ k) (hg : g.IsStrong)
    (hDg : LocallyLipschitzOn (extChartAt I a).target
      (fderivWithin ℝ (g.chartMetric a) (range I))) :
    LocallyLipschitzOn (extChartAt I a).target
      (christoffelSecondKindWithin (g.chartMetric a) (range I)) := fun z hz ↦ by
  -- Near a point of the chart target, neighbourhoods within the target and within `range I`
  -- agree.
  have hT := nhdsWithin_le_of_mem (extChartAt_target_mem_nhdsWithin_of_mem hz)
  have hT' := nhdsWithin_mono z (extChartAt_target_subset_range (I := I) a)
  obtain ⟨C, t, ht, hC⟩ := hDg hz
  obtain ⟨K, u, hu, hK⟩ := exists_holderOnWith_christoffelSecondKindWithin_chartMetric hk hg hz
    one_pos le_rfl (hT ht) (holderOnWith_one.2 hC)
  exact ⟨K, u, hT' hu, holderOnWith_one.1 hK⟩

end Holder

end Regularity

/-- On a finite-dimensional model, the connection `chartLeviCivitaConnection` of a smooth metric
agrees with the Levi-Civita connection `leviCivitaConnection` constructed from the Koszul formula,
on vector fields differentiable at the base point. -/
theorem chartLeviCivitaConnection_apply_eq_leviCivitaConnection [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    g.chartLeviCivitaConnection Y x v = g.leviCivitaConnection Y x v :=
  g.leviCivitaConnection_unique
    (isMetricCompatible_chartLeviCivitaConnection ENat.LEInfty.out g.isStrong)
    g.isTorsionFree_chartLeviCivitaConnection
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    g.isLeviCivitaConnection_leviCivitaConnection.isTorsionFree hY v

end TauCeti.Manifold.ContMDiffNondegenerateMetric
