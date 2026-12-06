/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Chart
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Within
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

/-!
# The Levi-Civita connection of a strong metric on a Banach manifold

Let `g` be a symmetric nondegenerate metric of class `C^k`, `k ≥ 1`, of any signature, on a
manifold modelled on a real Banach space, possibly with boundary or corners, and suppose that `g`
is strong: each flat map `g x : T_x M →L[ℝ] (T_x M →L[ℝ] ℝ)` is a continuous linear isomorphism.
This file constructs a torsion-free covariant derivative on `TM` compatible with `g`. Together with
`TauCeti.Manifold.ContMDiffNondegenerateMetric.leviCivitaConnection_unique` this is the
fundamental theorem of semi-Riemannian geometry on Banach manifolds, without the regularity of
the connection.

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

On a finite-dimensional model, where every nondegenerate metric is strong, the construction
agrees with `TauCeti.Manifold.ContMDiffNondegenerateMetric.leviCivitaConnection` on vector fields
differentiable at the base point.

## Main definitions and results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `chartChristoffel`: the Christoffel map of `g` in the chart at a point, at that point.
* `chartChristoffel_comm`: it is symmetric.
* `fderivWithin_chartMetric_apply_eq_chartChristoffel_add`: at a point where `g` is strong, the
  derivative of the chart metric is `D(u)(v, w) = g(Γ(u, v), w) + g(v, Γ(u, w))`.
* `chartLeviCivitaConnection`: the connection `∇_v Y = D Yₓ(v) + Γ(v, Y x)`.
* `isTorsionFree_chartLeviCivitaConnection`: it is torsion free.
* `isMetricCompatible_chartLeviCivitaConnection`: it is compatible with a strong metric of class
  `C^k`, `k ≥ 1`.
* `exists_isMetricCompatible_and_isTorsionFree`: a strong metric of class `C^k`, `k ≥ 1`, on a
  manifold modelled on a Banach space has a torsion-free compatible connection.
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
open scoped ContDiff Manifold Topology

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

/-- Near the chart image of its centre, within `range I`, the chart metric is symmetric. -/
theorem eventually_isSymm_chartMetric (x : M) :
    ∀ᶠ z in 𝓝[range I] extChartAt I x x, (g.chartMetric x z).toBilinForm.IsSymm :=
  eventually_of_mem (extChartAt_target_mem_nhdsWithin x) fun _ hz ↦
    LinearMap.BilinForm.isSymm_iff.mpr (g.isSymm_chartMetric hz)

/-- The Christoffel map of a metric in the chart at a point is symmetric. -/
theorem chartChristoffel_comm (x : M) (u v : E) :
    g.chartChristoffel x u v = g.chartChristoffel x v u :=
  christoffelSecondKindWithin_comm I.uniqueDiffWithinAt_image (mem_range_self _)
    (g.eventually_isSymm_chartMetric x) u v

/-- **Metric compatibility of the Christoffel map in the chart at a point.** Where `g x` is
invertible, the derivative `D` within `range I` of the chart metric at the chart image of `x`
satisfies `D(u)(v, w) = g(Γ(u, v), w) + g(v, Γ(u, w))` for the Christoffel map `Γ` in the chart at
`x`. -/
theorem fderivWithin_chartMetric_apply_eq_chartChristoffel_add (hx : (g x).IsInvertible)
    (u v w : E) :
    fderivWithin ℝ (g.chartMetric x) (range I) (extChartAt I x x) u v w =
      g x (g.chartChristoffel x u v) w + g x v (g.chartChristoffel x u w) := by
  have hG : g.chartMetric x (extChartAt I x x) = g x :=
    ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦
      g.chartMetric_extChartAt_self_apply x _ _
  have h := fderivWithin_apply_eq_christoffelSecondKindWithin_add (x := extChartAt I x x)
    I.uniqueDiffWithinAt_image
    (mem_range_self _) (g.eventually_isSymm_chartMetric x) (hG ▸ hx) u v w
  rwa [hG] at h

/-- The pairing of two vector fields with `g` near `x` is the chart metric at `x` evaluated on
their chart representatives, composed with the chart. -/
theorem apply_eventuallyEq_chartMetric (Y Z : Π x : M, TangentSpace I x) (x : M) :
    (fun y ↦ g y (Y y) (Z y)) =ᶠ[𝓝 x] (fun z ↦ g.chartMetric x z
      (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm Y (range I) z)
      (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm Z (range I) z)) ∘ extChartAt I x := by
  filter_upwards [(isOpen_extChartAt_source (I := I) x).mem_nhds (mem_extChartAt_source x)]
    with y hy
  have hbase : y ∈ (trivializationAt E (TangentSpace I) x).baseSet := by simpa using hy
  have hinv := isInvertible_mfderivWithin_extChartAt_symm ((extChartAt I x).map_source hy)
  -- The inverse trivialization at `y` is the derivative of the inverse chart at the image of `y`,
  -- which inverts the chart representative.
  have hsymm (u : E) : (trivializationAt E (TangentSpace I) x).symm y u =
      mfderiv[range I] (extChartAt I x).symm (extChartAt I x y) u := by
    rw [← Trivialization.symmL_apply (R := ℝ) _ hbase,
      TangentBundle.symmL_trivializationAt (by simpa using hy)]
    rfl
  have hrep (W : Π x : M, TangentSpace I x) :
      (trivializationAt E (TangentSpace I) x).symm y
        (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm W (range I) (extChartAt I x y)) =
        W y := by
    refine (hsymm _).trans ?_
    rw [mpullbackWithin_apply, (extChartAt I x).left_inv hy]
    exact hinv.self_apply_inverse _
  rw [Function.comp_apply]
  exact ((g.chartMetric_extChartAt_apply hy _ _).trans
    (congrArg₂ (fun a b ↦ g y a b) (hrep Y) (hrep Z))).symm

/-! ### The connection -/

variable [CompleteSpace E]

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
      chartCovariantDerivative I M Y x v + g.chartChristoffel x v (Y x) :=
  congrArg (chartCovariantDerivative I M Y x v + ·) (g.chartChristoffel_comm x (Y x) v)

/-- The connection `chartLeviCivitaConnection` is torsion free, since the Christoffel map is
symmetric. -/
theorem isTorsionFree_chartLeviCivitaConnection : g.chartLeviCivitaConnection.IsTorsionFree :=
  CovariantDerivative.isTorsionFree_addOneForm isTorsionFree_chartCovariantDerivative
    g.chartChristoffel_comm

variable {g}

/-- **The connection `chartLeviCivitaConnection` is compatible with a strong metric** of class
`C^k`, `k ≥ 1`, on a manifold modelled on a Banach space: in the chart at `x`, the derivative of
`g(Y, Z)` is `D(Yₓ, Zₓ) + G(D Yₓ, Zₓ) + G(Yₓ, D Zₓ)` for the chart representatives `Yₓ` and
`Zₓ`, and the derivative `D` of the chart metric `G` is absorbed by the Christoffel map. -/
theorem isMetricCompatible_chartLeviCivitaConnection (hk : 1 ≤ k) (hg : g.IsStrong) :
    g.IsMetricCompatible g.chartLeviCivitaConnection := by
  refine (isMetricCompatible_def g).2 fun x Y Z hY hZ v ↦ ?_
  -- Lowering the regularity to `C¹` does not change the chart metric, which is then `C¹`.
  have hof : (g.ofLE hk).chartMetric x = g.chartMetric x := by
    funext z
    simp only [chartMetric_def, inCoordinates_eq_tangentBilinFormInCoordinates, ofLE_apply]
  have hG : DifferentiableWithinAt ℝ (g.chartMetric x) (range I) (extChartAt I x x) :=
    hof ▸ (((g.ofLE hk).contDiffOn_chartMetric x _ (mem_extChartAt_target x)).differentiableWithinAt
      one_ne_zero).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x)
  have hY' := differentiableWithinAt_mpullbackWithin_extChartAt_symm hY
  have hZ' := differentiableWithinAt_mpullbackWithin_extChartAt_symm hZ
  -- The product rule for `z ↦ G z (Yₓ z) (Zₓ z)` within `range I`, composed with the chart.
  have hderiv := ((((hG.hasFDerivWithinAt.clm_apply hY'.hasFDerivWithinAt).clm_apply
      hZ'.hasFDerivWithinAt).hasMFDerivWithinAt.comp x
      (mdifferentiableAt_extChartAt (mem_chart_source H x)).hasMFDerivAt.hasMFDerivWithinAt
      (fun _ hz ↦ extChartAt_target_subset_range x ((extChartAt I x).map_source hz))).hasMFDerivAt
        ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
      |>.congr_of_eventuallyEq (g.apply_eventuallyEq_chartMetric Y Z x)).mfderiv
  have hcomp := g.fderivWithin_chartMetric_apply_eq_chartChristoffel_add
    (hg.isInvertible x) v (Y x) (Z x)
  have hG₀ : g.chartMetric x (extChartAt I x x) = g x :=
    ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦
      g.chartMetric_extChartAt_self_apply x _ _
  rw [mvfderiv, hderiv, mfderiv_extChartAt_self, g.chartLeviCivitaConnection_apply,
    g.chartLeviCivitaConnection_apply, chartCovariantDerivative_apply,
    chartCovariantDerivative_apply]
  simp only [hG₀, mpullbackWithin_extChartAt_symm_apply_self]
  -- The identifications of the tangent spaces of `ℝ` with `ℝ` and of `T_x M` with the model
  -- space are definitionally identities, so the derivative is the sum of the three terms of the
  -- product rule.
  change g x (Y x) (fderivWithin ℝ
        (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm Z (range I) : E → E)
        (range I) (extChartAt I x x) v) +
      (g x (fderivWithin ℝ (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm Y (range I) : E → E)
        (range I) (extChartAt I x x) v) (Z x) +
      fderivWithin ℝ (g.chartMetric x) (range I) (extChartAt I x x) v (Y x) (Z x)) = _
  rw [hcomp, map_add, map_add, add_apply]
  ac_rfl

/-- **Existence of the Levi-Civita connection** of a strong symmetric nondegenerate metric of
class `C^k`, `k ≥ 1`, of any signature, on a manifold modelled on a real Banach space, possibly
with boundary or corners: there is a covariant derivative on `TM` which is compatible with `g` and
torsion free, `∇_X Y - ∇_Y X = [X, Y]`. By
`TauCeti.Manifold.ContMDiffNondegenerateMetric.leviCivitaConnection_unique` it is unique on
vector fields differentiable at the base point. -/
theorem exists_isMetricCompatible_and_isTorsionFree (hk : 1 ≤ k) (hg : g.IsStrong) :
    ∃ cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x),
      g.IsMetricCompatible cov ∧ cov.IsTorsionFree :=
  ⟨g.chartLeviCivitaConnection, isMetricCompatible_chartLeviCivitaConnection hk hg,
    g.isTorsionFree_chartLeviCivitaConnection⟩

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
