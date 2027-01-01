/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Legendre.Metric
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LagrangianVectorField
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

/-!
# The geodesic spray is the Lagrangian vector field of the kinetic energy

Let `g` be a smooth symmetric nondegenerate metric on a finite-dimensional manifold `M`, of any
signature (`TauCeti.Manifold.ContMDiffNondegenerateMetric`), and let
`L(v) = ½ g(v, v)` be its kinetic Lagrangian (`TauCeti.mechanicalLagrangian g 0`). Its Legendre
map `FL(v) = g(v, ·)` pulls the canonical symplectic form of `T*M` back to the Cartan two-form
`ω_L` on `TM`, and the *Lagrangian vector field* is the Hamiltonian vector field `X_E` of the energy
`E_L(v) = ½ g(v, v)` for `ω_L`, with `ι_(X_E) ω_L = dE_L`.

This file proves that `X_E` is the spray of the Levi-Civita connection of `g`: read in the chart
of `TM` at a tangent vector `v` at `x`, it is

`X_E(v) = (v, -Γ_x(v, v))`,

where `Γ` is the Christoffel map of any Levi-Civita connection of `g` in the trivialization at `x`
(`IsLeviCivitaConnection.hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero`, in the
namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric` like the other results on `g`).
The computation takes place in the chart at `v`, where `FL(q, u) = (q, G(q) u)` and
`E_L(q, u) = ½ G(q)(u, u)` for the chart metric `G`. The canonical form gives
`ω_L((a, b), (a', b')) = (G b' + DG(a') u)(a) - (G b + DG(a) u)(a')` at `(q, u)`, and metric
compatibility in coordinates, `DG(a)(v, w) = G(Γ(v, a), w) + G(v, Γ(w, a))`, together with the
symmetry of `G` and of `Γ` (torsion freeness) turns `ω_L((u, -Γ(u, u)), ·)` into `dE_L`
(`IsLeviCivitaConnection.eval₂_cartanTwoForm_mechanicalLagrangian_zero`).
This pointwise identity holds at boundary and corner points as well; identifying `X_E` itself uses
the nondegeneracy of `ω_L`, which is known on boundaryless tangent bundles.

So `X_E` is the geodesic spray of the Levi-Civita connection, and the Legendre map carries it to the
Hamiltonian vector field of the kinetic Hamiltonian `H(x, ξ) = ½ g⁻¹_x(ξ, ξ)` for the canonical
symplectic form of `T*M`. Hence a curve `t ↦ (x(t), ξ(t))` in `T*M` is an integral curve of that
field exactly when `x` is a geodesic with velocity `x' = ξ^♯`
(`IsLeviCivitaConnection.isMIntegralCurveOn_kineticHamiltonian_iff`), and the maximal flows agree.

For a Riemannian metric, given by the ambient Riemannian bundle instance, the Levi-Civita
connection is Mathlib's `CovariantDerivative.leviCivitaConnection`, so the Lagrangian vector field
of `½ ‖v‖²` is its geodesic spray `CovariantDerivative.geodesicSpray`
(`TauCeti.hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray`). The Hamiltonian of this
hyperregular Lagrangian is the kinetic energy `‖p‖² / 2` of covectors
(`TauCeti.IsHyperregularLagrangian.hamiltonian_eq_kineticHamiltonian` and
`TauCeti.kineticHamiltonian_ofRiemannianBundle`, in
`TauCeti.Geometry.Symplectic.Cotangent.Bundle.Legendre.Metric` with the hyperregularity and the
Riesz identities of the Legendre map), so the Legendre map carries the
geodesic spray to the cogeodesic field, the Hamiltonian vector field of the kinetic energy for the
canonical symplectic form (`TauCeti.mfderiv_legendreMap_geodesicSpray`). Hence the metric geodesic
flow is the kinetic Hamiltonian flow: a `C²` curve `γ` is a geodesic exactly when the Legendre
transform `t ↦ g(γ'(t), ·)` of its velocity is an integral curve of the cogeodesic field.
The equivalence also holds within any parameter set with unique derivatives
(`TauCeti.isMIntegralCurveOn_legendreMap_comp_curveVelocityLiftWithin_iff`). These results
are the Riemannian case of those for a metric of any signature, which specialize the conjugacy of
Lagrangian and Hamiltonian flows of a hyperregular Lagrangian
(`TauCeti.IsHyperregularLagrangian.isMIntegralCurveOn_legendreMap_comp_iff`,
`TauCeti.IsHyperregularLagrangian.legendreMap_flowOf_hamiltonianVectorField`). The Legendre map
inverts the Riesz isomorphism and is isometric on fibres, so the flow results are also stated for
an arbitrary initial covector `p`, whose geodesic starts with the Riesz dual of `p`. On a
boundaryless manifold every kinetic Hamiltonian trajectory on a parameter set with unique
derivatives projects to a geodesic there, and the Legendre map conjugates the maximal flows and
their domains; no geodesic completeness is assumed.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsLeviCivitaConnection.hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero`: the
  Lagrangian vector field of the kinetic Lagrangian is the spray `(v, -Γ(v, v))`.
* `hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero`: on a boundaryless manifold,
  the same formula with `Γ` the Christoffel symbols of the chart metric, with no connection given.
* `IsLeviCivitaConnection.hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray` and
  `IsLeviCivitaConnection.mfderiv_legendreMap_geodesicSpray`: the Lagrangian vector field is the
  geodesic spray, and the Legendre map carries it to the kinetic Hamiltonian vector field.
* `IsLeviCivitaConnection.isMIntegralCurveOn_kineticHamiltonian_iff`: integral curves of the kinetic
  Hamiltonian vector field are geodesics with velocity the sharp of the momentum.
* `kineticHamiltonian_eq_of_isMIntegralCurveOn`: the kinetic Hamiltonian is conserved.
* `IsLeviCivitaConnection.proj_flowOf_kineticHamiltonian` and
  `IsLeviCivitaConnection.mem_flowDomain_kineticHamiltonian_iff`: the kinetic Hamiltonian flow
  through a covector projects to the maximal geodesic, and is defined as long as it is.

In the namespace `TauCeti`:

* `TauCeti.hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray`: for a Riemannian metric it is
  the geodesic spray.
* `TauCeti.isMIntegralCurve_curveVelocityLift_hamiltonianVectorField_iff`: a `C²` curve is a
  geodesic exactly when its velocity lift is an integral curve of the Lagrangian vector field.
* `TauCeti.mfderiv_legendreMap_geodesicSpray`: the Legendre map carries the geodesic spray to the
  cogeodesic field.
* `TauCeti.isMIntegralCurve_legendreMap_comp_curveVelocityLift_iff`: a `C²` curve is a geodesic
  exactly when the Legendre transform of its velocity lift is an integral curve of the
  cogeodesic field.
* `TauCeti.isMIntegralCurveOn_legendreMap_comp_curveVelocityLiftWithin_iff`: the equivalence on
  parameter sets, including finite-lifetime geodesics.
* `TauCeti.isGeodesicCurveOn_proj_of_isMIntegralCurveOn_kineticEnergy`: kinetic Hamiltonian
  trajectories on parameter sets with unique derivatives project to geodesics there.
* `TauCeti.legendreMap_flowOf_geodesicSpray` and
  `TauCeti.mem_flowDomain_kineticEnergy_legendreMap_iff`: conjugacy of the maximal flows and
  identification of their time domains with the maximal geodesic interval.
* `TauCeti.flowOf_kineticEnergy`, `TauCeti.proj_flowOf_kineticEnergy` and
  `TauCeti.mem_flowDomain_kineticEnergy_iff`: the kinetic Hamiltonian flow through an arbitrary
  covector `p`, read through the maximal geodesic with initial velocity the Riesz dual of `p`.

## References

* R. Abraham, J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Benjamin/Cummings, 1978,
  Section 3.7 (the geodesic spray as the Lagrangian vector field of the kinetic energy).
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Section 7.5.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### Chart formulas -/

section Chart

variable (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))

/-- **The Legendre map of a mechanical Lagrangian in a chart.** Read in the preferred charts at
`z` and at its Legendre transform, it is `(q, u) ↦ (q, G(q) u)`, for the chart metric `G` of
`g` at `z.proj`. -/
private theorem writtenInExtChartAt_legendreMap_mechanicalLagrangian (V : M → ℝ)
    (z : TangentBundle I M) {w : E × E} (hw : w ∈ (extChartAt I.tangent z).target) :
    writtenInExtChartAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z
        (legendreMap (mechanicalLagrangian g V)) w =
      (w.1, g.chartMetric z.proj w.1 w.2) := by
  have hw1 := fst_mem_extChartAt_target z hw
  have hb := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hw1
  rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply,
    extChartAt_symm_apply_of_mem_baseSet z hb w.2, CotangentBundle.extChartAt_apply,
    legendreMap_mechanicalLagrangian_snd g.apply_comm V, proj_legendreMap,
    proj_legendreMap]
  refine Prod.ext ((extChartAt I z.proj).right_inv hw1) (ContinuousLinearMap.ext fun u ↦ ?_)
  rw [g.chartMetric_apply hw1, ContinuousLinearMap.comp_apply, Trivialization.symmL_apply _ hb]

/-- **The energy of the kinetic Lagrangian in a chart** is `(q, u) ↦ ½ G(q)(u, u)`. -/
private theorem writtenInExtChartAt_lagrangianEnergy_mechanicalLagrangian_zero
    (z : TangentBundle I M)
    {w : E × E} (hw : w ∈ (extChartAt I.tangent z).target) :
    writtenInExtChartAt I.tangent 𝓘(ℝ) z (lagrangianEnergy (mechanicalLagrangian g 0)) w =
      2⁻¹ * g.chartMetric z.proj w.1 w.2 w.2 := by
  rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq, extChartAt_symm_apply_of_mem_baseSet z
      (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet
        (fst_mem_extChartAt_target z hw)) w.2,
    lagrangianEnergy_mechanicalLagrangian,
    g.chartMetric_apply (fst_mem_extChartAt_target z hw), Pi.zero_apply, add_zero]

/-- The derivative of the Legendre map of a mechanical Lagrangian at `(x, u)`, read in charts:
`(a, b) ↦ (a, G b + DG(a) u)` with `G` the chart metric at the chart image of `x`, `DG` its
derivative and `u` the tangent coordinate. -/
private def legendreChartDeriv (x : M) (u : E) : E × E →L[ℝ] E × (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.fst ℝ E E).prod
    ((g.chartMetric x (extChartAt I x x)).comp (ContinuousLinearMap.snd ℝ E E) +
      ((fderivWithin ℝ (g.chartMetric x) (extChartAt I x).target
        (extChartAt I x x)).comp (ContinuousLinearMap.fst ℝ E E)).flip u)

/-- The derivative of the energy of the kinetic Lagrangian at `(x, u)`, read in charts:
`(a, b) ↦ ½ (G(u, b) + G(b, u) + DG(a)(u, u))`. -/
private def energyChartDeriv (x : M) (u : E) : E × E →L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • ((g.chartMetric x (extChartAt I x x) u).comp
      (ContinuousLinearMap.snd ℝ E E) +
    ((g.chartMetric x (extChartAt I x x)).comp (ContinuousLinearMap.snd ℝ E E) +
      ((fderivWithin ℝ (g.chartMetric x) (extChartAt I x).target
        (extChartAt I x x)).comp (ContinuousLinearMap.fst ℝ E E)).flip
          u).flip u)

@[simp]
private theorem legendreChartDeriv_apply (x : M) (u : E) (w : E × E) :
    legendreChartDeriv g x u w =
      (w.1, g.chartMetric x (extChartAt I x x) w.2 +
        fderivWithin ℝ (g.chartMetric x) (extChartAt I x).target
          (extChartAt I x x) w.1 u) := by
  simp only [legendreChartDeriv, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

@[simp]
private theorem energyChartDeriv_apply (x : M) (u : E) (w : E × E) :
    energyChartDeriv g x u w =
      2⁻¹ * (g.chartMetric x (extChartAt I x x) u w.2 +
        (g.chartMetric x (extChartAt I x x) w.2 u +
          fderivWithin ℝ (g.chartMetric x) (extChartAt I x).target
            (extChartAt I x x) w.1 u u)) := by
  simp only [energyChartDeriv, smul_apply, smul_eq_mul, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

/-- The Legendre map of the kinetic Lagrangian has derivative `legendreChartDeriv` in charts. -/
private theorem hasMFDerivAt_legendreMap_mechanicalLagrangian_zero (z : TangentBundle I M) :
    HasMFDerivAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap (mechanicalLagrangian g 0)) z
      (legendreChartDeriv g z.proj z.snd) := by
  -- On the chart target the chart expression is `(q, u) ↦ (q, G(q) u)`.
  have hΦ := HasFDerivWithinAt.fst_prodMk_clm_apply_snd (E := E) (F := E)
    (p := ((extChartAt I z.proj z.proj : E), (z.snd : E)))
    ((g.contDiffOn_chartMetric z.proj _ (mem_extChartAt_target z.proj)).differentiableWithinAt
      (by simp)).hasFDerivWithinAt (fun _ ↦ fst_mem_extChartAt_target z)
  exact Manifold.hasMFDerivAt_of_hasFDerivWithinAt_extChartAt_target
    (TangentBundle.extChartAt_self z)
    (contMDiff_legendreMap (m := 0) g.contMDiff_mechanicalLagrangian_zero (by simp) z).continuousAt
    hΦ fun _ hw ↦ writtenInExtChartAt_legendreMap_mechanicalLagrangian g 0 z hw

/-- The energy of the kinetic Lagrangian has derivative `energyChartDeriv` in charts. -/
private theorem hasMFDerivAt_lagrangianEnergy_mechanicalLagrangian_zero (z : TangentBundle I M) :
    HasMFDerivAt I.tangent 𝓘(ℝ) (lagrangianEnergy (mechanicalLagrangian g 0)) z
      (energyChartDeriv g z.proj z.snd) := by
  -- On the chart target the chart expression is `(q, u) ↦ ½ G(q)(u, u)`.
  have hΦ := (HasFDerivWithinAt.comp_fst_clm_apply_snd_self (E := E) (F := E)
    (p := ((extChartAt I z.proj z.proj : E), (z.snd : E)))
    ((g.contDiffOn_chartMetric z.proj _ (mem_extChartAt_target z.proj)).differentiableWithinAt
      (by simp)).hasFDerivWithinAt (fun _ ↦ fst_mem_extChartAt_target z)).const_smul
    (2⁻¹ : ℝ)
  refine Manifold.hasMFDerivAt_of_hasFDerivWithinAt_extChartAt_target
    (TangentBundle.extChartAt_self z)
    (contMDiff_lagrangianEnergy (m := 0)
      g.contMDiff_mechanicalLagrangian_zero (by norm_num) z).continuousAt hΦ fun w hw ↦ ?_
  rw [writtenInExtChartAt_lagrangianEnergy_mechanicalLagrangian_zero g z hw, Pi.smul_apply,
    smul_eq_mul]

end Chart

/-! ### The Lagrangian vector field of a kinetic Lagrangian -/

namespace Manifold.ContMDiffNondegenerateMetric

variable [FiniteDimensional ℝ E] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

open Module in
/-- **The spray of the Levi-Civita connection solves the Lagrangian equation of the kinetic
energy.** For the kinetic Lagrangian `L(v) = ½ g(v, v)` of a nondegenerate metric `g` and a
Levi-Civita connection of `g`, the vector `(v, -Γ_x(v, v))` at a tangent vector `v` at `x`, read in
the chart of `TM` at `v` with `Γ` the Christoffel map in the trivialization at `x`, satisfies
`ω_L((v, -Γ_x(v, v)), Y) = dE_L(Y)` for the Cartan two-form `ω_L` and the energy `E_L`. -/
theorem IsLeviCivitaConnection.eval₂_cartanTwoForm_mechanicalLagrangian_zero
    (hcov : g.IsLeviCivitaConnection cov)
    {ι : Type*} [Fintype ι] (basis : Basis ι ℝ E) (z : TangentBundle I M)
    (Y : TangentSpace I.tangent z) :
    SmoothBundleForm.eval₂
      (cartanTwoForm (mechanicalLagrangian g 0) g.contMDiff_mechanicalLagrangian_zero) z
        ((z.snd, -christoffelMap basis (cov.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) z.proj).baseSet)) z.proj z.snd z.snd) :
          TangentSpace I.tangent z) Y =
      mvfderiv I.tangent (lagrangianEnergy (mechanicalLagrangian g 0)) z Y := by
  obtain ⟨a, b⟩ := Y
  -- Abbreviations for the chart data at the base point `x`: the chart metric `G` at the chart
  -- image of `x`, its derivative `DG`, the fibre coordinate `u` and the Christoffel map `Γ`.
  let x := z.proj
  let u : E := z.snd
  let G : E →L[ℝ] E →L[ℝ] ℝ := g.chartMetric x (extChartAt I x x)
  let DG := fderivWithin ℝ (g.chartMetric x) (extChartAt I x).target (extChartAt I x x)
  let Γ := christoffelMap basis (cov.isCovariantDerivativeOn
    (s := (trivializationAt E (TangentSpace I) x).baseSet)) x
  -- Evaluate the chart derivatives of the Legendre map and of the energy.
  have hX : mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap (mechanicalLagrangian g 0)) z
      ((z.snd, -Γ z.snd z.snd) : TangentSpace I.tangent z) =
      ((u, G (-Γ u u) + DG u u) : E × (E →L[ℝ] ℝ)) := by
    rw [(hasMFDerivAt_legendreMap_mechanicalLagrangian_zero g z).mfderiv]
    exact legendreChartDeriv_apply g z.proj z.snd _
  have hY : mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap (mechanicalLagrangian g 0)) z
      ((a, b) : TangentSpace I.tangent z) = ((a, G b + DG a u) : E × (E →L[ℝ] ℝ)) := by
    rw [(hasMFDerivAt_legendreMap_mechanicalLagrangian_zero g z).mfderiv]
    exact legendreChartDeriv_apply g z.proj z.snd _
  have hE : mvfderiv I.tangent (lagrangianEnergy (mechanicalLagrangian g 0)) z
      ((a, b) : TangentSpace I.tangent z) = 2⁻¹ * (G u b + (G b u + DG a u u)) := by
    refine ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ z _).trans
      (NormedSpace.fromTangentSpace_apply _ _)).trans ?_
    rw [(hasMFDerivAt_lagrangianEnergy_mechanicalLagrangian_zero g z).mfderiv]
    exact energyChartDeriv_apply g z.proj z.snd (a, b)
  -- `ω_L = FL^* ω`, and `ω` is the linear cotangent form in the chart at `FL(z)`.
  have h := SmoothForm.eval₂_mpullback (legendreMap (mechanicalLagrangian g 0))
    (contMDiff_legendreMap g.contMDiff_mechanicalLagrangian_zero (by simp))
    (CotangentBundle.symplecticForm I M) z
    ((z.snd, -Γ z.snd z.snd) : TangentSpace I.tangent z) ((a, b) : TangentSpace I.tangent z)
  rw [mpullback_legendreMap_symplecticForm g.contMDiff_mechanicalLagrangian_zero,
    CotangentBundle.eval₂_symplecticForm, hX, hY] at h
  rw [h, hE, strongDualCotangentSymplecticForm_apply]
  dsimp only
  -- Metric compatibility in coordinates, and the symmetries of `G` and of `Γ`.
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hc (p q r : E) : DG p q r = G (Γ q p) r + G q (Γ r p) :=
    hcov.isMetricCompatible.fderivWithin_chartMetric_apply basis (by simp) hx p q r
  have hsymm (p q : E) : G p q = G q p :=
    (g.isSymm_chartMetric (mem_extChartAt_target x)).eq p q
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hΓ (p q : E) : Γ p q = Γ q p :=
    christoffelMap_comm ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      hcov.torsion) basis x hx p q
  rw [add_apply, add_apply, hc a u u, hc u u a, map_neg G,
    neg_apply (G (Γ u u)) a, hΓ a u, hsymm u b, hsymm u (Γ u a)]
  ring

open Module in
/-- **The Lagrangian vector field of the kinetic energy is the spray of the Levi-Civita
connection.** For the kinetic Lagrangian `L(v) = ½ g(v, v)` of a nondegenerate metric `g` on a
finite-dimensional manifold with boundaryless tangent bundle, the Hamiltonian vector field of the
energy for the Cartan two-form is, at a tangent vector `v` at `x` and in the chart of `TM` at `v`,
the vector `(v, -Γ_x(v, v))`, where `Γ` is the Christoffel map of a Levi-Civita connection of `g`
in the trivialization at `x`. -/
theorem IsLeviCivitaConnection.hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero
    [BoundarylessManifold I.tangent (TangentBundle I M)] (hcov : g.IsLeviCivitaConnection cov)
    {ι : Type*} [Fintype ι] (basis : Basis ι ℝ E) (z : TangentBundle I M) :
    (cartanTwoForm (mechanicalLagrangian g 0)
      g.contMDiff_mechanicalLagrangian_zero).hamiltonianVectorField
        (lagrangianEnergy (mechanicalLagrangian g 0)) z =
      ((z.snd, -christoffelMap basis (cov.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) z.proj).baseSet)) z.proj z.snd z.snd) :
          TangentSpace I.tangent z) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hω := ((g.isHyperregularLagrangian_mechanicalLagrangian 0).isRegularLagrangian
    |>.isSymplectic_cartanTwoForm g.contMDiff_mechanicalLagrangian_zero).isNondegenerate
  exact congrFun (hω.isHamiltonianVectorField_iff_eq.1
    (SmoothTwoForm.isHamiltonianVectorField_iff.2
      (hcov.eval₂_cartanTwoForm_mechanicalLagrangian_zero basis))).symm z

variable (g) in
/-- **The Lagrangian vector field of the kinetic energy in chart Christoffel symbols.** For the
kinetic Lagrangian `L(v) = ½ g(v, v)` of a nondegenerate metric `g` on a finite-dimensional
boundaryless manifold, of any signature, the Hamiltonian vector field of the energy for the Cartan
two-form is, at a tangent vector `v` at `x` and in the chart of `TM` at `v`, the vector
`(v, -Γ(v, v))`, where `Γ` is the Christoffel symbol of the second kind of the chart metric at the
chart image of `x`. -/
theorem hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero [I.Boundaryless]
    (z : TangentBundle I M) :
    (cartanTwoForm (mechanicalLagrangian g 0)
      g.contMDiff_mechanicalLagrangian_zero).hamiltonianVectorField
        (lagrangianEnergy (mechanicalLagrangian g 0)) z =
      ((z.snd, -christoffelSecondKind (g.chartMetric z.proj) (extChartAt I z.proj z.proj)
        z.snd z.snd) : TangentSpace I.tangent z) := by
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  rw [hcov.hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero
      (Module.finBasis ℝ E) z]
  have h := hcov.christoffelMap_apply_eq_christoffelSecondKind (Module.finBasis ℝ E)
    (by simp) (mem_extChartAt_source z.proj) (by simp [I.range_eq_univ]) z.snd z.snd
  exact congrArg (fun w : E ↦ ((z.snd, -w) : TangentSpace I.tangent z)) h

/-! ### The geodesic spray and the kinetic Hamiltonian -/

section Spray

variable [BoundarylessManifold I.tangent (TangentBundle I M)]

/-- **The geodesic spray is the Lagrangian vector field of the kinetic energy**, for a nondegenerate
metric of any signature: for the Lagrangian `½ g(v, v)`, the Hamiltonian vector field of the energy
for the Cartan two-form is the geodesic spray of a Levi-Civita connection of `g`. -/
theorem IsLeviCivitaConnection.hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray
    (hcov : g.IsLeviCivitaConnection cov) :
    (cartanTwoForm (mechanicalLagrangian g 0)
      g.contMDiff_mechanicalLagrangian_zero).hamiltonianVectorField
        (lagrangianEnergy (mechanicalLagrangian g 0)) = cov.geodesicSpray := by
  funext z
  rw [hcov.hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero
      (Module.finBasis ℝ E) z, CovariantDerivative.geodesicSpray_apply]
  -- The two sides differ only in the smoothness instances through which the Christoffel map is
  -- elaborated.
  rfl

/-- **The Legendre map carries the geodesic spray to the kinetic Hamiltonian vector field**, for a
nondegenerate metric of any signature. -/
theorem IsLeviCivitaConnection.mfderiv_legendreMap_geodesicSpray
    (hcov : g.IsLeviCivitaConnection cov) (z : TangentBundle I M) :
    mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap (mechanicalLagrangian g 0)) z
        (cov.geodesicSpray z) =
      (CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian
        (legendreMap (mechanicalLagrangian g 0) z) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := g.isHyperregularLagrangian_mechanicalLagrangian 0
  rw [← h.hamiltonian_eq_kineticHamiltonian g,
    ← hcov.hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray]
  exact h.mfderiv_legendreMap_hamiltonianVectorField g.contMDiff_mechanicalLagrangian_zero z

/-- On any parameter set, the Legendre map identifies integral curves of the geodesic spray with
integral curves of the kinetic Hamiltonian vector field. -/
theorem IsLeviCivitaConnection.isMIntegralCurveOn_legendreMap_comp_iff_geodesicSpray
    (hcov : g.IsLeviCivitaConnection cov) {γ : ℝ → TangentBundle I M} {s : Set ℝ} :
    IsMIntegralCurveOn (legendreMap (mechanicalLagrangian g 0) ∘ γ)
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian) s ↔
      IsMIntegralCurveOn γ cov.geodesicSpray s := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := g.isHyperregularLagrangian_mechanicalLagrangian 0
  rw [← h.hamiltonian_eq_kineticHamiltonian g,
    ← hcov.hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray]
  exact h.isMIntegralCurveOn_legendreMap_comp_iff g.contMDiff_mechanicalLagrangian_zero

/-- A `C²` curve `γ` is a geodesic of a Levi-Civita connection of `g` on a parameter set with unique
derivatives exactly when `t ↦ g(γ'(t), ·)` is an integral curve of the kinetic Hamiltonian vector
field there. -/
theorem IsLeviCivitaConnection.isMIntegralCurveOn_legendreMap_comp_curveVelocityLiftWithin_iff
    (hcov : g.IsLeviCivitaConnection cov) {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ) I 2 γ s) :
    IsMIntegralCurveOn (legendreMap (mechanicalLagrangian g 0) ∘ curveVelocityLiftWithin I γ s)
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian) s ↔
      cov.IsGeodesicOn γ s := by
  rw [hcov.isMIntegralCurveOn_legendreMap_comp_iff_geodesicSpray]
  exact cov.isMIntegralCurveOn_curveVelocityLiftWithin_iff hs hγ

/-- An integral curve of the kinetic Hamiltonian vector field is the Legendre transform of the
velocity lift of its projection, at every parameter at which the parameter set has unique
derivatives. -/
theorem eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn_kineticHamiltonian
    {δ : ℝ → CotangentBundle I M} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hδ : IsMIntegralCurveOn δ
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian) s)
    (ht : t ∈ s) :
    δ t = legendreMap (mechanicalLagrangian g 0)
      (curveVelocityLiftWithin I (fun r ↦ (δ r).proj) s t) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := g.isHyperregularLagrangian_mechanicalLagrangian 0
  rw [← h.hamiltonian_eq_kineticHamiltonian g] at hδ
  exact h.eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn
    g.contMDiff_mechanicalLagrangian_zero hs hδ ht

/-- **The first Hamilton equation `x' = ξ^♯`** of the kinetic Hamiltonian `½ g⁻¹(ξ, ξ)`: the
projection of an integral curve has velocity the sharp of its momentum. -/
theorem curveVelocityWithin_proj_eq_sharp_of_isMIntegralCurveOn_kineticHamiltonian
    {δ : ℝ → CotangentBundle I M} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hδ : IsMIntegralCurveOn δ
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian) s)
    (ht : t ∈ s) :
    curveVelocityWithin I (fun r ↦ (δ r).proj) s t = g.sharp (δ t).proj (δ t).snd := by
  have h := eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn_kineticHamiltonian hs hδ ht
  rw [← g.legendreMap_mechanicalLagrangian_sharp 0 (δ t), curveVelocityLiftWithin_apply] at h
  exact eq_of_heq (TotalSpace.ext_iff.1
    ((g.isHyperregularLagrangian_mechanicalLagrangian 0).bijective_legendreMap.1 h)).2.symm

/-- Every integral curve of the kinetic Hamiltonian vector field on a parameter set with unique
derivatives projects to a geodesic there; the integral-curve equation supplies the projection's
`C²` regularity. -/
theorem IsLeviCivitaConnection.isGeodesicOn_proj_of_isMIntegralCurveOn_kineticHamiltonian
    (hcov : g.IsLeviCivitaConnection cov) {δ : ℝ → CotangentBundle I M} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hδ : IsMIntegralCurveOn δ
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian) s) :
    cov.IsGeodesicOn (fun t ↦ (δ t).proj) s := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hL := g.contMDiff_mechanicalLagrangian_zero
  have hreg := (g.isHyperregularLagrangian_mechanicalLagrangian 0).isRegularLagrangian
  -- `δ` is the Legendre transform of the velocity lift of its projection, which therefore is an
  -- integral curve of the geodesic spray.
  have hγ : IsMIntegralCurveOn (curveVelocityLiftWithin I (fun r ↦ (δ r).proj) s)
      cov.geodesicSpray s :=
    hcov.isMIntegralCurveOn_legendreMap_comp_iff_geodesicSpray.1 <| hδ.congr fun t ht ↦
      (eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn_kineticHamiltonian (hs t ht)
        hδ ht).symm
  -- The spray is smooth, being the Hamiltonian vector field of a smooth energy.
  have hspray := (hreg.isSymplectic_cartanTwoForm hL).isNondegenerate
    |>.contMDiff_hamiltonianVectorField (n := 0) (by simp)
      ((contMDiff_lagrangianEnergy (m := 1) hL (by norm_num)).of_le (by simp))
  rw [hcov.hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray] at hspray
  simpa only [curveVelocityLiftWithin_proj] using
    cov.isGeodesicOn_proj_of_continuousAt_geodesicSpray hs hγ
      fun _ _ ↦ hspray.continuous.continuousAt

/-- **Bicharacteristics of a metric are geodesics.** On a parameter set with unique derivatives, a
curve `t ↦ (x(t), ξ(t))` in `T*M` is an integral curve of the Hamiltonian vector field of
`½ g⁻¹(ξ, ξ)` exactly when `x` is a geodesic of a Levi-Civita connection of `g` with velocity
`x' = ξ^♯`. The metric `g` may have any signature. -/
theorem IsLeviCivitaConnection.isMIntegralCurveOn_kineticHamiltonian_iff
    (hcov : g.IsLeviCivitaConnection cov) {δ : ℝ → CotangentBundle I M} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) :
    IsMIntegralCurveOn δ
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian) s ↔
      cov.IsGeodesicOn (fun t ↦ (δ t).proj) s ∧
        ∀ t ∈ s, curveVelocityWithin I (fun r ↦ (δ r).proj) s t =
          g.sharp (δ t).proj (δ t).snd := by
  refine ⟨fun h ↦ ⟨hcov.isGeodesicOn_proj_of_isMIntegralCurveOn_kineticHamiltonian hs h,
    fun t ht ↦ curveVelocityWithin_proj_eq_sharp_of_isMIntegralCurveOn_kineticHamiltonian (hs t ht)
      h ht⟩, fun ⟨hγ, hv⟩ ↦ ?_⟩
  refine ((hcov.isMIntegralCurveOn_legendreMap_comp_curveVelocityLiftWithin_iff hs
    hγ.contMDiffOn).2 hγ).congr fun t ht ↦ ?_
  rw [Function.comp_apply, curveVelocityLiftWithin_apply, hv t ht]
  exact (g.legendreMap_mechanicalLagrangian_sharp 0 (δ t)).symm

/-- **Conservation of the kinetic Hamiltonian**: `½ g⁻¹(ξ, ξ)` is constant along each integral curve
of its Hamiltonian vector field, on a preconnected parameter set. -/
theorem kineticHamiltonian_eq_of_isMIntegralCurveOn {δ : ℝ → CotangentBundle I M} {s : Set ℝ}
    (hs : IsPreconnected s) (hδ : IsMIntegralCurveOn δ
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian) s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    g.kineticHamiltonian (δ t) = g.kineticHamiltonian (δ t₀) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hL := g.contMDiff_mechanicalLagrangian_zero
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have := ((g.isHyperregularLagrangian_mechanicalLagrangian 0).legendreDiffeomorph
    hL).boundarylessManifold (by simp)
  exact (CotangentBundle.isSymplectic_symplecticForm.isNondegenerate
    |>.isHamiltonianVectorField_hamiltonianVectorField g.kineticHamiltonian)
    |>.apply_eq_of_isMIntegralCurveOn hs hδ
      (fun _ _ ↦ g.contMDiff_kineticHamiltonian.mdifferentiable (by simp) _) ht₀ ht

section Flow

variable [T2Space M]

/-- The Legendre map conjugates the maximal geodesic-spray flow and the kinetic Hamiltonian flow of
a nondegenerate metric, including their initial-point junk values outside the common maximal
domain. -/
theorem IsLeviCivitaConnection.legendreMap_flowOf_geodesicSpray
    (hcov : g.IsLeviCivitaConnection cov) (t : ℝ) (z : TangentBundle I M) :
    legendreMap (mechanicalLagrangian g 0) (flowOf cov.geodesicSpray t z) =
      flowOf ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian) t
        (legendreMap (mechanicalLagrangian g 0) z) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := g.isHyperregularLagrangian_mechanicalLagrangian 0
  rw [← h.hamiltonian_eq_kineticHamiltonian g,
    ← hcov.hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray]
  exact h.legendreMap_flowOf_hamiltonianVectorField g.contMDiff_mechanicalLagrangian_zero t z

/-- The kinetic Hamiltonian flow through a covector `p` projects to the maximal geodesic with
initial velocity the sharp of `p`. -/
theorem IsLeviCivitaConnection.proj_flowOf_kineticHamiltonian
    (hcov : g.IsLeviCivitaConnection cov) (p : CotangentBundle I M) (t : ℝ) :
    (flowOf ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian) t
      p).proj = cov.maximalGeodesic p.proj (g.sharp p.proj p.snd) t := by
  conv_lhs => rw [← g.legendreMap_mechanicalLagrangian_sharp 0 p]
  rw [← hcov.legendreMap_flowOf_geodesicSpray, proj_legendreMap, flowOf_apply,
    CovariantDerivative.maximalGeodesic_def]

end Flow

/-- The kinetic Hamiltonian flow through the covector `g(v, ·)` at `p` is defined exactly on the
maximal interval of the geodesic with initial data `(p, v)`. -/
theorem IsLeviCivitaConnection.mem_flowDomain_kineticHamiltonian_legendreMap_iff
    (hcov : g.IsLeviCivitaConnection cov) (p : M) (v : TangentSpace I p) (t : ℝ) :
    (t, legendreMap (mechanicalLagrangian g 0) (TotalSpace.mk' E p v)) ∈ flowDomain
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian) ↔
      t ∈ cov.geodesicInterval p v := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := g.isHyperregularLagrangian_mechanicalLagrangian 0
  rw [← h.hamiltonian_eq_kineticHamiltonian g,
    h.mem_flowDomain_legendreMap_iff g.contMDiff_mechanicalLagrangian_zero,
    hcov.hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray, mem_flowDomain,
    CovariantDerivative.geodesicInterval_def]

/-- The kinetic Hamiltonian flow through a covector `p` is defined exactly on the maximal interval
of the geodesic with initial velocity the sharp of `p`. -/
theorem IsLeviCivitaConnection.mem_flowDomain_kineticHamiltonian_iff
    (hcov : g.IsLeviCivitaConnection cov) (p : CotangentBundle I M) (t : ℝ) :
    (t, p) ∈ flowDomain
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian) ↔
      t ∈ cov.geodesicInterval p.proj (g.sharp p.proj p.snd) := by
  conv_lhs => rw [← g.legendreMap_mechanicalLagrangian_sharp 0 p]
  exact hcov.mem_flowDomain_kineticHamiltonian_legendreMap_iff _ _ t

end Spray

end Manifold.ContMDiffNondegenerateMetric

/-! ### The geodesic spray and the cogeodesic flow of a Riemannian metric -/

section Riemannian

open _root_.TauCeti.Manifold CovariantDerivative

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section BoundarylessTangentBundle

variable [BoundarylessManifold I.tangent (TangentBundle I M)]

/-- **The geodesic spray is the Lagrangian vector field of the kinetic energy.** For the Lagrangian
`½ ‖v‖²` of a Riemannian metric, the Hamiltonian vector field of the energy for the Cartan two-form
is the geodesic spray. -/
@[simp]
theorem hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray :
    SmoothTwoForm.hamiltonianVectorField
      (cartanTwoForm _
        (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).contMDiff_mechanicalLagrangian_zero)
        (lagrangianEnergy
          (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0)) =
      (leviCivitaConnection I M).geodesicSpray :=
  (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
    I M).hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray

/-- **Geodesics are the motions of a free particle.** The velocity lift of a `C²` curve is an
integral curve of the Lagrangian vector field of `½ ‖v‖²` exactly when the curve is a geodesic. -/
theorem isMIntegralCurve_curveVelocityLift_hamiltonianVectorField_iff
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 2 γ) :
    IsMIntegralCurve (curveVelocityLift I γ)
        (SmoothTwoForm.hamiltonianVectorField
          (cartanTwoForm _ (ContMDiffNondegenerateMetric.contMDiff_mechanicalLagrangian_zero
            (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)))
          (lagrangianEnergy
            (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0))) ↔
      IsGeodesicCurve I γ := by
  rw [hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray]
  exact isMIntegralCurve_curveVelocityLift_iff hγ

/-- **The Legendre map carries the geodesic spray to the cogeodesic field.** For the Lagrangian
`½ ‖v‖²` of a Riemannian metric, the differential of the Legendre map `v ↦ ⟪v, ·⟫` sends the
geodesic spray to the Hamiltonian vector field of the kinetic energy `‖p‖² / 2` for the canonical
symplectic form of `T*M`. -/
theorem mfderiv_legendreMap_geodesicSpray
    (z : TangentBundle I M) :
    mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (legendreMap (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0))
        z ((leviCivitaConnection I M).geodesicSpray z) =
      (CotangentBundle.symplecticForm I M).hamiltonianVectorField
        (CotangentBundle.kineticEnergy I M)
        (legendreMap (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0)
          z) := by
  simpa only [kineticHamiltonian_ofRiemannianBundle] using
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I M).mfderiv_legendreMap_geodesicSpray z

/-- On any parameter set, the Legendre map identifies integral curves of the geodesic spray
with integral curves of the kinetic Hamiltonian vector field. -/
theorem isMIntegralCurveOn_legendreMap_comp_iff_geodesicSpray
    {γ : ℝ → TangentBundle I M} {s : Set ℝ} :
    IsMIntegralCurveOn
        (legendreMap
          (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0) ∘ γ)
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
          (CotangentBundle.kineticEnergy I M)) s ↔
      IsMIntegralCurveOn γ (leviCivitaConnection I M).geodesicSpray s := by
  simpa only [kineticHamiltonian_ofRiemannianBundle] using
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I M).isMIntegralCurveOn_legendreMap_comp_iff_geodesicSpray (γ := γ) (s := s)

/-- A `C²` curve is a geodesic on a parameter set with unique derivatives exactly when the
Legendre transform of its within-velocity lift is an integral curve of the kinetic Hamiltonian
vector field there. This includes finite-lifetime geodesics on incomplete manifolds. -/
theorem isMIntegralCurveOn_legendreMap_comp_curveVelocityLiftWithin_iff
    {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ) I 2 γ s) :
    IsMIntegralCurveOn
        (legendreMap
          (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0) ∘
            curveVelocityLiftWithin I γ s)
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
          (CotangentBundle.kineticEnergy I M)) s ↔
      IsGeodesicCurveOn I γ s := by
  rw [isMIntegralCurveOn_legendreMap_comp_iff_geodesicSpray]
  exact isMIntegralCurveOn_curveVelocityLiftWithin_iff hs hγ

/-- **The geodesic flow is the cogeodesic flow.** A `C²` curve `γ` in a Riemannian manifold is a
geodesic exactly when the Legendre transform `t ↦ ⟪γ'(t), ·⟫` of its velocity is an integral curve
of the Hamiltonian vector field of the kinetic energy `‖p‖² / 2` on `T*M`. -/
theorem isMIntegralCurve_legendreMap_comp_curveVelocityLift_iff
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 2 γ) :
    IsMIntegralCurve
        (legendreMap
          (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0) ∘
            curveVelocityLift I γ)
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
          (CotangentBundle.kineticEnergy I M)) ↔
      IsGeodesicCurve I γ := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn, ← isGeodesicCurveOn_univ,
    ← curveVelocityLiftWithin_univ]
  exact isMIntegralCurveOn_legendreMap_comp_curveVelocityLiftWithin_iff uniqueDiffOn_univ
    (contMDiffOn_univ.2 hγ)

/-- A kinetic Hamiltonian trajectory is the Legendre transform of the within-velocity lift of
its projection, at every parameter at which the parameter set has unique derivatives. -/
theorem eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn_kineticEnergy
    {δ : ℝ → CotangentBundle I M} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hδ : IsMIntegralCurveOn δ ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
      (CotangentBundle.kineticEnergy I M)) s) (ht : t ∈ s) :
    δ t = legendreMap
      (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0)
        (curveVelocityLiftWithin I (fun r ↦ (δ r).proj) s t) := by
  rw [← kineticHamiltonian_ofRiemannianBundle] at hδ
  open ContMDiffNondegenerateMetric in
  exact eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn_kineticHamiltonian hs hδ ht

variable [T2Space M]

/-- The Legendre map conjugates the maximal geodesic-spray flow and the kinetic Hamiltonian
flow, including their initial-point junk values outside the common maximal domain. -/
theorem legendreMap_flowOf_geodesicSpray (t : ℝ) (z : TangentBundle I M) :
    legendreMap
        (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0)
        (flowOf (leviCivitaConnection I M).geodesicSpray t z) =
      flowOf ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
        (CotangentBundle.kineticEnergy I M)) t
        (legendreMap
          (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0) z) := by
  simpa only [kineticHamiltonian_ofRiemannianBundle] using
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I M).legendreMap_flowOf_geodesicSpray t z

/-- The kinetic Hamiltonian flow is the Legendre transform of the geodesic-spray flow through the
Riesz dual of the initial covector. -/
theorem flowOf_kineticEnergy (t : ℝ) (p : CotangentBundle I M) :
    flowOf ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
        (CotangentBundle.kineticEnergy I M)) t p =
      legendreMap (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0)
        (flowOf (leviCivitaConnection I M).geodesicSpray t
          (TotalSpace.mk' E p.proj (Riemannian.Tensor.rieszDual (I := I) p.proj p.snd))) := by
  rw [legendreMap_flowOf_geodesicSpray,
    legendreMap_mechanicalLagrangian_ofRiemannianBundle_rieszDual]

/-- Projecting the kinetic Hamiltonian flow with initial covector `g(v, ·)` gives the maximal
geodesic with initial data `(p, v)`. -/
theorem proj_flowOf_kineticEnergy_legendreMap
    (p : M) (v : TangentSpace I p) (t : ℝ) :
    (flowOf ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
      (CotangentBundle.kineticEnergy I M)) t
      (legendreMap
        (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0)
          (TotalSpace.mk' E p v))).proj = maximalGeodesic I M p v t := by
  rw [← legendreMap_flowOf_geodesicSpray, proj_legendreMap, flowOf_apply, maximalGeodesic_def]

/-- Projecting the kinetic Hamiltonian flow with initial covector `p` gives the maximal geodesic
whose initial velocity is the Riesz dual of `p`. -/
theorem proj_flowOf_kineticEnergy (p : CotangentBundle I M) (t : ℝ) :
    (flowOf ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
      (CotangentBundle.kineticEnergy I M)) t p).proj =
      maximalGeodesic I M p.proj (Riemannian.Tensor.rieszDual (I := I) p.proj p.snd) t := by
  conv_lhs => rw [← legendreMap_mechanicalLagrangian_ofRiemannianBundle_rieszDual 0 p]
  exact proj_flowOf_kineticEnergy_legendreMap _ _ t

end BoundarylessTangentBundle

section Boundaryless

variable [I.Boundaryless]

/-- Every integral curve of the kinetic Hamiltonian vector field on a parameter set with unique
derivatives projects to a geodesic there; the integral-curve equation supplies the projection's
`C²` regularity. -/
theorem isGeodesicCurveOn_proj_of_isMIntegralCurveOn_kineticEnergy
    {δ : ℝ → CotangentBundle I M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hδ : IsMIntegralCurveOn δ ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
      (CotangentBundle.kineticEnergy I M)) s) :
    IsGeodesicCurveOn I (fun t ↦ (δ t).proj) s := by
  rw [← kineticHamiltonian_ofRiemannianBundle] at hδ
  exact isGeodesicCurveOn_iff_isGeodesicOn.2
    ((ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I M).isGeodesicOn_proj_of_isMIntegralCurveOn_kineticHamiltonian hs hδ)

/-- The kinetic Hamiltonian flow through the Legendre transform of `(p, v)` has exactly the
maximal geodesic interval of `(p, v)` as its time domain. -/
theorem mem_flowDomain_kineticEnergy_legendreMap_iff
    (p : M) (v : TangentSpace I p) (t : ℝ) :
    (t, legendreMap
      (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0)
        (TotalSpace.mk' E p v)) ∈
      flowDomain ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
        (CotangentBundle.kineticEnergy I M)) ↔ t ∈ geodesicInterval I M p v := by
  rw [← kineticHamiltonian_ofRiemannianBundle,
    geodesicInterval_eq_geodesicInterval_leviCivitaConnection]
  exact (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
    I M).mem_flowDomain_kineticHamiltonian_legendreMap_iff p v t

/-- The kinetic Hamiltonian flow through a covector `p` has exactly the maximal geodesic interval
of the Riesz dual of `p` as its time domain. -/
theorem mem_flowDomain_kineticEnergy_iff (p : CotangentBundle I M) (t : ℝ) :
    (t, p) ∈ flowDomain ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
        (CotangentBundle.kineticEnergy I M)) ↔
      t ∈ geodesicInterval I M p.proj (Riemannian.Tensor.rieszDual (I := I) p.proj p.snd) := by
  conv_lhs => rw [← legendreMap_mechanicalLagrangian_ofRiemannianBundle_rieszDual 0 p]
  exact mem_flowDomain_kineticEnergy_legendreMap_iff _ _ t

end Boundaryless

end Riemannian

end TauCeti
