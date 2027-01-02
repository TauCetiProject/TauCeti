/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod

/-!
# Curvature on quotients of Riemannian products

A free, properly discontinuous smooth action on a Riemannian product preserving the
product metric gives a locally isometric quotient. The range of scalar curvature on this
quotient is the set of sums of values of the two scalar curvatures, and the quotient
has positive scalar curvature exactly when every such sum is positive. The sectional
curvature of the projection of every mixed plane is zero.

This applies to diagonal actions, for example the antipodal and conjugation action in
a Dold manifold, without requiring the action on either factor to be free. The argument
only uses invariance of the product metric, allowing even isometries interchanging factors.
-/

public section

open Bundle CovariantDerivative
open TauCeti.Manifold (tangentSpaceProdEquiv)
open scoped ContDiff Manifold

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace K N] [IsManifold J ∞ N]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  (h : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))

/-- The two factor directions have zero sectional curvature for the product metric. -/
theorem sectionalCurvature_prodTangentSpace_mixed (p : M × N)
    (u : TangentSpace I p.1) (v : TangentSpace J p.2) :
    letI : RiemannianBundle (fun x : M × N ↦ TangentSpace (I.prod J) x) :=
      ⟨(g.prodTangentSpace h).toRiemannianMetric⟩
    (CovariantDerivative.leviCivitaConnection (I.prod J) (M × N)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (I.prod J)) p
      ((tangentSpaceProdEquiv p).symm (u, 0)) ((tangentSpaceProdEquiv p).symm (0, v)) = 0 := by
  let : RiemannianBundle (fun x : M × N ↦ TangentSpace (I.prod J) x) :=
    ⟨(g.prodTangentSpace h).toRiemannianMetric⟩
  rw [sectionalCurvature_apply, ← riemannCurvatureTensor_apply,
    riemannCurvatureTensor_prodTangentSpace]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  simp

variable {Γ : Type*} [Group Γ] [MulAction Γ (M × N)] [ContMDiffConstSMul (I.prod J) ∞ Γ (M × N)]
  [ProperlyDiscontinuousSMul Γ (M × N)] [IsCancelSMul Γ (M × N)]
  (hΓ : ∀ (a : Γ) (p : M × N) (u v : TangentSpace (I.prod J) p),
    (g.prodTangentSpace h).inner (a • p) (mfderiv (I.prod J) (I.prod J) (a • ·) p u)
      (mfderiv (I.prod J) (I.prod J) (a • ·) p v) = (g.prodTangentSpace h).inner p u v)

/-- All sums of factor scalar curvatures occur on the quotient and exhaust the range. -/
theorem range_scalarCurvature_quotient_prodTangentSpace :
    let _ : ContinuousConstSMul Γ (M × N) :=
      ContMDiffConstSMul.continuousConstSMul (I := I.prod J) ∞
    let _ : LocallyCompactSpace (M × N) := by
      have := (I.prod J).locallyCompactSpace
      exact ChartedSpace.locallyCompactSpace (ModelProd H K) (M × N)
    Set.range ((g.prodTangentSpace h).quotient hΓ).scalarCurvature =
      Set.image2 (· + ·) (Set.range g.scalarCurvature) (Set.range h.scalarCurvature) := by
  intro hcont hlc
  ext r
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := Quotient.mk_surjective p
    rw [scalarCurvature_quotient, scalarCurvature_prodTangentSpace]
    exact ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨Quotient.mk _ (x, y), by rw [scalarCurvature_quotient, scalarCurvature_prodTangentSpace]⟩

/-- The descended metric has positive scalar curvature if and only if the two summands
add to a positive number for every pair of points. -/
theorem hasPositiveScalarCurvature_quotient_prodTangentSpace_iff :
    let _ : ContinuousConstSMul Γ (M × N) :=
      ContMDiffConstSMul.continuousConstSMul (I := I.prod J) ∞
    let _ : LocallyCompactSpace (M × N) := by
      have := (I.prod J).locallyCompactSpace
      exact ChartedSpace.locallyCompactSpace (ModelProd H K) (M × N)
    ((g.prodTangentSpace h).quotient hΓ).HasPositiveScalarCurvature ↔
      ∀ x y, 0 < g.scalarCurvature x + h.scalarCurvature y := by
  intro hcont hlc
  rw [hasPositiveScalarCurvature_quotient_iff, hasPositiveScalarCurvature_iff]
  simp only [Prod.forall, scalarCurvature_prodTangentSpace]

/-- Every mixed plane projects to a plane of zero sectional curvature in the quotient. -/
theorem sectionalCurvature_quotient_prodTangentSpace_mixed (p : M × N)
    (u : TangentSpace I p.1) (v : TangentSpace J p.2) :
    let _ : ContinuousConstSMul Γ (M × N) :=
      ContMDiffConstSMul.continuousConstSMul (I := I.prod J) ∞
    let _ : LocallyCompactSpace (M × N) := by
      have := (I.prod J).locallyCompactSpace
      exact ChartedSpace.locallyCompactSpace (ModelProd H K) (M × N)
    letI : RiemannianBundle (fun x : MulAction.orbitRel.Quotient Γ (M × N) ↦
        TangentSpace (I.prod J) x) := ⟨((g.prodTangentSpace h).quotient hΓ).toRiemannianMetric⟩
    let proj := Quotient.mk (MulAction.orbitRel Γ (M × N))
    (CovariantDerivative.leviCivitaConnection (I.prod J)
      (MulAction.orbitRel.Quotient Γ (M × N))).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (I.prod J)) (proj p)
      (mfderiv (I.prod J) (I.prod J) proj p ((tangentSpaceProdEquiv p).symm (u, 0)))
      (mfderiv (I.prod J) (I.prod J) proj p ((tangentSpaceProdEquiv p).symm (0, v))) = 0 := by
  let : RiemannianBundle (fun x : M × N ↦ TangentSpace (I.prod J) x) :=
    ⟨(g.prodTangentSpace h).toRiemannianMetric⟩
  intro hcont hlc
  let : RiemannianBundle (fun x : MulAction.orbitRel.Quotient Γ (M × N) ↦
      TangentSpace (I.prod J) x) := ⟨((g.prodTangentSpace h).quotient hΓ).toRiemannianMetric⟩
  have hπ := (g.prodTangentSpace h).isLocalRiemannianIsometry_quotient hΓ
  exact (hπ.sectionalCurvature_mfderiv p _ _).trans
    (sectionalCurvature_prodTangentSpace_mixed g h p u v)

end Bundle.ContMDiffRiemannianMetric

end
