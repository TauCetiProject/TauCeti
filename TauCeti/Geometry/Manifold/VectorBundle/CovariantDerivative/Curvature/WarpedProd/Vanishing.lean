/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.WarpedProd

/-!
# Vanishing mixed curvature components of a warped product

For the metric `g_M + f² g_N`, curvature with two horizontal inputs annihilates vertical
vectors, and curvature with two vertical inputs annihilates horizontal vectors. These
identities remove the off-diagonal components when taking the Ricci contraction of the
warped-product curvature tensor. They do not assert that mixed sectional curvature vanishes.
They are deduced from the identities for nondegenerate metrics of any signature. Only the warped
metric is assumed smooth: the metrics of the factors inherit its smoothness, and there is a smooth
nowhere vanishing warping function
(`TauCeti.Manifold.IsWarpedProduct.exists_isLeviCivitaConnection_warpedProdTangentSpace`).

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press (1983), Chapter 7, Proposition 42.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  [IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
    (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  {f : M → ℝ}

variable [T2Space M] [T2Space N]

/-- Curvature with two vertical inputs annihilates horizontal vectors in a warped product. -/
theorem IsWarpedProduct.curvatureTensor_vertical_vertical_horizontal
    (h : IsWarpedProduct I J N f) (p : M × N)
    (u v : TangentSpace J p.2) (w : TangentSpace I p.1) :
    (leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p (0, u) (0, v) (w, 0) = 0 := by
  obtain ⟨_, _, _, _, _, -, hL⟩ := h.exists_isLeviCivitaConnection_warpedProdTangentSpace p
  have hR := hL.curvatureTensor_warpedProdTangentSpace_vertical_vertical_horizontal
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection I M)
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection J N) (by simp) p u v w
  simp only [tangentSpaceProdEquiv_symm_apply] at hR
  exact hR

/-- Curvature with two horizontal inputs annihilates vertical vectors in a warped product. -/
theorem IsWarpedProduct.curvatureTensor_horizontal_horizontal_vertical
    (h : IsWarpedProduct I J N f) (p : M × N)
    (u v : TangentSpace I p.1) (w : TangentSpace J p.2) :
    (leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p (u, 0) (v, 0) (0, w) = 0 := by
  obtain ⟨_, _, _, _, _, -, hL⟩ := h.exists_isLeviCivitaConnection_warpedProdTangentSpace p
  have hR := hL.curvatureTensor_warpedProdTangentSpace_horizontal_horizontal_vertical
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection I M)
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection J N) (by simp) p u v w
  simp only [tangentSpaceProdEquiv_symm_apply] at hR
  exact hR

end TauCeti.Manifold
