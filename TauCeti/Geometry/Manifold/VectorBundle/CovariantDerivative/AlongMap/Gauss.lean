/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Metric
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Gauss formula along a map

For a field along a map into an isometrically immersed Euclidean submanifold,
ambient differentiation followed by tangential projection agrees with the
covariant derivative along the map. The inner-product formulation lets one
evaluate the tangential part without constructing a frame along the map.
-/

public section

open Bundle FiberBundle TauCeti TauCeti.Manifold
open scoped Manifold

namespace CovariantDerivative

variable
  {E H M V G N F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 2 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 V (fun y : N ↦ TangentSpace J y)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {cov : CovariantDerivative J V (TangentSpace J : N → Type _)}
  {g : M → N} {x : M} {i : N → F}

/-- The Gauss formula for a differentiable section along a map into a Euclidean submanifold. -/
theorem IsLeviCivitaConnection.inner_alongMap_eq_inner_mvfderiv
    (hcov : cov.IsLeviCivitaConnection) (hi : ContMDiffAt J 𝓘(ℝ, F) 2 i (g x))
    (hisom : ∀ y (v w : TangentSpace J y), inner ℝ v w =
      inner ℝ (mvfderiv J i y v) (mvfderiv J i y w))
    (hg : MDifferentiableAt I J g x) {S : Π y : M, TangentSpace J (g y)}
    (hS : MDifferentiableAt I J.tangent (fun y ↦ (⟨g y, S y⟩ : TangentBundle J N)) x)
    (v : TangentSpace I x) (w : TangentSpace J (g x)) :
    inner ℝ (cov.alongMap I g S x v) w =
      inner ℝ (mvfderiv I (fun y ↦ mvfderiv J i (g y) (S y)) x v) (mvfderiv J i (g x) w) := by
  let Y := FiberBundle.extend V w
  let Z := FiberBundle.extend V (mfderiv I J g x v)
  have hY : MDiffAt (T% Y) (g x) := mdifferentiableAt_extend J V w
  have hZ : MDiffAt (T% Z) (g x) := mdifferentiableAt_extend J V _
  have hy : Y (g x) = w := FiberBundle.extend_apply_self V w
  have hz : Z (g x) = mfderiv I J g x v := FiberBundle.extend_apply_self V _
  have hSY : MDifferentiableAt I J.tangent
      (fun y ↦ (⟨g y, Y (g y)⟩ : TangentBundle J N)) x := hY.comp x hg
  have hS_coord := mdifferentiableAt_sectionCoord g S hS
    (mem_baseSet_trivializationAt V (TangentSpace J) (g x))
  have hY_coord := mdifferentiableAt_sectionCoord g (fun y ↦ Y (g y)) hSY
    (mem_baseSet_trivializationAt V (TangentSpace J) (g x))
  have hDom := hcov.isMetricCompatible.mvfderiv_inner_alongMap hg hS_coord hY_coord v
  have hdS :
      MDiffAt (fun y ↦ mvfderiv J i (g y) (S y)) x := by
    have hd := hi.contMDiffAt_mvfderiv_apply (m := 1) (p := ⟨g x, S x⟩) le_rfl
    exact (hd.mdifferentiableAt one_ne_zero).comp x hS
  have hdY : MDiffAt (fun y ↦ mvfderiv J i y (Y y)) (g x) :=
    mdifferentiableAt_mvfderiv_apply hi le_rfl hY
  have hAmb := mvfderiv_inner_apply (𝕜 := ℝ) hdS (hdY.comp x hg) v
  have hpair :
      (fun y ↦ inner ℝ (S y) (Y (g y))) =
        (fun y ↦ inner ℝ (mvfderiv J i (g y) (S y))
          (((fun z ↦ mvfderiv J i z (Y z)) ∘ g) y)) :=
    funext fun y ↦ hisom (g y) (S y) (Y (g y))
  have hGauss := hcov.inner_apply_eq_inner_mvfderiv hi
    (Filter.Eventually.of_forall hisom) hZ hY (S x)
  rw [hz] at hGauss
  rw [hpair, hAmb, alongMap_pullback (J := I) (X := Y) cov g hg hY,
    ContinuousLinearMap.comp_apply, hy] at hDom
  rw [mvfderiv_comp x hdY hg, ContinuousLinearMap.comp_apply] at hDom
  simp only [Function.comp_apply, hy] at hDom
  rw [← real_inner_comm (mvfderiv J i (g x) (S x)), ← hGauss,
    ← real_inner_comm (cov Y (g x) (mfderiv I J g x v))] at hDom
  exact (add_right_cancel hDom).symm

end CovariantDerivative
