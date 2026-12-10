/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Basic

/-!
# Metric copies of Riemannian products

The copy carrying a product metric is canonically isometric to the product of
the two copies carrying the factor metrics.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold TauCeti

namespace TauCeti.WithMetric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N] {n : ℕ∞ω}
  (g₁ : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
  (g₂ : ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _))

/-- The canonical isometry from the copy carrying the product metric to the product
of the copies carrying the factor metrics. -/
def prodTangentSpaceIsometry :
    RiemannianIsometry (I.prod J) (I.prod J) (WithMetric (g₁.prodTangentSpace g₂))
      (WithMetric g₁ × WithMetric g₂) :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₁.toRiemannianMetric⟩
  letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g₂.toRiemannianMetric⟩
  let Φ := riemannianIsometryOfInner (g₁.prodTangentSpace g₂) fun p v w ↦ by
    rw [Manifold.inner_tangentSpace_prod, ContMDiffRiemannianMetric.prodTangentSpace_inner]
    rw [g₁.inner_riemannianBundle, g₂.inner_riemannianBundle]
  Φ.trans ((riemannianIsometry g₁).symm.prodCongr (riemannianIsometry g₂).symm)

/-- The product isometry sends a point to its two component metric copies. -/
@[simp]
theorem prodTangentSpaceIsometry_apply (p : WithMetric (g₁.prodTangentSpace g₂)) :
    prodTangentSpaceIsometry g₁ g₂ p =
      (toWithMetric g₁ p.ofWithMetric.1, toWithMetric g₂ p.ofWithMetric.2) := by
  calc
    _ = prodTangentSpaceIsometry g₁ g₂ (toWithMetric _ p.ofWithMetric) := by
      rw [toWithMetric_ofWithMetric]
    _ = _ := by simp [prodTangentSpaceIsometry, Prod.map]

/-- The inverse product isometry assembles the two points in the product metric copy. -/
@[simp]
theorem prodTangentSpaceIsometry_symm_apply (p : WithMetric g₁ × WithMetric g₂) :
    (prodTangentSpaceIsometry g₁ g₂).symm p =
      toWithMetric (g₁.prodTangentSpace g₂) (p.1.ofWithMetric, p.2.ofWithMetric) := by
  let q := toWithMetric (g₁.prodTangentSpace g₂) (p.1.ofWithMetric, p.2.ofWithMetric)
  have hq : prodTangentSpaceIsometry g₁ g₂ q = p := by simp [q]
  calc
    _ = (prodTangentSpaceIsometry g₁ g₂).symm (prodTangentSpaceIsometry g₁ g₂ q) :=
      congrArg (prodTangentSpaceIsometry g₁ g₂).symm hq.symm
    _ = _ := (prodTangentSpaceIsometry g₁ g₂).symm_apply_apply q

local notation "gℝ" => ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  (IB := 𝓘(ℝ)) (n := n) (F := ℝ) (V := (TangentSpace 𝓘(ℝ) : ℝ → Type _))

/-- The product metric copy splits isometrically into the standard line and the metric copy
of the other factor. -/
def realProdTangentSpaceIsometry :
    RiemannianIsometry (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
      (WithMetric ((gℝ).prodTangentSpace g₁)) (ℝ × WithMetric g₁) :=
  let e := riemannianIsometryOfInner (gℝ) fun x v w ↦
    (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner x v w).symm
  (prodTangentSpaceIsometry (gℝ) g₁).trans (e.prodCongr
    (RiemannianIsometry.refl I (WithMetric g₁)))

/-- The standard-line product isometry keeps the real coordinate and gives the factor metric
copy of the other coordinate. -/
@[simp]
theorem realProdTangentSpaceIsometry_apply
    (p : WithMetric ((gℝ).prodTangentSpace g₁)) :
    realProdTangentSpaceIsometry g₁ p =
      (p.ofWithMetric.1, toWithMetric g₁ p.ofWithMetric.2) := by
  simp [realProdTangentSpaceIsometry]

/-- The inverse standard-line product isometry assembles both coordinates in the product
metric copy. -/
@[simp]
theorem realProdTangentSpaceIsometry_symm_apply (p : ℝ × WithMetric g₁) :
    (realProdTangentSpaceIsometry g₁).symm p =
      toWithMetric ((gℝ).prodTangentSpace g₁) (p.1, p.2.ofWithMetric) := by
  let q := toWithMetric ((gℝ).prodTangentSpace g₁) (p.1, p.2.ofWithMetric)
  have hq : realProdTangentSpaceIsometry g₁ q = p := by simp [q]
  calc
    _ = (realProdTangentSpaceIsometry g₁).symm (realProdTangentSpaceIsometry g₁ q) :=
      congrArg (realProdTangentSpaceIsometry g₁).symm hq.symm
    _ = _ := (realProdTangentSpaceIsometry g₁).symm_apply_apply q

end TauCeti.WithMetric
