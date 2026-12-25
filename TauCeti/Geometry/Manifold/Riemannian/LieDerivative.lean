/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual

/-!
# Lie derivative of a smooth Riemannian metric

The Levi-Civita derivative of a vector field, lowered by the metric and added to its transpose,
gives a smooth bilinear section. On differentiable vector fields this section agrees with the
formula using the directional derivative of the metric pairing and the two Lie brackets.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative TauCeti.Manifold VectorField
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

private def loweredCovariantDerivative
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    BilinearSection I E (TangentSpace I : M → Type _) ℝ ∞ := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let cov := CovariantDerivative.leviCivitaConnection I M
  refine ⟨fun x ↦ (innerSL ℝ).comp (cov X x), ?_⟩
  have hcov := contMDiffOn_leviCivitaConnection (I := I) (n := ∞) (m := ∞) (k := ∞)
    isOpen_univ (by simp) (by simp) (by simpa using X.contMDiff.contMDiffOn)
  exact (IsContMDiffRiemannianBundle.contMDiff_innerSL (I := I) (n := ∞)
    (F := E) (V := (TangentSpace I : M → Type _))).clm_bundle_comp
      (contMDiffOn_univ.mp hcov)

private theorem loweredCovariantDerivative_apply
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (u v : TangentSpace I x) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    g.loweredCovariantDerivative X x u v =
      g.inner x (CovariantDerivative.leviCivitaConnection I M X x u) v :=
  (rfl)

/-- The Lie derivative of the metric along a smooth vector field, as a smooth bilinear section. -/
def lieDerivative (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    BilinearSection I E (TangentSpace I : M → Type _) ℝ ∞ :=
  g.loweredCovariantDerivative X + transposeBilinearSection (g.loweredCovariantDerivative X)

/-- The metric Lie derivative is the sum of the two pairings with the Levi-Civita derivative. -/
theorem lieDerivative_apply (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (u v : TangentSpace I x) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let cov := CovariantDerivative.leviCivitaConnection I M
    g.lieDerivative X x u v = g.inner x (cov X x u) v + g.inner x u (cov X x v) := by
  dsimp only
  simp only [lieDerivative, ContMDiffSection.coe_add, Pi.add_apply,
    add_apply, transposeBilinearSection_apply, loweredCovariantDerivative_apply]
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [g.symm x (CovariantDerivative.leviCivitaConnection I M X x v) u]

section AmbientMetric

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The Lie derivative of the metric packaged from the ambient Riemannian bundle is the sum
of the two ambient Levi-Civita pairings. -/
theorem ofIsContMDiffRiemannianBundle_lieDerivative_apply
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (y : M) (u z : TangentSpace I y) :
    (ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := (TangentSpace I : M → Type _))).lieDerivative X y u z =
      Inner.inner ℝ (CovariantDerivative.leviCivitaConnection I M X y u) z +
        Inner.inner ℝ u (CovariantDerivative.leviCivitaConnection I M X y z) := by
  let g := ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := (TangentSpace I : M → Type _))
  rw [g.lieDerivative_apply]
  rw [leviCivitaConnection_ofIsContMDiffRiemannianBundle (I := I) (M := M) (n := ∞)
    (by simp)]
  simp only [g, ofIsContMDiffRiemannianBundle_inner_eq_inner]

end AmbientMetric

/-- Interchanging the tangent arguments leaves the metric Lie derivative unchanged. -/
theorem lieDerivative_comm (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (u v : TangentSpace I x) :
    g.lieDerivative X x u v = g.lieDerivative X x v u := by
  simp [lieDerivative, add_comm]

/-- The metric Lie derivative evaluated on differentiable vector fields is the directional
derivative of the pairing minus the two Lie-bracket pairings. -/
theorem lieDerivative_apply_fields (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {Y Z : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    g.lieDerivative X x (Y x) (Z x) =
      mvfderiv I (fun y ↦ g.inner y (Y y) (Z y)) x (X x) -
        g.inner x (mlieBracket I X Y x) (Z x) - g.inner x (Y x) (mlieBracket I X Z x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [lieDerivative_apply]
  exact ((isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_sub_inner_mlieBracket
    (torsion_leviCivitaConnection_eq_zero I) (X.contMDiff.mdifferentiable (by simp) x) hY hZ).symm

/-- The Lie derivative along the zero section vanishes. -/
@[simp]
theorem lieDerivative_zero : g.lieDerivative 0 = 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  ext x u v
  rw [lieDerivative_apply]
  have hz := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero
    (x := x) (by trivial)
  simp [hz]

/-- Negating the generating section negates the metric Lie derivative. -/
@[simp]
theorem lieDerivative_neg (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    g.lieDerivative (-X) = -g.lieDerivative X := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  ext x u v
  have hneg := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.neg
    (x := x) (X.contMDiff.mdifferentiable (by simp) x)
  simp only [ContMDiffSection.coe_neg, Pi.neg_apply, lieDerivative_apply, hneg, neg_apply,
    map_neg]
  abel

end Bundle.ContMDiffRiemannianMetric
