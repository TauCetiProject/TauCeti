/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

/-!
# Round metrics on sphere quotients

A free, properly discontinuous smooth action preserving the round metric of the unit sphere in
a real inner-product space of dimension `n + 1` gives the orbit space a round metric.
Its curvature tensor has parameter one, and its scalar curvature is `n (n - 1)`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 1.
* [LeanEval Poincaré formalization](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Manifold Metric Module
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {G : Type*} [Group G]

local notation "S" => sphere (0 : E) 1

section LocalIsometry

variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q]
  [IsManifold (𝓡 n) ∞ Q] {q : sphere (0 : E) 1 → Q}
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : Q ↦ TangentSpace (𝓡 n) x)}
  (hinner : ∀ (x : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) x),
    g.inner (q x) (mfderiv (𝓡 n) (𝓡 n) q x v) (mfderiv (𝓡 n) (𝓡 n) q x w) = inner ℝ v w)

include hinner in
/-- A locally isometric map from the round sphere pulls the base metric back to the round metric. -/
theorem pullback_eq_sphereRoundMetric
    (hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ((∞ : ℕ∞ω) + 1) q) :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
    g.pullback q hf.contMDiff (fun x ↦ (hf.isInvertible_mfderiv (by simp) x).injective) =
      (sphereRoundMetric (E := E) (n := n)).ofLE (m := ∞) le_top := by
  have := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  apply ContMDiffRiemannianMetric.ext
  intro x v w
  rw [ContMDiffRiemannianMetric.pullback_inner, hinner,
    ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner, ← inner_tangentSpace_sphere]

include hinner in
/-- A surjective local isometry from the round unit sphere gives curvature one on the base. -/
theorem isConstantCurvatureTensor_of_sphere [T2Space Q]
    (hsurj : Function.Surjective q)
    (hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ((∞ : ℕ∞ω) + 1) q) :
    g.IsConstantCurvatureTensor 1 := by
  have := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  apply (g.isConstantCurvatureTensor_pullback_iff_of_isInvertible hf.contMDiff
    (hf.isInvertible_mfderiv (by simp)) hsurj 1).mp
  rw [pullback_eq_sphereRoundMetric hinner hf]
  exact isConstantCurvatureTensor_sphereRoundMetric_ofLE

end LocalIsometry

variable [MulAction G (sphere (0 : E) 1)]
  (h : ∀ (a : G) (x : sphere (0 : E) 1) (u v : TangentSpace (𝓡 n) x),
    inner ℝ (mfderiv (𝓡 n) (𝓡 n) (a • ·) x u) (mfderiv (𝓡 n) (𝓡 n) (a • ·) x v) =
      inner ℝ u v)

local notation "Q" => MulAction.orbitRel.Quotient G S

include h in
private theorem preserves_sphereRoundMetric (a : G) (x : S) (u v : TangentSpace (𝓡 n) x) :
    ((sphereRoundMetric (E := E) (n := n)).ofLE (m := ∞) le_top).inner (a • x)
        (mfderiv (𝓡 n) (𝓡 n) (a • ·) x u) (mfderiv (𝓡 n) (𝓡 n) (a • ·) x v) =
      ((sphereRoundMetric (E := E) (n := n)).ofLE (m := ∞) le_top).inner x u v := by
  simpa only [ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner,
    ← inner_tangentSpace_sphere] using h a x u v

variable [ProperlyDiscontinuousSMul G (sphere (0 : E) 1)]
  [ContinuousConstSMul G (sphere (0 : E) 1)] [IsCancelSMul G (sphere (0 : E) 1)]
  [ContMDiffConstSMul (𝓡 n) ∞ G (sphere (0 : E) 1)]

/-- The round metric on a free smooth isometric orbit quotient of the unit sphere. -/
def sphereRoundQuotientMetric :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : Q ↦ TangentSpace (𝓡 n) x) :=
  haveI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  ((sphereRoundMetric (E := E) (n := n)).ofLE le_top).quotient (preserves_sphereRoundMetric h)

/-- The orbit projection preserves the round inner product on tangent spaces. -/
@[simp]
theorem sphereRoundQuotientMetric_inner_mfderiv (x : S) (u v : TangentSpace (𝓡 n) x) :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
    (sphereRoundQuotientMetric h).inner (Quotient.mk _ x)
        (mfderiv (𝓡 n) (𝓡 n) (Quotient.mk (MulAction.orbitRel G S)) x u)
        (mfderiv (𝓡 n) (𝓡 n) (Quotient.mk (MulAction.orbitRel G S)) x v) =
      inner ℝ u v := by
  have := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  exact
    (ContMDiffRiemannianMetric.quotient_inner_mfderiv _ (preserves_sphereRoundMetric h) x u v).trans
      (by rw [ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner,
      ← inner_tangentSpace_sphere])

/-- The orbit projection onto the round quotient is a local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_quotientMk_sphereRoundQuotientMetric :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
    letI : RiemannianBundle (fun x : Q ↦ TangentSpace (𝓡 n) x) :=
      ⟨(sphereRoundQuotientMetric h).toRiemannianMetric⟩
    IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (Quotient.mk (MulAction.orbitRel G S)) := by
  have := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  have hsource :
      (⟨((sphereRoundMetric (E := E) (n := n)).ofLE (m := ∞) le_top).toRiemannianMetric⟩ :
        RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 n) x)) =
      instRiemannianBundleSphere (E := E) (n := n) := by
    rw [ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]
    -- The canonical sphere bundle installs the round metric before restricting regularity.
    rfl
  have hlocal := ContMDiffRiemannianMetric.isLocalRiemannianIsometry_quotient _
    (preserves_sphereRoundMetric h)
  rwa [hsource] at hlocal

/-- The round metric on the orbit space has constant-curvature tensor with parameter one. -/
theorem isConstantCurvatureTensor_sphereRoundQuotientMetric :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
    (sphereRoundQuotientMetric h).IsConstantCurvatureTensor 1 := by
  have := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  exact (ContMDiffRiemannianMetric.isConstantCurvatureTensor_quotient_iff _
    (preserves_sphereRoundMetric h) 1).2 isConstantCurvatureTensor_sphereRoundMetric_ofLE

/-- The scalar curvature of the round quotient of the unit `n`-sphere is `n (n - 1)`. -/
@[simp]
theorem scalarCurvature_sphereRoundQuotientMetric (y : Q) :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
    (sphereRoundQuotientMetric h).scalarCurvature y = n * ((n : ℝ) - 1) := by
  have := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  exact (ContMDiffRiemannianMetric.scalarCurvature_quotient _
    (preserves_sphereRoundMetric h) x).trans
    (scalarCurvature_sphereRoundMetric_ofLE x)

end TauCeti

end
