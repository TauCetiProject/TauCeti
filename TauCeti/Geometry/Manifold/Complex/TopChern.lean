/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.Chern.Top
public import TauCeti.Geometry.Manifold.Complex.EulerClass
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian

/-!
# The integral top tangent Chern number

In every positive complex dimension, the top tangent Chern class of a compact complex manifold
on the native Euclidean model evaluates to its Euler characteristic. The real tangent bundle and
integral fundamental class use the same canonical complex orientation, and the pairing uses the
inverse native unit integral coefficient equivalence. Milnor and Stasheff, *Characteristic Classes*
(1974), Corollary 11.12 and §14.
-/

public section
noncomputable section
open CategoryTheory MonoidalCategory Bundle Module
open scoped Manifold ContDiff Bundle
namespace TauCeti
attribute [local instance 1100] ModuleCat.instLinear

/-- The real Euclidean model uses the restriction of its canonical complex inner product. -/
local instance (priority := 1100) instRealInnerProductEuclideanModel (r : ℕ) :
    InnerProductSpace ℝ (EuclideanSpace ℂ (Fin (r + 1))) :=
  InnerProductSpace.complexToReal

section TangentEuler

variable {r : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℂ (Fin (r + 1))) M]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin (r + 1))) 1 M]
  [T2Space M] [CompactSpace M]

/-- The actual complex tangent Euler number on the native model is the Euler characteristic. -/
private theorem evalFundamentalClass_complexTangentEuler :
    let F := EuclideanSpace ℂ (Fin (r + 1))
    have : FiniteCWType M := ComplexManifold.finiteCWType M 𝓘(ℂ, F) one_ne_zero
    have : IsManifold 𝓘(ℝ, F) ∞ M := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›
    let hR : finrank ℝ F = 2 * r + 1 + 1 := by
      rw [finrank_real_eq_two_mul_finrank_complex]; simp [F]; omega
    let oM := (complexManifoldOrientation F M).reindex
      (finCongr (by simp [F]; omega : 2 * finrank ℂ F = 2 * r + 1 + 1))
    ((oM.toHomologicalOrientation hR).evalFundamentalClass hR
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass F (TangentSpace 𝓘(ℂ, F) : M → Type) (r := r) (by simp [F]))).down =
      eulerChar M := by
  let F := EuclideanSpace ℂ (Fin (r + 1))
  have : FiniteCWType M := ComplexManifold.finiteCWType M 𝓘(ℂ, F) one_ne_zero
  have : IsManifold 𝓘(ℝ, F) ∞ M := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›
  dsimp only
  rw [complexEulerClass_tangentSpace_eq_eulerClass (E := F) (M := M) (r := r) (by simp [F])]
  exact Manifold.Orientation.evalFundamentalClass_eulerClass_eq_eulerChar
    (X := F) (M := M) (n := 2 * r + 1)
    (by rw [finrank_real_eq_two_mul_finrank_complex]; simp [F]; omega)
    ((complexManifoldOrientation F M).reindex (finCongr (by simp [F]; omega)))

/-- The real tangent bundle is the native restriction of the actual complex tangent bundle. -/
local instance vectorBundleRealComplexTangent :
    VectorBundle ℝ (EuclideanSpace ℂ (Fin (r + 1)))
      (TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin (r + 1))) : M → Type) :=
  VectorBundle.restrictScalars ℝ ℂ _ _

/-- The top tangent Chern number in every positive complex dimension is the integer Euler
characteristic. The native Euclidean model determines the complex and real ranks and the auxiliary
Hermitian space; only a continuous (`C⁰`) compatible metric is needed. Both orientations are the
same reindexed canonical complex orientation, with inverse native unit integral coefficients. -/
theorem evalFundamentalClass_topTangentChern_eq_eulerChar
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ (Fin (r + 1))) 0
      (EuclideanSpace ℂ (Fin (r + 1)))
      (TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin (r + 1))) : M → Type))
    (hI : ∀ x (v w : TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin (r + 1))) x),
      g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) :
    let F := EuclideanSpace ℂ (Fin (r + 1))
    have : FiniteCWType M := ComplexManifold.finiteCWType M 𝓘(ℂ, F) one_ne_zero
    have : IsManifold 𝓘(ℝ, F) ∞ M := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›
    have : Fact (finrank ℂ F = finrank ℂ F) := ⟨rfl⟩
    letI : RiemannianBundle (TangentSpace 𝓘(ℂ, F) : M → Type) := ⟨g.toRiemannianMetric⟩
    letI : ∀ x, NormedAddCommGroup (TangentSpace 𝓘(ℂ, F) x) := fun x ↦
      (g.toRiemannianMetric.toCore x).toNormedAddCommGroupOfTopology
        (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
    letI : ∀ x, InnerProductSpace ℝ (TangentSpace 𝓘(ℂ, F) x) := fun x ↦
      InnerProductSpace.ofCoreOfTopology (g.toRiemannianMetric.toCore x)
        (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
    let : IsContinuousRiemannianBundle F (TangentSpace 𝓘(ℂ, F) : M → Type) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let : ContinuousFiberNorm F (TangentSpace 𝓘(ℂ, F) : M → Type) := inferInstance
    letI : ∀ x, InnerProductSpace ℂ (TangentSpace 𝓘(ℂ, F) x) := g.complexInnerProductSpace hI
    let hR : finrank ℝ F = 2 * r + 1 + 1 := by
      rw [finrank_real_eq_two_mul_finrank_complex]; simp [F]; omega
    let hD : 2 * r + 2 = 2 * (r + 1) := by omega
    let oM := (complexManifoldOrientation F M).reindex
      (finCongr (by simp [F]; omega : 2 * finrank ℂ F = 2 * r + 1 + 1))
    ((oM.toHomologicalOrientation hR).evalFundamentalClass hR
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (((TopCat.of M).uliftIntegralCohomologyEquiv (2 * r + 2)).symm
          (hD.symm ▸ chernClass F (TangentSpace 𝓘(ℂ, F) : M → Type) F (r + 1)))).down =
      eulerChar M := by
  let F := EuclideanSpace ℂ (Fin (r + 1))
  have : FiniteCWType M := ComplexManifold.finiteCWType M 𝓘(ℂ, F) one_ne_zero
  have : IsManifold 𝓘(ℝ, F) ∞ M := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›
  have : Fact (finrank ℂ F = finrank ℂ F) := ⟨rfl⟩
  let : RiemannianBundle (TangentSpace 𝓘(ℂ, F) : M → Type) := ⟨g.toRiemannianMetric⟩
  let : ∀ x, NormedAddCommGroup (TangentSpace 𝓘(ℂ, F) x) := fun x ↦
    (g.toRiemannianMetric.toCore x).toNormedAddCommGroupOfTopology
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  let : ∀ x, InnerProductSpace ℝ (TangentSpace 𝓘(ℂ, F) x) := fun x ↦
    InnerProductSpace.ofCoreOfTopology (g.toRiemannianMetric.toCore x)
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  let : IsContinuousRiemannianBundle F (TangentSpace 𝓘(ℂ, F) : M → Type) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : ContinuousFiberNorm F (TangentSpace 𝓘(ℂ, F) : M → Type) := inferInstance
  let : ∀ x, InnerProductSpace ℂ (TangentSpace 𝓘(ℂ, F) x) := g.complexInnerProductSpace hI
  dsimp only
  rw [chernClass_top_eq_uliftIntegralCohomologyEquiv_complexEulerClass (r := r) (by simp)]
  simp only [LinearEquiv.symm_apply_apply]
  exact evalFundamentalClass_complexTangentEuler

end TangentEuler

end TauCeti
