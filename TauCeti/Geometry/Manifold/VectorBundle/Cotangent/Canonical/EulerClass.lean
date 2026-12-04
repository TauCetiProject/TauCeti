/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical.Curve
public import TauCeti.Geometry.Manifold.Complex.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.VectorBundle.Orientation.Complex.Dual

/-!
# The degree of the canonical line on a Riemann surface

The canonical line is the strong dual of the complex tangent line. The dual Euler
formula therefore identifies its first Chern class with the negative of the tangent
class. On a compact Riemann surface the tangent class evaluates to the Euler
characteristic, so the canonical line has degree `-χ`.
-/

public noncomputable section

open Bundle CategoryTheory Module
open scoped ContDiff Manifold

namespace TauCeti.CanonicalBundle

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
  [T2Space M]

variable [SigmaCompactSpace M] in
/-- The first Chern class of the canonical line is the negative of the complex tangent class. -/
theorem lineFirstChernClass_eq_neg_lineFirstChernClass_tangentSpace :
    lineFirstChernClass (ℂ [⋀^Fin (finrank ℂ ℂ)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ) M)
      (finBasis ℂ ℂ).finrank_continuousAlternatingMap_eq_one =
      -lineFirstChernClass ℂ (TangentSpace 𝓘(ℂ) : M → Type) (finrank_self ℂ) := by
  let E : M → Type := TangentSpace 𝓘(ℂ)
  have hK : finrank ℂ (ℂ [⋀^Fin (finrank ℂ ℂ)]→L[ℂ] ℂ) = 0 + 1 :=
    (finBasis ℂ ℂ).finrank_continuousAlternatingMap_eq_one
  have hD : finrank ℂ (StrongDual ℂ ℂ) = 0 + 1 := by
    rw [ContinuousLinearMap.dual_finrank_eq, finrank_self]
  have hc : Continuous (fun p : TotalSpace (ℂ [⋀^Fin (finrank ℂ ℂ)]→L[ℂ] ℂ)
      (CanonicalBundle 𝓘(ℂ) M) ↦
      TotalSpace.mk' (StrongDual ℂ ℂ)
        (E := fun x : M ↦ StrongDual ℂ (TangentSpace 𝓘(ℂ) x))
        p.proj (complexCurveDualEquiv p.proj p.snd)) := by
    exact (complexCurveDualHomeomorph (M := M)).continuous.congr
      complexCurveDualHomeomorph_apply
  simp only [lineFirstChernClass_def]
  rw [complexEulerClass_eq_of_fiberwise hD hK hc]
  let : IsManifold 𝓘(ℂ) ∞ M := IsManifold.of_ne_zero ∞ one_ne_zero ‹_›
  let : IsManifold 𝓘(ℝ, ℂ) ∞ M := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›
  let : VectorBundle ℝ ℂ E := VectorBundle.restrictScalars ℝ ℂ ℂ E
  let : ∀ x : M, ContinuousSMul ℝ (E x) := VectorBundle.continuousSMul ℝ ℂ E
  let : ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, ℂ) :=
    (inferInstance : ContMDiffVectorBundle ∞ ℂ E 𝓘(ℂ)).restrictScalars_modelWithCornersSelf ℝ
  obtain ⟨g, hI⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, ℂ)) (n := ⊤) (F := ℂ) (V := E)
  let : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  let : ∀ x : M, InnerProductSpace ℂ (E x) := g.complexInnerProductSpace hI
  let : IsContinuousRiemannianBundle ℂ E :=
    ⟨⟨g.inner, g.contMDiff.continuous, g.inner_eq⟩⟩
  exact complexEulerClass_dual_eq_neg_of_finrank_eq_one_of_continuousFiberNorm (E := E) hD

variable [CompactSpace M]

/-- The canonical line of a compact Riemann surface has degree minus its Euler characteristic. -/
theorem evalFundamentalClass_lineFirstChernClass_eq_neg_eulerChar :
    ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (lineFirstChernClass (ℂ [⋀^Fin (finrank ℂ ℂ)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ) M)
          (finBasis ℂ ℂ).finrank_continuousAlternatingMap_eq_one)).down = -eulerChar M := by
  rw [lineFirstChernClass_eq_neg_lineFirstChernClass_tangentSpace, lineFirstChernClass_def, map_neg]
  exact congrArg Neg.neg (evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar (M := M))

end TauCeti.CanonicalBundle
