/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange.Bockstein
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Geometry.Manifold.Instances.OnePoint.LineBundle.ChernNumber
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Canonical
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical.Determinant
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.StiefelWhitney
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Conjugate
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive
public import TauCeti.Topology.VectorBundle.Projectivization.Realification.StiefelWhitney
public import TauCeti.Topology.Compactification.OnePoint.Sphere
import TauCeti.Algebra.CharP.Two
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars

/-!
# Characteristic classes of the canonical and tangent bundles

For a compact complex manifold, the canonical line is the determinant of the complex cotangent
bundle. A Hermitian metric identifies the cotangent bundle conjugate-linearly with the tangent
bundle, hence

`c₁(K_M) = -c₁(T¹⁰M)`.

After forgetting complex scalars, the canonical comparison between the complex and real tangent
bundles and the realification formula give

`w₂(TM) = ρ₂(c₁(K_M))`.

The coefficient exact sequence then identifies spin with divisibility of the canonical class by
two. We also record the obstruction supplied by a nonzero class of exact order two when the
integral cohomology has no element of order four.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, 2012 author edition,
  Chapter VII, §3, (3.4), p. 334.
* J. Milnor and J. Stasheff, *Characteristic Classes*, Princeton, 1974, Lemma 14.9,
  p. 168, and Problem 14-B, p. 171.
-/

public noncomputable section

open Bundle CategoryTheory Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.CanonicalBundle

/-- The first Chern class of the complex tangent bundle of a product is the sum of the
pullbacks of the first Chern classes of the factors. -/
theorem firstChernClass_tangentSpace_prod
    {E₁ E₂ M₁ M₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℂ, E₁) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℂ, E₂) ∞ M₂] :
    firstChernClass (E₁ × E₂)
        (TangentSpace (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)) : M₁ × M₂ → Type) =
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.fst : C(M₁ × M₂, M₁))) 2
          (firstChernClass E₁ (TangentSpace 𝓘(ℂ, E₁) : M₁ → Type)) +
        TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.snd : C(M₁ × M₂, M₂))) 2
          (firstChernClass E₂ (TangentSpace 𝓘(ℂ, E₂) : M₂ → Type)) := by
  let : FiberBundle E₁
      ((Prod.fst : M₁ × M₂ → M₁) *ᵖ (TangentSpace 𝓘(ℂ, E₁))) :=
    FiberBundle.pullback (⟨Prod.fst, continuous_fst⟩ : C(M₁ × M₂, M₁))
  let : VectorBundle ℂ E₁
      ((Prod.fst : M₁ × M₂ → M₁) *ᵖ (TangentSpace 𝓘(ℂ, E₁))) :=
    VectorBundle.pullback ℂ (⟨Prod.fst, continuous_fst⟩ : C(M₁ × M₂, M₁))
  let : FiberBundle E₂
      ((Prod.snd : M₁ × M₂ → M₂) *ᵖ (TangentSpace 𝓘(ℂ, E₂))) :=
    FiberBundle.pullback (⟨Prod.snd, continuous_snd⟩ : C(M₁ × M₂, M₂))
  let : VectorBundle ℂ E₂
      ((Prod.snd : M₁ × M₂ → M₂) *ᵖ (TangentSpace 𝓘(ℂ, E₂))) :=
    VectorBundle.pullback ℂ (⟨Prod.snd, continuous_snd⟩ : C(M₁ × M₂, M₂))
  let : TopologicalSpace (TotalSpace E₁
      (fun p : M₁ × M₂ ↦ TangentSpace 𝓘(ℂ, E₁) p.1)) :=
    Pullback.TotalSpace.topologicalSpace E₁ (TangentSpace 𝓘(ℂ, E₁)) Prod.fst
  let : TopologicalSpace (TotalSpace E₂
      (fun p : M₁ × M₂ ↦ TangentSpace 𝓘(ℂ, E₂) p.2)) :=
    Pullback.TotalSpace.topologicalSpace E₂ (TangentSpace 𝓘(ℂ, E₂)) Prod.snd
  let : FiberBundle E₁ (fun p : M₁ × M₂ ↦ TangentSpace 𝓘(ℂ, E₁) p.1) :=
    FiberBundle.pullback (F := E₁) (E := TangentSpace 𝓘(ℂ, E₁))
      (⟨Prod.fst, continuous_fst⟩ : C(M₁ × M₂, M₁))
  let : VectorBundle ℂ E₁ (fun p : M₁ × M₂ ↦ TangentSpace 𝓘(ℂ, E₁) p.1) :=
    VectorBundle.pullback ℂ (F := E₁) (E := TangentSpace 𝓘(ℂ, E₁))
      (⟨Prod.fst, continuous_fst⟩ : C(M₁ × M₂, M₁))
  let : FiberBundle E₂ (fun p : M₁ × M₂ ↦ TangentSpace 𝓘(ℂ, E₂) p.2) :=
    FiberBundle.pullback (F := E₂) (E := TangentSpace 𝓘(ℂ, E₂))
      (⟨Prod.snd, continuous_snd⟩ : C(M₁ × M₂, M₂))
  let : VectorBundle ℂ E₂ (fun p : M₁ × M₂ ↦ TangentSpace 𝓘(ℂ, E₂) p.2) :=
    VectorBundle.pullback ℂ (F := E₂) (E := TangentSpace 𝓘(ℂ, E₂))
      (⟨Prod.snd, continuous_snd⟩ : C(M₁ × M₂, M₂))
  let : TopologicalSpace (TotalSpace (E₁ × E₂)
      (fun p : M₁ × M₂ ↦
        TangentSpace 𝓘(ℂ, E₁) p.1 × TangentSpace 𝓘(ℂ, E₂) p.2)) :=
    FiberBundle.Prod.topologicalSpace E₁
      (fun p : M₁ × M₂ ↦ TangentSpace 𝓘(ℂ, E₁) p.1) E₂
      (fun p : M₁ × M₂ ↦ TangentSpace 𝓘(ℂ, E₂) p.2)
  let : FiberBundle (E₁ × E₂) (fun p : M₁ × M₂ ↦
      TangentSpace 𝓘(ℂ, E₁) p.1 × TangentSpace 𝓘(ℂ, E₂) p.2) := inferInstance
  let : VectorBundle ℂ (E₁ × E₂) (fun p : M₁ × M₂ ↦
      TangentSpace 𝓘(ℂ, E₁) p.1 × TangentSpace 𝓘(ℂ, E₂) p.2) := inferInstance
  have hprod : Continuous fun v :
      TangentBundle (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)) (M₁ × M₂) ↦
      TotalSpace.mk' (E₁ × E₂)
        (E := ((Prod.fst : M₁ × M₂ → M₁) *ᵖ (TangentSpace 𝓘(ℂ, E₁))) ×ᵇ
          ((Prod.snd : M₁ × M₂ → M₂) *ᵖ (TangentSpace 𝓘(ℂ, E₂)))) v.proj
        (Manifold.tangentSpaceProdEquiv v.proj v.snd) := by
    have hpair := (contMDiff_equivTangentBundleProd
      (I := 𝓘(ℂ, E₁)) (I' := 𝓘(ℂ, E₂)) (M := M₁) (M' := M₂) (n := 0)).continuous
    have hfirst : Continuous fun v :
        TangentBundle (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)) (M₁ × M₂) ↦
        (equivTangentBundleProd 𝓘(ℂ, E₁) M₁ 𝓘(ℂ, E₂) M₂ v).1 := hpair.fst
    have hsecond : Continuous fun v :
        TangentBundle (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)) (M₁ × M₂) ↦
        (equivTangentBundleProd 𝓘(ℂ, E₁) M₁ 𝓘(ℂ, E₂) M₂ v).2 := hpair.snd
    have hfst : Continuous fun v :
        TangentBundle (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)) (M₁ × M₂) ↦
        (⟨v.proj, (equivTangentBundleProd 𝓘(ℂ, E₁) M₁ 𝓘(ℂ, E₂) M₂ v).1.snd⟩ :
          TotalSpace E₁ ((Prod.fst : M₁ × M₂ → M₁) *ᵖ
            (TangentSpace 𝓘(ℂ, E₁)))) :=
      (inducing_pullbackTotalSpaceEmbedding E₁ (TangentSpace 𝓘(ℂ, E₁)) Prod.fst).continuous_iff.2
        ((FiberBundle.continuous_proj (E₁ × E₂)
          (TangentSpace (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)))).prodMk hfirst)
    have hsnd : Continuous fun v :
        TangentBundle (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)) (M₁ × M₂) ↦
        (⟨v.proj, (equivTangentBundleProd 𝓘(ℂ, E₁) M₁ 𝓘(ℂ, E₂) M₂ v).2.snd⟩ :
          TotalSpace E₂ ((Prod.snd : M₁ × M₂ → M₂) *ᵖ
            (TangentSpace 𝓘(ℂ, E₂)))) :=
      (inducing_pullbackTotalSpaceEmbedding E₂ (TangentSpace 𝓘(ℂ, E₂)) Prod.snd).continuous_iff.2
        ((FiberBundle.continuous_proj (E₁ × E₂)
          (TangentSpace (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)))).prodMk hsecond)
    exact ((FiberBundle.Prod.isInducing_diag E₁
      ((Prod.fst : M₁ × M₂ → M₁) *ᵖ (TangentSpace 𝓘(ℂ, E₁))) E₂
      ((Prod.snd : M₁ × M₂ → M₂) *ᵖ (TangentSpace 𝓘(ℂ, E₂)))).continuous_iff.2
      (hfst.prodMk hsnd)).congr fun v ↦ by
        rw [Manifold.tangentSpaceProdEquiv_apply]
        cases v
        rfl
  have htangent :
      firstChernClass (E₁ × E₂)
          (TangentSpace (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)) : M₁ × M₂ → Type) =
        firstChernClass (E₁ × E₂) (fun p : M₁ × M₂ ↦
          TangentSpace 𝓘(ℂ, E₁) p.1 × TangentSpace 𝓘(ℂ, E₂) p.2) :=
    firstChernClass_eq_of_fiberwise
      (F' := E₁ × E₂)
      (E' := (TangentSpace (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)) : M₁ × M₂ → Type))
      (F := E₁ × E₂)
      (E := fun p : M₁ × M₂ ↦
        TangentSpace 𝓘(ℂ, E₁) p.1 × TangentSpace 𝓘(ℂ, E₂) p.2)
      (φ := fun p ↦ Manifold.tangentSpaceProdEquiv p) hprod
  have hfstC : firstChernClass E₁
      (fun p : M₁ × M₂ ↦ TangentSpace 𝓘(ℂ, E₁) p.1) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.fst : C(M₁ × M₂, M₁))) 2
        (firstChernClass E₁ (TangentSpace 𝓘(ℂ, E₁) : M₁ → Type)) := by
    change firstChernClass E₁
      ((⇑(ContinuousMap.fst : C(M₁ × M₂, M₁))) *ᵖ
        (TangentSpace 𝓘(ℂ, E₁) : M₁ → Type)) = _
    exact firstChernClass_pullback (ContinuousMap.fst : C(M₁ × M₂, M₁))
  have hsndC : firstChernClass E₂
      (fun p : M₁ × M₂ ↦ TangentSpace 𝓘(ℂ, E₂) p.2) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.snd : C(M₁ × M₂, M₂))) 2
        (firstChernClass E₂ (TangentSpace 𝓘(ℂ, E₂) : M₂ → Type)) := by
    change firstChernClass E₂
      ((⇑(ContinuousMap.snd : C(M₁ × M₂, M₂))) *ᵖ
        (TangentSpace 𝓘(ℂ, E₂) : M₂ → Type)) = _
    exact firstChernClass_pullback (ContinuousMap.snd : C(M₁ × M₂, M₂))
  rw [htangent, firstChernClass_prod_eq_add, hfstC, hsndC]

/-- The lower integral homology of the Riemann sphere is projective. -/
private theorem projective_singularHomology_onePoint_lt_two :
    ∀ j < 2, Projective (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} ℤ) j).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (OnePoint ℂ))) := by
  intro j hj
  interval_cases j
  · exact Projective.of_iso
      (asIso ((TopCat.of (OnePoint ℂ)).singularHomology₀ε
        (ModuleCat.of ℤ (ULift.{0} ℤ)))).symm inferInstance
  · exact ((isZero_singularHomologyFunctor_topCatSphere_of_ne
      (C := ModuleCat.{0} ℤ) (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (n := 2) (q := 0) (by norm_num)).of_iso
        ((onePointHomeomorphTopCatSphere.toHomotopyEquiv.singularHomologyIso
          (ModuleCat.of ℤ (ULift.{0} ℤ)) 1))).projective

/-- The first Chern class of the Riemann sphere tangent bundle is twice the class of `𝒪(1)`. -/
theorem firstChernClass_tangentSpace_onePoint_eq_two_twistOne :
    firstChernClass ℂ (TangentSpace 𝓘(ℂ) : OnePoint ℂ → Type) =
      firstChernClass ℂ (OnePoint.twistCore (𝕜 := ℂ) 1).Fiber +
        firstChernClass ℂ (OnePoint.twistCore (𝕜 := ℂ) 1).Fiber := by
  apply ((complexHomologicalOrientation
      (OnePoint ℂ)).evalFundamentalClass_id_bijective_of_projective
    Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ))
    projective_singularHomology_onePoint_lt_two).1
  apply ULift.down_injective
  rw [map_add, ULift.add_down]
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ),
    evalFundamentalClass_lineFirstChernClass_tangentSpace_onePoint]
  have htwist :
      ((complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id (OnePoint ℂ))
        (firstChernClass ℂ (OnePoint.twistCore (𝕜 := ℂ) (1 : ℤ)).Fiber)).down = 1 := by
    exact_mod_cast OnePoint.evalFundamentalClass_firstChernClass_twistCore 1
  rw [htwist]
  norm_num

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **The canonical class is the negative first Chern class of the holomorphic tangent bundle.**
The canonical bundle is first identified with the determinant of the cotangent bundle. A smooth
Hermitian metric then identifies the tangent bundle conjugate-linearly with its continuous dual,
which negates the first Chern class. -/
theorem lineFirstChernClass_eq_neg_firstChernClass_tangentSpace :
    lineFirstChernClass
        (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) M)
        (finBasis ℂ E).finrank_continuousAlternatingMap_eq_one =
      -firstChernClass E (TangentSpace 𝓘(ℂ, E) : M → Type) := by
  let : TopologicalSpace
      (TotalSpace (StrongDual ℂ E) (fun x : M ↦ StrongDual ℂ (TangentSpace 𝓘(ℂ, E) x))) :=
    inferInstance
  let : FiberBundle (StrongDual ℂ E)
      (fun x : M ↦ StrongDual ℂ (TangentSpace 𝓘(ℂ, E) x)) := inferInstance
  let : VectorBundle ℂ (StrongDual ℂ E)
      (fun x : M ↦ StrongDual ℂ (TangentSpace 𝓘(ℂ, E) x)) := inferInstance
  let : IsManifold 𝓘(ℝ, E) ∞ M :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)
  let : VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type) :=
    VectorBundle.restrictScalars ℝ ℂ E _
  let : ContMDiffVectorBundle ∞ E (TangentSpace 𝓘(ℂ, E) : M → Type) 𝓘(ℝ, E) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ (𝕜' := ℂ) inferInstance
  let : ∀ x : M, ContinuousSMul ℝ (TangentSpace 𝓘(ℂ, E) x) :=
    VectorBundle.continuousSMul ℝ E (TangentSpace 𝓘(ℂ, E))
  obtain ⟨g, hI⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (B := M) (X := E) (H := E) (IB := 𝓘(ℝ, E)) (n := ⊤) (F := E)
    (V := TangentSpace 𝓘(ℂ, E))
  let : RiemannianBundle (TangentSpace 𝓘(ℂ, E) : M → Type) :=
    ⟨g.toRiemannianMetric⟩
  let : ∀ x : M, InnerProductSpace ℂ (TangentSpace 𝓘(ℂ, E) x) :=
    g.complexInnerProductSpace hI
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℂ, E) : M → Type) :=
    ⟨⟨g.inner, g.contMDiff.continuous, g.inner_eq⟩⟩
  have hdual :
      firstChernClass E (TangentSpace 𝓘(ℂ, E) : M → Type) =
        -firstChernClass (StrongDual ℂ E)
          (fun x ↦ StrongDual ℂ (TangentSpace 𝓘(ℂ, E) x)) :=
    firstChernClass_eq_neg_of_conjugateFiberwise
      (F := StrongDual ℂ E)
      (E := fun x ↦ StrongDual ℂ (TangentSpace 𝓘(ℂ, E) x))
      (F' := E) (E' := TangentSpace 𝓘(ℂ, E))
      (φ := fun x ↦
        (bundleToDual E (TangentSpace 𝓘(ℂ, E)) ℂ x).toContinuousLinearEquiv)
      (continuous_bundleToDual ℂ)
  have hcotangent :
      firstChernClass (StrongDual ℂ E)
          (fun x ↦ StrongDual ℂ (TangentSpace 𝓘(ℂ, E) x)) =
        -firstChernClass E (TangentSpace 𝓘(ℂ, E) : M → Type) := by
    simpa only [neg_neg] using (congrArg Neg.neg hdual).symm
  have hcanonical :
      lineFirstChernClass
          (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) M)
          (finBasis ℂ E).finrank_continuousAlternatingMap_eq_one =
        firstChernClass (StrongDual ℂ E)
          (fun x ↦ StrongDual ℂ (TangentSpace 𝓘(ℂ, E) x)) := by
    rw [firstChernClass_def, lineFirstChernClass_def, lineFirstChernClass_def]
    apply complexEulerClass_eq_of_fiberwise
      (F' := E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (E' := CanonicalBundle 𝓘(ℂ, E) M)
      (F := ℂ)
      (E := DetBundle ℂ (StrongDual ℂ E)
        (fun x ↦ StrongDual ℂ (TangentSpace 𝓘(ℂ, E) x)))
      (φ := fun x ↦
        (DetBundle.dualAlternatingEquiv ℂ E (TangentSpace 𝓘(ℂ, E)) x).symm)
      (finrank_self ℂ) (finBasis ℂ E).finrank_continuousAlternatingMap_eq_one
    exact ((detCotangentDiffeomorph 𝓘(ℂ, E) M 0).symm.continuous.congr fun p ↦
      detCotangentDiffeomorph_symm_apply 0 p)
  exact hcanonical.trans hcotangent

variable [CompactSpace M]

/-- The underlying real smooth manifold structure of the complex manifold `M`. -/
local instance canonicalIsManifoldReal : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

/-- **The second Stiefel--Whitney class of a complex manifold is the canonical class mod two.**
For every continuous Riemannian metric on the real tangent bundle,
`w₂(TM) = ρ₂(c₁(K_M))`. Thus the equality is independent of the metric used to define `w₂`. -/
theorem tangentStiefelWhitneyClass_two_eq_canonicalClass_modTwo
    (gR : ContinuousRiemannianMetric E (TangentSpace 𝓘(ℝ, E) : M → Type)) :
    tangentStiefelWhitneyClass gR 2 =
      (TopCat.of M).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
        ((TopCat.of M).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass
            (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) M)
            (finBasis ℂ E).finrank_continuousAlternatingMap_eq_one)) := by
  let : VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type) :=
    VectorBundle.restrictScalars ℝ ℂ E _
  let : ContMDiffVectorBundle ∞ E (TangentSpace 𝓘(ℂ, E) : M → Type) 𝓘(ℝ, E) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ (𝕜' := ℂ) inferInstance
  let : ∀ x : M, ContinuousSMul ℝ (TangentSpace 𝓘(ℂ, E) x) :=
    VectorBundle.continuousSMul ℝ E (TangentSpace 𝓘(ℂ, E))
  obtain ⟨gC, hI⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (B := M) (X := E) (H := E) (IB := 𝓘(ℝ, E)) (n := ⊤) (F := E)
    (V := TangentSpace 𝓘(ℂ, E))
  let : RiemannianBundle (TangentSpace 𝓘(ℂ, E) : M → Type) :=
    ⟨gC.toRiemannianMetric⟩
  let : ∀ x : M, InnerProductSpace ℂ (TangentSpace 𝓘(ℂ, E) x) :=
    gC.complexInnerProductSpace hI
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℂ, E) : M → Type) :=
    ⟨⟨gC.inner, gC.contMDiff.continuous, gC.inner_eq⟩⟩
  let φ : ∀ x : M, TangentSpace 𝓘(ℂ, E) x ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    TangentSpace.complexToRealEquiv
  have hφ : Continuous fun v : TangentBundle 𝓘(ℂ, E) M ↦
      (TotalSpace.mk' E v.proj (φ v.proj v.snd) : TangentBundle 𝓘(ℝ, E) M) := by
    have h : (fun v : TangentBundle 𝓘(ℂ, E) M ↦
        (TotalSpace.mk' E v.proj (φ v.proj v.snd) : TangentBundle 𝓘(ℝ, E) M)) =
          TangentBundle.restrictScalarsHomeomorph ℝ M :=
      funext fun v ↦ by
        rw [TangentSpace.complexToRealEquiv_apply]
        exact (TangentBundle.restrictScalarsHomeomorph_apply ℝ M v.proj v.snd).symm
    rw [h]
    exact (TangentBundle.restrictScalarsHomeomorph ℝ M).continuous
  let : Fact
      (finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) = finrank ℝ E) := ⟨by simp⟩
  have hcompare := stiefelWhitneyClass_withFiberMetric_eq_of_continuousLinearEquiv
    (B := M) (F' := E) (E' := TangentSpace 𝓘(ℂ, E))
    (F := E) (E := TangentSpace 𝓘(ℝ, E))
    (V := EuclideanSpace ℝ (Fin (finrank ℝ E))) gC.toContinuousRiemannianMetric gR hφ 2
  rw [tangentStiefelWhitneyClass_def, ← hcompare,
    stiefelWhitneyClass_withFiberMetric,
    stiefelWhitneyClass_two_eq_singularCohomologyRingCoefficientMap_firstChernClass]
  have htangent :
      firstChernClass E (TangentSpace 𝓘(ℂ, E) : M → Type) =
        -lineFirstChernClass
          (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) M)
          (finBasis ℂ E).finrank_continuousAlternatingMap_eq_one := by
    simpa only [neg_neg] using
      (congrArg Neg.neg lineFirstChernClass_eq_neg_firstChernClass_tangentSpace).symm
  rw [htangent, map_neg, map_neg]
  rw [TauCeti.neg_eq_self_of_charTwo (ZMod 2)]

/-- **Vanishing of `w₂` is divisibility of the canonical class by two.** The integral class is
read in the coefficient model used by the change-of-coefficients map. -/
theorem tangentStiefelWhitneyClass_two_eq_zero_iff_canonicalClass_eq_two_smul
    (gR : ContinuousRiemannianMetric E (TangentSpace 𝓘(ℝ, E) : M → Type)) :
    tangentStiefelWhitneyClass gR 2 = 0 ↔
      ∃ b,
        (TopCat.of M).uliftIntegralCohomologyEquiv 2
            (lineFirstChernClass
              (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) M)
              (finBasis ℂ E).finrank_continuousAlternatingMap_eq_one) =
          b + b := by
  rw [tangentStiefelWhitneyClass_two_eq_canonicalClass_modTwo]
  simpa only [two_smul ℤ] using
    (TopCat.of M).singularCohomologyRingCoefficientMap_eq_zero_iff
    (Int.castRingHom (ZMod 2)) (ZMod.ringHom_surjective _) (r := 2)
    (mem_nonZeroDivisors_of_ne_zero two_ne_zero) (ZMod.ker_intCastRingHom 2)

/-- **An exact two-torsion canonical class obstructs spin in the absence of four-torsion.** If
the lifted integral canonical class has additive order two and integral degree-two cohomology has
no element of additive order four, then `w₂(TM)` is nonzero. -/
theorem tangentStiefelWhitneyClass_two_ne_zero_of_canonicalClass_addOrderOf_eq_two
    (gR : ContinuousRiemannianMetric E (TangentSpace 𝓘(ℝ, E) : M → Type))
    (hK : addOrderOf
        ((TopCat.of M).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass
            (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) M)
            (finBasis ℂ E).finrank_continuousAlternatingMap_eq_one)) = 2)
    (h4 : ∀ b : (TopCat.of M).singularCohomology
        (MonoidalCategoryStruct.tensorUnit (ModuleCat.{0} ℤ)) ℤ
        (MonoidalCategoryStruct.tensorUnit (ModuleCat.{0} ℤ)) 2,
      addOrderOf b ≠ 4) :
    tangentStiefelWhitneyClass gR 2 ≠ 0 := by
  intro hw
  obtain ⟨b, hb⟩ :=
    (tangentStiefelWhitneyClass_two_eq_zero_iff_canonicalClass_eq_two_smul gR).1 hw
  let κ := (TopCat.of M).uliftIntegralCohomologyEquiv 2
    (lineFirstChernClass
      (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) M)
      (finBasis ℂ E).finrank_continuousAlternatingMap_eq_one)
  have hκ_order : addOrderOf κ = 2 := by simpa only [κ] using hK
  have hκ_ne : κ ≠ 0 := by
    intro hκ
    rw [show addOrderOf κ = 1 from AddMonoid.addOrderOf_eq_one_iff.mpr hκ] at hκ_order
    omega
  have hb_two_ne : 2 • b ≠ 0 := by
    rw [two_nsmul]
    exact fun h ↦ hκ_ne (hb.trans h)
  have hκ_two : 2 • κ = 0 := by
    simpa only [hκ_order] using addOrderOf_nsmul_eq_zero κ
  have hb_two : 2 • b = κ := (two_nsmul b).trans hb.symm
  have hb_four : 2 ^ (1 + 1) • b = 0 := by
    calc
      2 ^ (1 + 1) • b = 2 • (2 • b) := by rw [← mul_nsmul]; norm_num
      _ = 2 • κ := by rw [hb_two]
      _ = 0 := hκ_two
  have hord : addOrderOf b = 4 := by
    simpa using
      (addOrderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using hb_two_ne) hb_four)
  exact h4 b hord

/-! ### The native `ℙ¹ × ℙ¹` consumer -/

/-- The first ruling `x ↦ (x, p)` of `ℙ¹ × ℙ¹`. -/
def onePointProdFirstRuling (p : OnePoint ℂ) : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) :=
  (ContinuousMap.id (OnePoint ℂ)).prodMk (ContinuousMap.const (OnePoint ℂ) p)

/-- The second ruling `x ↦ (p, x)` of `ℙ¹ × ℙ¹`. -/
def onePointProdSecondRuling (p : OnePoint ℂ) : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) :=
  (ContinuousMap.const (OnePoint ℂ) p).prodMk (ContinuousMap.id (OnePoint ℂ))

/-- `ℙ¹ × ℙ¹` as a charted space on the model `ℂ × ℂ` itself rather than on `ModelProd ℂ ℂ`. -/
local instance onePointProdChartedSpaceSelf :
    ChartedSpace (ℂ × ℂ) (OnePoint ℂ × OnePoint ℂ) :=
  inferInstanceAs (ChartedSpace (ModelProd ℂ ℂ) (OnePoint ℂ × OnePoint ℂ))

/-- `ℙ¹ × ℙ¹` is a smooth complex manifold on the model `ℂ × ℂ`. -/
local instance onePointProdIsManifoldSelf :
    IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ (OnePoint ℂ × OnePoint ℂ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (n := ∞) (OnePoint ℂ) (OnePoint ℂ)

/-- The underlying real smooth manifold structure of `ℙ¹ × ℙ¹` on the model `ℂ × ℂ`. -/
local instance onePointProdIsManifoldRealSelf :
    IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ (OnePoint ℂ × OnePoint ℂ) :=
  IsManifold.restrictScalars ℝ
    (inferInstance : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ (OnePoint ℂ × OnePoint ℂ))

private theorem eval_firstRuling_fst (p : OnePoint ℂ)
    (c : (TopCat.of (OnePoint ℂ)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    (complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (onePointProdFirstRuling p)
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.fst : C(OnePoint ℂ × OnePoint ℂ, OnePoint ℂ))) 2 c) =
      (complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id (OnePoint ℂ)) c := by
  rw [← HomologicalOrientation.evalFundamentalClass_comp]
  congr 1

private theorem eval_firstRuling_snd (p : OnePoint ℂ)
    (c : (TopCat.of (OnePoint ℂ)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    (complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (onePointProdFirstRuling p)
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.snd : C(OnePoint ℂ × OnePoint ℂ, OnePoint ℂ))) 2 c) = 0 := by
  rw [← HomologicalOrientation.evalFundamentalClass_comp]
  change (complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass
      Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.const (OnePoint ℂ) p) c = 0
  rw [HomologicalOrientation.evalFundamentalClass_apply,
    HomologicalOrientation.mapFundamentalClass_const _ _ two_ne_zero, map_zero]

private theorem eval_secondRuling_fst (p : OnePoint ℂ)
    (c : (TopCat.of (OnePoint ℂ)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    (complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (onePointProdSecondRuling p)
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.fst : C(OnePoint ℂ × OnePoint ℂ, OnePoint ℂ))) 2 c) = 0 := by
  rw [← HomologicalOrientation.evalFundamentalClass_comp]
  change (complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass
      Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.const (OnePoint ℂ) p) c = 0
  rw [HomologicalOrientation.evalFundamentalClass_apply,
    HomologicalOrientation.mapFundamentalClass_const _ _ two_ne_zero, map_zero]

private theorem eval_secondRuling_snd (p : OnePoint ℂ)
    (c : (TopCat.of (OnePoint ℂ)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    (complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (onePointProdSecondRuling p)
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.snd : C(OnePoint ℂ × OnePoint ℂ, OnePoint ℂ))) 2 c) =
      (complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id (OnePoint ℂ)) c := by
  rw [← HomologicalOrientation.evalFundamentalClass_comp]
  congr 1

private theorem firstChernClass_tangentSpace_onePoint_prod_self :
    firstChernClass (ℂ × ℂ)
        (TangentSpace 𝓘(ℂ, ℂ × ℂ) : OnePoint ℂ × OnePoint ℂ → Type) =
      TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.fst : C(OnePoint ℂ × OnePoint ℂ, OnePoint ℂ))) 2
          (firstChernClass ℂ (TangentSpace 𝓘(ℂ) : OnePoint ℂ → Type)) +
        TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.snd : C(OnePoint ℂ × OnePoint ℂ, OnePoint ℂ))) 2
          (firstChernClass ℂ (TangentSpace 𝓘(ℂ) : OnePoint ℂ → Type)) := by
  suffices ∀ I₀ : ModelWithCorners ℂ (ℂ × ℂ) (ℂ × ℂ),
      I₀ = 𝓘(ℂ).prod 𝓘(ℂ) →
      ∀ [IsManifold I₀ ∞ (OnePoint ℂ × OnePoint ℂ)],
        firstChernClass (ℂ × ℂ)
            (TangentSpace I₀ : OnePoint ℂ × OnePoint ℂ → Type) =
          TopCat.singularCohomologyMap
              (TopCat.ofHom (ContinuousMap.fst : C(OnePoint ℂ × OnePoint ℂ, OnePoint ℂ))) 2
              (firstChernClass ℂ (TangentSpace 𝓘(ℂ) : OnePoint ℂ → Type)) +
            TopCat.singularCohomologyMap
              (TopCat.ofHom (ContinuousMap.snd : C(OnePoint ℂ × OnePoint ℂ, OnePoint ℂ))) 2
              (firstChernClass ℂ (TangentSpace 𝓘(ℂ) : OnePoint ℂ → Type)) from
    this _ modelWithCornersSelf_prod
  rintro I₀ rfl _
  exact firstChernClass_tangentSpace_prod

/-- The canonical class of `ℙ¹ × ℙ¹` evaluates to `-2` on the first ruling. -/
theorem canonicalClass_pairing_firstRuling_onePoint_prod (p : OnePoint ℂ) :
    ((complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass
      Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (onePointProdFirstRuling p)
      (lineFirstChernClass
        ((ℂ × ℂ) [⋀^Fin (finrank ℂ (ℂ × ℂ))]→L[ℂ] ℂ)
        (CanonicalBundle 𝓘(ℂ, ℂ × ℂ) (OnePoint ℂ × OnePoint ℂ))
        (finBasis ℂ (ℂ × ℂ)).finrank_continuousAlternatingMap_eq_one)).down = -2 := by
  rw [lineFirstChernClass_eq_neg_firstChernClass_tangentSpace,
    firstChernClass_tangentSpace_onePoint_prod_self, map_neg, map_add,
    eval_firstRuling_fst, eval_firstRuling_snd, ULift.neg_down, ULift.add_down,
    ULift.zero_down, add_zero]
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ),
    evalFundamentalClass_lineFirstChernClass_tangentSpace_onePoint]

/-- The canonical class of `ℙ¹ × ℙ¹` evaluates to `-2` on the second ruling. -/
theorem canonicalClass_pairing_secondRuling_onePoint_prod (p : OnePoint ℂ) :
    ((complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass
      Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (onePointProdSecondRuling p)
      (lineFirstChernClass
        ((ℂ × ℂ) [⋀^Fin (finrank ℂ (ℂ × ℂ))]→L[ℂ] ℂ)
        (CanonicalBundle 𝓘(ℂ, ℂ × ℂ) (OnePoint ℂ × OnePoint ℂ))
        (finBasis ℂ (ℂ × ℂ)).finrank_continuousAlternatingMap_eq_one)).down = -2 := by
  rw [lineFirstChernClass_eq_neg_firstChernClass_tangentSpace,
    firstChernClass_tangentSpace_onePoint_prod_self, map_neg, map_add,
    eval_secondRuling_fst, eval_secondRuling_snd, ULift.neg_down, ULift.add_down,
    ULift.zero_down, zero_add]
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ),
    evalFundamentalClass_lineFirstChernClass_tangentSpace_onePoint]

/-- The real tangent bundle of `ℙ¹ × ℙ¹` has vanishing second Stiefel--Whitney class, for every
continuous fibre metric. -/
theorem tangentStiefelWhitneyClass_two_onePoint_prod_eq_zero
    (gR : ContinuousRiemannianMetric (ℂ × ℂ)
      (TangentSpace 𝓘(ℝ, ℂ × ℂ) : OnePoint ℂ × OnePoint ℂ → Type)) :
    tangentStiefelWhitneyClass gR 2 = 0 := by
  apply (tangentStiefelWhitneyClass_two_eq_zero_iff_canonicalClass_eq_two_smul gR).2
  let u := firstChernClass ℂ (OnePoint.twistCore (𝕜 := ℂ) 1).Fiber
  let a := TopCat.singularCohomologyMap
    (TopCat.ofHom (ContinuousMap.fst : C(OnePoint ℂ × OnePoint ℂ, OnePoint ℂ))) 2 u
  let b := TopCat.singularCohomologyMap
    (TopCat.ofHom (ContinuousMap.snd : C(OnePoint ℂ × OnePoint ℂ, OnePoint ℂ))) 2 u
  refine ⟨-(TopCat.of (OnePoint ℂ × OnePoint ℂ)).uliftIntegralCohomologyEquiv 2 (a + b), ?_⟩
  rw [lineFirstChernClass_eq_neg_firstChernClass_tangentSpace,
    firstChernClass_tangentSpace_onePoint_prod_self,
    firstChernClass_tangentSpace_onePoint_eq_two_twistOne]
  simp only [u, a, b, map_neg, map_add]
  abel

end TauCeti.CanonicalBundle
