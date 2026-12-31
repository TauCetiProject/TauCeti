/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ScalarOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism.ScalarOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative.Hom
import TauCeti.Topology.VectorBundle.ContinuousSection
import TauCeti.Topology.VectorBundle.Riemannian.OperatorNorm

/-!
# Uniform bounds for the derivatives of an endomorphism field

Let `V` be a Riemannian vector bundle over a compact Riemannian manifold, with a smooth connection
`∇` and a parallel field `J` of endomorphisms, and let `P` be a smooth field of endomorphisms that
commutes with `J`. The derivatives of `P` for a twisted connection `∇' = ∇ + θ ⊗ J` are those for
`∇` (`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism.ScalarOneForm`), and
those are bounded by compactness. So `∇'P`, `∇'²P`, `∇'*∇' P` and `∇'(∇'*∇' P)` are bounded by one
constant that does not depend on the one-form `θ`.

For a complex vector bundle with `J` the multiplication by `i`, this bounds the derivatives of a
complex-linear endomorphism for all the connections `∇ + i θ` at once. In gauge theory `θ` is an
unknown of the equations, and estimates for their solutions need constants independent of it.

## Main results

* `CovariantDerivative.exists_forall_norm_hom_le`: the bound for the derivatives of a smooth
  endomorphism field with one connection.
* `CovariantDerivative.exists_forall_norm_hom_addOneForm_smulRightOneForm_le`: the bound for the
  twists `∇ + θ ⊗ J`, uniform in `θ`.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] {J P : Π x : M, V x →L[ℝ] V x}
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative covT ∞]

-- Compactness arguments need a continuous metric, which the smooth ones are.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **The derivatives of an endomorphism field are bounded.** On a compact manifold let `P` be a
smooth field of endomorphisms of a bundle with a smooth connection `∇`. One constant bounds `∇P`,
`∇²P`, `∇*∇ P` and `∇(∇*∇ P)`. -/
theorem exists_forall_norm_hom_le
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x))) :
    ∃ p ≥ 0, (∀ x, ‖cov.hom cov P x‖ ≤ p) ∧
      (∀ x u w, ‖covT.hom (cov.hom cov) (cov.hom cov P) x u w‖ ≤ p * ‖u‖ * ‖w‖) ∧
      (∀ x, ‖(cov.hom cov).roughLaplacian covT P x‖ ≤ p) ∧
      ∀ x, ‖cov.hom cov ((cov.hom cov).roughLaplacian covT P) x‖ ≤ p := by
  have : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  -- Cache the nested operator norms to bound instance search for the Hom-bundle evaluations.
  let _ : NormedAddCommGroup (F →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (F →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E →L[ℝ] F →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let _ (x : M) : NormedAddCommGroup (V x →L[ℝ] V x) := ContinuousLinearMap.toNormedAddCommGroup
  let _ (x : M) : NormedSpace ℝ (V x →L[ℝ] V x) := ContinuousLinearMap.toNormedSpace
  let _ (x : M) : NormedAddCommGroup (TangentSpace I x →L[ℝ] V x →L[ℝ] V x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ (x : M) : NormedSpace ℝ (TangentSpace I x →L[ℝ] V x →L[ℝ] V x) :=
    ContinuousLinearMap.toNormedSpace
  have hD₁ := (cov.hom cov).contMDiff_covariantDerivative (n := ∞) (by simpa using hP)
  have hD₂ := (covT.hom (cov.hom cov)).contMDiff_covariantDerivative (n := ∞) (by simpa using hD₁)
  have hD₃ := (cov.hom cov).contMDiff_roughLaplacian covT P
  have hD₄ := (cov.hom cov).contMDiff_covariantDerivative (n := ∞) (by simpa using hD₃)
  have hM : IsCompact (Set.univ : Set M) := isCompact_univ
  obtain ⟨p₁, hp₁, h₁⟩ := hM.exists_forall_norm_section_le hD₁.continuous.continuousOn
  obtain ⟨p₂, hp₂, h₂⟩ := hM.exists_forall_norm_section_le (F := E →L[ℝ] E →L[ℝ] F →L[ℝ] F)
    (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x →L[ℝ] V x)
    hD₂.continuous.continuousOn
  obtain ⟨p₃, hp₃, h₃⟩ := hM.exists_forall_norm_section_le hD₃.continuous.continuousOn
  obtain ⟨p₄, hp₄, h₄⟩ := hM.exists_forall_norm_section_le hD₄.continuous.continuousOn
  simp only [Set.mem_univ, forall_const] at h₁ h₂ h₃ h₄
  refine ⟨p₁ + p₂ + p₃ + p₄, by positivity, fun x ↦ (h₁ x).trans (by linarith), fun x u w ↦ ?_,
    fun x ↦ (h₃ x).trans (by linarith), fun x ↦ (h₄ x).trans (by linarith)⟩
  refine (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right
    (((ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right (h₂ x)
      (norm_nonneg u))).trans ?_) (norm_nonneg w))
  gcongr
  linarith

/-- **The derivatives of an endomorphism field are bounded uniformly over the twists.** On a compact
manifold let `P` be a smooth field of endomorphisms commuting with the parallel field `J`. One
constant bounds `∇'P`, `∇'²P`, `∇'*∇' P` and `∇'(∇'*∇' P)` for all the connections
`∇' = ∇ + θ ⊗ J`: since `P` and its derivatives commute with `J`, their derivatives do not depend
on `θ`. -/
theorem exists_forall_norm_hom_addOneForm_smulRightOneForm_le
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hJp : ∀ x, cov.hom cov J x = 0)
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
    (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x)) :
    ∃ p ≥ 0, ∀ θ : SmoothForm I M ℝ 1,
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
      let cov' := cov.addOneForm (smulRightOneForm θ J)
      (∀ x, ‖cov'.hom cov' P x‖ ≤ p) ∧
      (∀ x u w, ‖covT.hom (cov'.hom cov') (cov'.hom cov' P) x u w‖ ≤ p * ‖u‖ * ‖w‖) ∧
      (∀ x, ‖(cov'.hom cov').roughLaplacian covT P x‖ ≤ p) ∧
      ∀ x, ‖cov'.hom cov' ((cov'.hom cov').roughLaplacian covT P) x‖ ≤ p := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  obtain ⟨p, hp, h₁, h₂, h₃, h₄⟩ := exists_forall_norm_hom_le cov covT hP
  have hD₃ := (cov.hom cov).contMDiff_roughLaplacian covT P
  refine ⟨p, hp, fun θ ↦ ?_⟩
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  intro cov'
  have hΔ := roughLaplacian_hom_addOneForm_smulRightOneForm cov covT θ hJs hJp hP hPJ
  refine ⟨fun x ↦ ?_, fun x u w ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hom_addOneForm_smulRightOneForm cov θ J (hP.mdifferentiable (by simp)) hPJ]
    exact h₁ x
  · rw [← secondCovariantDerivative_eq_hom_apply _ _ hP,
      secondCovariantDerivative_hom_addOneForm_smulRightOneForm cov covT θ hJs hJp hP hPJ,
      secondCovariantDerivative_eq_hom_apply _ _ hP]
    exact h₂ x u w
  · rw [hΔ]
    exact h₃ x
  · rw [hΔ, hom_addOneForm_smulRightOneForm cov θ J (hD₃.mdifferentiable (by simp))
      (roughLaplacian_hom_comp_comm cov covT hP hJs hJp hPJ)]
    exact h₄ x

end CovariantDerivative
