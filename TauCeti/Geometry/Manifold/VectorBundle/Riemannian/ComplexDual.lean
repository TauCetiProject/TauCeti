/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.RealModule
public import TauCeti.Analysis.InnerProductSpace.StrongDual
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.LocalFrame

/-!
# The Hermitian metric of the dual bundle

Let `V` be a complex vector bundle of finite rank with a Hermitian metric over a real manifold. The
fibres of the dual bundle `x ↦ V x →L[ℂ] ℂ` carry the inner product `⟪φ, ψ⟫ = ⟪ψ♯, φ♯⟫`
(`StrongDual.innerProductSpace`), where `φ♯` is the vector representing `φ`.

If the metric of `V` is `C^n`, then `φ ↦ φ♯` takes `C^n` sections of the dual bundle to `C^n`
sections of `V` (`ContMDiffWithinAt.toDual_symm_bundle`), since `φ♯` is the vector which represents
the real part of `φ` for the real part of the metric. Hence the metric of the dual bundle is `C^n`
(`TauCeti.isContMDiffRiemannianBundle_complexDual`).
-/

public section

open Bundle Module Set
open scoped ContDiff InnerProductSpace Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [∀ x, CompleteSpace (V x)]

/-- The vector which represents a complex functional for a Hermitian inner product represents its
real part for the real part of the inner product. -/
private theorem inverse_innerSL_re_eq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [InnerProductSpace ℂ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W] (φ : W →L[ℂ] ℂ) :
    (innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ).inverse (Complex.reCLM.comp (φ.restrictScalars ℝ)) =
      (InnerProductSpace.toDual ℂ W).symm φ := by
  rw [InnerProductSpace.isInvertible_innerSL.inverse_apply_eq]
  ext w
  rw [innerSL_apply_apply, TauCeti.inner_real_eq_re_inner ℂ, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply,
    RCLike.re_eq_complex_re]

omit [∀ x, CompleteSpace (V x)] [∀ x, InnerProductSpace ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [VectorBundle ℂ F V] [FiniteDimensional ℂ F] in
/-- In coordinates, taking the real part of a complex valued covector is composition with the real
part. -/
private theorem inCoordinates_reCLM_comp (φ : Π x, V x →L[ℝ] ℂ) (x y : M) :
    ContinuousLinearMap.inCoordinates F V ℝ (Trivial M ℝ) x y x y (Complex.reCLM.comp (φ y)) =
      Complex.reCLM.comp
        (ContinuousLinearMap.inCoordinates F V ℂ (Trivial M ℂ) x y x y (φ y)) := by
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
  rfl

/-- The vectors representing a `C^n` section of the complex dual bundle for a `C^n` Hermitian metric
form a `C^n` section. -/
theorem ContMDiffWithinAt.toDual_symm_bundle [IsContMDiffRiemannianBundle I n F V]
    {φ : Π x, V x →L[ℂ] ℂ} {s : Set M} {x : M}
    (hφ : ContMDiffWithinAt I (I.prod 𝓘(ℝ, F →L[ℂ] ℂ)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℂ] ℂ) (E := fun y ↦ V y →L[ℂ] Trivial M ℂ y) y (φ y)) s x) :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F y ((InnerProductSpace.toDual ℂ (V y)).symm (φ y))) s x := by
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  have hre : ContMDiffWithinAt I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial M ℝ y) y
        (Complex.reCLM.comp ((φ y).restrictScalars ℝ))) s x := by
    have h := (contMDiffWithinAt_hom_bundle _).1 hφ.clm_bundle_restrictScalars
    refine (contMDiffWithinAt_hom_bundle _).2 ⟨h.1, ?_⟩
    exact ((contMDiffWithinAt_const (c := Complex.reCLM)).clm_comp h.2).congr
      (fun y _ ↦ inCoordinates_reCLM_comp (fun z ↦ (φ z).restrictScalars ℝ) x y)
      (inCoordinates_reCLM_comp (fun z ↦ (φ z).restrictScalars ℝ) x x)
  simpa only [inverse_innerSL_re_eq] using
    ((IsContMDiffRiemannianBundle.contMDiff_innerSL_inverse (I := I) (n := n) (F := F) (V := V)
      x).contMDiffWithinAt (s := s)).clm_bundle_apply hre

/-- The vectors representing a section of the complex dual bundle differentiable at a point, for a
`C¹` Hermitian metric, form a section differentiable at that point. -/
theorem MDifferentiableAt.toDual_symm_bundle [IsContMDiffRiemannianBundle I 1 F V]
    {φ : Π x, V x →L[ℂ] ℂ} {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, F →L[ℂ] ℂ))
      (fun y ↦ TotalSpace.mk' (F →L[ℂ] ℂ) (E := fun y ↦ V y →L[ℂ] Trivial M ℂ y) y (φ y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F y ((InnerProductSpace.toDual ℂ (V y)).symm (φ y))) x := by
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  have hre : MDifferentiableAt I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial M ℝ y) y
        (Complex.reCLM.comp ((φ y).restrictScalars ℝ))) x := by
    have h := (mdifferentiableAt_hom_bundle _).1 hφ.clm_bundle_restrictScalars
    refine (mdifferentiableAt_hom_bundle _).2 ⟨h.1, ?_⟩
    exact (mdifferentiableAt_const.clm_comp h.2).congr_of_eventuallyEq
      (.of_forall fun y ↦ inCoordinates_reCLM_comp (fun z ↦ (φ z).restrictScalars ℝ) x y)
  simpa only [inverse_innerSL_re_eq] using
    ((IsContMDiffRiemannianBundle.contMDiff_innerSL_inverse (I := I) (n := 1) (F := F) (V := V)
      x).mdifferentiableAt one_ne_zero).clm_bundle_apply hre

namespace TauCeti

attribute [local instance] StrongDual.innerProductSpace

-- The real structure of the fibres of the dual bundle is that of their real inner products, and not
-- the one induced by the real structure of `ℂ`.
attribute [local instance high] InnerProductSpace.realModule InnerProductSpace.realSMul

/-- **The Hermitian metric of the dual bundle is `C^n`.** If the Hermitian metric of a complex
bundle `V` of finite rank over a real manifold is `C^n`, so is the metric `⟪φ, ψ⟫ = ⟪ψ♯, φ♯⟫` of its
dual bundle. The real inner products on the fibres of the dual bundle are arbitrary ones with the
norm of the dual, hence equal to the real part of its Hermitian metric. -/
instance isContMDiffRiemannianBundle_complexDual
    [IsContMDiffRiemannianBundle I n F V] [∀ x, InnerProductSpace ℝ (V x →L[ℂ] Trivial M ℂ x)]
    [VectorBundle ℝ (F →L[ℂ] ℂ) (fun x ↦ V x →L[ℂ] Trivial M ℂ x)]
    [ContMDiffVectorBundle n (F →L[ℂ] ℂ) (fun x ↦ V x →L[ℂ] Trivial M ℂ x) I] :
    IsContMDiffRiemannianBundle I n (F →L[ℂ] ℂ) (fun x ↦ V x →L[ℂ] Trivial M ℂ x) := by
  have : FiniteDimensional ℝ (F →L[ℂ] ℂ) := FiniteDimensional.trans ℝ ℂ _
  refine isContMDiffRiemannianBundle_of_contMDiffOn_inner_localFrame (finBasis ℝ (F →L[ℂ] ℂ))
    fun x i k ↦ ?_
  have hs (i) : ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℂ] ℂ)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℂ] ℂ) (E := fun y ↦ V y →L[ℂ] Trivial M ℂ y) y
        ((trivializationAt (F →L[ℂ] ℂ) (fun x ↦ V x →L[ℂ] Trivial M ℂ x) x).localFrame
          (finBasis ℝ (F →L[ℂ] ℂ)) i y))
      (trivializationAt (F →L[ℂ] ℂ) (fun x ↦ V x →L[ℂ] Trivial M ℂ x) x).baseSet :=
    Trivialization.contMDiffOn_localFrame_baseSet n
      (trivializationAt (F →L[ℂ] ℂ) (fun x ↦ V x →L[ℂ] Trivial M ℂ x) x) (finBasis ℝ (F →L[ℂ] ℂ)) i
  -- The real inner product of two functionals is that of the vectors representing them.
  have hs' (i) := fun y hy ↦ (hs i y hy).toDual_symm_bundle
  exact (ContMDiffOn.inner_bundle (hs' k) (hs' i)).congr fun y _ ↦ by
      rw [inner_real_eq_re_inner ℂ, inner_real_eq_re_inner ℂ, StrongDual.inner_eq]

end TauCeti
