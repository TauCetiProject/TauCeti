/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Dual.InnerProduct
public import TauCeti.Analysis.InnerProductSpace.RealModule
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Dual.ComplexLinear
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.LocalFrame

/-!
# The Hermitian metric of the dual bundle

Let `V` be a complex vector bundle of finite rank with a Hermitian metric over a real manifold. The
fibres of the dual bundle `x ↦ V x →L[ℂ] ℂ` carry the inner product `⟪φ, ψ⟫ = ⟪ψ♯, φ♯⟫`
(`InnerProductSpace.instStrongDual`), where `φ♯` is the vector representing `φ`.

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

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] {b : P → M}
  {φ : Π p, V (b p) →L[ℂ] ℂ} {s : Set P} {p : P}

/-- The vectors representing a `C^n` section along `b` of the complex dual bundle for a `C^n`
Hermitian metric form a `C^n` section along `b`. -/
theorem ContMDiffWithinAt.toDual_symm_bundle [IsContMDiffRiemannianBundle I n F V]
    (hφ : ContMDiffWithinAt IP (I.prod 𝓘(ℝ, F →L[ℂ] ℂ)) n
      (fun q ↦ TotalSpace.mk' (F →L[ℂ] ℂ) (E := fun y ↦ V y →L[ℂ] Trivial M ℂ y) (b q) (φ q)) s p) :
    ContMDiffWithinAt IP (I.prod 𝓘(ℝ, F)) n
      (fun q ↦ TotalSpace.mk' F (b q) ((InnerProductSpace.toDual ℂ (V (b q))).symm (φ q))) s p := by
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  have hb : ContMDiffWithinAt IP I n b s p := (contMDiffWithinAt_totalSpace_iff.1 hφ).1
  have hL : ContMDiffWithinAt IP (I.prod 𝓘(ℝ, ℂ →L[ℝ] ℝ)) n
      (fun q ↦ TotalSpace.mk' (ℂ →L[ℝ] ℝ) (E := fun y ↦ Trivial M ℂ y →L[ℝ] Trivial M ℝ y) (b q)
        Complex.reCLM) s p :=
    (TauCeti.contMDiff_const_trivialHom Complex.reCLM (b p)).comp_contMDiffWithinAt p hb
  have hre : ContMDiffWithinAt IP (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun q ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial M ℝ y) (b q)
        (Complex.reCLM.comp ((φ q).restrictScalars ℝ))) s p :=
    hL.clm_bundle_comp (V₂ := Trivial M ℂ) (V₃ := Trivial M ℝ)
      (hφ.clm_bundle_restrictScalars (W := Trivial M ℂ))
  simpa only [Function.comp_apply,
    InnerProductSpace.inverse_innerSL_reCLM_comp_restrictScalars] using
    ((IsContMDiffRiemannianBundle.contMDiff_innerSL_inverse (I := I) (n := n) (F := F) (V := V)
      (b p)).comp_contMDiffWithinAt p hb).clm_bundle_apply hre

/-- The vectors representing a section along `b` of the complex dual bundle differentiable at a
point, for a `C¹` Hermitian metric, form a section along `b` differentiable at that point. -/
theorem MDifferentiableAt.toDual_symm_bundle [IsContMDiffRiemannianBundle I 1 F V]
    (hφ : MDifferentiableAt IP (I.prod 𝓘(ℝ, F →L[ℂ] ℂ))
      (fun q ↦ TotalSpace.mk' (F →L[ℂ] ℂ) (E := fun y ↦ V y →L[ℂ] Trivial M ℂ y) (b q) (φ q)) p) :
    MDifferentiableAt IP (I.prod 𝓘(ℝ, F))
      (fun q ↦ TotalSpace.mk' F (b q) ((InnerProductSpace.toDual ℂ (V (b q))).symm (φ q))) p := by
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  have hb : MDifferentiableAt IP I b p := ((mdifferentiableAt_totalSpace_iff _ _).1 hφ).1
  have hL : MDifferentiableAt IP (I.prod 𝓘(ℝ, ℂ →L[ℝ] ℝ))
      (fun q ↦ TotalSpace.mk' (ℂ →L[ℝ] ℝ) (E := fun y ↦ Trivial M ℂ y →L[ℝ] Trivial M ℝ y) (b q)
        Complex.reCLM) p :=
    ((TauCeti.contMDiff_const_trivialHom (n := 1) Complex.reCLM).mdifferentiableAt
      one_ne_zero).comp p hb
  have hre : MDifferentiableAt IP (I.prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun q ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial M ℝ y) (b q)
        (Complex.reCLM.comp ((φ q).restrictScalars ℝ))) p :=
    hL.clm_bundle_comp (V₂ := Trivial M ℂ) (V₃ := Trivial M ℝ)
      (hφ.clm_bundle_restrictScalars (W := Trivial M ℂ))
  simpa only [Function.comp_apply,
    InnerProductSpace.inverse_innerSL_reCLM_comp_restrictScalars] using
    (((IsContMDiffRiemannianBundle.contMDiff_innerSL_inverse (I := I) (n := 1) (F := F) (V := V)
      (b p)).mdifferentiableAt one_ne_zero).comp p hb).clm_bundle_apply hre

namespace TauCeti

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
      rw [inner_real_eq_re_inner ℂ, inner_real_eq_re_inner ℂ, StrongDual.inner_eq_inner_toDual_symm]

end TauCeti
