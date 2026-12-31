/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.ChernConnection.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ComplexDual
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ChernConnection.Dual
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.Bilinear
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The Chern connection of the dual bundle

Let `V` be a holomorphic vector bundle with a Hermitian metric over a complex manifold. For the dual
metric `⟪φ, ψ⟫ = ⟪ψ♯, φ♯⟫` on `V*` (`StrongDual.innerProductSpace`), where `φ♯` is the
vector representing `φ`, the Chern connection of `V*` is the dual of the Chern connection of `V`:

`(∇ φ)(s) = d(φ(s)) - φ(∇ s)`

(`TauCeti.chernConnection_dual_apply`). Equivalently, the conjugate linear Riesz isomorphism is
parallel, `(∇ φ)♯ = ∇ (φ♯)` (`TauCeti.toDual_symm_chernConnection_dual`). The curvature of `V*` is
the negative of the transpose of the curvature of `V`
(`TauCeti.curvatureTensor_chernConnection_dual_apply`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, (12.1)–(12.4).
-/

public section

open Bundle Module Set
open scoped ContDiff InnerProductSpace Manifold TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] StrongDual.innerProductSpace

-- The real structure of the fibres of the dual bundle is that of their real inner products, and not
-- the one induced by the real structure of `ℂ`.
attribute [local instance high] InnerProductSpace.realModule InnerProductSpace.realSMul

open SmoothAlmostComplexStructure (ofComplexManifold)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [∀ x, CompleteSpace (V x)] [∀ x, InnerProductSpace ℝ (V x →L[ℂ] Trivial M ℂ x)]
  [∀ x, IsScalarTower ℝ ℂ (V x →L[ℂ] Trivial M ℂ x)]
  [VectorBundle ℝ (F →L[ℂ] ℂ) (fun x ↦ V x →L[ℂ] Trivial M ℂ x)]

section Connection

variable [ContMDiffVectorBundle 1 F V 𝓘(ℂ, E)] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V]
  {φ : Π x : M, V x →L[ℂ] Trivial M ℂ x} {s : Π x : M, V x} {x : M}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V] [∀ x, CompleteSpace (V x)] in
/-- The product rule for `∂bar` and the pairing of the dual bundle with the bundle. -/
private theorem dbarFunction_dual_apply
    (hφ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℂ] ℂ))
      (fun y ↦ TotalSpace.mk' (F →L[ℂ] ℂ) (E := fun y ↦ V y →L[ℂ] Trivial M ℂ y) y (φ y)) x)
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (ofComplexManifold E M).dbarFunction (fun y ↦ (φ y (s y) : ℂ)) x v =
      dbarSection E (F →L[ℂ] ℂ) φ x v (s x) + φ x (dbarSection E F s x v) := by
  have hφs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦ (φ y (s y) : ℂ)) x :=
    Trivial.mdifferentiableAt_section_iff.1 (hφ.clm_bundle_restrictScalars.clm_bundle_apply hs)
  rw [← dbarSection_trivial hφs]
  exact dbarSection_hom_apply hφ hs v

/-- **The Riesz isomorphism is parallel for the Chern connections of a Hermitian holomorphic bundle
and its dual**: `(∇ φ)♯ = ∇ (φ♯)` at the points where the section `φ` of the dual bundle is real
differentiable. -/
theorem toDual_symm_chernConnection_dual
    (hφ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℂ] ℂ))
      (fun y ↦ TotalSpace.mk' (F →L[ℂ] ℂ) (E := fun y ↦ V y →L[ℂ] Trivial M ℂ y) y (φ y)) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (InnerProductSpace.toDual ℂ (V x)).symm
        (chernConnection E (F →L[ℂ] ℂ) (fun x ↦ V x →L[ℂ] Trivial M ℂ x)
          (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I) φ x v) =
      chernConnection E F V (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I)
        (fun y ↦ (InnerProductSpace.toDual ℂ (V y)).symm (φ y)) x v :=
  (isChernConnection_chernConnection _).map_riesz (isChernConnection_chernConnection _)
    (ρ := fun y φ ↦ (InnerProductSpace.toDual ℂ (V y)).symm φ)
    (fun _ _ _ ↦ (StrongDual.inner_eq _ _).symm) (InnerProductSpace.toDual ℂ (V x)).symm.surjective
    (fun _ h ↦ h.toDual_symm_bundle) (fun φ s hφ hs v ↦ by
      simpa only [InnerProductSpace.toDual_symm_apply] using dbarFunction_dual_apply hφ hs v) hφ v

/-- **The Chern connection of the dual bundle is the dual connection**: for sections `φ` of `V*` and
`s` of `V` real differentiable at `x`, `(∇ φ)(s) = d(φ(s)) - φ(∇ s)` at `x`. -/
theorem chernConnection_dual_apply
    (hφ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℂ] ℂ))
      (fun y ↦ TotalSpace.mk' (F →L[ℂ] ℂ) (E := fun y ↦ V y →L[ℂ] Trivial M ℂ y) y (φ y)) x)
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    chernConnection E (F →L[ℂ] ℂ) (fun x ↦ V x →L[ℂ] Trivial M ℂ x)
        (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I) φ x v (s x) =
      mvfderiv 𝓘(ℝ, E) (fun y ↦ (φ y (s y) : ℂ)) x v - φ x (chernConnection E F V
        (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I) s x v) := by
  rw [eq_sub_iff_add_eq]
  have h := (isChernConnection_chernConnection
      (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I)).mvfderiv_inner_riesz
    (isChernConnection_chernConnection
      (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I))
    (ρ := fun y φ ↦ (InnerProductSpace.toDual ℂ (V y)).symm φ)
    (fun _ _ _ ↦ (StrongDual.inner_eq _ _).symm) (InnerProductSpace.toDual ℂ (V x)).symm.surjective
    (fun _ h ↦ h.toDual_symm_bundle) (fun φ s hφ hs v ↦ by
      simpa only [InnerProductSpace.toDual_symm_apply] using dbarFunction_dual_apply hφ hs v)
    hφ hs v
  simpa only [InnerProductSpace.toDual_symm_apply] using h.symm

end Connection

section Curvature

variable [FiniteDimensional ℂ E] [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

/-- The evaluation `(φ, a) ↦ φ a` as a continuous real bilinear map. -/
private noncomputable def evalReal (x : M) :
    (V x →L[ℂ] Trivial M ℂ x) →L[ℝ] V x →L[ℝ] Trivial M ℂ x :=
  letI : NormedSpace ℝ (V x →L[ℂ] Trivial M ℂ x) := InnerProductSpace.toNormedSpace
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun (φ : V x →L[ℂ] Trivial M ℂ x) (a : V x) ↦ φ a)
    (fun _ _ _ ↦ rfl)
    (fun r φ a ↦ by
      rw [← algebraMap_smul ℂ r φ, ← algebraMap_smul ℂ r (φ a)]
      -- Complex multiples of functionals are evaluated pointwise.
      rfl)
    (fun φ a b ↦ map_add φ a b) (fun r φ a ↦ φ.map_smul_of_tower r a)) 1
    fun φ a ↦ by simpa using φ.le_opNorm a

/-- **The curvature of the dual bundle.** The curvature of the Chern connection of the dual of a
Hermitian holomorphic vector bundle with a smooth metric is the negative of the transpose of the
curvature of the bundle: `(R(u, v) φ)(a) = -φ(R(u, v) a)`. -/
theorem curvatureTensor_chernConnection_dual_apply [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V]
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) (φ : V x →L[ℂ] Trivial M ℂ x) (a : V x) :
    (chernConnection E (F →L[ℂ] ℂ) (fun x ↦ V x →L[ℂ] Trivial M ℂ x)
        (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I)).curvatureTensor
          x u v φ a =
      -φ ((chernConnection E F V
        (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I)).curvatureTensor
          x u v a) := by
  have h := CovariantDerivative.curvatureTensor_clm_apply₂_of_leibniz
    (chernConnection E (F →L[ℂ] ℂ) (fun x ↦ V x →L[ℂ] Trivial M ℂ x) _) (chernConnection E F V _)
    (CovariantDerivative.trivial (I := 𝓘(ℝ, E)) (M := M) ℂ) (m := evalReal)
    (fun φ s hφ hs x ↦
      ContMDiffAt.clm_bundle_apply (ContMDiffWithinAt.clm_bundle_restrictScalars (hφ x)) (hs x))
    (fun φ s x hφ hs v ↦ by
      rw [CovariantDerivative.trivial_apply]
      exact (eq_sub_iff_add_eq.1 (chernConnection_dual_apply hφ hs v)).symm) x u v φ a
  rw [CovariantDerivative.curvatureTensor_trivial] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end Curvature

end TauCeti
