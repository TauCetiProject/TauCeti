/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.DifferentialOperator
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Composition

/-!
# Parallel homomorphisms commute with the formal adjoints

Let `V` and `W` be vector bundles with connections over a Riemannian manifold `M`, and `A : V → W` a
bundle homomorphism which is parallel for the connection induced on `Hom(V, W)`. Then `A` commutes
with the covariant derivative of `V`-valued one-forms, `∇ (A ∘ α) = A ∘ ∇ α`, and so with the
metric traces of covariant derivatives which define the formal adjoint `∇*` on one-forms and the
exterior codifferential `d_∇*` on two-forms. The homomorphism need not preserve metrics.

## Main results

* `CovariantDerivative.formalAdjoint_comp_of_hom_eq_zero`: `∇* (A ∘ α) = A (∇* α)`.
* `CovariantDerivative.smoothExteriorCodifferential_apply_of_hom_eq_zero`:
  `d_∇* (A ∘ η) = A ∘ d_∇* η`.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.1 (the operators `d_A` and `d_A*`).
-/

public section

open Bundle FiberBundle Riemannian.Tensor TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  {W : M → Type*} [TopologicalSpace (TotalSpace K W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle K W] [VectorBundle ℝ K W]
  (covV : _root_.CovariantDerivative I F V) (covW : _root_.CovariantDerivative I K W)
  {A : Π x : M, V x →L[ℝ] W x} {x : M}

section FormalAdjoint

variable [IsManifold I 2 M] [ContMDiffVectorBundle 1 F V I]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))

/-- **A parallel homomorphism commutes with the formal adjoint on one-forms.** If the bundle
homomorphism `A : V → W` is parallel at `x`, then `∇* (A ∘ α) = A (∇* α)` at `x` for every
`V`-valued one-form `α` differentiable at `x`. -/
theorem formalAdjoint_comp_of_hom_eq_zero [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {α : Π x : M, TangentSpace I x →L[ℝ] V x}
    (hA : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] K) (E := fun z ↦ V z →L[ℝ] W z) y (A y)) x)
    (hpar : covV.hom covW A x = 0)
    (hα : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (α y)) x) :
    covW.formalAdjoint covT (fun y ↦ (A y).comp (α y)) x = A x (covV.formalAdjoint covT α x) := by
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [formalAdjoint_eq_sum _ _ _ _ b, formalAdjoint_eq_sum _ _ _ _ b, map_neg, map_sum]
  simp [covT.hom_comp covV covW hα hA, hpar]

end FormalAdjoint

section Codifferential

variable [T2Space M] [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]
  [ContMDiffVectorBundle ∞ K W I] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [ContMDiffCovariantDerivative covV ∞] [ContMDiffCovariantDerivative covW ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative covT ∞]

/-- **A parallel homomorphism commutes with the exterior codifferential of two-forms.** Let the
bundle homomorphism `A : V → W` be parallel at `x`, and let `η` and `η'` be smooth two-forms with
values in `V` and `W` with `η' = A ∘ η`. Then `d_∇* η' = A ∘ d_∇* η` at `x`. -/
theorem smoothExteriorCodifferential_apply_of_hom_eq_zero
    {η : Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯}
    {η' : Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] K, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] W x⟯}
    (hη : ∀ y v, η' y v = A y (η y v))
    (hA : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] K) (E := fun z ↦ V z →L[ℝ] W z) y (A y)) x)
    (hpar : covV.hom covW A x = 0) :
    covW.smoothExteriorCodifferential covT η' x =
      (A x).comp (covV.smoothExteriorCodifferential covT η x) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 K W I := .of_le (n := ∞) (by simp)
  set ζ := SmoothBundleForm.toBilinearSection (SmoothBundleForm.ofContMDiffSection η)
  set ζ' := SmoothBundleForm.toBilinearSection (SmoothBundleForm.ofContMDiffSection η')
  have hζ (y) (u : TangentSpace I y) : ζ' y u = (A y).comp (ζ y u) := by
    ext w
    simpa [ζ, ζ'] using hη y ![u, w]
  -- The second-order covariant derivative of `ζ' = A ∘ ζ`, by the Leibniz rule in the first slot.
  have key (v u : TangentSpace I x) : covT.hom (covT.hom covW) ζ' x v u =
      (A x).comp (covT.hom (covT.hom covV) ζ x v u) := by
    have hu := mdifferentiableAt_extend I E u
    rw [hom_apply_eq_extend _ _ ζ'.mdifferentiableAt, hom_apply_eq_extend _ _ ζ.mdifferentiableAt,
      funext fun y ↦ hζ y _, hζ,
      covT.hom_comp covV covW (ζ.mdifferentiableAt.clm_bundle_apply hu) hA, hpar]
    ext w
    simp
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [smoothExteriorCodifferential_apply, smoothExteriorCodifferential_apply,
    smoothFormalAdjoint_apply, smoothFormalAdjoint_apply, formalAdjoint_eq_sum _ _ _ _ b,
    formalAdjoint_eq_sum _ _ _ _ b]
  simp only [ζ, ζ'] at key
  ext w
  simp [key]

end Codifferential

end CovariantDerivative
