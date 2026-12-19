/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative.Hom

/-!
# Second covariant derivatives of the tangent curvature

The second derivative of bundle curvature uses the connection induced on the bundle of curvature
maps by the bundle and tangent connections. The Ricci identity computes the difference upon
swapping the two derivative directions. The cyclic and skew identities of the first
curvature derivative persist under further differentiation.

## References

* P. Topping, *Lectures on the Ricci Flow*, Cambridge University Press (2006), Section 2.4,
  Proposition 2.4.1.
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
-/

public noncomputable section

open Bundle FiberBundle
open scoped ContDiff InnerProductSpace Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section BundleCurvature

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative covT ∞]

/-- The second covariant derivative of bundle curvature, evaluated in order on the two
derivative directions, the two curvature directions, and the vector acted on by curvature. -/
def secondCovariantDerivativeCurvatureTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →L[ℝ]
      TangentSpace I x →L[ℝ] V x →L[ℝ] V x :=
  (covT.hom (covT.hom (cov.hom cov))).secondCovariantDerivative
    covT cov.curvatureTensorCLM x

/-- The second covariant derivative of curvature unfolds to the second covariant derivative
of `curvatureTensorCLM` for the connection induced on the iterated Hom bundle. -/
theorem secondCovariantDerivativeCurvatureTensor_def (x : M)
    (a b u v : TangentSpace I x) (w : V x) :
    cov.secondCovariantDerivativeCurvatureTensor covT x a b u v w =
      (covT.hom (covT.hom (cov.hom cov))).secondCovariantDerivative
        covT cov.curvatureTensorCLM x a b u v w := (rfl)

/-- The second derivative of curvature is the induced Hom derivative of the first derivative.
The first two arguments give the outer and inner differentiation directions. -/
theorem secondCovariantDerivativeCurvatureTensor_eq_hom (x : M)
    (a b u v : TangentSpace I x) (w : V x) :
    cov.secondCovariantDerivativeCurvatureTensor covT x a b u v w =
      (covT.hom (covT.hom (covT.hom (cov.hom cov))))
        (cov.derivCurvatureTensorCLM covT) x a b u v w := by
  have h := (covT.hom (covT.hom (cov.hom cov))).secondCovariantDerivative_eq_hom_apply covT
    cov.contMDiff_curvatureTensorCLM x a b
  have hderiv : (covT.hom (covT.hom (cov.hom cov))) cov.curvatureTensorCLM =
      cov.derivCurvatureTensorCLM covT :=
    funext fun y ↦ (cov.derivCurvatureTensorCLM_eq_hom covT y).symm
  simpa only [secondCovariantDerivativeCurvatureTensor, hderiv] using
    congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
      V x →L[ℝ] V x ↦ B u v w) h

/-- Where the tangent connection has zero torsion, the commutator of the second derivatives of
bundle curvature acts on its output and subtracts the curvature actions on its three inputs. -/
theorem secondCovariantDerivativeCurvatureTensor_sub_swap (x : M) (ht : covT.torsion x = 0)
    (a b u v : TangentSpace I x) (w : V x) :
    let K := cov.curvatureTensor x
    let KT := covT.curvatureTensor x
    cov.secondCovariantDerivativeCurvatureTensor covT x a b u v w -
        cov.secondCovariantDerivativeCurvatureTensor covT x b a u v w =
      K a b (K u v w) - K (KT a b u) v w - K u (KT a b v) w - K u v (K a b w) := by
  let covR := covT.hom (covT.hom (cov.hom cov))
  have h := covR.secondCovariantDerivative_sub_swap_of_torsion_eq_zero covT ht
    cov.contMDiff_curvatureTensorCLM a b
  have he := congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
    V x →L[ℝ] V x ↦ B u v w) h
  simp only [covR, sub_apply, curvatureTensor_hom_apply,
    curvatureTensorCLM_apply] at he
  dsimp only
  simp only [secondCovariantDerivativeCurvatureTensor]
  rw [he]
  abel

/-- Evaluation of the second derivative of curvature, with one correction for the
derivative of each input of the first curvature derivative. -/
theorem secondCovariantDerivativeCurvatureTensor_apply
    {S T U : ∀ y : M, TangentSpace I y} {W : ∀ y : M, V y} {x : M}
    (hS : MDiffAt (T% S) x) (hT : MDiffAt (T% T) x)
    (hU : MDiffAt (T% U) x) (hW : MDiffAt (T% W) x) (a : TangentSpace I x) :
    let B := cov.derivCurvatureTensorCLM covT
    cov.secondCovariantDerivativeCurvatureTensor covT x a (S x) (T x) (U x) (W x) =
      cov (fun y ↦ B y (S y) (T y) (U y) (W y)) x a -
        B x (covT S x a) (T x) (U x) (W x) - B x (S x) (covT T x a) (U x) (W x) -
        B x (S x) (T x) (covT U x a) (W x) - B x (S x) (T x) (U x) (cov W x a) := by
  rw [secondCovariantDerivativeCurvatureTensor_eq_hom]
  have hST := cov.mdifferentiableAt_derivCurvatureTensorCLM_apply₂ covT hS hT
  dsimp only
  rw [hom_hom_apply covT covT (covT.hom (cov.hom cov))
    (cov.mdifferentiableAt_derivCurvatureTensorCLM covT x) hS hT]
  simp only [sub_apply]
  rw [hom_hom_apply covT cov cov hST hU hW]
  abel

/-- Differentiating the second Bianchi identity keeps the cyclic sum zero with the
outer derivative direction fixed, where the tangent connection is torsion-free near `x`. -/
theorem secondCovariantDerivativeCurvatureTensor_cyclic_eq_zero
    (x : M) (ht : ∀ᶠ y in 𝓝 x, covT.torsion y = 0) (a b u v : TangentSpace I x) (w : V x) :
    cov.secondCovariantDerivativeCurvatureTensor covT x a b u v w +
      cov.secondCovariantDerivativeCurvatureTensor covT x a u v b w +
      cov.secondCovariantDerivativeCurvatureTensor covT x a v b u w = 0 := by
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Q, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I F ∞ w
  let D := cov.derivCurvatureTensorCLM covT
  have hcyc := cov.derivCurvatureTensorCLM_cyclic_apply_eq_zero covT
  have hBx := hB.mdifferentiableAt (x := x) (by simp)
  have hUx := hU.mdifferentiableAt (x := x) (by simp)
  have hVx := hV.mdifferentiableAt (x := x) (by simp)
  have hWx := hW.mdifferentiableAt (x := x) (by simp)
  have h1 := cov.mdifferentiableAt_derivCurvatureTensorCLM_apply covT hBx hUx hVx hWx
  have h2 := cov.mdifferentiableAt_derivCurvatureTensorCLM_apply covT hUx hVx hBx hWx
  have h3 := cov.mdifferentiableAt_derivCurvatureTensorCLM_apply covT hVx hBx hUx hWx
  have hzero : ∀ᶠ y in 𝓝 x, ((fun y ↦ D y (B y) (U y) (Q y) (W y)) +
        (fun y ↦ D y (U y) (Q y) (B y) (W y)) +
        (fun y ↦ D y (Q y) (B y) (U y) (W y))) y = 0 :=
    ht.mono fun y hy ↦ hcyc y hy (B y) (U y) (Q y) (W y)
  have hd := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem
    (mdifferentiableAt_add_section (mdifferentiableAt_add_section h1 h2) h3) hzero
  have hdz := congrArg (fun A : TangentSpace I x →L[ℝ] V x ↦ A a) hd
  -- The pointwise zero function in the eventual equality is definitionally the zero section.
  change _ = cov (0 : ∀ y, V y) x a at hdz
  rw [cov.isCovariantDerivativeOnUniv.add (mdifferentiableAt_add_section h1 h2) h3,
    cov.isCovariantDerivativeOnUniv.add h1 h2, add_apply, add_apply,
    cov.isCovariantDerivativeOnUniv.zero, zero_apply] at hdz
  rw [cov.secondCovariantDerivativeCurvatureTensor_apply covT hBx hUx hVx hWx,
    cov.secondCovariantDerivativeCurvatureTensor_apply covT hUx hVx hBx hWx,
    cov.secondCovariantDerivativeCurvatureTensor_apply covT hVx hBx hUx hWx]
  have hB' := hcyc x ht.self_of_nhds (covT B x a) (U x) (Q x) (W x)
  have hU' := hcyc x ht.self_of_nhds (B x) (covT U x a) (Q x) (W x)
  have hV' := hcyc x ht.self_of_nhds (B x) (U x) (covT Q x a) (W x)
  have hW' := hcyc x ht.self_of_nhds (B x) (U x) (Q x) (cov W x a)
  calc
    _ = (cov (fun y ↦ D y (B y) (U y) (Q y) (W y)) x a +
          cov (fun y ↦ D y (U y) (Q y) (B y) (W y)) x a +
          cov (fun y ↦ D y (Q y) (B y) (U y) (W y)) x a) -
        (D x (covT B x a) (U x) (Q x) (W x) + D x (U x) (Q x) (covT B x a) (W x) +
          D x (Q x) (covT B x a) (U x) (W x)) -
        (D x (B x) (covT U x a) (Q x) (W x) + D x (covT U x a) (Q x) (B x) (W x) +
          D x (Q x) (B x) (covT U x a) (W x)) -
        (D x (B x) (U x) (covT Q x a) (W x) + D x (U x) (covT Q x a) (B x) (W x) +
          D x (covT Q x a) (B x) (U x) (W x)) -
        (D x (B x) (U x) (Q x) (cov W x a) + D x (U x) (Q x) (B x) (cov W x a) +
          D x (Q x) (B x) (U x) (cov W x a)) := by
      dsimp only [D]
      abel
    _ = 0 := by rw [hdz, hB', hU', hV', hW', sub_zero, sub_zero, sub_zero, sub_zero]

/-- The second derivative of curvature remains antisymmetric in the curvature directions. -/
theorem secondCovariantDerivativeCurvatureTensor_antisymm
    (x : M) (a b u v : TangentSpace I x) (w : V x) :
    cov.secondCovariantDerivativeCurvatureTensor covT x a b u v w =
      -cov.secondCovariantDerivativeCurvatureTensor covT x a b v u w := by
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Q, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I F ∞ w
  let D := cov.derivCurvatureTensorCLM covT
  have hskew (y : M) (b u v : TangentSpace I y) (w : V y) : D y b u v w = -D y b v u w := by
    simp only [D, derivCurvatureTensorCLM_apply]
    rw [cov.derivCurvatureTensor_antisymm covT y b u v, LinearMap.neg_apply]
  have hBx := hB.mdifferentiableAt (x := x) (by simp)
  have hUx := hU.mdifferentiableAt (x := x) (by simp)
  have hVx := hV.mdifferentiableAt (x := x) (by simp)
  have hWx := hW.mdifferentiableAt (x := x) (by simp)
  have hf : (fun y ↦ D y (B y) (U y) (Q y) (W y)) =
      -(fun y ↦ D y (B y) (Q y) (U y) (W y)) :=
    funext fun y ↦ hskew y _ _ _ _
  have hd := congrArg (fun S : ∀ y, V y ↦ cov S x a) hf
  rw [cov.isCovariantDerivativeOnUniv.neg
    (cov.mdifferentiableAt_derivCurvatureTensorCLM_apply covT hBx hVx hUx hWx), neg_apply] at hd
  rw [cov.secondCovariantDerivativeCurvatureTensor_apply covT hBx hUx hVx hWx,
    cov.secondCovariantDerivativeCurvatureTensor_apply covT hBx hVx hUx hWx]
  dsimp only [D] at hd hskew
  rw [hd, hskew x (covT B x a) (U x) (Q x) (W x),
    hskew x (B x) (covT U x a) (Q x) (W x), hskew x (B x) (U x) (covT Q x a) (W x),
    hskew x (B x) (U x) (Q x) (cov W x a)]
  abel

/-- The second curvature derivative vanishes when both curvature directions coincide. -/
@[simp] theorem secondCovariantDerivativeCurvatureTensor_self
    (x : M) (a b u : TangentSpace I x) (w : V x) :
    cov.secondCovariantDerivativeCurvatureTensor covT x a b u u w = 0 := by
  have h := cov.secondCovariantDerivativeCurvatureTensor_antisymm covT x a b u u w
  linear_combination (norm := module) (1 / 2 : ℝ) • h

end BundleCurvature

end CovariantDerivative
