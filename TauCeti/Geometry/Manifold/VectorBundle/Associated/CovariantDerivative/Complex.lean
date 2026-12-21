/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Topology.Algebra.Module.ComplexSmulI

/-!
# Multiplication by `i` is parallel for connections induced on complex associated bundles

Let `P → B` be a smooth principal `G`-bundle and `F` a complex representation of `G`. A connection
form `A` on `P` induces a covariant derivative `∇` on the associated bundle `P ×_G F`
(`TauCeti.AssociatedBundle.covariantDerivative`), which is complex linear
(`TauCeti.AssociatedBundle.covariantDerivative_const_smul`). Equivalently, fibrewise
multiplication by `i` (`Complex.smulIEquiv`), a field of real endomorphisms of `P ×_G F`, is
parallel: its covariant derivative for the connection induced on the endomorphism bundle vanishes
(`TauCeti.AssociatedBundle.hom_smulIEquiv_eq_zero`). This is the form in which the complex
structure of a bundle of spinors enters results stated for real bundles with a parallel field of
complex structures, such as the canonical line of a `Spinᶜ` structure.
-/

public section

noncomputable section

open Bundle FiberBundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.AssociatedBundle

variable {B G F : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [SMulCommClass G ℂ F]

/-- **Multiplication by `i` is parallel.** For a connection form `A` and a complex representation
`F`, fibrewise multiplication by `i` on `P ×_G F` has vanishing covariant derivative for the
connection that the covariant derivative induced by `A` defines on the endomorphism bundle. -/
@[simp]
theorem hom_smulIEquiv_eq_zero [ContMDiffVectorBundle 1 F (AssociatedBundle G P F) IB]
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (x : B) :
    (covariantDerivative (F := F) A).hom (covariantDerivative A)
      (fun y ↦ (Complex.smulIEquiv (AssociatedBundle G P F y)).toContinuousLinearMap) x = 0 := by
  by_cases hJ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ AssociatedBundle G P F z →L[ℝ] AssociatedBundle G P F z) y
      (Complex.smulIEquiv (AssociatedBundle G P F y)).toContinuousLinearMap) x
  · ext v ψ
    rw [CovariantDerivative.hom_apply_eq_extend _ _ hJ v ψ]
    simp only [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply]
    rw [covariantDerivative_const_smul (𝕜 := ℂ) A (mdifferentiableAt_extend IB F ψ) Complex.I v]
    simp
  · exact CovariantDerivative.hom_eq_zero_of_not_mdifferentiableAt _ _ hJ

end TauCeti.AssociatedBundle
