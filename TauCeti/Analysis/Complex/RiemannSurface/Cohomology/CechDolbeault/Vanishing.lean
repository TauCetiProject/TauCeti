/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.VectorBundleVanishing
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct
import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.CechDolbeault.Isomorphism

/-!
# Solving `∂bar s = η` in high twists of a vector bundle

Let `V` be a holomorphic vector bundle of finite rank on a compact Riemann surface `X`. This file
shows that after twisting `V` by a high multiple of an effective divisor of positive degree, every
smooth `(0,1)`-form is `∂bar` of a smooth section.

* On a connected surface, this holds for `V((n + 1) p)`, for every point `p` and all large `n`.
* On a connected surface, it holds for `V ⊗ 𝒪(nD)`, for every effective `D ≠ 0` and all large `n`.
* On a disjoint union of compact connected surfaces, with a bundle whose rank may differ from one
  component to another, it holds for `V ⊗ 𝒪(nD)` on every component, for every effective `D` with
  positive degree on every component and all large `n`.

By the Dolbeault isomorphism `TauCeti.dolbeaultEquiv`, the smooth `(0,1)`-forms modulo `∂bar` of
smooth sections are the first cohomology of the sheaf of holomorphic sections. So these statements
are the vanishing theorems for `H¹` of
`TauCeti.Analysis.Complex.RiemannSurface.Cohomology.VectorBundleVanishing`, read on forms. As there,
an effective divisor is given by a list `d` of points, its line bundle `𝒪(d)` is
`TauCeti.divisorCore` of the points of `d` with positive sign, and the fibres of `V ⊗ 𝒪(d)` carry
their module topology.

## Main results

All names are in the namespace `TauCeti.RiemannSurface`.

* `eventually_dbarSmoothL_surjective_iteratedPointTwist`: high multiples of a point.
* `eventually_dbarSmoothL_surjective_tensor_divisorCore`: high multiples of a nonzero effective
  divisor.
* `eventually_dbarSmoothL_surjective_tensor_divisorCore_sigma`: a disjoint union of surfaces.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §§15, 16 and 29.
-/

public section

open Bundle Filter Function
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.RiemannSurface

/-- Real scalars act continuously on the fibres of a tensor product of complex bundles. -/
local instance instContinuousSMulRealTensorProduct {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace (A ⊗[ℂ] B)] [IsModuleTopology ℂ (A ⊗[ℂ] B)] :
    ContinuousSMul ℝ (A ⊗[ℂ] B) :=
  IsScalarTower.continuousSMul ℂ

section Connected

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X] [CompactSpace X]
  [T2Space X] [PreconnectedSpace X]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (V : X → Type) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ω F V 𝓘(ℂ)]

/-- **Every form is exact in a high twist by a point.** Let `V` be a holomorphic vector bundle of
finite rank on a compact connected Riemann surface, and `p` a point. For all large `n`, every smooth
`(0,1)`-form with values in `V((n + 1) p)` is `∂bar` of a smooth section. -/
theorem eventually_dbarSmoothL_surjective_iteratedPointTwist (p : X) :
    ∀ᶠ n in atTop, Surjective (dbarSmoothL F (iteratedPointTwistCore F V p n).Fiber) := by
  filter_upwards
    [eventually_subsingleton_holomorphicSectionCechCohomology_one_iteratedPointTwist_of_finite
      F V p] with n hn
  exact (dbarSmoothL_surjective_iff_subsingleton_holomorphicSectionCechCohomology_one _ _).2 hn

/-- **Every form is exact in a high twist by an effective divisor.** Let `V` be a holomorphic vector
bundle of finite rank on a compact connected Riemann surface, and `D` a nonzero effective divisor.
For all large `n` and every list of points presenting `nD`, every smooth `(0,1)`-form with values in
`V ⊗ 𝒪(nD)` is `∂bar` of a smooth section. -/
theorem eventually_dbarSmoothL_surjective_tensor_divisorCore {D : Multiset X} (hD : D ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ d : List X, (↑d : Multiset X) = n • D →
      ∀ [∀ z, TopologicalSpace (V z ⊗[ℂ] (divisorCore (d.map fun y ↦ (y, true))).Fiber z)]
        [∀ z, IsModuleTopology ℂ (V z ⊗[ℂ] (divisorCore (d.map fun y ↦ (y, true))).Fiber z)],
        Surjective (dbarSmoothL (ProjectiveTensor ℂ F ℂ)
          fun z ↦ V z ⊗[ℂ] (divisorCore (d.map fun y ↦ (y, true))).Fiber z) := by
  filter_upwards
    [eventually_subsingleton_holomorphicSectionCechCohomology_one_tensor_divisorCore F V hD]
    with n hn d hd _ _
  exact (dbarSmoothL_surjective_iff_subsingleton_holomorphicSectionCechCohomology_one _ _).2
    (hn d hd)

end Connected

section Sigma

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.WeilDivisor

variable {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, PreconnectedSpace (X i)] [∀ i, DecidableEq (X i)]
  (F : ι → Type) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
  [∀ i, FiniteDimensional ℂ (F i)] (E : ∀ i, X i → Type)
  [∀ i, TopologicalSpace (TotalSpace (F i) (E i))] [∀ i z, TopologicalSpace (E i z)]
  [∀ i, FiberBundle (F i) (E i)] [∀ i z, AddCommGroup (E i z)] [∀ i z, Module ℂ (E i z)]
  [∀ i, VectorBundle ℂ (F i) (E i)] [∀ i, ContMDiffVectorBundle ω (F i) (E i) 𝓘(ℂ)]
  {D : WeilDivisor (Σ i, X i)}

/-- **Every form is exact in a high twist, on a disconnected surface.** Let `E i` be a holomorphic
vector bundle of finite rank on a compact connected Riemann surface `X i`, for each `i`, and let `D`
be a divisor on the disjoint union of the `X i` which has positive degree on each of them. The ranks
may vary. Then for all large `n` and every family of lists of points presenting `nD`, on every
component every smooth `(0,1)`-form with values in `E i ⊗ 𝒪(nD)` is `∂bar` of a smooth section. Such
lists exist for `n > 0` only if `D` is effective. -/
theorem eventually_dbarSmoothL_surjective_tensor_divisorCore_sigma
    (hpos : ∀ i, 0 < WeilDivisor.degree
      (WeilDivisor.pullback (f := Sigma.mk i) sigma_mk_injective D)) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ∀ i, List (X i),
      (∀ i z, ((d i).count z : ℤ) = WeilDivisor.coeff (n • D) ⟨i, z⟩) →
      ∀ [∀ i z, TopologicalSpace (E i z ⊗[ℂ] (divisorCore ((d i).map fun y ↦ (y, true))).Fiber z)]
        [∀ i z, IsModuleTopology ℂ
          (E i z ⊗[ℂ] (divisorCore ((d i).map fun y ↦ (y, true))).Fiber z)] (i : ι),
        Surjective (dbarSmoothL (ProjectiveTensor ℂ (F i) ℂ)
          fun z ↦ E i z ⊗[ℂ] (divisorCore ((d i).map fun y ↦ (y, true))).Fiber z) := by
  filter_upwards
    [eventually_subsingleton_holomorphicSectionCechCohomology_one_tensor_divisorCore_sigma
      F E hpos] with n hn d hd _ _ i
  exact (dbarSmoothL_surjective_iff_subsingleton_holomorphicSectionCechCohomology_one _ _).2
    (hn d hd i)

end Sigma

end TauCeti.RiemannSurface
