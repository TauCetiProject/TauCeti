/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.AlmostComplex
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.ComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Equiv

/-!
# Almost complex structures of order zero on Sobolev spaces

Let `V` be a smooth real vector bundle of finite rank over a compact manifold `M`, and let `J` be an
almost complex structure of the real vector space `Γ(V)` of smooth sections which is a differential
operator of order zero, that is, the action of a bundle map `V → V` with square `-1`. For every real
`s` it extends to an almost complex structure of the Sobolev space `H^s(V)`
(`TauCeti.SquareChartPartition.sobolevSpaceComplexStructure`), which is continuous but in general
not an isometry of the chosen norm.

If a differential operator `D : Γ(V) → Γ(W)` intertwines such structures `J` and `J'` on smooth
sections, then `D : H^s(V) → H^t(W)` intertwines their extensions
(`TauCeti.SquareChartPartition.isComplexLinearMap_sobolevDifferentialOperatorCLM`).

For the structure of multiplication by `i` in the fibres of a complex vector bundle see
`TauCeti.SquareChartPartition.sobolevComplexStructureL`. The construction here applies to bundles
without a given complex structure on their fibres, such as `Λ¹ T*M` and `ℝ ⊕ Λ⁺` over an almost
Hermitian four-manifold.

## Main definitions

* `TauCeti.SquareChartPartition.sobolevSpaceComplexStructure`: the extension of an almost complex
  structure of order zero to `H^s(V)`.

## Main results

* `TauCeti.SquareChartPartition.sobolevSpaceComplexStructure_ofContMDiffSection`: its values on
  smooth sections.
* `TauCeti.SquareChartPartition.continuous_sobolevSpaceComplexStructure`: it is continuous.
* `TauCeti.SquareChartPartition.isComplexLinearMap_sobolevDifferentialOperatorCLM`: complex-linear
  differential operators are complex linear on Sobolev spaces.
* `TauCeti.SquareChartPartition.sobolevSpaceMapEquiv_sobolevSpaceComplexStructure`: so are
  complex-linear isomorphisms of bundles.
* `TauCeti.SquareChartPartition.sobolevSpaceComplexStructure_ofComplexModule`: for multiplication by
  `i` it is the complex structure `TauCeti.SquareChartPartition.sobolevAlmostComplexStructure`.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SquareChartPartition

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {J : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, E); F, V⟯}
  {J' : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, E); G, W⟯}
  (hJ : J.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
    Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ 0)
  (hJ' : J'.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); G, W⟯
    Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ 0)

/-- **The almost complex structure of a bundle map on `H^s(V)`.** An almost complex structure `J` of
the smooth sections of `V` which is a differential operator of order zero extends to an almost
complex structure of the Sobolev space `H^s(V)`, for every real order `s`. -/
def sobolevSpaceComplexStructure (s : ℝ) : AlmostComplexStructure (A.sobolevSpace s) where
  toLinearMap := A.sobolevDifferentialOperatorCLM A hJ (t := s) (s := s) (by simp)
  square_neg := LinearMap.ext <| congrFun <|
    (A.denseRange_ofContMDiffSection s).equalizer
      ((A.sobolevDifferentialOperatorCLM A hJ _).continuous.comp
        (A.sobolevDifferentialOperatorCLM A hJ _).continuous) continuous_neg <| by
      ext1 u
      simp

/-- The almost complex structure of `J` on `H^s(V)` is the extension of the operator `J`. -/
theorem sobolevSpaceComplexStructure_apply {s : ℝ} (h : s + ((0 : ℕ) : ℝ) ≤ s)
    (u : A.sobolevSpace s) :
    A.sobolevSpaceComplexStructure hJ s u = A.sobolevDifferentialOperatorCLM A hJ h u :=
  (rfl)

/-- On smooth sections, the almost complex structure of `J` on `H^s(V)` is `J`. -/
@[simp]
theorem sobolevSpaceComplexStructure_ofContMDiffSection (s : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    A.sobolevSpaceComplexStructure hJ s (A.ofContMDiffSection s u) =
      A.ofContMDiffSection s (J u) :=
  A.sobolevDifferentialOperatorCLM_ofContMDiffSection A hJ _ u

/-- The almost complex structure of `J` on `H^s(V)` is continuous. -/
theorem continuous_sobolevSpaceComplexStructure (s : ℝ) :
    Continuous (A.sobolevSpaceComplexStructure hJ s) :=
  (A.sobolevDifferentialOperatorCLM A hJ (by simp)).continuous

/-- **Complex-linear differential operators are complex linear on Sobolev spaces.** If `D` of order
at most `m` intertwines `J` and `J'` on smooth sections, then `D : H^s(V) → H^t(W)`, `t + m ≤ s`,
intertwines the almost complex structures of `J` on `H^s(V)` and of `J'` on `H^t(W)`. -/
theorem isComplexLinearMap_sobolevDifferentialOperatorCLM
    {D : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯} {m : ℕ}
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (hDJ : IsComplexLinearMap J J' D) {s t : ℝ} (h : t + m ≤ s) :
    IsComplexLinearMap (A.sobolevSpaceComplexStructure hJ s) (B.sobolevSpaceComplexStructure hJ' t)
      (A.sobolevDifferentialOperatorCLM B hD h : A.sobolevSpace s →ₗ[ℝ] B.sobolevSpace t) := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 <| congrFun <|
    (A.denseRange_ofContMDiffSection s).equalizer
      ((A.sobolevDifferentialOperatorCLM B hD h).continuous.comp
        (A.continuous_sobolevSpaceComplexStructure hJ s))
      ((B.continuous_sobolevSpaceComplexStructure hJ' t).comp
        (A.sobolevDifferentialOperatorCLM B hD h).continuous) ?_
  ext1 u
  simp [(isComplexLinearMap_iff_apply _ _ _).1 hDJ u]

/-- **Complex-linear bundle isomorphisms are complex linear on Sobolev spaces.** If an isomorphism
`e : Γ(V) ≃ Γ(W)` of modules over the smooth functions intertwines `J` and `J'`, then
`H^s(V) ≃ H^s(W)` intertwines their extensions. -/
theorem sobolevSpaceMapEquiv_sobolevSpaceComplexStructure
    (e : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ ≃ₗ[C^∞⟮𝓘(ℝ, E), M; ℝ⟯] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯)
    (he : ∀ u, e (J u) = J' (e u)) {s : ℝ} (u : A.sobolevSpace s) :
    A.sobolevSpaceMapEquiv B e s (A.sobolevSpaceComplexStructure hJ s u) =
      B.sobolevSpaceComplexStructure hJ' s (A.sobolevSpaceMapEquiv B e s u) := by
  rw [A.sobolevSpaceComplexStructure_apply hJ (by simp),
    B.sobolevSpaceComplexStructure_apply hJ' (by simp)]
  exact (A.sobolevDifferentialOperatorCLM_sobolevSpaceMapEquiv B e A B e hJ hJ' _ _
    (fun u ↦ (he u).symm) u).symm

/-! ### Multiplication by `i` -/

section ComplexBundle

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousConstSMul ℂ (V x)] [VectorBundle ℂ F V]

/-- **Multiplication by `i` on `H^s(V)`** is the extension of multiplication by `i` on the smooth
sections of a complex vector bundle `V`: the almost complex structure
`TauCeti.SquareChartPartition.sobolevAlmostComplexStructure` is the one which
`TauCeti.SquareChartPartition.sobolevSpaceComplexStructure` associates to it. -/
@[simp]
theorem sobolevSpaceComplexStructure_ofComplexModule
    (h : (AlmostComplexStructure.ofComplexModule Cₛ^∞⟮𝓘(ℝ, E); F, V⟯).toLinearMap ∈
      differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ 0) (s : ℝ) :
    A.sobolevSpaceComplexStructure h s = A.sobolevAlmostComplexStructure s := by
  refine AlmostComplexStructure.ext fun u ↦ ?_
  rw [sobolevAlmostComplexStructure_apply]
  induction u using (A.denseRange_ofContMDiffSection s).induction_on with
  | hp => exact isClosed_eq (A.continuous_sobolevSpaceComplexStructure h s) (by fun_prop)
  | ih u =>
    rw [sobolevSpaceComplexStructure_ofContMDiffSection,
      sobolevComplexStructureL_ofContMDiffSection]
    congr 1
    ext x
    simp

end ComplexBundle

end TauCeti.SquareChartPartition
