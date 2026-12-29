/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Basic
public import TauCeti.Geometry.Symplectic.AlmostComplex

/-!
# Almost complex structures of order zero on Sobolev spaces of sections

Let `V`, `W` be smooth real vector bundles over a manifold `M` modelled on a finite-dimensional real
inner product space. An almost complex structure `J` on the real vector space `Γ(V)` which is a
differential operator of order zero is a bundle map `V → V` of square `-1`. It acts on every Sobolev
space `H^s(V)`, again with square `-1`
(`TauCeti.SquareChartPartition.sobolevAlmostComplexStructure`), and a differential operator
`D : Γ(V) → Γ(W)` which intertwines two such structures `J`, `J'` is complex linear on Sobolev
spaces (`TauCeti.SquareChartPartition.isComplexLinearMap_sobolevDifferentialOperatorCLM`).

## Main definitions

* `TauCeti.SquareChartPartition.sobolevAlmostComplexStructure`: the action of an almost complex
  structure of order zero on a Sobolev space.

## Main results

* `TauCeti.SquareChartPartition.isComplexLinearMap_sobolevDifferentialOperatorCLM`: a differential
  operator which is complex linear on smooth sections is complex linear on Sobolev spaces.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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

/-- The smooth sections of `V`. -/
local notation "Γ(V)" => Cₛ^∞⟮𝓘(ℝ, E); F, V⟯

/-- The smooth sections of `W`. -/
local notation "Γ(W)" => Cₛ^∞⟮𝓘(ℝ, E); G, W⟯

namespace SquareChartPartition

variable [MeasurableSpace E] [BorelSpace E]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {J : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, E); F, V⟯}
  {J' : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, E); G, W⟯}
  (hJ : J.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ 0)
  (hJ' : J'.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ 0)

/-- **The almost complex structure on `H^s(V)`** of an almost complex structure on the smooth
sections of `V` which is a differential operator of order zero, that is, a bundle map. -/
def sobolevAlmostComplexStructure (s : ℝ) : AlmostComplexStructure (A.sobolevSpace s) where
  toLinearMap := A.sobolevDifferentialOperatorCLM A (m := 0) hJ (t := s) (s := s) (by simp)
  square_neg := by
    have h : ⇑((A.sobolevDifferentialOperatorCLM A (m := 0) hJ (t := s) (s := s) (by simp)).comp
        (A.sobolevDifferentialOperatorCLM A (m := 0) hJ (t := s) (s := s) (by simp))) =
        ⇑(-ContinuousLinearMap.id ℝ (A.sobolevSpace s)) :=
      (A.denseRange_ofContMDiffSection s).equalizer (ContinuousLinearMap.continuous _)
        (ContinuousLinearMap.continuous _) <| funext fun u ↦ by
          simp [J.apply_apply]
    exact LinearMap.ext fun u ↦ congrFun h u

/-- The almost complex structure on `H^s(V)` is the action of the operator `J` of order zero. -/
theorem sobolevAlmostComplexStructure_apply (s : ℝ) (u : A.sobolevSpace s) :
    A.sobolevAlmostComplexStructure hJ s u =
      A.sobolevDifferentialOperatorCLM A (m := 0) hJ (t := s) (s := s) (by simp) u :=
  (rfl)

/-- On smooth sections the almost complex structure on `H^s(V)` is the given one. -/
@[simp]
theorem sobolevAlmostComplexStructure_ofContMDiffSection (s : ℝ) (u : Γ(V)) :
    A.sobolevAlmostComplexStructure hJ s (A.ofContMDiffSection s u) =
      A.ofContMDiffSection s (J u) := by
  simp [sobolevAlmostComplexStructure_apply]

/-- The almost complex structure on `H^s(V)` is continuous. -/
theorem continuous_sobolevAlmostComplexStructure (s : ℝ) :
    Continuous (A.sobolevAlmostComplexStructure hJ s) :=
  (A.sobolevDifferentialOperatorCLM A (m := 0) hJ (t := s) (s := s) (by simp)).continuous

/-- **Complex-linear operators are complex linear on Sobolev spaces.** -/
theorem isComplexLinearMap_sobolevDifferentialOperatorCLM {D : Γ(V) →ₗ[ℝ] Γ(W)} {m : ℕ}
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Γ(V) Γ(W) m)
    (hC : IsComplexLinearMap J J' D) {s t : ℝ} (h : t + m ≤ s) :
    IsComplexLinearMap (A.sobolevAlmostComplexStructure hJ s)
      (B.sobolevAlmostComplexStructure hJ' t)
      (A.sobolevDifferentialOperatorCLM B hD h : A.sobolevSpace s →ₗ[ℝ] B.sobolevSpace t) := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 (congrFun ?_)
  refine (A.denseRange_ofContMDiffSection s).equalizer
    ((ContinuousLinearMap.continuous _).comp (A.continuous_sobolevAlmostComplexStructure hJ s))
    ((B.continuous_sobolevAlmostComplexStructure hJ' t).comp (ContinuousLinearMap.continuous _))
    (funext fun u ↦ ?_)
  simp [(isComplexLinearMap_iff_apply _ _ _).1 hC u]

end SquareChartPartition

end TauCeti
