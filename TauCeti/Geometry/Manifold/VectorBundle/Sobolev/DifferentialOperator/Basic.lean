/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth.Basic
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Geometry.Manifold.DifferentialOperator.WaveFrontSet
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.BesselPotential
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Differential operators on the Sobolev spaces of distributional sections

Let `M` be a compact manifold without boundary, modelled on a finite-dimensional real inner product
space, and `V`, `W` smooth real vector bundles of finite rank over `M`. A differential operator
`D : Γ(V) → Γ(W)` of order at most `m`, in Grothendieck's sense, acts on distributional sections
by `φ ↦ T (Dᵗ φ)`, for the density transpose `Dᵗ` of `D`
(`TauCeti.BundleDistribution.differentialOperatorCLM`).

The Sobolev space `H^s(V)` of a square chart partition consists of the distributional sections whose
localizations in charts are `H^s` (`TauCeti.SquareChartPartition.sobolevSpace`), for every real
order `s`. Since `D` costs at most `m` orders of local Sobolev regularity, it maps `H^s(V)` to
`H^t(W)` whenever `t + m ≤ s`. The resulting operator

`D : H^s(V) →L[ℝ] H^t(W)`

(`TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM`) is bounded, by the closed graph
theorem: the value of a distributional section at a fixed test is continuous on both spaces. It is
the unique bounded operator that agrees with `D` on smooth sections, since these are dense, and so
it is compatible with composition. The target order `t` is a separate parameter, with a hypothesis
`t + m ≤ s`, rather than `s - m`, so that composites need no casts between Sobolev spaces of
propositionally equal orders.

If `t + m < s`, the operator `D : H^s(V) → H^t(W)` factors through the inclusion
`H^s(V) ⊆ H^(t + m)(V)`, so it is compact by Rellich's theorem. Hence two operators which differ by
an operator of order at most `k` with `t + k < s` agree up to a compact operator as maps
`H^s(V) → H^t(W)`.

## Main definitions

* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM`: the bounded operator
  `H^s(V) → H^t(W)`, for `t + m ≤ s`.

## Main results

* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM_ofContMDiffSection`: the operator
  extends the action on smooth sections.
* `TauCeti.SquareChartPartition.MemSobolev.differentialOperatorCLM`: `D` maps `H^s` to `H^t` for
  `t + m ≤ s`.
* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM_comp`: the operator of a composite is
  the composite of the operators.
* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM_add`,
  `TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM_sub`,
  `TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM_smul`: the operator depends linearly
  on `D`.
* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM_add_smul_sub`: the operator depends
  affinely on `D` along segments.
* `TauCeti.SquareChartPartition.isCompactOperator_sobolevDifferentialOperatorCLM`: the operator is
  compact if `t + m < s`.
* `TauCeti.SquareChartPartition.isCompactOperator_sobolevDifferentialOperatorCLM_sub`: operators
  which differ by an operator of lower order differ by a compact operator.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §2 (Sobolev spaces of sections and the action of differential operators).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff CompactConvergenceCLM

namespace TauCeti

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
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
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {U : M → Type*} [TopologicalSpace (TotalSpace L U)]
  [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [FiberBundle L U] [VectorBundle ℝ L U] [ContMDiffVectorBundle ∞ L U 𝓘(ℝ, E)]
  {D : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯} {m k : ℕ}

/-! ### The action on the Sobolev spaces -/

namespace SquareChartPartition

variable [MeasurableSpace E] [BorelSpace E]

/-- **Differential operators cost their order in Sobolev regularity.** If `D` has order at most `m`
and `T` is `H^s`, then `D T` is `H^t` whenever `t + m ≤ s`. -/
theorem MemSobolev.differentialOperatorCLM
    {A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)}
    (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
      (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) {s t : ℝ} (h : t + m ≤ s)
    {T : BundleDistribution 𝓘(ℝ, E) M F V} (hT : A.MemSobolev s T) :
    B.MemSobolev t (BundleDistribution.differentialOperatorCLM hD T) := by
  refine MemSobolev.mono (le_sub_iff_add_le.2 h) ?_
  rw [memSobolev_iff_forall_isLocallySobolevAt] at hT ⊢
  rw [BundleDistribution.differentialOperatorCLM_def]
  exact fun x ↦ (hT x).localOperatorDualCLM
    (LinearMap.densityTranspose_mem_differentialOperators hD)

variable
  (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, E) (L →L[ℝ] ℝ)
    (fun x ↦ U x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {r s t : ℝ}

/-- The linear map underlying `TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM`. -/
private def sobolevDifferentialOperatorₗ
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ s) :
    A.sobolevSpace s →ₗ[ℝ] B.sobolevSpace t where
  toFun u := B.ofMemSobolev t ((A.memSobolev_toDistribution s u).differentialOperatorCLM B hD h)
  map_add' u v := B.toDistribution_injective t (by simp)
  map_smul' c u := B.toDistribution_injective t (by simp)

/-- **Differential operators on Sobolev spaces.** A differential operator `D : Γ(V) → Γ(W)` of order
at most `m` as a bounded operator `H^s(V) → H^t(W)`, for real orders with `t + m ≤ s`. It is the
restriction of the action of `D` on distributional sections
(`TauCeti.SquareChartPartition.toDistribution_sobolevDifferentialOperatorCLM`), and agrees with `D`
on smooth sections
(`TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM_ofContMDiffSection`). -/
def sobolevDifferentialOperatorCLM
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ s) :
    A.sobolevSpace s →L[ℝ] B.sobolevSpace t where
  toLinearMap := A.sobolevDifferentialOperatorₗ B hD h
  cont := (A.sobolevDifferentialOperatorₗ B hD h).continuous_of_injective_comp_eq
    (f := fun u ↦ ⇑(BundleDistribution.differentialOperatorCLM hD (A.toDistribution s u)))
    (g := fun v ↦ ⇑(B.toDistribution t v))
    (continuous_pi fun φ ↦ by
      simp only [BundleDistribution.differentialOperatorCLM_apply]
      exact A.continuous_toDistribution_apply s _)
    (continuous_pi (B.continuous_toDistribution_apply t))
    (DFunLike.coe_injective.comp (B.toDistribution_injective t))
    fun u ↦ congrArg DFunLike.coe (B.toDistribution_ofMemSobolev t _)

/-- The operator on Sobolev spaces is the restriction of the action on distributional sections. -/
@[simp]
theorem toDistribution_sobolevDifferentialOperatorCLM
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ s) (u : A.sobolevSpace s) :
    B.toDistribution t (A.sobolevDifferentialOperatorCLM B hD h u) =
      BundleDistribution.differentialOperatorCLM hD (A.toDistribution s u) :=
  B.toDistribution_ofMemSobolev t _

/-- On smooth sections, the operator on Sobolev spaces is the given differential operator. -/
@[simp]
theorem sobolevDifferentialOperatorCLM_ofContMDiffSection
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ s) (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    A.sobolevDifferentialOperatorCLM B hD h (A.ofContMDiffSection s u) =
      B.ofContMDiffSection t (D u) :=
  B.toDistribution_injective t (by simp)

/-- Applying a differential operator after lowering the order of the source. -/
@[simp]
theorem sobolevDifferentialOperatorCLM_inclusion
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ r) (hrs : r ≤ s) (u : A.sobolevSpace s) :
    A.sobolevDifferentialOperatorCLM B hD h (A.inclusion hrs u) =
      A.sobolevDifferentialOperatorCLM B hD (h.trans hrs) u :=
  B.toDistribution_injective t (by simp)

/-- Lowering the order of the target after applying a differential operator. -/
@[simp]
theorem inclusion_sobolevDifferentialOperatorCLM
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ s) (hrt : r ≤ t) (u : A.sobolevSpace s) :
    B.inclusion hrt (A.sobolevDifferentialOperatorCLM B hD h u) =
      A.sobolevDifferentialOperatorCLM B hD (by linarith) u :=
  B.toDistribution_injective r (by simp)

/-- **Composition.** On Sobolev spaces, the composite of the operators of `R` and `D` is the
operator of `R ∘ D`. The order bound `n` of the composite is a separate parameter, since `R ∘ D` may
be known to have another order than the sum of those of `R` and `D`. -/
theorem sobolevDifferentialOperatorCLM_comp
    {R : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); L, U⟯}
    (hR : R ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); G, W⟯
      Cₛ^∞⟮𝓘(ℝ, E); L, U⟯ k)
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) {n : ℕ}
    (hRD : R ∘ₗ D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); L, U⟯ n)
    (h₁ : t + k ≤ s) (h₂ : s + m ≤ r) (h : t + n ≤ r) :
    (B.sobolevDifferentialOperatorCLM C hR h₁).comp (A.sobolevDifferentialOperatorCLM B hD h₂) =
      A.sobolevDifferentialOperatorCLM C hRD h :=
  DFunLike.coe_injective <| (A.denseRange_ofContMDiffSection r).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) <| by
    ext1 u
    simp

/-! ### Linearity in the operator -/

/-- **Additivity in the operator.** On Sobolev spaces, the operator of `D + D'` is the sum of the
operators of `D` and `D'`. The three order bounds are separate parameters, so that `D'` may be a
perturbation of lower order than `D`. -/
theorem sobolevDifferentialOperatorCLM_add
    {D' : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯} {n : ℕ}
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ n)
    (hDD' : D + D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ k)
    (hm : t + m ≤ s) (hn : t + n ≤ s) (hk : t + k ≤ s) :
    A.sobolevDifferentialOperatorCLM B hDD' hk =
      A.sobolevDifferentialOperatorCLM B hD hm + A.sobolevDifferentialOperatorCLM B hD' hn :=
  DFunLike.coe_injective <| (A.denseRange_ofContMDiffSection s).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) <| by
    ext1 u
    simp

/-- **Subtraction in the operator.** On Sobolev spaces, the operator of `D - D'` is the difference
of the operators of `D` and `D'`. The three order bounds are separate parameters, since `D - D'` may
have lower order than `D` and `D'`. -/
theorem sobolevDifferentialOperatorCLM_sub
    {D' : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯} {n : ℕ}
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ n)
    (hDD' : D - D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ k)
    (hm : t + m ≤ s) (hn : t + n ≤ s) (hk : t + k ≤ s) :
    A.sobolevDifferentialOperatorCLM B hDD' hk =
      A.sobolevDifferentialOperatorCLM B hD hm - A.sobolevDifferentialOperatorCLM B hD' hn :=
  DFunLike.coe_injective <| (A.denseRange_ofContMDiffSection s).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) <| by
    ext1 u
    simp

/-- **Homogeneity in the operator.** On Sobolev spaces, the operator of `c D` is `c` times the
operator of `D`. The order bounds of `D` and `c D` are separate parameters. -/
theorem sobolevDifferentialOperatorCLM_smul (c : ℝ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m)
    (hcD : c • D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ k) (hm : t + m ≤ s) (hk : t + k ≤ s) :
    A.sobolevDifferentialOperatorCLM B hcD hk = c • A.sobolevDifferentialOperatorCLM B hD hm :=
  DFunLike.coe_injective <| (A.denseRange_ofContMDiffSection s).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) <| by
    ext1 u
    simp

/-- **Segments of operators.** On Sobolev spaces, the operator of `D + c (D' - D)` is the
corresponding point of the segment from the operator of `D` to that of `D'`. The three order bounds
are separate parameters. -/
theorem sobolevDifferentialOperatorCLM_add_smul_sub
    {D' : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯} {n : ℕ} (c : ℝ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ n)
    (hc : D + c • (D' - D) ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ k)
    (hm : t + m ≤ s) (hn : t + n ≤ s) (hk : t + k ≤ s) :
    A.sobolevDifferentialOperatorCLM B hc hk =
      A.sobolevDifferentialOperatorCLM B hD hm +
        c • (A.sobolevDifferentialOperatorCLM B hD' hn -
          A.sobolevDifferentialOperatorCLM B hD hm) :=
  DFunLike.coe_injective <| (A.denseRange_ofContMDiffSection s).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) <| by
    ext1 u
    simp

/-! ### Compactness -/

/-- **Operators of lower order are compact.** A differential operator of order at most `m` is a
compact operator `H^s(V) → H^t(W)` if `t + m < s`: it factors through the inclusion
`H^s(V) ⊆ H^(t + m)(V)`, which is compact by Rellich's theorem. -/
theorem isCompactOperator_sobolevDifferentialOperatorCLM
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m < s) :
    IsCompactOperator (A.sobolevDifferentialOperatorCLM B hD h.le) := by
  have hfac : A.sobolevDifferentialOperatorCLM B hD h.le =
      A.sobolevDifferentialOperatorCLM B hD le_rfl ∘L A.inclusion h.le :=
    ContinuousLinearMap.ext fun u ↦
      (A.sobolevDifferentialOperatorCLM_inclusion B hD le_rfl h.le u).symm
  rw [hfac]
  exact (A.isCompactOperator_inclusion h).clm_comp (A.sobolevDifferentialOperatorCLM B hD le_rfl)

/-- **Lower-order perturbations are compact.** If the differential operators `D` and `D'` differ by
an operator of order at most `k` and `t + k < s`, then their actions `H^s(V) → H^t(W)` differ by a
compact operator. The orders `m` and `n` of `D` and `D'` only enter through the existence of these
actions. -/
theorem isCompactOperator_sobolevDifferentialOperatorCLM_sub
    {D' : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯} {n : ℕ}
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ n)
    (hsub : D' - D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ k)
    (hm : t + m ≤ s) (hn : t + n ≤ s) (hk : t + k < s) :
    IsCompactOperator
      (A.sobolevDifferentialOperatorCLM B hD' hn - A.sobolevDifferentialOperatorCLM B hD hm) := by
  rw [← A.sobolevDifferentialOperatorCLM_sub B hD' hD hsub hn hm hk.le]
  exact A.isCompactOperator_sobolevDifferentialOperatorCLM B hsub hk

end SquareChartPartition

end TauCeti
