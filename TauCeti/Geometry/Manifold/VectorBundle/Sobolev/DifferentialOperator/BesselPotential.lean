/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.LowerExponent
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.MetricPairing
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Geometry.Manifold.DifferentialOperator.WaveFrontSet
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.Lp
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Differential operators on the spaces `H^{s,p}` of distributional sections

Let `M` be a compact manifold without boundary, modelled on a finite-dimensional real inner product
space, `V`, `W` smooth real vector bundles of finite rank over `M`, and `1 < p < ∞`. A differential
operator `D : Γ(V) → Γ(W)` of order at most `m` acts on distributional sections
(`TauCeti.BundleDistribution.differentialOperatorCLM`) and costs at most `m` orders of local
`H^{s,p}` regularity (`TauCeti.BundleTest.IsLocallyMemSobolevAt.localOperatorDualCLM`). So for all
real orders with `t + m ≤ s` it restricts to an operator

`D : H^{s,p}(V) →L[ℝ] H^{t,p}(W)`

between the Bessel-potential spaces of square chart partitions
(`TauCeti.SquareChartPartition.besselPotentialDifferentialOperatorCLM`), which is bounded by the
closed graph theorem. It is the unique bounded operator that agrees with `D` on smooth sections,
since these are dense. For `p = 2` it is the operator
`TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM` on the Sobolev spaces `H^s`. As there,
the target order `t` is a separate parameter.

If `t + m < s`, the operator factors through the inclusion `H^{s,p}(V) ⊆ H^{t + m,p}(V)`, so it is
compact by Rellich's theorem, and operators which differ by an operator of lower order differ by a
compact operator.

If `M` carries a Riemannian metric and `V`, `W` smooth fibre metrics, and `D'` is a formal adjoint
of `D`, then `∫ ⟪w, D u⟫ dV = ∫ ⟪D' w, u⟫ dV` for every `u ∈ H^{s,p}(V)` and every smooth section
`w` of `W`, for the extensions of the `L²` pairings
(`TauCeti.SquareChartPartition.besselPotentialMetricPairing`).

## Main definitions

* `TauCeti.SquareChartPartition.besselPotentialDifferentialOperatorCLM`: the bounded operator
  `H^{s,p}(V) → H^{t,p}(W)`, for `t + m ≤ s`.

## Main results

* `TauCeti.SquareChartPartition.MemBesselPotential.differentialOperatorCLM`: `D` maps `H^{s,p}` to
  `H^{t,p}` for `t + m ≤ s`.
* `besselPotentialDifferentialOperatorCLM_besselPotentialOfContMDiffSection` in the namespace
  `TauCeti.SquareChartPartition`: the operator extends the action on smooth sections.
* `TauCeti.SquareChartPartition.besselPotentialDifferentialOperatorCLM_comp`,
  `TauCeti.SquareChartPartition.besselPotentialDifferentialOperatorCLM_add`,
  `TauCeti.SquareChartPartition.besselPotentialDifferentialOperatorCLM_sub`,
  `TauCeti.SquareChartPartition.besselPotentialDifferentialOperatorCLM_smul`: compatibility with
  composition, and linearity in `D`.
* `TauCeti.SquareChartPartition.isCompactOperator_besselPotentialDifferentialOperatorCLM_sub`:
  operators which differ by an operator of lower order differ by a compact operator.
* `besselPotentialMetricPairing_besselPotentialDifferentialOperatorCLM` in the namespace
  `TauCeti.SquareChartPartition`: formal adjoints are adjoint for the `L²` pairings of `H^{s,p}`
  with smooth sections.

## References

* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 13, §6 (operators on the spaces `H^{s,p}`).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff CompactConvergenceCLM ENNReal

universe u

namespace TauCeti.SquareChartPartition

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {E : Type u} {M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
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
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {r s t : ℝ}

/-! ### The action on the spaces `H^{s,p}` -/

section SigmaCompact

variable [SigmaCompactSpace M]

/-- **Differential operators cost their order in `H^{s,p}` regularity.** Let `1 < p < ∞`. If `D` has
order at most `m` and `T` is `H^{s,p}`, then `D T` is `H^{t,p}` whenever `t + m ≤ s`. -/
theorem MemBesselPotential.differentialOperatorCLM
    {A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)}
    (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
      (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ s)
    {T : BundleDistribution 𝓘(ℝ, E) M F V} (hT : A.MemBesselPotential s p T) :
    B.MemBesselPotential t p (BundleDistribution.differentialOperatorCLM hD T) := by
  refine MemBesselPotential.of_le ?_ (le_sub_iff_add_le.2 h)
  rw [memBesselPotential_iff_forall_isLocallyMemSobolevAt _ hp hp_top] at hT ⊢
  rw [BundleDistribution.differentialOperatorCLM_def]
  exact fun x ↦ (hT x).localOperatorDualCLM hp hp_top
    (LinearMap.densityTranspose_mem_differentialOperators hD)

variable
  (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))

/-- The linear map underlying
`TauCeti.SquareChartPartition.besselPotentialDifferentialOperatorCLM`. -/
private def besselPotentialDifferentialOperatorₗ (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ s) :
    A.besselPotentialSpace s p →ₗ[ℝ] B.besselPotentialSpace t p where
  toFun u := B.ofMemBesselPotential
    ((A.memBesselPotential_besselPotentialToDistribution u).differentialOperatorCLM B hp hp_top
      hD h)
  map_add' u v := B.besselPotentialToDistribution_injective (by simp)
  map_smul' c u := B.besselPotentialToDistribution_injective (by simp)

/-- **Differential operators on the spaces `H^{s,p}`.** For `1 < p < ∞`, a differential operator
`D : Γ(V) → Γ(W)` of order at most `m` as a bounded operator `H^{s,p}(V) → H^{t,p}(W)`, for real
orders with `t + m ≤ s`. It is the restriction of the action of `D` on distributional sections
(`besselPotentialToDistribution_besselPotentialDifferentialOperatorCLM`), and agrees with `D` on
smooth sections (`besselPotentialDifferentialOperatorCLM_besselPotentialOfContMDiffSection`). -/
def besselPotentialDifferentialOperatorCLM (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ s) :
    A.besselPotentialSpace s p →L[ℝ] B.besselPotentialSpace t p where
  toLinearMap := A.besselPotentialDifferentialOperatorₗ B hp hp_top hD h
  cont := (A.besselPotentialDifferentialOperatorₗ B hp hp_top hD h).continuous_of_injective_comp_eq
    (f := fun u ↦ ⇑(BundleDistribution.differentialOperatorCLM hD
      (A.besselPotentialToDistribution s p u)))
    (g := fun v ↦ ⇑(B.besselPotentialToDistribution t p v))
    (continuous_pi fun φ ↦ by
      simp only [BundleDistribution.differentialOperatorCLM_apply]
      exact A.continuous_besselPotentialToDistribution_apply s p _)
    (continuous_pi (B.continuous_besselPotentialToDistribution_apply t p))
    (DFunLike.coe_injective.comp B.besselPotentialToDistribution_injective)
    fun u ↦ congrArg DFunLike.coe (B.besselPotentialToDistribution_ofMemBesselPotential _)

/-- The operator on the spaces `H^{s,p}` is the restriction of the action on distributional
sections. -/
@[simp]
theorem besselPotentialToDistribution_besselPotentialDifferentialOperatorCLM (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ s) (u : A.besselPotentialSpace s p) :
    B.besselPotentialToDistribution t p
        (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h u) =
      BundleDistribution.differentialOperatorCLM hD (A.besselPotentialToDistribution s p u) :=
  B.besselPotentialToDistribution_ofMemBesselPotential _

/-- Applying a differential operator after lowering the order of the source. -/
@[simp]
theorem besselPotentialDifferentialOperatorCLM_besselPotentialInclusion (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ r) (hrs : r ≤ s) (u : A.besselPotentialSpace s p) :
    A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h (A.besselPotentialInclusion hrs u) =
      A.besselPotentialDifferentialOperatorCLM B hp hp_top hD (h.trans hrs) u :=
  B.besselPotentialToDistribution_injective (by simp)

/-- Lowering the order of the target after applying a differential operator. -/
@[simp]
theorem besselPotentialInclusion_besselPotentialDifferentialOperatorCLM (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ s) (hrt : r ≤ t) (u : A.besselPotentialSpace s p) :
    B.besselPotentialInclusion hrt (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h u) =
      A.besselPotentialDifferentialOperatorCLM B hp hp_top hD (by linarith) u :=
  B.besselPotentialToDistribution_injective (by simp)

/-- The actions of a differential operator on `H^{s,p}` and on `H^{s,q}`, for `q ≤ p`, agree on
`H^{s,p} ⊆ H^{s,q}`. -/
theorem besselPotentialDifferentialOperatorCLM_besselPotentialExponentInclusion {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p)
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ s) (u : A.besselPotentialSpace s p) :
    A.besselPotentialDifferentialOperatorCLM B hq (ne_top_of_le_ne_top hp_top hqp) hD h
        (A.besselPotentialExponentInclusion s hq hp_top hqp u) =
      B.besselPotentialExponentInclusion t hq hp_top hqp
        (A.besselPotentialDifferentialOperatorCLM B (hq.trans_le hqp) hp_top hD h u) :=
  B.besselPotentialToDistribution_injective (by simp)

/-- For `p = 2`, the action on `H^{s,2}` is the action on the Sobolev space `H^s`. -/
@[simp]
theorem besselPotentialSpaceTwoEquivSobolevSpace_besselPotentialDifferentialOperatorCLM
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ s) (u : A.besselPotentialSpace s 2) :
    B.besselPotentialSpaceTwoEquivSobolevSpace t
        (A.besselPotentialDifferentialOperatorCLM B ENNReal.one_lt_two ENNReal.ofNat_ne_top hD h
          u) =
      A.sobolevDifferentialOperatorCLM B hD h (A.besselPotentialSpaceTwoEquivSobolevSpace s u) :=
  B.toDistribution_injective t (by simp)

end SigmaCompact

/-! ### Smooth sections, composition and linearity -/

variable [CompactSpace M]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, E) (L →L[ℝ] ℝ)
    (fun x ↦ U x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))

/-- On smooth sections, the operator on the spaces `H^{s,p}` is the given differential operator. -/
@[simp]
theorem besselPotentialDifferentialOperatorCLM_besselPotentialOfContMDiffSection
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ s) (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h
        (A.besselPotentialOfContMDiffSection s hp hp_top u) =
      B.besselPotentialOfContMDiffSection t hp hp_top (D u) :=
  B.besselPotentialToDistribution_injective (by simp)

/-- **Composition.** On the spaces `H^{s,p}`, the composite of the operators of `R` and `D` is the
operator of `R ∘ D`. The order bound `n` of the composite is a separate parameter, since `R ∘ D` may
be known to have another order than the sum of those of `R` and `D`. -/
theorem besselPotentialDifferentialOperatorCLM_comp
    {R : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); L, U⟯}
    (hR : R ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); G, W⟯
      Cₛ^∞⟮𝓘(ℝ, E); L, U⟯ k)
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) {n : ℕ}
    (hRD : R ∘ₗ D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); L, U⟯ n)
    (h₁ : t + k ≤ s) (h₂ : s + m ≤ r) (h : t + n ≤ r) :
    (B.besselPotentialDifferentialOperatorCLM C hp hp_top hR h₁).comp
        (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h₂) =
      A.besselPotentialDifferentialOperatorCLM C hp hp_top hRD h :=
  A.clm_ext_of_forall_besselPotentialOfContMDiffSection hp hp_top fun u ↦ by simp

/-- **Additivity in the operator.** On the spaces `H^{s,p}`, the operator of `D + D'` is the sum of
the operators of `D` and `D'`. The three order bounds are separate parameters, so that `D'` may be a
perturbation of lower order than `D`. -/
theorem besselPotentialDifferentialOperatorCLM_add
    {D' : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯} {n : ℕ}
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ n)
    (hDD' : D + D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ k)
    (hm : t + m ≤ s) (hn : t + n ≤ s) (hk : t + k ≤ s) :
    A.besselPotentialDifferentialOperatorCLM B hp hp_top hDD' hk =
      A.besselPotentialDifferentialOperatorCLM B hp hp_top hD hm +
        A.besselPotentialDifferentialOperatorCLM B hp hp_top hD' hn :=
  A.clm_ext_of_forall_besselPotentialOfContMDiffSection hp hp_top fun u ↦ by simp

/-- **Subtraction in the operator.** On the spaces `H^{s,p}`, the operator of `D - D'` is the
difference of the operators of `D` and `D'`. The three order bounds are separate parameters, since
`D - D'` may have lower order than `D` and `D'`. -/
theorem besselPotentialDifferentialOperatorCLM_sub
    {D' : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯} {n : ℕ}
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ n)
    (hDD' : D - D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ k)
    (hm : t + m ≤ s) (hn : t + n ≤ s) (hk : t + k ≤ s) :
    A.besselPotentialDifferentialOperatorCLM B hp hp_top hDD' hk =
      A.besselPotentialDifferentialOperatorCLM B hp hp_top hD hm -
        A.besselPotentialDifferentialOperatorCLM B hp hp_top hD' hn :=
  A.clm_ext_of_forall_besselPotentialOfContMDiffSection hp hp_top fun u ↦ by simp

/-- **Homogeneity in the operator.** On the spaces `H^{s,p}`, the operator of `c D` is `c` times the
operator of `D`. The order bounds of `D` and `c D` are separate parameters. -/
theorem besselPotentialDifferentialOperatorCLM_smul (c : ℝ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m)
    (hcD : c • D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ k) (hm : t + m ≤ s) (hk : t + k ≤ s) :
    A.besselPotentialDifferentialOperatorCLM B hp hp_top hcD hk =
      c • A.besselPotentialDifferentialOperatorCLM B hp hp_top hD hm :=
  A.clm_ext_of_forall_besselPotentialOfContMDiffSection hp hp_top fun u ↦ by simp

/-! ### Compactness -/

omit [CompactSpace M] in
/-- **Operators of lower order are compact.** Let `1 < p < ∞`. A differential operator of order at
most `m` is a compact operator `H^{s,p}(V) → H^{t,p}(W)` if `t + m < s`: it factors through the
inclusion `H^{s,p}(V) ⊆ H^{t + m,p}(V)`, which is compact by Rellich's theorem. -/
theorem isCompactOperator_besselPotentialDifferentialOperatorCLM [SigmaCompactSpace M]
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m < s) :
    IsCompactOperator (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le) := by
  have hfac : A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le =
      A.besselPotentialDifferentialOperatorCLM B hp hp_top hD le_rfl ∘L
        A.besselPotentialInclusion h.le :=
    ContinuousLinearMap.ext fun u ↦
      (A.besselPotentialDifferentialOperatorCLM_besselPotentialInclusion B hp hp_top hD le_rfl
        h.le u).symm
  rw [hfac]
  exact (A.isCompactOperator_besselPotentialInclusion hp hp_top h).clm_comp
    (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD le_rfl)

/-- **Lower-order perturbations are compact.** Let `1 < p < ∞`. If the differential operators `D`
and `D'` differ by an operator of order at most `k` and `t + k < s`, then their actions `H^{s,p}(V)
→ H^{t,p}(W)` differ by a compact operator. The orders `m` and `n` of `D` and `D'` only enter
through the existence of these actions. -/
theorem isCompactOperator_besselPotentialDifferentialOperatorCLM_sub
    {D' : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯} {n : ℕ}
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ n)
    (hsub : D' - D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ k)
    (hm : t + m ≤ s) (hn : t + n ≤ s) (hk : t + k < s) :
    IsCompactOperator (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD' hn -
      A.besselPotentialDifferentialOperatorCLM B hp hp_top hD hm) := by
  rw [← A.besselPotentialDifferentialOperatorCLM_sub B hp hp_top hD' hD hsub hn hm hk.le]
  exact A.isCompactOperator_besselPotentialDifferentialOperatorCLM B hp hp_top hsub hk

end TauCeti.SquareChartPartition

/-! ### Formal adjoints -/

open MeasureTheory
open scoped RealInnerProductSpace

namespace TauCeti.SquareChartPartition

-- A smooth Riemannian metric on `M` is continuous.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  {D : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F, V⟯} {m : ℕ}
  (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Formal adjoints on the spaces `H^{s,p}`.** Let `D'` be a formal adjoint of the differential
operator `D : Γ(V) → Γ(W)` for the Riemannian volume. Then `∫ ⟪w, D u⟫ dV = ∫ ⟪D' w, u⟫ dV` for
every `u ∈ H^{s,p}(V)` and every smooth section `w` of `W`, for the extensions of the `L²` pairings
to `H^{t,p}(W)` and `H^{s,p}(V)`. -/
theorem besselPotentialMetricPairing_besselPotentialDifferentialOperatorCLM
    (gV : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V) (hgV : ∀ x (v w : V x), gV.inner x v w = ⟪v, w⟫)
    (gW : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ G W) (hgW : ∀ x (v w : W x), gW.inner x v w = ⟪v, w⟫)
    (hDD' : D.IsFormalAdjoint D' (riemannianVolume 𝓘(ℝ, E) M)) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ s) (w : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯)
    (u : A.besselPotentialSpace s p) :
    B.besselPotentialMetricPairing t p gW w
        (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h u) =
      A.besselPotentialMetricPairing s p gV (D' w) u := by
  refine (A.denseRange_besselPotentialOfContMDiffSection s hp hp_top).induction_on
    (p := fun u ↦ B.besselPotentialMetricPairing t p gW w
        (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h u) =
      A.besselPotentialMetricPairing s p gV (D' w) u) u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  simp only [besselPotentialDifferentialOperatorCLM_besselPotentialOfContMDiffSection,
    besselPotentialMetricPairing_besselPotentialOfContMDiffSection, hgV, hgW]
  exact (hDD'.symm.integral_inner_eq (s := w) (t := v) (.inr v.isClosed_tsupport.isCompact)).symm

end TauCeti.SquareChartPartition
