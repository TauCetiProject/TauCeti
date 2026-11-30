/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import TauCeti.Geometry.Manifold.MFDeriv.Inner

/-!
# Induced connections are metric for invariant fibre metrics

Let `P → B` be a smooth principal `G`-bundle with a connection form `A`, and let `G` act linearly
and isometrically on a finite-dimensional real or complex inner product space `F`. The associated
bundle `V = P ×_G F` carries the invariant fibre metric of `TauCeti.AssociatedBundle`, and `A`
induces the covariant derivative `∇ = TauCeti.AssociatedBundle.covariantDerivative A` on `V`.
This file proves that `∇` is compatible with the fibre metric:

`d⟪σ, τ⟫ v = ⟪∇_v σ, τ⟫ + ⟪σ, ∇_v τ⟫`

for sections `σ`, `τ` differentiable at the base point, with the real or Hermitian inner product
(`TauCeti.AssociatedBundle.mvfderiv_inner_eq`). For a real inner product space `F` this is
Mathlib's `CovariantDerivative.IsMetricCompatible`
(`TauCeti.AssociatedBundle.isMetricCompatible_covariantDerivative`).

The proof reads both sections in the preferred section `s₀` of `P` at the base point, as
`σ = [s₀, u]` and `τ = [s₀, w]`. Since the action is isometric, `⟪σ, τ⟫ = ⟪u, w⟫` near the base
point, and the local expression `∇[s₀, u] = [s₀, du + (s₀^* A)_F u]`
(`TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`) reduces the claim to the
product rule for `⟪u, w⟫` together with the skew-adjointness `⟪ξ_F u, w⟫ = -⟪u, ξ_F w⟫` of the
infinitesimal action of the Lie algebra (`TauCeti.inner_fundamentalLinearMap_left`).

## Main results

* `TauCeti.AssociatedBundle.mvfderiv_inner_eq`: the induced covariant derivative is compatible
  with the real or Hermitian invariant fibre metric.
* `TauCeti.AssociatedBundle.isMetricCompatible_covariantDerivative`: for a real invariant fibre
  metric, the induced covariant derivative is metric compatible.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (covariant differentiation on associated vector bundles).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.10 (induced covariant derivatives).
-/

public section

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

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

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [SMulCommClass G 𝕜 F] [ContinuousSMul G F]
  [IsIsometricSMul G F] [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]

/-- **Induced connections are metric.** For a connection form `A` and an isometric linear action
of `G` on the real or complex inner product space `F`, the covariant derivative induced by `A` on
`P ×_G F` is compatible with the invariant fibre metric: for sections `σ` and `τ` differentiable
at `x`,

`d⟪σ, τ⟫ v = ⟪∇_v σ, τ⟫ + ⟪σ, ∇_v τ⟫`. -/
theorem mvfderiv_inner_eq {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) {σ τ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (hτ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (τ y)) x)
    (v : TangentSpace IB x) :
    mvfderiv IB (fun y ↦ ⟪σ y, τ y⟫_𝕜) x v =
      ⟪covariantDerivative A σ x v, τ x⟫_𝕜 + ⟪σ x, covariantDerivative A τ x v⟫_𝕜 := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  have hx := mem_baseSet_trivializationAt G P x
  have hnhds := (trivializationAt G P x).open_baseSet.mem_nhds hx
  -- The preferred section `s₀` of `P` at `x`, and the coordinates `u`, `w` of `σ`, `τ` in the
  -- preferred chart of the associated bundle at `x`.
  set s₀ : ∀ y, P y := fun y ↦ (trivializationAt G P x).symm y 1
  set e := trivializationAt F (AssociatedBundle G P F) x
  set u : B → F := fun y ↦ (e ⟨y, σ y⟩).2
  set w : B → F := fun y ↦ (e ⟨y, τ y⟩).2
  have hs : MDifferentiableAt IB (IB.prod IG)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s₀ y⟩) x := by
    refine (PrincipalBundle.mdifferentiableAt_preferredSection x).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y hy
    rw [eq_comm, ← Homeomorph.symm_apply_eq, PrincipalBundle.homeomorph_symm_preferredSection hy]
    exact ((trivializationAt G P x).mk_symm hy 1).symm
  have hu : MDifferentiableAt IB 𝓘(ℝ, F) u x := (mdifferentiableAt_section _ σ).mp hσ
  have hw : MDifferentiableAt IB 𝓘(ℝ, F) w x := (mdifferentiableAt_section _ τ).mp hτ
  -- Near `x`, a section is the class of its coordinate in the preferred section.
  have hmk (ρ : ∀ y, AssociatedBundle G P F y) :
      ∀ᶠ y in 𝓝 x, ρ y = mk G (s₀ y) (e ⟨y, ρ y⟩).2 := by
    filter_upwards [hnhds] with y hy
    have hyV : y ∈ e.baseSet := by rwa [baseSet_trivializationAt]
    rw [mk_eq_symmL (𝕜 := ℝ) hy, (trivializationAt G P x).apply_mk_symm hy, one_smul,
      ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hyV,
      Trivialization.symmL_continuousLinearMapAt _ hyV]
  -- Near `x`, the inner product of the sections is that of their coordinates.
  have hinner : (fun y ↦ ⟪σ y, τ y⟫_𝕜) =ᶠ[𝓝 x] fun y ↦ ⟪u y, w y⟫_𝕜 := by
    filter_upwards [hnhds] with y hy
    exact (inner_trivializationAt hy (σ y) (τ y)).symm
  have hσu : ∀ᶠ y in 𝓝 x, σ y = mk G (s₀ y) (u y) := hmk σ
  have hτw : ∀ᶠ y in 𝓝 x, τ y = mk G (s₀ y) (w y) := hmk τ
  rw [hinner.mvfderiv_eq, mvfderiv_inner_apply hu hw,
    covariantDerivative_apply_of_eventuallyEq_mk hA hs hu hσu,
    covariantDerivative_apply_of_eventuallyEq_mk hA hs hw hτw,
    hσu.self_of_nhds, hτw.self_of_nhds, inner_mk, inner_mk, inner_add_left, inner_add_right]
  -- The Lie algebra acts by skew-adjoint maps, so the two zeroth-order terms cancel.
  set a : GroupLieAlgebra IG G := mpullback (F := EG) IB (IB.prod IG)
    (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s₀ y⟩) A.val x ![v]
  rw [inner_fundamentalLinearMap_left a (u x) (w x)]
  ring

end RCLike

section Real

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [IsIsometricSMul G F] [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]
  [ContMDiffVectorBundle 1 F (AssociatedBundle G P F) IB]

/-- **Induced connections are metric compatible.** For a connection form `A` and an isometric
linear action of `G` on the real inner product space `F`, the covariant derivative induced by `A`
on `P ×_G F` is compatible with the invariant fibre metric. The smooth vector bundle structure is
supplied by `TauCeti.AssociatedBundle.contMDiffVectorBundle`. -/
theorem isMetricCompatible_covariantDerivative
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) :
    (covariantDerivative (F := F) A).IsMetricCompatible := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  exact fun _ hσ hτ ↦ mvfderiv_inner_eq hA hσ hτ _

end Real

end TauCeti.AssociatedBundle
