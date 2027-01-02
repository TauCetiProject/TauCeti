/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Positive
public import TauCeti.Geometry.Lie.Adjoint.Derivation
public import TauCeti.Geometry.Lie.Exponential.Basic
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula

/-!
# The adjoint action of exponentials on restricted root spaces

Let `𝔞` be a subspace of the Lie algebra of a real Lie group and let `H₀ ∈ 𝔞`. On the restricted
root space of `μ` the operator `Ad (exp (-t H₀))` is multiplication by `exp (-t μ(H₀))`. So as
`t → ∞` it contracts the sum of the restricted root spaces of the roots positive at `H₀` to `0`
(`TauCeti.Lie.tendsto_Ad_lieExp_neg_smul_atTop_nhds_zero`).
-/

public section

open Filter
open scoped ContDiff Manifold Topology

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

/-- **Contraction of the positive root spaces**: `Ad (exp (-t H₀)) Z → 0` as `t → ∞`, for `Z` in the
sum of the restricted root spaces of the roots positive at `H₀`. -/
theorem tendsto_Ad_lieExp_neg_smul_atTop_nhds_zero
    {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)} (H₀ : 𝔞) {Z : LeftInvariantDerivation I G}
    (hZ : Z ∈ 𝔞.positiveRestrictedRootSpace H₀) :
    Tendsto (fun t : ℝ ↦ Ad (I := I) (lieExp (-(t • (H₀ : LeftInvariantDerivation I G)))) Z)
      atTop (𝓝 0) := by
  -- The elements with this property form a subspace, which contains the root spaces.
  let W : Submodule ℝ (LeftInvariantDerivation I G) :=
    { carrier := {Z | Tendsto (fun t : ℝ ↦ Ad (I := I)
        (lieExp (-(t • (H₀ : LeftInvariantDerivation I G)))) Z) atTop (𝓝 0)}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]
        exact tendsto_const_nhds
      add_mem' := fun {_ _} hx hy ↦ by
        simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
        simpa only [add_zero] using Tendsto.add hx hy
      smul_mem' := fun c _ hx ↦ by
        simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢
        simpa only [smul_zero] using Tendsto.const_smul hx c }
  suffices h : 𝔞.positiveRestrictedRootSpace H₀ ≤ W from h hZ
  refine Submodule.positiveRestrictedRootSpace_le_iff.2 fun μ hμ z hz ↦ ?_
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t * μ H₀)) • z) atTop (𝓝 0) := by
    simpa only [zero_smul, Function.comp_apply, id_eq] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hμ)).smul_const z
  refine hexp.congr fun t ↦ (Ad_lieExp_apply_of_lie_eq_smul ?_).symm
  rw [neg_lie, smul_lie, Submodule.mem_restrictedRootSpace.1 hz, smul_smul, neg_smul]

end TauCeti.Lie
