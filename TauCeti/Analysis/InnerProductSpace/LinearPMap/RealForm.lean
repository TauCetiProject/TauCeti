/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification
public import TauCeti.LinearAlgebra.LinearPMap.Comap
public import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars
public import TauCeti.Topology.Algebra.Module.LinearPMap.Intertwining
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.Isometry
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation

/-!
# Operators on a real form of a Hilbert space

Let `K` be a Hilbert space over `𝕜 = ℝ` or `ℂ`, and let `j : H → K` be a real-linear isometry from a
real Hilbert space, such as the inclusion of real functions into complex functions. An operator `A`
on `K` induces an operator on `H`, the pullback `(A.restrictScalars ℝ).comap j j`: the pair `(u, w)`
lies on its graph exactly when `(j u, j w)` lies on that of `A`
(`LinearPMap.mem_graph_comap_restrictScalars_iff`). For `j` the inclusion of `H` into its Hilbert
complexification and `A` the complexification of a real operator `T`, it is `T`
(`LinearPMap.comap_restrictScalars_complexifyL2`).

If `A` is symmetric, so is the pullback (`LinearPMap.IsFormalAdjoint.comap_restrictScalars`). The
pullback of a self-adjoint operator need not be self-adjoint, since its domain can be too small.
It is self-adjoint when every weak solution `(u, w)`, tested against some set of points of the
graph, lies on the graph
(`LinearPMap.IsFormalAdjoint.isSelfAdjoint_of_forall_mem_graph`); for the realization of an elliptic
operator this is elliptic regularity, with smooth functions as test functions.

A self-adjoint operator on `H` that `j` intertwines with an operator with compact resolvent on `K`
has itself compact resolvent (`IsSelfAdjoint.hasCompactResolvent_of_intertwines`).

## Main results

* `LinearPMap.IsFormalAdjoint.comap_restrictScalars`: pullbacks of formal adjoints are formal
  adjoints.
* `LinearPMap.comap_restrictScalars_complexifyL2`: a real operator is the pullback of its
  complexification.
* `IsSelfAdjoint.hasCompactResolvent_of_intertwines`: compact resolvents descend along `j`.
-/

public section

open scoped InnerProductSpace

namespace LinearPMap

section RealForm

variable {𝕜 H G K L : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [Module ℝ K] [IsScalarTower ℝ 𝕜 K]
  [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]

/-- **Pullbacks of formal adjoints are formal adjoints**: if `T` and `S` are formal adjoints of each
other, so are their pullbacks along real-linear isometries. In particular the pullback
`(A.restrictScalars ℝ).comap j j` of a symmetric operator is symmetric. -/
theorem IsFormalAdjoint.comap_restrictScalars {T : K →ₗ.[𝕜] L} {S : L →ₗ.[𝕜] K}
    (h : T.IsFormalAdjoint S) (a : H →ₗᵢ[ℝ] K) (c : G →ₗᵢ[ℝ] L) :
    ((T.restrictScalars ℝ).comap a.toLinearMap c.toLinearMap).IsFormalAdjoint
      ((S.restrictScalars ℝ).comap c.toLinearMap a.toLinearMap) := by
  intro x y
  have hx := (mem_graph_comap_restrictScalars_iff c.injective).1 (mem_graph _ x)
  have hy := (mem_graph_comap_restrictScalars_iff a.injective).1 (mem_graph _ y)
  have key := h ⟨_, mem_domain_of_mem_graph hx⟩ ⟨_, mem_domain_of_mem_graph hy⟩
  rw [← (image_iff _).2 hx, ← (image_iff _).2 hy] at key
  refine RCLike.re_to_real.symm.trans (Eq.trans ?_ RCLike.re_to_real)
  rw [← c.re_inner_map_map (𝕜₂ := 𝕜), ← a.re_inner_map_map (𝕜₂ := 𝕜)]
  exact congrArg RCLike.re key

/-- **A real operator is the pullback of its complexification** along the inclusion of the real
Hilbert space into its Hilbert complexification. -/
@[simp]
theorem comap_restrictScalars_complexifyL2 (T : H →ₗ.[ℝ] G) :
    (T.complexifyL2.restrictScalars ℝ).comap (WithLp.complexificationOfRealₗᵢ H).toLinearMap
      (WithLp.complexificationOfRealₗᵢ G).toLinearMap = T :=
  eq_of_eq_graph <| by
    ext ⟨x, y⟩
    rw [mem_graph_comap_restrictScalars_iff (LinearIsometry.injective _),
      mem_graph_complexifyL2_iff]
    simp

end RealForm

end LinearPMap

/-- **Compact resolvents descend along a real embedding.** Let `T` be a self-adjoint operator on a
real Hilbert space, and `A` an operator with compact resolvent on a real or complex normed space.
If a real-linear continuous map `j`, bounded below, intertwines `T` with `A`, then `T` has compact
resolvent. This applies to real-linear isometries, with `C = 1`. -/
theorem IsSelfAdjoint.hasCompactResolvent_of_intertwines {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K] [NormedSpace ℝ K] [IsScalarTower ℝ 𝕜 K]
    {T : H →ₗ.[ℝ] H} (hT : IsSelfAdjoint T) {A : K →ₗ.[𝕜] K} (hA : A.HasCompactResolvent)
    (j : H →L[ℝ] K) {C : ℝ} (hC : ∀ x, ‖x‖ ≤ C * ‖j x‖)
    (hj : T.Intertwines (A.restrictScalars ℝ) j) :
    T.HasCompactResolvent := by
  obtain ⟨z, hz, hR⟩ := LinearPMap.hasCompactResolvent_def.1 hA
  obtain ⟨c, B, hB, hle⟩ := LinearPMap.exists_real_norm_le_mul_norm_resolvent hz hR
  -- For some real `c`, the shift `c - T` is bounded below through the compact operator `S = R ∘ j`,
  -- where `R` is a compact resolvent of `A`.
  let S : H →L[ℝ] K := (A.resolvent z).restrictScalars ℝ ∘L j
  have hS (v : T.domain) : ‖(v : H)‖ ≤ |C| * B * ‖S (c • (v : H) - T v)‖ := by
    have h : j v ∈ A.domain := (A.mem_restrictScalars_domain ℝ).1 (hj.mem_domain v)
    have hv : j (T v) = A ⟨j v, h⟩ := (hj.apply_eq v).trans (A.restrictScalars_apply ℝ _)
    have h₁ : S (c • (v : H) - T v) =
        A.resolvent z ((c : 𝕜) • j v - A ⟨j v, h⟩) := by
      rw [← hv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_sub,
        map_smul, ← algebraMap_smul 𝕜 c (j v)]
    rw [h₁, mul_assoc]
    exact (hC v).trans (mul_le_mul (le_abs_self C) (hle ⟨j v, h⟩) (norm_nonneg _) (abs_nonneg C))
  -- So `c` is in the resolvent set of `T`.
  have hM : 0 < |C| * B * ‖S‖ + 1 := by positivity
  have hcT : c ∈ T.continuousResolventSet := by
    refine hT.mem_continuousResolventSet_of_norm_le (inv_pos.2 hM) fun v ↦ ?_
    rw [inv_mul_le_iff₀ hM, add_mul, mul_assoc]
    exact ((hS v).trans (mul_le_mul_of_nonneg_left (S.le_opNorm _) (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  -- The resolvent of `T` at `c` is dominated by the compact operator `S`.
  have hSc : IsCompactOperator S := by
    rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_restrictScalars']
    exact hR.comp_clm j
  refine .of_isCompactOperator_resolvent hcT ?_
  rw [← ContinuousLinearMap.coe_coe]
  refine IsCompactOperator.of_norm_le_mul_norm (T₀ := S.toLinearMap) (C := |C| * B)
    (by rwa [ContinuousLinearMap.coe_coe]) fun y ↦ ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
  have h := hS ⟨T.resolvent c y, T.resolvent_mem_domain c y⟩
  rwa [LinearPMap.smul_sub_apply_resolvent hcT] at h
