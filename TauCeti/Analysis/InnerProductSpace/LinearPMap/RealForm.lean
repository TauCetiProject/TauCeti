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
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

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

* `LinearIsometry.re_inner_map_map`: a real-linear isometry preserves the real part of the inner
  product.
* `LinearPMap.IsFormalAdjoint.comap_restrictScalars`: pullbacks of formal adjoints are formal
  adjoints.
* `LinearPMap.IsFormalAdjoint.isSelfAdjoint_of_forall_mem_graph`: a symmetric operator whose graph
  contains the weak solutions is self-adjoint.
* `LinearPMap.exists_real_norm_le_mul_norm_resolvent`: a lower bound for `c - A`, for some real `c`,
  through a compact resolvent of `A`.
* `IsSelfAdjoint.hasCompactResolvent_of_intertwines`: compact resolvents descend along `j`.
-/

public section

open scoped InnerProductSpace

/-- **A real-linear isometry preserves the real part of the inner product**, by polarization. -/
theorem LinearIsometry.re_inner_map_map {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [Module ℝ K]
    (j : H →ₗᵢ[ℝ] K) (x y : H) : RCLike.re ⟪j x, j y⟫_𝕜 = ⟪x, y⟫_ℝ := by
  rw [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four, ← j.map_add, ← j.map_sub,
    j.norm_map, j.norm_map, ← re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := ℝ),
    RCLike.re_to_real]

namespace LinearPMap

/-- **Self-adjointness from weak solutions.** Let `A` be a symmetric operator, and `S` a set of
points of its graph. If every solution `(u, w)` of the weak equations `⟪u, b⟫ = ⟪w, a⟫` for
`(a, b) ∈ S` lies on the graph of `A`, then `A` is self-adjoint. Density of the domain need not be
assumed: if `w` is orthogonal to it then `(0, w)` solves the weak equations, so `w = A 0 = 0`. -/
theorem IsFormalAdjoint.isSelfAdjoint_of_forall_mem_graph {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : A.IsFormalAdjoint A) {S : Set (E × E)} (hS : S ⊆ A.graph)
    (hw : ∀ u w : E, (∀ p ∈ S, ⟪u, p.2⟫_𝕜 = ⟪w, p.1⟫_𝕜) → (u, w) ∈ A.graph) :
    IsSelfAdjoint A := by
  have hdom : Dense (A.domain : Set E) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    refine fun w hw₀ ↦ A.graph_fst_eq_zero_snd (hw 0 w fun p hp ↦ ?_) rfl
    rw [inner_zero_left, (Submodule.mem_orthogonal' _ _).1 hw₀ _
      (mem_domain_of_mem_graph (hS hp))]
  refine isSelfAdjoint_def.2 (le_antisymm (le_of_le_graph ?_) (hA.le_adjoint hdom))
  rintro ⟨u, w⟩ huw
  refine hw u w fun p hp ↦ ?_
  have hp' := mem_domain_of_mem_graph (hS hp)
  rw [(image_iff hp').2 (hS hp)]
  exact ((mem_graph_adjoint_iff hdom).1 huw ⟨p.1, hp'⟩).symm

section RealForm

variable {𝕜 H G K L : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [Module ℝ K] [IsScalarTower ℝ 𝕜 K]
  [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]

/-- `(u, w)` lies on the graph of the pullback of `A` along real-linear isometries `a` and `c`
exactly when `(a u, c w)` lies on the graph of `A`. -/
theorem mem_graph_comap_restrictScalars_iff {A : K →ₗ.[𝕜] L} {a : H →ₗᵢ[ℝ] K} {c : G →ₗᵢ[ℝ] L}
    {p : H × G} :
    p ∈ ((A.restrictScalars ℝ).comap a.toLinearMap c.toLinearMap).graph ↔
      (a p.1, c p.2) ∈ A.graph := by
  rw [mem_graph_comap_iff c.injective, restrictScalars_graph, Submodule.restrictScalars_mem]
  simp only [LinearIsometry.coe_toLinearMap]

/-- **Pullbacks of formal adjoints are formal adjoints**: if `T` and `S` are formal adjoints of each
other, so are their pullbacks along real-linear isometries. In particular the pullback
`(A.restrictScalars ℝ).comap j j` of a symmetric operator is symmetric. -/
theorem IsFormalAdjoint.comap_restrictScalars {T : K →ₗ.[𝕜] L} {S : L →ₗ.[𝕜] K}
    (h : T.IsFormalAdjoint S) (a : H →ₗᵢ[ℝ] K) (c : G →ₗᵢ[ℝ] L) :
    ((T.restrictScalars ℝ).comap a.toLinearMap c.toLinearMap).IsFormalAdjoint
      ((S.restrictScalars ℝ).comap c.toLinearMap a.toLinearMap) := by
  intro x y
  have hx := mem_graph_comap_restrictScalars_iff.1 (mem_graph _ x)
  have hy := mem_graph_comap_restrictScalars_iff.1 (mem_graph _ y)
  have key := h ⟨_, mem_domain_of_mem_graph hx⟩ ⟨_, mem_domain_of_mem_graph hy⟩
  rw [← (image_iff _).2 hx, ← (image_iff _).2 hy] at key
  rw [← c.re_inner_map_map (𝕜 := 𝕜), ← a.re_inner_map_map (𝕜 := 𝕜)]
  exact congrArg RCLike.re key

/-- **A real operator is the pullback of its complexification** along the inclusion of the real
Hilbert space into its Hilbert complexification. -/
theorem comap_restrictScalars_complexifyL2 (T : H →ₗ.[ℝ] G) :
    (T.complexifyL2.restrictScalars ℝ).comap (WithLp.complexificationOfRealₗᵢ H).toLinearMap
      (WithLp.complexificationOfRealₗᵢ G).toLinearMap = T :=
  eq_of_eq_graph <| by
    ext ⟨x, y⟩
    rw [mem_graph_comap_restrictScalars_iff, mem_graph_complexifyL2_iff]
    simp

end RealForm

end LinearPMap

/-- **A real resolvent estimate.** Let `A` be an operator on a normed space over `𝕜 = ℝ` or `ℂ`
whose resolvent `R` at `z` is compact. For some real `c` (all but countably many), the shift `c - A`
is bounded below in the strong sense that `‖v‖ ≤ B ‖R (c v - A v)‖` on the domain of `A`: with
`R (c v - A v) = (1 - (z - c) R) v`, this says that `1 - (z - c) R` is bounded below, which holds
when `(z - c)⁻¹` is not an eigenvalue of the compact operator `R`. No completeness is assumed. -/
theorem LinearPMap.exists_real_norm_le_mul_norm_resolvent {𝕜 K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K] {A : K →ₗ.[𝕜] K} {z : 𝕜}
    (hz : z ∈ A.continuousResolventSet) (hR : IsCompactOperator (A.resolvent z)) :
    ∃ c B : ℝ, 0 ≤ B ∧
      ∀ v : A.domain, ‖(v : K)‖ ≤ B * ‖A.resolvent z ((c : 𝕜) • (v : K) - A v)‖ := by
  set R := A.resolvent z
  -- Choose `c` such that `(z - c)⁻¹` is not one of the countably many eigenvalues of `R`.
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ¬ Module.End.HasEigenvalue (R : Module.End 𝕜 K) (z - (c : 𝕜))⁻¹ := by
    by_contra! h
    have hinj : Function.Injective fun c : ℝ ↦ (z - (c : 𝕜))⁻¹ :=
      inv_injective.comp (sub_right_injective.comp RCLike.ofReal_injective)
    exact Cardinal.not_countable_real ((hR.countable_eigenvalues.preimage hinj).mono fun c _ ↦ h c)
  -- Then `1 - (z - c) R` is injective, so bounded below, as `R` is compact.
  have hker : Disjoint (LinearMap.ker ((1 - (z - (c : 𝕜)) • R : K →L[𝕜] K) : K →ₗ[𝕜] K)) ⊤ := by
    rw [disjoint_top, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : x = (z - (c : 𝕜)) • R x := by simpa [sub_eq_zero] using hx
    by_contra h0
    have hzc : z - (c : 𝕜) ≠ 0 := fun h ↦ h0 (by rw [hx', h, zero_smul])
    exact hc (Module.End.hasEigenvalue_of_hasEigenvector (x := x)
      ⟨Module.End.mem_eigenspace_iff.2 ((eq_inv_smul_iff₀ hzc).2 hx'.symm), h0⟩)
  obtain ⟨δ, hδ, hle⟩ := (hR.smul (z - (c : 𝕜))).exists_pos_mul_norm_le_of_disjoint_ker
    (K := (z - (c : 𝕜)) • R) isClosed_univ hker
  refine ⟨c, δ⁻¹, by positivity, fun v ↦ ?_⟩
  have h₁ := LinearPMap.resolvent_smul_sub_apply hz v
  rw [_root_.map_sub, _root_.map_smul] at h₁
  have h₂ : R ((c : 𝕜) • (v : K) - A v) = (1 - (z - (c : 𝕜)) • R) (v : K) := by
    rw [_root_.map_sub, _root_.map_smul, eq_sub_of_add_eq' (sub_eq_iff_eq_add.1 h₁).symm]
    have h₃ : (1 - (z - (c : 𝕜)) • R) (v : K) = v - (z - (c : 𝕜)) • R v := by simp
    rw [h₃]
    module
  rw [h₂, le_inv_mul_iff₀ hδ]
  exact hle v Submodule.mem_top

/-- **Compact resolvents descend along a real embedding.** Let `T` be a self-adjoint operator on a
real Hilbert space, and `A` an operator with compact resolvent on a real or complex normed space.
If a real-linear continuous map `j`, bounded below, intertwines `T` with `A`, then `T` has compact
resolvent. This applies to real-linear isometries, with `C = 1`.

By `LinearPMap.exists_real_norm_le_mul_norm_resolvent` some real `c` satisfies
`‖v‖ ≤ B ‖R (j (c v - T v))‖`, where `R` is a compact resolvent of `A`. So `c` is in the resolvent
set of `T`, and the resolvent of `T` at `c` is dominated by the compact operator `R ∘ j`. -/
theorem IsSelfAdjoint.hasCompactResolvent_of_intertwines {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K] [NormedSpace ℝ K] [IsScalarTower ℝ 𝕜 K]
    {T : H →ₗ.[ℝ] H} (hT : IsSelfAdjoint T) {A : K →ₗ.[𝕜] K} (hA : A.HasCompactResolvent)
    (j : H →L[ℝ] K) {C : ℝ} (hC : ∀ x, ‖x‖ ≤ C * ‖j x‖)
    (hj : ∀ v : T.domain, ∃ h : j v ∈ A.domain, A ⟨j v, h⟩ = j (T v)) :
    T.HasCompactResolvent := by
  obtain ⟨z, hz, hR⟩ := LinearPMap.hasCompactResolvent_def.1 hA
  obtain ⟨c, B, hB, hle⟩ := LinearPMap.exists_real_norm_le_mul_norm_resolvent hz hR
  let S : H →L[ℝ] K := (A.resolvent z).restrictScalars ℝ ∘L j
  have hS (v : T.domain) : ‖(v : H)‖ ≤ |C| * B * ‖S (c • (v : H) - T v)‖ := by
    obtain ⟨h, hv⟩ := hj v
    have h₁ : S (c • (v : H) - T v) =
        A.resolvent z ((c : 𝕜) • j v - A ⟨j v, h⟩) := by
      rw [hv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_sub,
        map_smul, ← algebraMap_smul 𝕜 c (j v)]
    rw [h₁, mul_assoc]
    exact (hC v).trans (mul_le_mul (le_abs_self C) (hle ⟨j v, h⟩) (norm_nonneg _) (abs_nonneg C))
  have hM : 0 < |C| * B * ‖S‖ + 1 := by positivity
  have hcT : c ∈ T.continuousResolventSet := by
    refine hT.mem_continuousResolventSet_of_norm_le (inv_pos.2 hM) fun v ↦ ?_
    rw [inv_mul_le_iff₀ hM, add_mul, mul_assoc]
    exact ((hS v).trans (mul_le_mul_of_nonneg_left (S.le_opNorm _) (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  refine .of_isCompactOperator_resolvent hcT (IsCompactOperator.of_norm_le_mul_norm
    (T₀ := S.toLinearMap) (T := (T.resolvent c).toLinearMap) (C := |C| * B)
    (hR.comp_clm j) fun y ↦ ?_)
  have h := hS ⟨T.resolvent c y, LinearPMap.resolvent_mem_domain hcT y⟩
  rwa [LinearPMap.smul_sub_apply_resolvent hcT] at h
