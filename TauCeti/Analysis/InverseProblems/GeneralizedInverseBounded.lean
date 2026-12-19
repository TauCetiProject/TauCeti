/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.GeneralizedInverse

/-!
# Full domain and the Penrose conditions for the generalized inverse

* `TauCeti.generalizedInverseDomain_eq_top_iff`: for complete `Y`, the subspace
  `range K + (range K)ᗮ` is all of `Y` if and only if the range of `K` is closed.
* `TauCeti.isMoorePenroseInverse_iff_forall_mem_graph_generalizedInverse`: a linear map `B` on
  all of `Y` satisfies the four Penrose conditions if and only if its graph is contained in that
  of `K†`.

## References

* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996:
  Proposition 2.3, p. 33, and Proposition 2.4, p. 34.
-/

public section

namespace TauCeti

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]

variable (K : X →L[𝕜] Y)

/-- For complete `Y`, the subspace `range K + (range K)ᗮ`, which is the domain of `K†` when `X` is
complete, is all of `Y` if and only if the range of `K` is closed. -/
theorem generalizedInverseDomain_eq_top_iff [CompleteSpace Y] :
    generalizedInverseDomain K = ⊤ ↔ IsClosed (Set.range K) := by
  refine ⟨fun h ↦ ?_, generalizedInverseDomain_eq_top⟩
  rw [← K.range_toLinearMap, ← LinearMap.coe_range]
  -- The decomposition of every vector makes the range equal to its double orthogonal complement.
  have : (LinearMap.range (K : X →ₗ[𝕜] Y)).HasOrthogonalProjection := ⟨fun y ↦ by
    obtain ⟨x, hx⟩ := mem_generalizedInverseDomain_iff.1
      (h ▸ Submodule.mem_top : y ∈ generalizedInverseDomain K)
    exact ⟨K x, LinearMap.mem_range_self (K : X →ₗ[𝕜] Y) x, hx⟩⟩
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range (K : X →ₗ[𝕜] Y))]
  exact Submodule.isClosed_orthogonal _

variable {K}

/-- **The Penrose conditions and the generalized inverse.** A linear map `B` defined on all of `Y`
satisfies the four Penrose conditions for `K` if and only if `B y = K† y` for every `y`, in the
sense that `(y, B y)` lies in the graph of `K†`. -/
theorem isMoorePenroseInverse_iff_forall_mem_graph_generalizedInverse {B : Y →ₗ[𝕜] X} :
    LinearMap.IsMoorePenroseInverse (K : X →ₗ[𝕜] Y) B ↔
      ∀ y, (y, B y) ∈ (generalizedInverse K).graph := by
  simp only [mem_graph_generalizedInverse_iff]
  refine ⟨fun h y ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩
  · refine (Submodule.mem_orthogonal _ _).2 fun k hk ↦ ?_
    -- `⟪k, B y⟫ = ⟪k, B K B y⟫ = ⟪B K k, B y⟫ = 0`.
    have hs := h.isSymmetric_comp' k (B y)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 hk, map_zero,
      inner_zero_left, h.apply_apply_apply'] at hs
    exact hs.symm
  · refine (Submodule.mem_orthogonal _ _).2 ?_
    rintro _ ⟨x, rfl⟩
    -- `⟪K x, y⟫ = ⟪K B K x, y⟫ = ⟪K x, K B y⟫`.
    have hs := h.isSymmetric_comp ((K : X →ₗ[𝕜] Y) x) y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h.apply_apply_apply] at hs
    rw [inner_sub_right, hs, ContinuousLinearMap.coe_coe, sub_self]
  -- `K B K x = K x`: the difference lies in the range of `K` and is orthogonal to it.
  have hKBK (x : X) : K (B (K x)) = K x := by
    have hx := (h (K x)).2
    rw [← map_sub] at hx
    have h0 := LinearMap.apply_eq_zero_of_apply_mem_orthogonal_range
      (X := (K : X →ₗ[𝕜] Y)) (b := x - B (K x)) (by simpa using hx)
    exact (sub_eq_zero.1 (by simpa using h0)).symm
  refine ⟨LinearMap.ext fun x ↦ hKBK x, LinearMap.ext fun y ↦ ?_, fun y z ↦ ?_, fun x z ↦ ?_⟩
  · exact LinearMap.eq_of_mem_orthogonal_ker (h (K (B y))).1 (h y).1 (hKBK (B y))
  · -- Both sides equal `⟪K B y, K B z⟫`.
    have hz := Submodule.inner_right_of_mem_orthogonal
      (LinearMap.mem_range_self (K : X →ₗ[𝕜] Y) (B y)) (h z).2
    have hy := Submodule.inner_left_of_mem_orthogonal
      (LinearMap.mem_range_self (K : X →ₗ[𝕜] Y) (B z)) (h y).2
    rw [inner_sub_right, sub_eq_zero] at hz
    rw [inner_sub_left, sub_eq_zero] at hy
    exact hz.trans hy.symm
  · -- Both sides equal `⟪B K x, B K z⟫`, since `x - B K x` and `z - B K z` lie in the kernel.
    have hker (u : X) : u - B (K u) ∈ LinearMap.ker (K : X →ₗ[𝕜] Y) := by
      rw [LinearMap.mem_ker, map_sub, ContinuousLinearMap.coe_coe, hKBK, sub_self]
    have hz := Submodule.inner_left_of_mem_orthogonal (hker z) (h (K x)).1
    have hx := Submodule.inner_right_of_mem_orthogonal (hker x) (h (K z)).1
    rw [inner_sub_right, sub_eq_zero] at hz
    rw [inner_sub_left, sub_eq_zero] at hx
    exact hz.trans hx.symm

end TauCeti
