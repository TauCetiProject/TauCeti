/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.InverseProblems.GeneralizedInverse
import TauCeti.Analysis.Fredholm.Adjoint

/-!
# Closed graph and boundedness of the generalized inverse

The generalized inverse `K†` (`TauCeti.generalizedInverse`) of a bounded operator `K : X →L[𝕜] Y`
between inner product spaces has a closed graph. For complete `X` and `Y` it is continuous on its
domain `range K + (range K)ᗮ` exactly when the range of `K` is closed, which is also the case
in which the domain is all of `Y`. Then `K†` is a bounded operator `Y →L[𝕜] X`, and it is the
Moore–Penrose inverse of `K` in the sense of the four Penrose conditions
`LinearMap.IsMoorePenroseInverse`.

Continuity is that of the map `K†` on the domain with the subspace topology, not of an extension
by zero.

## Main statements

* `TauCeti.isClosed_generalizedInverse`: `K†` has a closed graph.
* `TauCeti.generalizedInverseDomain_eq_top_iff`: for complete `Y`, the subspace
  `range K + (range K)ᗮ` is all of `Y` if and only if the range of `K` is closed.
* `TauCeti.isMoorePenroseInverse_iff_forall_mem_graph_generalizedInverse`: a linear map `B` on
  all of `Y` satisfies the four Penrose conditions if and only if its graph is contained in that
  of `K†`.
* `TauCeti.exists_isMoorePenroseInverse_of_isClosed_range`: for closed range, `K†` is the
  restriction of a bounded operator that satisfies the four Penrose conditions.
* `TauCeti.continuous_generalizedInverse_iff`: for complete `X` and `Y`, `K†` is continuous on
  its domain if and only if the range of `K` is closed, with the consequences of closed range.

## References

* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996:
  Proposition 2.3, p. 33, and Proposition 2.4, p. 34.

The closedness of the graph and the equivalence of continuity with closed range are adapted, from
real to `RCLike` scalars, from B. Braams, `lean-NASC`,
`NASC/Regularization/LinearInverseProblems.lean` (`isClosed_generalizedInverse_graph`,
`continuous_iff_isClosed_range_generalizedInverse`), <https://github.com/bjbraams/lean-NASC>.
-/

public section

namespace TauCeti

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]

variable (K : X →L[𝕜] Y)

/-- **The generalized inverse `K†` has a closed graph.** -/
theorem isClosed_generalizedInverse : (generalizedInverse K).IsClosed := by
  have h : ((generalizedInverse K).graph : Set (Y × X)) =
      {p | p.2 ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ} ∩
        {p | p.1 - K p.2 ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ} :=
    Set.ext fun _ ↦ mem_graph_generalizedInverse_iff
  rw [LinearPMap.IsClosed, h]
  exact ((Submodule.isClosed_orthogonal _).preimage continuous_snd).inter
    ((Submodule.isClosed_orthogonal _).preimage (by fun_prop))

/-- For complete `Y`, the subspace `range K + (range K)ᗮ`, which is the domain of `K†` when `X` is
complete, is all of `Y` if and only if the range of `K` is closed. -/
theorem generalizedInverseDomain_eq_top_iff [CompleteSpace Y] :
    generalizedInverseDomain K = ⊤ ↔ IsClosed (Set.range K) := by
  rw [← K.range_toLinearMap, ← LinearMap.coe_range]
  constructor
  · intro h
    -- The decomposition of every vector makes the range equal to its double orthogonal complement.
    have : (LinearMap.range (K : X →ₗ[𝕜] Y)).HasOrthogonalProjection := ⟨fun y ↦ by
      obtain ⟨x, hx⟩ := mem_generalizedInverseDomain_iff.1
        (h ▸ Submodule.mem_top : y ∈ generalizedInverseDomain K)
      exact ⟨K x, LinearMap.mem_range_self (K : X →ₗ[𝕜] Y) x, hx⟩⟩
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range (K : X →ₗ[𝕜] Y))]
    exact Submodule.isClosed_orthogonal _
  · intro h
    have : CompleteSpace (LinearMap.range (K : X →ₗ[𝕜] Y)) := h.completeSpace_coe
    rw [generalizedInverseDomain_def]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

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

variable [CompleteSpace X] [CompleteSpace Y]

/-- **Boundedness for closed range.** If the range of `K` is closed, then there is a bounded
operator `B : Y →L[𝕜] X` that satisfies the four Penrose conditions for `K` and agrees with `K†`
on its domain, which is then all of `Y` (`TauCeti.generalizedInverseDomain_eq_top_iff`). -/
theorem exists_isMoorePenroseInverse_of_isClosed_range (hK : IsClosed (Set.range K)) :
    ∃ B : Y →L[𝕜] X, LinearMap.IsMoorePenroseInverse (K : X →ₗ[𝕜] Y) (B : Y →ₗ[𝕜] X) ∧
      ∀ y : (generalizedInverse K).domain, B y = generalizedInverse K y := by
  have hR : IsClosed (LinearMap.range (K : X →ₗ[𝕜] Y) : Set Y) := by
    rwa [LinearMap.coe_range, K.range_toLinearMap]
  have : CompleteSpace (LinearMap.range (K : X →ₗ[𝕜] Y)) := hR.completeSpace_coe
  -- Project onto the range, then invert the restriction of `K` to `(ker K)ᗮ`.
  let B : Y →L[𝕜] X := (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.subtypeL ∘L
    ((K.orthogonalKerEquivRange hR).symm : _ →L[𝕜] (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ) ∘L
      (LinearMap.range (K : X →ₗ[𝕜] Y)).orthogonalProjectionOnto
  have hB (y : Y) : (y, B y) ∈ (generalizedInverse K).graph := by
    refine mem_graph_generalizedInverse_iff.2 ⟨Subtype.property _, ?_⟩
    have hKB : K (B y) = (LinearMap.range (K : X →ₗ[𝕜] Y)).starProjection y :=
      K.orthogonalKerEquivRange_symm_apply hR _
    rw [hKB]
    exact Submodule.sub_starProjection_mem_orthogonal y
  exact ⟨B, isMoorePenroseInverse_iff_forall_mem_graph_generalizedInverse.2 hB,
    fun y ↦ Eq.symm <|
      (generalizedInverse_apply_eq_iff y).2 (mem_graph_generalizedInverse_iff.1 (hB y))⟩

variable (K) in
/-- **Boundedness of the generalized inverse.** `K†` is continuous on its domain if and only if the
range of `K` is closed. In this case the domain `range K + (range K)ᗮ` is all of `Y`, and `K†` is
a bounded operator that satisfies the four Penrose conditions for `K`. -/
theorem continuous_generalizedInverse_iff :
    (Continuous (generalizedInverse K) ↔ IsClosed (Set.range K)) ∧
      (IsClosed (Set.range K) → generalizedInverseDomain K = ⊤ ∧
        ∃ B : Y →L[𝕜] X, LinearMap.IsMoorePenroseInverse (K : X →ₗ[𝕜] Y) (B : Y →ₗ[𝕜] X) ∧
          ∀ y : (generalizedInverse K).domain, B y = generalizedInverse K y) := by
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ⟨(generalizedInverseDomain_eq_top_iff K).2 h,
    exists_isMoorePenroseInverse_of_isClosed_range h⟩⟩
  · obtain ⟨C, _, hC⟩ := SemilinearMapClass.bound_of_continuous (generalizedInverse K).toFun h
    have hR := K.isClosed_range_of_forall_exists_mem_ker_norm_sub_le (C := C) fun x ↦ by
      -- `x - K† K x` lies in the kernel, and `‖K† K x‖ ≤ C ‖K x‖`.
      have hx : K x ∈ (generalizedInverse K).domain := by
        rw [domain_generalizedInverse, mem_generalizedInverseDomain_iff]
        exact ⟨x, by simp⟩
      have hls : (K : X →ₗ[𝕜] Y).IsLeastSquares (K x) x := by
        simp [LinearMap.isLeastSquares_iff_sub_mem_orthogonal_range]
      refine ⟨x - generalizedInverse K ⟨K x, hx⟩,
        (isLeastSquares_iff_sub_generalizedInverse_mem_ker ⟨K x, hx⟩).1 hls, ?_⟩
      rw [sub_sub_cancel]
      exact hC ⟨K x, hx⟩
    rwa [LinearMap.coe_range, K.range_toLinearMap] at hR
  · obtain ⟨B, _, hB⟩ := exists_isMoorePenroseInverse_of_isClosed_range h
    exact (B.continuous.comp continuous_subtypeVal).congr hB

end TauCeti
