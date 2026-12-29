/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
import TauCeti.Analysis.InnerProductSpace.LinearPMap.GraphSpace
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# The auxiliary operator of a closed operator

Let `T` be a partially defined operator between Hilbert spaces `E` and `F`. A bounded operator
`B : F → E` is an *auxiliary operator* of `T` if, for every `h`, the vector `B h` lies in the domain
of `T` and

`⟪B h, g⟫ + ⟪T (B h), T g⟫ = ⟪h, T g⟫` for every `g` in the domain of `T`.

So `B h` is the vector of the domain of `T` that represents the functional `g ↦ ⟪h, T g⟫` for the
graph inner product. A closed operator has exactly one auxiliary operator, and its norm is at most
`1 / 2`. For a densely defined `T` it is the operator `(1 + T†T)⁻¹ T†` on the domain of `T†`; the
variational definition needs neither the density of the domain nor von Neumann's theorem on `T†T`.

The auxiliary operator is the bounded operator with which the method of Dolbeault, Mouhot and
Schmeiser modifies the norm of a Hilbert space in order to prove exponential decay for a
degenerate dissipative evolution. There `T = A ∘ P`, for the antisymmetric part `A` of the
generator and an orthogonal projection `P`; the bounds for this case are in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.AuxiliaryOperator.Projection`.

## Main definitions

* `LinearPMap.IsAuxiliaryOperator T B`: the bounded operator `B` is an auxiliary operator of `T`.

## Main results

* `LinearPMap.IsClosed.existsUnique_isAuxiliaryOperator`: a closed operator between Hilbert spaces
  has exactly one auxiliary operator.
* `LinearPMap.IsAuxiliaryOperator.norm_le_half`: its norm is at most `1 / 2`.
* `LinearPMap.IsAuxiliaryOperator.apply_eq_zero_iff`: `B h = 0` exactly when `h` is orthogonal to
  the range of `T`.
* `LinearPMap.IsAuxiliaryOperator.mem_graph_adjointComp`: `B h + T†T (B h) = T† h` for `h` in the
  domain of `T†`.

## References

* J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations conserving
  mass*, Trans. Amer. Math. Soc. 367 (2015), 3807–3828.
* M. Grothaus, P. Stilgenbauer, *Hypocoercivity for Kolmogorov backward evolution equations and
  applications*, J. Funct. Anal. 267 (2014), 3515–3556, where the variational identity is (2.3).
-/

public section

open scoped LinearPMap InnerProductSpace

namespace LinearPMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- `B` is an **auxiliary operator** of `T`: for every `h`, the vector `B h` lies in the domain of
`T` and solves `⟪B h, g⟫ + ⟪T (B h), T g⟫ = ⟪h, T g⟫` for every `g` in the domain of `T`. -/
def IsAuxiliaryOperator (T : E →ₗ.[𝕜] F) (B : F →L[𝕜] E) : Prop :=
  ∀ h : F, ∃ hB : B h ∈ T.domain, ∀ g : T.domain,
    ⟪B h, (g : E)⟫_𝕜 + ⟪T ⟨B h, hB⟩, T g⟫_𝕜 = ⟪h, T g⟫_𝕜

variable {T : E →ₗ.[𝕜] F} {B : F →L[𝕜] E}

/-- `B` is an auxiliary operator of `T` exactly when every `B h` lies in the domain of `T` and
solves the variational identity `⟪B h, g⟫ + ⟪T (B h), T g⟫ = ⟪h, T g⟫` there. -/
theorem isAuxiliaryOperator_def :
    T.IsAuxiliaryOperator B ↔ ∀ h : F, ∃ hB : B h ∈ T.domain, ∀ g : T.domain,
      ⟪B h, (g : E)⟫_𝕜 + ⟪T ⟨B h, hB⟩, T g⟫_𝕜 = ⟪h, T g⟫_𝕜 :=
  Iff.rfl

/-- `B` is an auxiliary operator of `T` exactly when every `B h` is the first component of a point
`(B h, y)` of the graph of `T` with `⟪B h, g⟫ + ⟪y, z⟫ = ⟪h, z⟫` for every `(g, z)` on the graph. -/
theorem isAuxiliaryOperator_iff :
    T.IsAuxiliaryOperator B ↔ ∀ h : F, ∃ y, (B h, y) ∈ T.graph ∧
      ∀ g z, (g, z) ∈ T.graph → ⟪B h, g⟫_𝕜 + ⟪y, z⟫_𝕜 = ⟪h, z⟫_𝕜 := by
  refine forall_congr' fun h ↦ ⟨fun ⟨hB, H⟩ ↦ ⟨_, T.mem_graph ⟨B h, hB⟩, fun g z hg ↦ ?_⟩,
    fun ⟨y, hy, H⟩ ↦ ⟨mem_domain_of_mem_graph hy, fun g ↦ ?_⟩⟩
  · obtain ⟨g, rfl, rfl⟩ := T.mem_graph_iff.1 hg
    exact H g
  · rw [← (image_iff _).2 hy]
    exact H _ _ (T.mem_graph g)

namespace IsAuxiliaryOperator

/-- An auxiliary operator of `T` takes values in the domain of `T`. -/
theorem apply_mem_domain (hB : T.IsAuxiliaryOperator B) (h : F) : B h ∈ T.domain :=
  (hB h).1

/-- The variational identity of the auxiliary operator, for points of the graph of `T`. -/
theorem inner_add_inner (hB : T.IsAuxiliaryOperator B) {h y z : F} {g : E}
    (hy : (B h, y) ∈ T.graph) (hz : (g, z) ∈ T.graph) :
    ⟪B h, g⟫_𝕜 + ⟪y, z⟫_𝕜 = ⟪h, z⟫_𝕜 := by
  obtain ⟨y', hy', H⟩ := isAuxiliaryOperator_iff.1 hB h
  rw [T.mem_graph_snd_inj hy hy' rfl]
  exact H g z hz

/-- The variational identity determines the auxiliary operator: a point `(x, y)` of the graph of
`T` with `⟪x, g⟫ + ⟪y, z⟫ = ⟪h, z⟫` for every `(g, z)` on the graph is `(B h, T (B h))`. -/
theorem apply_eq_of_forall_inner (hB : T.IsAuxiliaryOperator B) {h y : F} {x : E}
    (hx : (x, y) ∈ T.graph)
    (H : ∀ g z, (g, z) ∈ T.graph → ⟪x, g⟫_𝕜 + ⟪y, z⟫_𝕜 = ⟪h, z⟫_𝕜) : B h = x := by
  have hy := T.mem_graph ⟨B h, hB.apply_mem_domain h⟩
  have hd := T.graph.sub_mem hy hx
  -- The difference `d` of the two solutions satisfies `⟪d, d⟫ + ⟪T d, T d⟫ = 0`.
  have h0 := congrArg₂ (· - ·) (hB.inner_add_inner hy hd) (H _ _ hd)
  simp only [sub_self] at h0
  rw [add_sub_add_comm, ← inner_sub_left, ← inner_sub_left] at h0
  have h1 := congrArg RCLike.re h0
  rw [_root_.map_add, ← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner, _root_.map_zero] at h1
  have h2 : ‖B h - x‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖B h - x‖, sq_nonneg ‖T ⟨B h, hB.apply_mem_domain h⟩ - y‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))

/-- An operator has at most one auxiliary operator. -/
theorem unique {B' : F →L[𝕜] E} (hB : T.IsAuxiliaryOperator B) (hB' : T.IsAuxiliaryOperator B') :
    B = B' := by
  ext h
  obtain ⟨y, hy, H⟩ := isAuxiliaryOperator_iff.1 hB' h
  exact hB.apply_eq_of_forall_inner hy H

/-! ### Norm bounds -/

/-- The energy identity `‖B h‖² + ‖T (B h)‖² = re ⟪h, T (B h)⟫` of the auxiliary operator. -/
theorem norm_sq_add_norm_sq (hB : T.IsAuxiliaryOperator B) {h y : F} (hy : (B h, y) ∈ T.graph) :
    ‖B h‖ ^ 2 + ‖y‖ ^ 2 = RCLike.re ⟪h, y⟫_𝕜 := by
  rw [← hB.inner_add_inner hy hy, _root_.map_add, norm_sq_eq_re_inner (𝕜 := 𝕜) (B h),
    norm_sq_eq_re_inner (𝕜 := 𝕜) y]

/-- `‖T (B h)‖ ≤ ‖h‖` for the auxiliary operator `B` of `T`. -/
theorem norm_le_of_mem_graph (hB : T.IsAuxiliaryOperator B) {h y : F} (hy : (B h, y) ∈ T.graph) :
    ‖y‖ ≤ ‖h‖ := by
  have h1 := hB.norm_sq_add_norm_sq hy
  have h2 := re_inner_le_norm (𝕜 := 𝕜) h y
  by_contra! hlt
  nlinarith [sq_nonneg ‖B h‖, norm_nonneg h]

/-- `‖B h‖ ≤ ‖h‖ / 2` for an auxiliary operator `B`. -/
theorem norm_apply_le (hB : T.IsAuxiliaryOperator B) (h : F) : ‖B h‖ ≤ ‖h‖ / 2 := by
  have h1 := hB.norm_sq_add_norm_sq (T.mem_graph ⟨B h, hB.apply_mem_domain h⟩)
  have h2 := re_inner_le_norm (𝕜 := 𝕜) h (T ⟨B h, hB.apply_mem_domain h⟩)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [sq_nonneg (‖h‖ / 2 - ‖T ⟨B h, hB.apply_mem_domain h⟩‖)]

/-- The norm of an auxiliary operator is at most `1 / 2`. -/
theorem norm_le_half (hB : T.IsAuxiliaryOperator B) : ‖B‖ ≤ 1 / 2 :=
  B.opNorm_le_bound (by norm_num) fun h ↦ (hB.norm_apply_le h).trans_eq (by ring)

/-! ### Kernel and range -/

/-- The auxiliary operator of `T` vanishes at `h` exactly when `h` is orthogonal to the range of
`T`. -/
theorem apply_eq_zero_iff (hB : T.IsAuxiliaryOperator B) {h : F} :
    B h = 0 ↔ ∀ g z, (g, z) ∈ T.graph → ⟪h, z⟫_𝕜 = 0 := by
  refine ⟨fun h0 g z hz ↦ ?_, fun H ↦ ?_⟩
  · have h1 := hB.inner_add_inner (h0 ▸ T.graph.zero_mem : (B h, 0) ∈ T.graph) hz
    rw [← h1, h0, inner_zero_left, inner_zero_left, add_zero]
  · exact hB.apply_eq_of_forall_inner T.graph.zero_mem fun g z hz ↦ by
      rw [H g z hz, inner_zero_left, inner_zero_left, add_zero]

/-- The auxiliary operator of `T` takes values in the orthogonal complement of the kernel of
`T`. -/
theorem apply_mem_orthogonal_ker (hB : T.IsAuxiliaryOperator B) (h : F) : B h ∈ T.kerᗮ := by
  refine (Submodule.mem_orthogonal' _ _).2 fun g hg ↦ ?_
  simpa using hB.inner_add_inner (T.mem_graph ⟨B h, hB.apply_mem_domain h⟩)
    (T.mem_ker_iff_mem_graph.1 hg)

/-! ### The resolvent formula -/

/-- For a densely defined `T`, the auxiliary operator is `(1 + T†T)⁻¹ T†` on the domain of `T†`:
for `h` there, `B h` lies in the domain of `T†T` and `B h + T†T (B h) = T† h`. -/
theorem mem_graph_adjointComp [CompleteSpace E] (hB : T.IsAuxiliaryOperator B)
    (hd : Dense (T.domain : Set E)) (h : T†.domain) :
    (B h, T† h - B h) ∈ T.adjointComp.graph := by
  have hy := T.mem_graph ⟨B h, hB.apply_mem_domain h⟩
  refine mem_graph_adjointComp_iff.2 ⟨_, hy, (mem_graph_adjoint_iff hd).2 fun g ↦ ?_⟩
  rw [inner_sub_left, adjoint_isFormalAdjoint hd h g, ← hB.inner_add_inner hy (T.mem_graph g),
    add_sub_cancel_left]

end IsAuxiliaryOperator

/-- **The auxiliary operator exists and is unique.** A closed operator `T` between Hilbert spaces
has exactly one auxiliary operator. No density of the domain of `T` is needed. -/
theorem IsClosed.existsUnique_isAuxiliaryOperator [CompleteSpace E] [CompleteSpace F]
    (hT : T.IsClosed) : ∃! B : F →L[𝕜] E, T.IsAuxiliaryOperator B := by
  have := hT.completeSpace_graphSpace
  -- On the graph space `T` is the bounded operator `graphSnd`; take the first component of its
  -- adjoint.
  have hB : T.IsAuxiliaryOperator (T.graphFst ∘L T.graphSnd.adjoint) := by
    refine isAuxiliaryOperator_iff.2 fun h ↦ ⟨T.graphSnd (T.graphSnd.adjoint h), ?_, ?_⟩
    · rw [ContinuousLinearMap.comp_apply, graphFst_apply, graphSnd_apply]
      exact T.mem_graphSpace_iff.1 (T.graphSnd.adjoint h).property
    · intro g z hz
      obtain ⟨g, rfl, rfl⟩ := T.mem_graph_iff.1 hz
      rw [ContinuousLinearMap.comp_apply, ← T.graphFst_toGraphSpace g, ← T.graphSnd_toGraphSpace g,
        inner_graphFst_add_inner_graphSnd, ContinuousLinearMap.adjoint_inner_left]
  exact ⟨_, hB, fun B' hB' ↦ hB'.unique hB⟩

end LinearPMap
