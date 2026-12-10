/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# The Moore–Penrose generalized inverse of a bounded operator

For a bounded operator `K : X →L[𝕜] Y` between Hilbert spaces, the equation `K x = y` need not
have a solution, and when it has one the solution need not be unique. The *Moore–Penrose
generalized inverse* `K†` selects, for each `y` in its domain `R(K) + R(K)ᗮ`, the least-squares
solution of least norm. It is defined here, for an arbitrary bounded operator, as a linear partial
map `Y →ₗ.[𝕜] X` given by its graph: the pairs `(K x + z, x)` with `x` orthogonal to the kernel of
`K` and `z` orthogonal to the range of `K`. Equivalently, `K† y = x` exactly when `x` is orthogonal
to the kernel and the residual `y - K x` is orthogonal to the range. On the range, `K†` inverts the
restriction of `K` to the orthogonal complement of its kernel, and it vanishes on `R(K)ᗮ`.

The domain of `K†` is dense, and `K†` is a closed operator. It is continuous on its domain exactly
when the range of `K` is closed; then its domain is all of `Y`, and `K†` is a bounded operator
satisfying the four Penrose conditions of `LinearMap.IsMoorePenroseInverse`. When the range is not
closed, `K†` is unbounded, and the equation `K x = y` is ill-posed. The generalized inverse is the
exact solution operator that the regularization methods of this directory approximate.

## Main definitions

* `TauCeti.generalizedInverseDomain K`: the subspace `R(K) + R(K)ᗮ` of `Y`.
* `TauCeti.generalizedInverseGraph K`: the graph of `K†`, the pairs `(y, x)` with `x ∈ (ker K)ᗮ`
  and `y - K x ∈ R(K)ᗮ`.
* `TauCeti.generalizedInverse K`: the Moore–Penrose generalized inverse `K†`, a linear partial map.

## Main statements

* `TauCeti.graph_generalizedInverse`, `TauCeti.domain_generalizedInverse`: the graph of `K†` is
  `generalizedInverseGraph K` and its domain is `R(K) + R(K)ᗮ`.
* `TauCeti.dense_generalizedInverseDomain`: the domain of `K†` is dense.
* `TauCeti.exists_isLeastSquares_iff`: a least-squares solution of `K x = y` exists exactly for
  `y` in `R(K) + R(K)ᗮ`.
* `TauCeti.isLeastSquares_iff_sub_generalizedInverse_mem_ker`: the least-squares solutions are the
  coset `K† y + ker K`; by `ContinuousLinearMap.isLeastSquares_iff_adjoint_apply` they are the
  solutions of the normal equation `K* K x = K* y`.
* `TauCeti.eq_generalizedInverse_iff`, `TauCeti.norm_generalizedInverse_le`,
  `TauCeti.eq_generalizedInverse_of_norm_le`: `K† y` is the unique least-squares solution
  orthogonal to the kernel, and the unique least-squares solution of least norm.
* `TauCeti.apply_generalizedInverse`, `TauCeti.generalizedInverse_apply_apply`: the Moore–Penrose
  equations `K K† y = Q y` and `K† K x = (I - P) x`, with `Q` the orthogonal projection onto the
  closure of the range and `P` the orthogonal projection onto the kernel.
* `TauCeti.isClosed_generalizedInverse`: `K†` has a closed graph.
* `TauCeti.continuous_generalizedInverse_iff`: `K†` is continuous on its domain exactly when the
  range of `K` is closed.
* `TauCeti.generalizedInverseDomain_eq_top`,
  `TauCeti.exists_isMoorePenroseInverse_generalizedInverse`: when the range of `K` is closed, the
  domain of `K†` is `Y`, and `K†` is a bounded operator satisfying the four Penrose conditions.

## References

* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996:
  Definition 2.2 and (2.7), p. 33; Proposition 2.3, (2.12)–(2.13), p. 33; Proposition 2.4, p. 34;
  Theorems 2.5, p. 34, and 2.6, p. 35.
* M. Benning, M. Burger, Modern regularization methods for inverse problems, *Acta Numerica* 27
  (2018), 1–111: Definition 4.1, p. 21.
-/

public section

open Submodule
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]

/-- The natural domain `R(K) + R(K)ᗮ` of the Moore–Penrose generalized inverse of `K`. -/
def generalizedInverseDomain (K : X →L[𝕜] Y) : Submodule 𝕜 Y :=
  LinearMap.range (K : X →ₗ[𝕜] Y) ⊔ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ

/-- The graph of the Moore–Penrose generalized inverse of `K`: the pairs `(y, x)` with `x`
orthogonal to the kernel of `K` and `y - K x` orthogonal to the range of `K`. These are the pairs
`(K x + z, x)` with `x ∈ (ker K)ᗮ` and `z ∈ R(K)ᗮ`
(`TauCeti.mem_generalizedInverseGraph_iff_exists`). -/
def generalizedInverseGraph (K : X →L[𝕜] Y) : Submodule 𝕜 (Y × X) :=
  (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.comap (LinearMap.snd 𝕜 Y X) ⊓
    (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ.comap
      (LinearMap.fst 𝕜 Y X - (K : X →ₗ[𝕜] Y) ∘ₗ LinearMap.snd 𝕜 Y X)

/-- The **Moore–Penrose generalized inverse** `K†` of a bounded operator `K`, the linear partial
map whose graph is `TauCeti.generalizedInverseGraph K`. Its domain is `R(K) + R(K)ᗮ`
(`TauCeti.domain_generalizedInverse`), and `K† y` is the least-squares solution of `K x = y` of
least norm. -/
noncomputable def generalizedInverse (K : X →L[𝕜] Y) : Y →ₗ.[𝕜] X :=
  (generalizedInverseGraph K).toLinearPMap

variable (K : X →L[𝕜] Y)

/-- `y` lies in `R(K) + R(K)ᗮ` exactly when it is `K x + z` with `z` orthogonal to the range. -/
theorem mem_generalizedInverseDomain_iff {y : Y} :
    y ∈ generalizedInverseDomain K ↔ ∃ x : X, ∃ z ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ,
      K x + z = y := by
  simp [generalizedInverseDomain, Submodule.mem_sup]

/-- `(y, x)` lies in the graph of `K†` exactly when `x ∈ (ker K)ᗮ` and `y - K x ∈ R(K)ᗮ`. -/
theorem mem_generalizedInverseGraph {p : Y × X} :
    p ∈ generalizedInverseGraph K ↔ p.2 ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ∧
      p.1 - K p.2 ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ := by
  simp [generalizedInverseGraph]

/-- The graph of `K†` consists of the pairs `(K x + z, x)` with `x ∈ (ker K)ᗮ` and
`z ∈ R(K)ᗮ`. -/
theorem mem_generalizedInverseGraph_iff_exists {p : Y × X} :
    p ∈ generalizedInverseGraph K ↔ ∃ x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ,
      ∃ z ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ, (K x + z, x) = p := by
  rw [mem_generalizedInverseGraph]
  refine ⟨fun h ↦ ⟨p.2, h.1, p.1 - K p.2, h.2, by simp⟩, ?_⟩
  rintro ⟨x, hx, z, hz, rfl⟩
  exact ⟨hx, by simpa using hz⟩

/-- `generalizedInverseGraph K` is the graph of a function: its only element with first
component `0` is `(0, 0)`. -/
private theorem snd_eq_zero_of_mem_generalizedInverseGraph (p : Y × X)
    (hp : p ∈ generalizedInverseGraph K) (h0 : p.1 = 0) : p.2 = 0 := by
  rw [mem_generalizedInverseGraph, h0, zero_sub, neg_mem_iff] at hp
  have hK : K p.2 = 0 := by
    simpa using Submodule.disjoint_def.mp (LinearMap.range (K : X →ₗ[𝕜] Y)).orthogonal_disjoint
      _ (LinearMap.mem_range_self (K : X →ₗ[𝕜] Y) p.2) hp.2
  exact Submodule.disjoint_def.mp (LinearMap.ker (K : X →ₗ[𝕜] Y)).orthogonal_disjoint _
    (by simpa using hK) hp.1

/-- The graph of `K†` is `TauCeti.generalizedInverseGraph K`. -/
@[simp]
theorem graph_generalizedInverse : (generalizedInverse K).graph = generalizedInverseGraph K :=
  (generalizedInverseGraph K).toLinearPMap_graph_eq
    (snd_eq_zero_of_mem_generalizedInverseGraph K)

/-- `(y, x)` lies in the graph of `K†`, that is `y` is in the domain and `K† y = x`, exactly when
`x ∈ (ker K)ᗮ` and `y - K x ∈ R(K)ᗮ`. -/
theorem mem_graph_generalizedInverse {y : Y} {x : X} :
    (y, x) ∈ (generalizedInverse K).graph ↔ x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ∧
      y - K x ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ := by
  rw [graph_generalizedInverse, mem_generalizedInverseGraph]

/-- The defining property of `K† y` in terms of residuals: `x = K† y` exactly when `x` is
orthogonal to the kernel and `y - K x` is orthogonal to the range. -/
private theorem eq_generalizedInverse_iff_mem_orthogonal (y : (generalizedInverse K).domain)
    {x : X} : x = generalizedInverse K y ↔ x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ∧
      (y : Y) - K x ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ := by
  rw [← mem_graph_generalizedInverse, ← LinearPMap.image_iff y.property]

/-- `K† y` is orthogonal to the kernel of `K`. -/
@[simp]
theorem generalizedInverse_apply_mem_orthogonal_ker (y : (generalizedInverse K).domain) :
    generalizedInverse K y ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ :=
  ((eq_generalizedInverse_iff_mem_orthogonal K y).mp rfl).1

/-- The residual `y - K K† y` is orthogonal to the range of `K`. -/
theorem sub_apply_generalizedInverse_mem_orthogonal_range (y : (generalizedInverse K).domain) :
    (y : Y) - K (generalizedInverse K y) ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ :=
  ((eq_generalizedInverse_iff_mem_orthogonal K y).mp rfl).2

/-- `K†` vanishes on the orthogonal complement of the range of `K`. -/
theorem generalizedInverse_apply_of_mem_orthogonal_range (y : (generalizedInverse K).domain)
    (hy : (y : Y) ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ) : generalizedInverse K y = 0 :=
  ((eq_generalizedInverse_iff_mem_orthogonal K y).mpr ⟨zero_mem _, by simpa using hy⟩).symm

/-- `K† y` is a least-squares solution of `K x = y`. -/
@[simp]
theorem isLeastSquares_generalizedInverse (y : (generalizedInverse K).domain) :
    (K : X →ₗ[𝕜] Y).IsLeastSquares y (generalizedInverse K y) :=
  LinearMap.isLeastSquares_iff_sub_mem_orthogonal_range.mpr
    (sub_apply_generalizedInverse_mem_orthogonal_range K y)

/-- `K† y` is the unique least-squares solution of `K x = y` orthogonal to the kernel of `K`. -/
theorem eq_generalizedInverse_iff (y : (generalizedInverse K).domain) {x : X} :
    x = generalizedInverse K y ↔
      (K : X →ₗ[𝕜] Y).IsLeastSquares y x ∧ x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ := by
  rw [eq_generalizedInverse_iff_mem_orthogonal,
    LinearMap.isLeastSquares_iff_sub_mem_orthogonal_range, ContinuousLinearMap.coe_coe, and_comm]

/-- **Least-squares solutions.** For `y` in the domain of `K†`, the least-squares solutions of
`K x = y` are the coset `K† y + ker K`. -/
theorem isLeastSquares_iff_sub_generalizedInverse_mem_ker (y : (generalizedInverse K).domain)
    {x : X} : (K : X →ₗ[𝕜] Y).IsLeastSquares y x ↔
      x - generalizedInverse K y ∈ LinearMap.ker (K : X →ₗ[𝕜] Y) :=
  (isLeastSquares_generalizedInverse K y).isLeastSquares_iff_sub_mem_ker

/-- **Minimal norm.** `K† y` has the least norm among the least-squares solutions of `K x = y`. -/
theorem norm_generalizedInverse_le (y : (generalizedInverse K).domain) {x : X}
    (hx : (K : X →ₗ[𝕜] Y).IsLeastSquares y x) : ‖generalizedInverse K y‖ ≤ ‖x‖ :=
  (isLeastSquares_generalizedInverse K y).norm_le_of_mem_orthogonal_ker
    (generalizedInverse_apply_mem_orthogonal_ker K y) hx

/-- **Uniqueness of the minimal-norm solution.** A least-squares solution of `K x = y` whose norm
is at most that of `K† y` is `K† y`. -/
theorem eq_generalizedInverse_of_norm_le (y : (generalizedInverse K).domain) {x : X}
    (hx : (K : X →ₗ[𝕜] Y).IsLeastSquares y x) (hle : ‖x‖ ≤ ‖generalizedInverse K y‖) :
    x = generalizedInverse K y :=
  (isLeastSquares_generalizedInverse K y).eq_of_norm_le
    (generalizedInverse_apply_mem_orthogonal_ker K y) hx hle

/-- **Existence of least-squares solutions.** The equation `K x = y` has a least-squares solution
exactly when `y ∈ R(K) + R(K)ᗮ`. -/
theorem exists_isLeastSquares_iff {y : Y} :
    (∃ x, (K : X →ₗ[𝕜] Y).IsLeastSquares y x) ↔ y ∈ generalizedInverseDomain K := by
  simp_rw [mem_generalizedInverseDomain_iff, LinearMap.isLeastSquares_iff_sub_mem_orthogonal_range,
    ContinuousLinearMap.coe_coe]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, _, hx, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨x, z, hz, rfl⟩
  exact ⟨x, by simpa using hz⟩

/-- **The closed graph of `K†`.** The generalized inverse of a bounded operator is a closed
operator. -/
theorem isClosed_generalizedInverse : (generalizedInverse K).IsClosed := by
  rw [LinearPMap.IsClosed, graph_generalizedInverse]
  exact ((isClosed_orthogonal _).preimage continuous_snd).inter
    ((isClosed_orthogonal _).preimage (continuous_fst.sub (K.continuous.comp continuous_snd)))

section CompleteSpace

variable [CompleteSpace X]

/-- **The domain of `K†`** is `R(K) + R(K)ᗮ`. -/
theorem domain_generalizedInverse :
    (generalizedInverse K).domain = generalizedInverseDomain K := by
  ext y
  rw [LinearPMap.mem_domain_iff, mem_generalizedInverseDomain_iff]
  simp_rw [mem_graph_generalizedInverse]
  refine ⟨fun ⟨x, _, hx⟩ ↦ ⟨x, _, hx, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨x, z, hz, rfl⟩
  have hux : K ((LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.starProjection x) = K x :=
    congr($(K.comp_starProjection_orthogonal_ker) x)
  exact ⟨_, starProjection_apply_mem _ x, by rwa [hux, add_sub_cancel_left]⟩

/-- Every value `K x` lies in the domain of `K†`. -/
theorem apply_mem_domain_generalizedInverse (x : X) : K x ∈ (generalizedInverse K).domain := by
  rw [domain_generalizedInverse]
  exact Submodule.mem_sup_left (LinearMap.mem_range_self (K : X →ₗ[𝕜] Y) x)

/-- **The Moore–Penrose equation `K† K = I - P`**, with `P` the orthogonal projection onto the
kernel of `K`: `K† (K x)` is the component of `x` orthogonal to the kernel. In particular `K†`
inverts `K` on the orthogonal complement of its kernel. -/
@[simp]
theorem generalizedInverse_apply_apply (x : X) :
    generalizedInverse K ⟨K x, apply_mem_domain_generalizedInverse K x⟩ =
      (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.starProjection x := by
  refine ((eq_generalizedInverse_iff_mem_orthogonal K _).mpr
    ⟨starProjection_apply_mem _ x, ?_⟩).symm
  have hux : K ((LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.starProjection x) = K x :=
    congr($(K.comp_starProjection_orthogonal_ker) x)
  rw [hux, sub_self]
  exact zero_mem _

end CompleteSpace

section CompleteSpace

variable [CompleteSpace Y]

/-- **The domain of `K†` is dense.** -/
theorem dense_generalizedInverseDomain : Dense (generalizedInverseDomain K : Set Y) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    Submodule.orthogonal_closure, generalizedInverseDomain, ← Submodule.inf_orthogonal]
  exact Submodule.inf_orthogonal_eq_bot _

/-- **The Moore–Penrose equation `K K† = Q`** on the domain of `K†`, with `Q` the orthogonal
projection onto the closure of the range of `K`. -/
theorem apply_generalizedInverse (y : (generalizedInverse K).domain) :
    K (generalizedInverse K y) =
      (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure.starProjection (y : Y) := by
  refine (eq_starProjection_of_mem_orthogonal
    (le_topologicalClosure _ (LinearMap.mem_range_self (K : X →ₗ[𝕜] Y) _)) ?_).symm
  rw [orthogonal_closure]
  exact sub_apply_generalizedInverse_mem_orthogonal_range K y

/-- When the range of `K` is closed, the domain of `K†` is all of `Y`. -/
theorem generalizedInverseDomain_eq_top (hK : IsClosed (Set.range K)) :
    generalizedInverseDomain K = ⊤ := by
  have hK' : IsClosed (LinearMap.range (K : X →ₗ[𝕜] Y) : Set Y) := by
    rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  have := hK'.completeSpace_coe
  exact sup_orthogonal_of_hasOrthogonalProjection

end CompleteSpace

section Bounded

variable [CompleteSpace X] [CompleteSpace Y]

/-- **Boundedness of `K†`.** The generalized inverse is continuous on its domain exactly when the
range of `K` is closed. -/
theorem continuous_generalizedInverse_iff :
    Continuous (generalizedInverse K) ↔ IsClosed (Set.range K) := by
  constructor
  · intro h
    -- A bound `‖K† y‖ ≤ C ‖y‖` gives `‖(I - P) x‖ = ‖K† (K x)‖ ≤ C ‖K x‖`, so every `x` lies
    -- within `C ‖K x‖` of the kernel, and the range of `K` is closed.
    let B : (generalizedInverse K).domain →L[𝕜] X := ⟨(generalizedInverse K).toFun, h⟩
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range]
    refine K.isClosed_range_of_forall_exists_mem_ker_norm_sub_le (C := ‖B‖) fun x ↦
      ⟨x - (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.starProjection x, ?_, ?_⟩
    · have hux : K ((LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.starProjection x) = K x :=
        congr($(K.comp_starProjection_orthogonal_ker) x)
      rw [LinearMap.mem_ker, map_sub, ContinuousLinearMap.coe_coe, hux, sub_self]
    · rw [sub_sub_cancel, ← generalizedInverse_apply_apply K x]
      exact B.le_opNorm ⟨K x, apply_mem_domain_generalizedInverse K x⟩
  · intro hK
    -- The domain is all of `Y`, and the graph is closed: the closed graph theorem applies.
    have hdom : IsClosed ((generalizedInverse K).domain : Set Y) := by
      rw [domain_generalizedInverse, generalizedInverseDomain_eq_top K hK, Submodule.top_coe]
      exact isClosed_univ
    have := hdom.completeSpace_coe
    refine LinearMap.continuous_of_isClosed_graph _ ?_
    convert (isClosed_generalizedInverse K).preimage
      (continuous_subtypeVal.prodMap continuous_id) using 1
    ext ⟨y, x⟩
    simp only [LinearMap.mem_graph_iff, LinearPMap.toFun_eq_coe, SetLike.mem_coe,
      Set.mem_preimage, Prod.map_apply, id_eq]
    exact ⟨fun h ↦ h ▸ (generalizedInverse K).mem_graph y,
      fun h ↦ (LinearPMap.image_iff y.property).mpr h⟩

/-- **The bounded generalized inverse.** When the range of `K` is closed, `K†` is a bounded
operator on all of `Y` satisfying the four Penrose conditions `K K† K = K`, `K† K K† = K†`, and
symmetry of `K K†` and `K† K`. -/
theorem exists_isMoorePenroseInverse_generalizedInverse (hK : IsClosed (Set.range K)) :
    ∃ B : Y →L[𝕜] X, LinearMap.IsMoorePenroseInverse (K : X →ₗ[𝕜] Y) (B : Y →ₗ[𝕜] X) ∧
      ∀ y : (generalizedInverse K).domain, B y = generalizedInverse K y := by
  have hdom : (generalizedInverse K).domain = ⊤ := by
    rw [domain_generalizedInverse, generalizedInverseDomain_eq_top K hK]
  let B : Y →L[𝕜] X :=
    ⟨(generalizedInverse K).toFun ∘ₗ (LinearEquiv.ofTop _ hdom).symm.toLinearMap,
      ((continuous_generalizedInverse_iff K).mpr hK).comp
        (continuous_id.subtype_mk fun y ↦ hdom ▸ Submodule.mem_top)⟩
  -- `B y` is `K†` at `y` viewed in the domain, by `LinearEquiv.ofTop_symm_apply`, which is `rfl`.
  have hB (y : Y) (hy : y ∈ (generalizedInverse K).domain) :
      B y = generalizedInverse K ⟨y, hy⟩ :=
    rfl
  have hBK (x : X) : B (K x) = (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.starProjection x := by
    rw [hB _ (apply_mem_domain_generalizedInverse K x), generalizedInverse_apply_apply]
  have hKB (y : Y) :
      K (B y) = (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure.starProjection y := by
    rw [hB y (hdom ▸ Submodule.mem_top), apply_generalizedInverse]
  refine ⟨B, ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun y ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩,
    fun y ↦ hB y y.property⟩
  · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hBK]
    exact congr($(K.comp_starProjection_orthogonal_ker) x)
  · have hy : B y ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ := by
      rw [hB y (hdom ▸ Submodule.mem_top)]
      exact generalizedInverse_apply_mem_orthogonal_ker K _
    simp [hBK, starProjection_eq_self_iff.mpr hy]
  · simpa [hKB] using
      (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure.starProjection_isSymmetric a b
  · simpa [hBK] using (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.starProjection_isSymmetric a b

end Bounded

end TauCeti
