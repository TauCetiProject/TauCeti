/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic

/-!
# The Moore–Penrose generalized inverse of a bounded operator

For a bounded operator `K : X →L[𝕜] Y` between inner product spaces whose range need not be
closed, the generalized inverse `K†` is the linear partial map `Y →ₗ.[𝕜] X` whose graph consists
of the pairs `(K x + z, x)` with `x ∈ (ker K)ᗮ` and `z ∈ (range K)ᗮ`. Equivalently, `(y, x)` is
in the graph when `x ∈ (ker K)ᗮ` and the residual `y - K x` is orthogonal to the range. On the
range, `K†` inverts the restriction of `K` to the orthogonal complement of its kernel, and it
vanishes on `(range K)ᗮ`.

Least-squares solutions are Tau Ceti's `LinearMap.IsLeastSquares` for the underlying linear map
of `K`: `x` minimizes the residual `‖y - K x‖`.

## Main definitions

* `TauCeti.generalizedInverseDomain K`: the subspace `range K + (range K)ᗮ`.
* `TauCeti.generalizedInverseGraph K`: the subspace of pairs `(K x + z, x)` above.
* `TauCeti.generalizedInverse K`: the linear partial map with that graph.

## Main results

* `TauCeti.mem_generalizedInverseGraph_iff`: `(y, x)` is in the graph if and only if
  `x ∈ (ker K)ᗮ` and `y - K x ∈ (range K)ᗮ`.
* `TauCeti.graph_generalizedInverse`: the graph of `K†` is `generalizedInverseGraph K`; when
  `ker K` has an orthogonal projection (for instance, `X` complete) its domain is
  `range K + (range K)ᗮ`; and when `Y` is complete this domain is dense.
* `TauCeti.exists_isLeastSquares_iff_mem_generalizedInverseDomain`: a least-squares solution
  exists exactly for `y ∈ range K + (range K)ᗮ`.
* `TauCeti.isLeastSquares_generalizedInverse_iff`: for `y` in the domain of `K†`, the
  least-squares solutions are the coset `K† y + ker K`.
* `TauCeti.isLeastSquaresSolution_iff`: for complete `X` and `Y`, the existence criterion, the
  normal equation `K* K x = K* y` (`ContinuousLinearMap.isLeastSquares_iff_adjoint_apply`), and
  the coset description together.
* `TauCeti.generalizedInverse_isMinimalNorm`: `K† y` lies in `(ker K)ᗮ`, is a least-squares
  solution, and is the unique least-squares solution of least norm.
* `TauCeti.generalizedInverse_moorePenrose`: `K K† y` is the orthogonal projection of `y` onto
  the closure of the range, and `K† K x` is the orthogonal projection of `x` onto `(ker K)ᗮ`.

## References

* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996,
  Definition 2.1, Definition 2.2, Proposition 2.3, Theorems 2.5 and 2.6, pp. 32–35.
* M. Benning, M. Burger, *Modern regularization methods for inverse problems*, Acta Numerica
  27 (2018), Definition 4.1, p. 21.

The domain and the description of the graph by `x ∈ (ker K)ᗮ` and an orthogonal residual are
adapted from B. Braams, `lean-NASC`, `NASC/Regularization/LinearInverseProblems.lean`
(`generalizedInverseDomain`, `isClosed_generalizedInverse_graph`),
<https://github.com/bjbraams/lean-NASC>.
-/

public section

noncomputable section

open Submodule ContinuousLinearMap

namespace TauCeti

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]

/-! ### Definitions -/

/-- The natural domain `range K + (range K)ᗮ` of the generalized inverse of `K`. -/
def generalizedInverseDomain (K : X →L[𝕜] Y) : Submodule 𝕜 Y :=
  LinearMap.range (K : X →ₗ[𝕜] Y) ⊔ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ

/-- The defining formula of `TauCeti.generalizedInverseDomain`. -/
theorem generalizedInverseDomain_def (K : X →L[𝕜] Y) :
    generalizedInverseDomain K =
      LinearMap.range (K : X →ₗ[𝕜] Y) ⊔ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ :=
  (rfl)

/-- The graph of the generalized inverse of `K`: the pairs `(K x + z, x)` with `x` orthogonal to
the kernel of `K` and `z` orthogonal to its range. -/
def generalizedInverseGraph (K : X →L[𝕜] Y) : Submodule 𝕜 (Y × X) :=
  LinearMap.range
    (LinearMap.prod
      ((K : X →ₗ[𝕜] Y) ∘ₗ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.subtype ∘ₗ LinearMap.fst 𝕜 _ _ +
        (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ.subtype ∘ₗ LinearMap.snd 𝕜 _ _)
      ((LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.subtype ∘ₗ LinearMap.fst 𝕜 _ _))

/-- The defining formula of `TauCeti.generalizedInverseGraph`. -/
theorem generalizedInverseGraph_def (K : X →L[𝕜] Y) :
    generalizedInverseGraph K = LinearMap.range
      (LinearMap.prod
        ((K : X →ₗ[𝕜] Y) ∘ₗ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.subtype ∘ₗ LinearMap.fst 𝕜 _ _ +
          (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ.subtype ∘ₗ LinearMap.snd 𝕜 _ _)
        ((LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.subtype ∘ₗ LinearMap.fst 𝕜 _ _)) :=
  (rfl)

/-- **The Moore–Penrose generalized inverse** `K†` of a bounded operator `K`: the linear partial
map whose graph is `generalizedInverseGraph K`. -/
def generalizedInverse (K : X →L[𝕜] Y) : Y →ₗ.[𝕜] X :=
  (generalizedInverseGraph K).toLinearPMap

/-- The defining formula of `TauCeti.generalizedInverse`. -/
theorem generalizedInverse_def (K : X →L[𝕜] Y) :
    generalizedInverse K = (generalizedInverseGraph K).toLinearPMap :=
  (rfl)

variable {K : X →L[𝕜] Y} {y : Y} {x : X}

/-- A vector lies in `range K + (range K)ᗮ` if and only if its residual `y - K x` is orthogonal
to the range for some `x`. -/
theorem mem_generalizedInverseDomain_iff :
    y ∈ generalizedInverseDomain K ↔ ∃ x, y - K x ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ := by
  rw [generalizedInverseDomain_def, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, z, hz, rfl⟩
    exact ⟨x, by simpa using hz⟩
  · rintro ⟨x, hx⟩
    exact ⟨K x, ⟨x, rfl⟩, y - K x, hx, add_sub_cancel _ _⟩

/-- `(y, x)` lies in the graph of the generalized inverse if and only if `x` is orthogonal to the
kernel of `K` and the residual `y - K x` is orthogonal to its range. -/
theorem mem_generalizedInverseGraph_iff {p : Y × X} :
    p ∈ generalizedInverseGraph K ↔
      p.2 ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ∧
        p.1 - K p.2 ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ := by
  rw [generalizedInverseGraph_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨u, z⟩, rfl⟩
    simp
  · rintro ⟨h₁, h₂⟩
    exact ⟨(⟨p.2, h₁⟩, ⟨p.1 - K p.2, h₂⟩), by ext <;> simp⟩

/-- The graph of the generalized inverse is the graph of a function: a pair `(0, x)` in it has
`x = 0`. -/
theorem generalizedInverseGraph_snd_eq_zero (p : Y × X) (hp : p ∈ generalizedInverseGraph K)
    (h0 : p.1 = 0) : p.2 = 0 := by
  obtain ⟨h₁, h₂⟩ := mem_generalizedInverseGraph_iff.mp hp
  rw [h0, zero_sub, Submodule.neg_mem_iff] at h₂
  have hK : K p.2 = 0 := by
    simpa using disjoint_def.mp (LinearMap.range (K : X →ₗ[𝕜] Y)).orthogonal_disjoint _
      (LinearMap.mem_range_self (K : X →ₗ[𝕜] Y) p.2) h₂
  exact LinearMap.eq_of_mem_orthogonal_ker h₁ (zero_mem _) (by simpa using hK)

/-- The graph of `K†` is `generalizedInverseGraph K`. -/
@[simp]
theorem graph_generalizedInverse_eq : (generalizedInverse K).graph = generalizedInverseGraph K :=
  toLinearPMap_graph_eq _ generalizedInverseGraph_snd_eq_zero

/-- `(y, x)` is in the graph of `K†` exactly when `x ∈ (ker K)ᗮ` and `y - K x ∈ (range K)ᗮ`. -/
theorem mem_graph_generalizedInverse_iff {p : Y × X} :
    p ∈ (generalizedInverse K).graph ↔
      p.2 ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ∧
        p.1 - K p.2 ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ := by
  rw [graph_generalizedInverse_eq, mem_generalizedInverseGraph_iff]

/-- The value `K† y` is orthogonal to the kernel, and the residual `y - K (K† y)` is orthogonal to
the range. -/
theorem generalizedInverse_apply_mem (y : (generalizedInverse K).domain) :
    generalizedInverse K y ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ∧
      (y : Y) - K (generalizedInverse K y) ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ :=
  mem_graph_generalizedInverse_iff.mp ((generalizedInverse K).mem_graph y)

/-- `K† y` is the unique vector `x` of `(ker K)ᗮ` whose residual `y - K x` is orthogonal to the
range. -/
theorem generalizedInverse_apply_eq_iff (y : (generalizedInverse K).domain) :
    generalizedInverse K y = x ↔ x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ∧
      (y : Y) - K x ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ := by
  refine ⟨fun h => h ▸ generalizedInverse_apply_mem y, fun h => ?_⟩
  have hmem : ((y : Y), x) ∈ (generalizedInverse K).graph := mem_graph_generalizedInverse_iff.mpr h
  have hsub := sub_mem ((generalizedInverse K).mem_graph y) hmem
  rw [graph_generalizedInverse_eq] at hsub
  exact sub_eq_zero.mp (generalizedInverseGraph_snd_eq_zero _ hsub (by simp))

/-- When `ker K` has an orthogonal projection, for instance when `X` is complete, the domain of
`K†` is `range K + (range K)ᗮ`. -/
theorem domain_generalizedInverse [(LinearMap.ker (K : X →ₗ[𝕜] Y)).HasOrthogonalProjection] :
    (generalizedInverse K).domain = generalizedInverseDomain K := by
  ext y
  rw [mem_generalizedInverseDomain_iff, generalizedInverse_def, toLinearPMap_domain,
    Submodule.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.2, (mem_generalizedInverseGraph_iff.mp hp).2⟩
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu, hKu⟩ := LinearMap.exists_mem_orthogonal_ker_apply_eq (K : X →ₗ[𝕜] Y) x
    refine ⟨(y, u), mem_generalizedInverseGraph_iff.mpr ⟨hu, ?_⟩, rfl⟩
    have hKu' : K u = K x := hKu
    simpa [hKu'] using hx

/-- For complete `Y`, the subspace `range K + (range K)ᗮ` is dense. -/
theorem dense_generalizedInverseDomain [CompleteSpace Y] :
    Dense (generalizedInverseDomain K : Set Y) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, topologicalClosure_eq_top_iff,
    generalizedInverseDomain_def, ← Submodule.inf_orthogonal]
  exact Submodule.inf_orthogonal_eq_bot _

variable (K) in
/-- **Graph and domain of `K†`.** The graph of `K†` is `generalizedInverseGraph K`, its domain is
`range K + (range K)ᗮ` when `ker K` has an orthogonal projection (for instance, `X` complete),
and this domain is dense when `Y` is complete. -/
theorem graph_generalizedInverse [(LinearMap.ker (K : X →ₗ[𝕜] Y)).HasOrthogonalProjection]
    [CompleteSpace Y] :
    (generalizedInverse K).graph = generalizedInverseGraph K ∧
      (generalizedInverse K).domain = generalizedInverseDomain K ∧
      Dense (generalizedInverseDomain K : Set Y) :=
  ⟨graph_generalizedInverse_eq, domain_generalizedInverse, dense_generalizedInverseDomain⟩

/-! ### Least-squares solutions -/

/-- A least-squares solution of `K x = y` exists if and only if `y ∈ range K + (range K)ᗮ`. -/
theorem exists_isLeastSquares_iff_mem_generalizedInverseDomain :
    (∃ x, (K : X →ₗ[𝕜] Y).IsLeastSquares y x) ↔ y ∈ generalizedInverseDomain K := by
  simp_rw [mem_generalizedInverseDomain_iff, LinearMap.isLeastSquares_iff_sub_mem_orthogonal_range,
    ContinuousLinearMap.coe_coe]

/-- For `y` in the domain of `K†`, the vector `K† y` is a least-squares solution. -/
theorem isLeastSquares_generalizedInverse (y : (generalizedInverse K).domain) :
    (K : X →ₗ[𝕜] Y).IsLeastSquares y (generalizedInverse K y) :=
  LinearMap.isLeastSquares_iff_sub_mem_orthogonal_range.mpr (generalizedInverse_apply_mem y).2

/-- For `y` in the domain of `K†`, the least-squares solutions are the coset `K† y + ker K`. -/
theorem isLeastSquares_generalizedInverse_iff (y : (generalizedInverse K).domain) :
    (K : X →ₗ[𝕜] Y).IsLeastSquares y x ↔
      x - generalizedInverse K y ∈ LinearMap.ker (K : X →ₗ[𝕜] Y) :=
  (isLeastSquares_generalizedInverse y).isLeastSquares_iff_sub_mem_ker

variable (K) in
/-- **Least-squares solutions and the generalized inverse.** For complete `X` and `Y`, a
least-squares solution of `K x = y` exists exactly for `y ∈ range K + (range K)ᗮ`; for `y` in the
domain of `K†`, `x` is one exactly when `K* K x = K* y`, and exactly when `x - K† y ∈ ker K`. -/
theorem isLeastSquaresSolution_iff [CompleteSpace X] [CompleteSpace Y] (y : Y) :
    ((∃ x, (K : X →ₗ[𝕜] Y).IsLeastSquares y x) ↔ y ∈ generalizedInverseDomain K) ∧
    ∀ (hy : y ∈ (generalizedInverse K).domain) (x : X),
      ((K : X →ₗ[𝕜] Y).IsLeastSquares y x ↔ adjoint K (K x) = adjoint K y) ∧
      ((K : X →ₗ[𝕜] Y).IsLeastSquares y x ↔
        x - generalizedInverse K ⟨y, hy⟩ ∈ LinearMap.ker (K : X →ₗ[𝕜] Y)) :=
  ⟨exists_isLeastSquares_iff_mem_generalizedInverseDomain, fun hy _ =>
    ⟨ContinuousLinearMap.isLeastSquares_iff_adjoint_apply,
      isLeastSquares_generalizedInverse_iff ⟨y, hy⟩⟩⟩

/-- **`K† y` is the minimal-norm least-squares solution.** It is orthogonal to the kernel, it is
a least-squares solution, and every least-squares solution has at least its norm, with equality
only for `K† y` itself. -/
theorem generalizedInverse_isMinimalNorm (y : (generalizedInverse K).domain) :
    generalizedInverse K y ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ∧
      (K : X →ₗ[𝕜] Y).IsLeastSquares y (generalizedInverse K y) ∧
      ∀ x, (K : X →ₗ[𝕜] Y).IsLeastSquares y x →
        ‖generalizedInverse K y‖ ≤ ‖x‖ ∧ (‖x‖ = ‖generalizedInverse K y‖ →
          x = generalizedInverse K y) := by
  have hk := (generalizedInverse_apply_mem y).1
  have hls := isLeastSquares_generalizedInverse y
  exact ⟨hk, hls, fun x hx => ⟨hls.norm_le_of_mem_orthogonal_ker hk hx,
    fun h => hls.eq_of_norm_le hk hx h.le⟩⟩

/-! ### The Moore–Penrose equations -/

/-- `K K† y` is the orthogonal projection of `y` onto the closure of the range of `K`. -/
theorem apply_generalizedInverse
    [(LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure.HasOrthogonalProjection]
    (y : (generalizedInverse K).domain) :
    K (generalizedInverse K y) =
      (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure.starProjection (y : Y) := by
  refine (eq_starProjection_of_mem_orthogonal ?_ ?_).symm
  · exact le_topologicalClosure _ (LinearMap.mem_range_self (K : X →ₗ[𝕜] Y) _)
  · rw [orthogonal_closure]
    exact (generalizedInverse_apply_mem y).2

/-- `K† K x` is the orthogonal projection of `x` onto the orthogonal complement of the kernel. -/
theorem generalizedInverse_apply_apply
    [(LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.HasOrthogonalProjection]
    (x : X) (hx : K x ∈ (generalizedInverse K).domain) :
    generalizedInverse K ⟨K x, hx⟩ = (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.starProjection x := by
  obtain ⟨hu, hres⟩ := generalizedInverse_apply_mem (K := K) ⟨K x, hx⟩
  -- `K (x - K† K x)` lies in the range and is orthogonal to it, so it vanishes.
  have hker : x - generalizedInverse K ⟨K x, hx⟩ ∈ LinearMap.ker (K : X →ₗ[𝕜] Y) := by
    rw [LinearMap.mem_ker, map_sub]
    exact disjoint_def.mp (LinearMap.range (K : X →ₗ[𝕜] Y)).orthogonal_disjoint _
      (sub_mem (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ _)) hres
  exact (eq_starProjection_of_mem_orthogonal hu (le_orthogonal_orthogonal _ hker)).symm

variable (K) in
/-- **The Moore–Penrose equations.** `K K† = Q` on the domain of `K†`, with `Q` the orthogonal
projection onto the closure of the range, and `K† K = I - P`, with `P` the orthogonal projection
onto the kernel. -/
theorem generalizedInverse_moorePenrose
    [(LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure.HasOrthogonalProjection]
    [(LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.HasOrthogonalProjection] :
    (∀ y : (generalizedInverse K).domain, K (generalizedInverse K y) =
      (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure.starProjection (y : Y)) ∧
    ∀ (x : X) (hx : K x ∈ (generalizedInverse K).domain),
      generalizedInverse K ⟨K x, hx⟩ =
        (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.starProjection x :=
  ⟨apply_generalizedInverse, generalizedInverse_apply_apply⟩

end TauCeti
