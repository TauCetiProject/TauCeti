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
import TauCeti.Analysis.InnerProductSpace.Projection.LinearMap
import TauCeti.Analysis.Normed.Module.AddMonoidHom
import TauCeti.Topology.Algebra.Module.LinearPMap.Basic

/-!
# The Moore–Penrose generalized inverse of a bounded operator

For a bounded operator `K : X →L[𝕜] Y` between inner product spaces whose range need not be
closed, the generalized inverse `K†` is the linear partial map `Y →ₗ.[𝕜] X` whose graph consists
of the pairs `(K x + z, x)` with `x ∈ (ker K)ᗮ` and `z ∈ (range K)ᗮ`. Equivalently, `(y, x)` is
in the graph when `x ∈ (ker K)ᗮ` and the residual `y - K x` is orthogonal to the range. The
values `K x` with `x ∈ (ker K)ᗮ` lie in the domain of `K†`, which inverts the restriction of `K`
to the orthogonal complement of its kernel, and `K†` vanishes on `(range K)ᗮ`. When `ker K` has
an orthogonal projection (for instance, `X` complete), the whole range lies in the domain.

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
* `TauCeti.mem_generalizedInverseDomain_iff_starProjection_mem_range`: this holds exactly when
  the projection of `y` onto the closure of the range belongs to the range.
* `TauCeti.generalizedInverse_apply_apply_of_mem_orthogonal_ker`,
  `TauCeti.generalizedInverse_apply_of_mem_orthogonal_range`: `K† (K x) = x` for `x ∈ (ker K)ᗮ`,
  and `K† z = 0` for `z ∈ (range K)ᗮ`.
* `TauCeti.isLeastSquares_iff_sub_generalizedInverse_mem_ker`: for `y` in the domain of `K†`, the
  least-squares solutions are the coset `K† y + ker K`.
* `TauCeti.isLeastSquaresSolution_iff`: for complete `X` and `Y`, the existence criterion, the
  normal equation `K* K x = K* y` (`ContinuousLinearMap.isLeastSquares_iff_adjoint_apply`), and
  the coset description together.
* `TauCeti.generalizedInverse_isMinimalNorm`: `K† y` lies in `(ker K)ᗮ`, is a least-squares
  solution, and is the unique least-squares solution of least norm.
* `TauCeti.generalizedInverse_moorePenrose`: `K K† y` is the orthogonal projection of `y` onto
  the closure of the range, and `K† K x` is the orthogonal projection of `x` onto `(ker K)ᗮ`
  whenever `K x` is in the domain of `K†` (always, for complete `X`).
* `TauCeti.isMoorePenroseInverse_iff_forall_mem_graph_generalizedInverse`: a linear map on all
  of `Y` satisfies the four Penrose conditions exactly when its graph lies in the graph of `K†`.
* `TauCeti.isClosed_generalizedInverse`: `K†` has a closed graph.
* `TauCeti.continuous_generalizedInverse_iff`: for complete `X` and `Y`, `K†` is continuous on its
  domain exactly when the range of `K` is closed.
* `TauCeti.exists_norm_lt_lt_norm_generalizedInverse`: if the range is not closed, arbitrarily
  small data in the range have arbitrarily large minimal-norm solutions.
* `TauCeti.generalizedInverseDomain_eq_top`,
  `TauCeti.exists_isMoorePenroseInverse_generalizedInverse`: for complete `Y` (and, for
  boundedness, complete `X`), when the range of `K` is closed, the domain of `K†` is `Y`, and `K†`
  is a bounded operator satisfying the four Penrose conditions `LinearMap.IsMoorePenroseInverse`.
* `TauCeti.generalizedInverse_apply_eq_moorePenroseInverse_apply`: in finite dimensions the
  generalized inverse agrees pointwise with `LinearMap.moorePenroseInverse`.

## References

* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996,
  Definition 2.1, Definition 2.2, Propositions 2.3 and 2.4, Theorems 2.5 and 2.6, pp. 32–35.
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
@[simp]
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
  rw [h0, zero_sub, Submodule.neg_mem_iff, ← ContinuousLinearMap.coe_coe] at h₂
  exact LinearMap.eq_of_mem_orthogonal_ker h₁ (zero_mem _)
    (by rw [map_zero, LinearMap.apply_eq_zero_of_apply_mem_orthogonal_range h₂])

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

/-- A vector lies in the domain of `K†` exactly when its residual `y - K x` is orthogonal to
the range for some `x` orthogonal to the kernel. -/
theorem mem_domain_generalizedInverse_iff :
    y ∈ (generalizedInverse K).domain ↔ ∃ x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ,
      y - K x ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ := by
  simp only [LinearPMap.mem_domain_iff, mem_graph_generalizedInverse_iff]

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
  exact ((LinearPMap.image_iff y.property).mpr (mem_graph_generalizedInverse_iff.mpr h)).symm

/-- For `x ∈ (ker K)ᗮ`, the value `K x` lies in the domain of `K†`. -/
theorem apply_mem_domain_generalizedInverse (hx : x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ) :
    K x ∈ (generalizedInverse K).domain :=
  mem_domain_generalizedInverse_iff.mpr ⟨x, hx, by simp⟩

/-- Every vector orthogonal to the range of `K` lies in the domain of `K†`. -/
theorem mem_domain_generalizedInverse_of_mem_orthogonal {z : Y}
    (hz : z ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ) : z ∈ (generalizedInverse K).domain :=
  mem_domain_generalizedInverse_iff.mpr ⟨0, zero_mem _, by simpa using hz⟩

/-- `K†` inverts `K` on `(ker K)ᗮ`: `K† (K x) = x`. -/
theorem generalizedInverse_apply_apply_of_mem_orthogonal_ker
    (hx : x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ) :
    generalizedInverse K ⟨K x, apply_mem_domain_generalizedInverse hx⟩ = x :=
  (generalizedInverse_apply_eq_iff _).mpr ⟨hx, by simp⟩

/-- `K†` vanishes on `(range K)ᗮ`. -/
theorem generalizedInverse_apply_of_mem_orthogonal_range {z : Y}
    (hz : z ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ) :
    generalizedInverse K ⟨z, mem_domain_generalizedInverse_of_mem_orthogonal hz⟩ = 0 :=
  (generalizedInverse_apply_eq_iff _).mpr ⟨zero_mem _, by simpa using hz⟩

/-- When `ker K` has an orthogonal projection, for instance when `X` is complete, the domain of
`K†` is `range K + (range K)ᗮ`. -/
theorem domain_generalizedInverse [(LinearMap.ker (K : X →ₗ[𝕜] Y)).HasOrthogonalProjection] :
    (generalizedInverse K).domain = generalizedInverseDomain K := by
  ext y
  rw [mem_domain_generalizedInverse_iff, mem_generalizedInverseDomain_iff]
  constructor
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu, hKu⟩ := LinearMap.exists_mem_orthogonal_ker_apply_eq (K : X →ₗ[𝕜] Y) x
    refine ⟨u, hu, ?_⟩
    simp only [ContinuousLinearMap.coe_coe] at hKu
    simpa [hKu] using hx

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
theorem isLeastSquares_iff_sub_generalizedInverse_mem_ker (y : (generalizedInverse K).domain) :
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
      isLeastSquares_iff_sub_generalizedInverse_mem_ker ⟨y, hy⟩⟩⟩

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

/-- A datum belongs to the generalized inverse domain exactly when its projection onto the
closure of the range belongs to the range itself. -/
theorem mem_generalizedInverseDomain_iff_starProjection_mem_range
    [K.range.topologicalClosure.HasOrthogonalProjection] :
    y ∈ generalizedInverseDomain K ↔ K.range.topologicalClosure.starProjection y ∈ K.range := by
  rw [mem_generalizedInverseDomain_iff, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  refine exists_congr fun x ↦ ?_
  rw [← orthogonal_closure]
  constructor
  · exact fun hx ↦ (eq_starProjection_of_mem_orthogonal
      (le_topologicalClosure _ (K.mem_range_self x)) hx).symm
  · intro hx
    rw [hx]
    exact sub_starProjection_mem_orthogonal _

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
    rw [LinearMap.mem_ker]
    refine LinearMap.apply_eq_zero_of_apply_mem_orthogonal_range ?_
    rwa [map_sub, ContinuousLinearMap.coe_coe]
  exact (eq_starProjection_of_mem_orthogonal hu (le_orthogonal_orthogonal _ hker)).symm

variable (K) in
/-- **The Moore–Penrose equations.** `K K† = Q` on the domain of `K†`, with `Q` the orthogonal
projection onto the closure of the range, and `K† K x` is the orthogonal projection of `x` onto
`(ker K)ᗮ` whenever `K x` is in the domain of `K†`. For complete `X` this is `K† K = I - P`, with
`P` the orthogonal projection onto the kernel. -/
theorem generalizedInverse_moorePenrose
    [(LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure.HasOrthogonalProjection]
    [(LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.HasOrthogonalProjection] :
    (∀ y : (generalizedInverse K).domain, K (generalizedInverse K y) =
      (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure.starProjection (y : Y)) ∧
    ∀ (x : X) (hx : K x ∈ (generalizedInverse K).domain),
      generalizedInverse K ⟨K x, hx⟩ =
        (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.starProjection x :=
  ⟨apply_generalizedInverse, generalizedInverse_apply_apply⟩

/-- **The Penrose conditions and the generalized inverse.** A linear map `B` defined on all of `Y`
satisfies the four Penrose conditions for `K` if and only if `B y = K† y` for every `y`, in the
sense that `(y, B y)` lies in the graph of `K†`. -/
theorem isMoorePenroseInverse_iff_forall_mem_graph_generalizedInverse {B : Y →ₗ[𝕜] X} :
    LinearMap.IsMoorePenroseInverse (K : X →ₗ[𝕜] Y) B ↔
      ∀ y, (y, B y) ∈ (generalizedInverse K).graph := by
  simp only [mem_graph_generalizedInverse_iff]
  refine ⟨fun h y ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩
  · exact (Submodule.mem_orthogonal _ _).2 fun k hk ↦
      Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self B y)
        (h.symm.apply_eq_zero_iff.mp (LinearMap.mem_ker.mp hk))
  · exact h.apply_eq_zero_iff.mp (by rw [map_sub, ← ContinuousLinearMap.coe_coe K,
      h.apply_apply_apply', sub_self])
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

/-! ### Closed graph and boundedness -/

/-- **The closed graph of `K†`.** The generalized inverse of a bounded operator is a closed
operator. -/
theorem isClosed_generalizedInverse : (generalizedInverse K).IsClosed := by
  have h : ((generalizedInverse K).graph : Set (Y × X)) =
      Prod.snd ⁻¹' ((LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ : Set X) ∩
        (fun p : Y × X => p.1 - K p.2) ⁻¹' ((LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ : Set Y) :=
    Set.ext fun _ => mem_graph_generalizedInverse_iff
  rw [LinearPMap.IsClosed, h]
  exact ((isClosed_orthogonal _).preimage continuous_snd).inter
    ((isClosed_orthogonal _).preimage (continuous_fst.sub (K.continuous.comp continuous_snd)))

/-- When `Y` is complete and the range of `K` is closed, `range K + (range K)ᗮ` is all of `Y`. -/
theorem generalizedInverseDomain_eq_top [CompleteSpace Y] (hK : IsClosed (Set.range K)) :
    generalizedInverseDomain K = ⊤ := by
  have hK' : IsClosed (LinearMap.range (K : X →ₗ[𝕜] Y) : Set Y) := by
    rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  have := hK'.completeSpace_coe
  exact sup_orthogonal_of_hasOrthogonalProjection

section Bounded

variable [CompleteSpace X] [CompleteSpace Y]

variable (K) in
/-- **Boundedness of `K†`.** For complete `X` and `Y`, the generalized inverse is continuous on its
domain exactly when the range of `K` is closed. -/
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
    · rw [LinearMap.mem_ker, map_sub, ContinuousLinearMap.coe_coe,
        K.apply_starProjection_orthogonal_ker, sub_self]
    · have hx : K x ∈ (generalizedInverse K).domain := by
        rw [domain_generalizedInverse]
        exact Submodule.mem_sup_left (LinearMap.mem_range_self (K : X →ₗ[𝕜] Y) x)
      rw [sub_sub_cancel, ← generalizedInverse_apply_apply x hx]
      exact B.le_opNorm ⟨K x, hx⟩
  · intro hK
    -- The domain is all of `Y`, and the graph is closed: the closed graph theorem applies.
    have hdom : IsClosed ((generalizedInverse K).domain : Set Y) := by
      rw [domain_generalizedInverse, generalizedInverseDomain_eq_top hK, Submodule.top_coe]
      exact isClosed_univ
    have := hdom.completeSpace_coe
    exact LinearMap.continuous_of_isClosed_graph _
      isClosed_generalizedInverse.isClosed_graph_toFun

/-- If the range is not closed, arbitrarily small data in the range have arbitrarily
large minimal-norm solutions. -/
theorem exists_norm_lt_lt_norm_generalizedInverse (hK : ¬ IsClosed (Set.range K))
    {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∃ y : (generalizedInverse K).domain, (y : Y) ∈ K.range ∧ ‖(y : Y)‖ < δ ∧
      M < ‖generalizedInverse K y‖ := by
  have hdisc := mt (continuous_generalizedInverse_iff K).mp hK
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  obtain ⟨y, hy, hM⟩ := (generalizedInverse K).toFun.toAddMonoidHom
    |>.exists_norm_lt_lt_norm_of_not_continuous hdisc hδ M
  -- Discard the orthogonal residual. The remaining datum lies in the range and has smaller
  -- or equal norm, with the same minimal-norm solution.
  have hx := (generalizedInverse_apply_mem y).1
  refine ⟨⟨_, apply_mem_domain_generalizedInverse hx⟩, K.mem_range_self _, ?_, ?_⟩
  · rw [Subtype.coe_mk, apply_generalizedInverse]
    exact (norm_starProjection_apply_le _ _).trans_lt hy
  · rw [generalizedInverse_apply_apply_of_mem_orthogonal_ker hx]
    exact hM

/-- **The bounded generalized inverse.** For complete `X` and `Y`, when the range of `K` is closed,
`K†` is a bounded operator on all of `Y` satisfying the four Penrose conditions `K K† K = K`,
`K† K K† = K†`, and symmetry of `K K†` and `K† K`. -/
theorem exists_isMoorePenroseInverse_generalizedInverse (hK : IsClosed (Set.range K)) :
    ∃ B : Y →L[𝕜] X, LinearMap.IsMoorePenroseInverse (K : X →ₗ[𝕜] Y) (B : Y →ₗ[𝕜] X) ∧
      ∀ y : (generalizedInverse K).domain, B y = generalizedInverse K y := by
  have hdom : (generalizedInverse K).domain = ⊤ := by
    rw [domain_generalizedInverse, generalizedInverseDomain_eq_top hK]
  have hmem (y : Y) : y ∈ (generalizedInverse K).domain := hdom ▸ Submodule.mem_top
  let B : Y →L[𝕜] X :=
    ⟨(generalizedInverse K).toFun ∘ₗ (LinearEquiv.ofTop _ hdom).symm.toLinearMap,
      ((continuous_generalizedInverse_iff K).mpr hK).comp (continuous_id.subtype_mk hmem)⟩
  -- `B y` is `K†` at `y` viewed in the domain, by `LinearEquiv.ofTop_symm_apply`, which is `rfl`.
  have hB (y : Y) : B y = generalizedInverse K ⟨y, hmem y⟩ := rfl
  refine ⟨B, isMoorePenroseInverse_iff_forall_mem_graph_generalizedInverse.mpr ?_, fun y ↦ hB y⟩
  exact fun y ↦ (generalizedInverse K).mem_graph ⟨y, hmem y⟩

end Bounded

/-- In finite dimensions the generalized inverse agrees pointwise with the Moore–Penrose
inverse constructed from the singular values. -/
theorem generalizedInverse_apply_eq_moorePenroseInverse_apply
    [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] (y : (generalizedInverse K).domain) :
    generalizedInverse K y = K.toLinearMap.moorePenroseInverse y := by
  have := FiniteDimensional.completeSpace 𝕜 X
  have := FiniteDimensional.completeSpace 𝕜 Y
  have hclosed : IsClosed (Set.range K) := K.range.isClosed_of_finiteDimensional
  obtain ⟨B, hB, hval⟩ := exists_isMoorePenroseInverse_generalizedInverse hclosed
  rw [← (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp hB,
    ContinuousLinearMap.coe_coe, hval]

end TauCeti
