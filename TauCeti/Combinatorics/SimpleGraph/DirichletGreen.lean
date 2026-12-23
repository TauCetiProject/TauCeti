/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.DiagonallyDominant
import TauCeti.LinearAlgebra.Matrix.ZMatrix

/-!
# Dirichlet Green functions on infinite graphs

Let `G` be an infinite connected locally finite graph on `V`, and let `m ≥ 0`. The Laplacian of `G`
acts on functions by `(-Δ u) x = deg x * u x - ∑_{y ∼ x} u y`. For a finite set `S` of vertices
the **Dirichlet matrix** `m - Δ_S` (`SimpleGraph.dirichletMatrix G S m`) is the block of `m - Δ`
at `S`: it has the entries `deg x + m` on the diagonal, where `deg x` counts all neighbours of `x`,
in `S` or not, and `-1` at the pairs of adjacent vertices of `S`. It acts on functions which vanish
outside `S`. This file shows that it is positive definite, also for `m = 0`, and studies its
inverse, the **Dirichlet Green function** `G_S(x, y)` (`SimpleGraph.dirichletGreen G S m x y`),
extended by zero to all `x` and `y`.

For `m ≥ 0` the matrix `m - Δ_S` is positive semidefinite with nonpositive entries off the diagonal,
so `G_S(x, y) ≥ 0`; this holds on every locally finite graph. Everything else follows from a
**minimum principle** (`SimpleGraph.nonneg_of_sum_neighborFinset_le`): a
function `u` on `V` which tends to `0` at infinity, is nonnegative outside a set `S` and satisfies
`(m - Δ) u ≥ 0` on `S` is nonnegative. Indeed, at a negative minimum of `u` all neighbours have
the same value, so by connectedness `u` is a nonzero constant, which does not tend to `0` on an
infinite graph. Consequently

* `m - Δ_S` is positive definite, also for `m = 0`;
* `G_S(x, y)` is non-decreasing in `S`;
* if some function `H` tending to `0` at infinity satisfies `(m - Δ) H = δ_y`, then
  `G_S(x, y) ≤ H x`, and `G_S(x, y)` converges to `H x` as `S` increases to `V`. Such an `H` is
  unique.

## Main declarations

* `SimpleGraph.nonneg_of_sum_neighborFinset_le`: the minimum principle.
* `SimpleGraph.dirichletMatrix`: the matrix `m - Δ_S`.
* `SimpleGraph.posDef_dirichletMatrix_of_pos` and `SimpleGraph.posDef_dirichletMatrix`: it is
  positive definite, for `m > 0` on every locally finite graph, and for `m ≥ 0` on infinite
  connected ones.
* `SimpleGraph.dirichletGreen`: the Dirichlet Green function, extended by zero.
* `SimpleGraph.dirichletGreen_nonneg`, `SimpleGraph.dirichletGreen_mono`: positivity and
  monotonicity in the volume.
* `SimpleGraph.tendsto_dirichletGreen`: convergence to the solution of `(m - Δ) H = δ_y` that
  vanishes at infinity.

## References

* A. D. Sokal, *An alternate constructive approach to the φ⁴₃ quantum field theory, and a possible
  destructive approach to φ⁴₄*, Ann. Inst. H. Poincaré A 37 (1982), Section 2.2 (the Dirichlet
  Laplacian of a finite set of lattice sites).
-/

public section

open Filter Topology Finset Matrix

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {m : ℝ}

/-! ### The minimum principle -/

/-- **The minimum principle.** Let `G` be an infinite connected locally finite graph and `m ≥ 0`. If
`u` tends to `0` at infinity, is nonnegative outside `S`, and satisfies `(m - Δ) u ≥ 0` on `S`,
that is `∑_{y ∼ x} u y ≤ (deg x + m) u x` for `x ∈ S`, then `u` is nonnegative. -/
theorem nonneg_of_sum_neighborFinset_le [Infinite V] (hG : G.Connected) (hm : 0 ≤ m) {u : V → ℝ}
    (hu : Tendsto u cofinite (𝓝 0)) {S : Set V}
    (hS : ∀ x ∈ S, ∑ y ∈ G.neighborFinset x, u y ≤ (G.degree x + m) * u x)
    (hS' : ∀ x ∉ S, 0 ≤ u x) : 0 ≤ u := by
  by_contra hneg
  obtain ⟨z, hz⟩ : ∃ z, u z < 0 := by simpa [Pi.le_def] using hneg
  -- `u` attains its minimum, which is negative.
  have hfin : {x | u x ≤ u z}.Finite := by
    simpa [Filter.eventually_cofinite] using hu.eventually (lt_mem_nhds hz)
  obtain ⟨x₀, hx₀, hmin₀⟩ := hfin.exists_minimalFor u _ ⟨z, (le_rfl : u z ≤ u z)⟩
  have hx₀neg : u x₀ < 0 := lt_of_le_of_lt hx₀ hz
  have hmin (x : V) : u x₀ ≤ u x := by
    rcases le_or_gt (u x) (u z) with h | h
    · exact (le_total (u x₀) (u x)).elim id fun h' ↦ hmin₀ h h'
    · exact hx₀.trans h.le
  -- The set where the minimum is attained is closed under taking neighbours.
  have hstep {x y : V} (hx : u x = u x₀) (hxy : G.Adj x y) : u y = u x₀ := by
    have hxS : x ∈ S := by
      by_contra h
      exact absurd (hS' x h) (not_le.2 (hx ▸ hx₀neg))
    have hle : ∑ y ∈ G.neighborFinset x, u y ≤ ∑ _y ∈ G.neighborFinset x, u x₀ := by
      rw [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
      refine (hS x hxS).trans ?_
      rw [hx, add_mul]
      linarith [mul_nonpos_of_nonneg_of_nonpos hm hx₀neg.le]
    have heq := (sum_eq_sum_iff_of_le fun y _ ↦ hmin y).1 (le_antisymm
      (sum_le_sum fun y _ ↦ hmin y) hle)
    exact (heq y ((G.mem_neighborFinset x y).2 hxy)).symm
  -- So `u` is constant, contradicting the decay at infinity.
  have hconst (x : V) : u x = u x₀ := by
    have h : Relation.ReflTransGen G.Adj x₀ x :=
      (G.reachable_iff_reflTransGen x₀ x).1 (hG.preconnected x₀ x)
    induction h with
    | refl => rfl
    | tail _ h ih => exact hstep ih h
  have hlim : Tendsto u cofinite (𝓝 (u x₀)) :=
    tendsto_const_nhds.congr fun x ↦ (hconst x).symm
  exact hx₀neg.ne (tendsto_nhds_unique hlim hu)

/-- **Uniqueness of decaying solutions.** On an infinite connected locally finite graph, with
`m ≥ 0`, two functions tending to `0` at infinity with the same image under `m - Δ` are equal. -/
theorem eq_of_sum_neighborFinset_eq [Infinite V] (hG : G.Connected) (hm : 0 ≤ m) {u v : V → ℝ}
    (hu : Tendsto u cofinite (𝓝 0)) (hv : Tendsto v cofinite (𝓝 0))
    (h : ∀ x, (G.degree x + m) * u x - ∑ y ∈ G.neighborFinset x, u y =
      (G.degree x + m) * v x - ∑ y ∈ G.neighborFinset x, v y) : u = v := by
  have key {f g : V → ℝ} (hf : Tendsto f cofinite (𝓝 0)) (hg : Tendsto g cofinite (𝓝 0))
      (hfg : ∀ x, (G.degree x + m) * f x - ∑ y ∈ G.neighborFinset x, f y =
        (G.degree x + m) * g x - ∑ y ∈ G.neighborFinset x, g y) : g ≤ f := by
    refine sub_nonneg.1 (nonneg_of_sum_neighborFinset_le hG hm (S := Set.univ)
      (by have h := hf.sub hg; rw [sub_zero] at h; exact h) (fun x _ ↦ ?_) (by simp))
    simp only [Pi.sub_apply, sum_sub_distrib]
    linarith [hfg x]
  exact le_antisymm (key hv hu fun x ↦ (h x).symm) (key hu hv h)

/-! ### The Dirichlet matrix -/

variable [DecidableEq V] [DecidableRel G.Adj]

variable (G) in
/-- The **Dirichlet matrix** `m - Δ_S` of a finite set `S` of vertices of a locally finite graph:
the block at `S` of the operator `m - Δ`, with diagonal entries `deg x + m`, where `deg x` is the
degree in the whole graph, and entries `-1` at the pairs of adjacent vertices. -/
def dirichletMatrix (S : Finset V) (m : ℝ) : Matrix S S ℝ :=
  diagonal (fun x : S ↦ (G.degree (x : V) : ℝ) + m) - (G.adjMatrix ℝ).submatrix (↑) (↑)

/-- Unfolding `SimpleGraph.dirichletMatrix`. -/
theorem dirichletMatrix_def (S : Finset V) (m : ℝ) :
    G.dirichletMatrix S m =
      diagonal (fun x : S ↦ (G.degree (x : V) : ℝ) + m) - (G.adjMatrix ℝ).submatrix (↑) (↑) :=
  (rfl)

@[simp]
theorem dirichletMatrix_apply_self (S : Finset V) (m : ℝ) (x : S) :
    G.dirichletMatrix S m x x = G.degree (x : V) + m := by
  simp [dirichletMatrix_def]

theorem dirichletMatrix_apply_of_ne (S : Finset V) (m : ℝ) {x y : S} (h : x ≠ y) :
    G.dirichletMatrix S m x y = -G.adjMatrix ℝ (x : V) y := by
  simp [dirichletMatrix_def, h]

theorem dirichletMatrix_apply_nonpos_of_ne (S : Finset V) (m : ℝ) {x y : S} (h : x ≠ y) :
    G.dirichletMatrix S m x y ≤ 0 := by
  rw [dirichletMatrix_apply_of_ne S m h, adjMatrix_apply]
  split_ifs <;> simp

theorem isSymm_dirichletMatrix (S : Finset V) (m : ℝ) : (G.dirichletMatrix S m).IsSymm :=
  (isSymm_diagonal _).sub ((G.isSymm_adjMatrix (α := ℝ)).submatrix _)

theorem isHermitian_dirichletMatrix (S : Finset V) (m : ℝ) :
    (G.dirichletMatrix S m).IsHermitian :=
  isHermitian_iff_isSymm.2 (isSymm_dirichletMatrix S m)

/-- Adding `r` to the mass term adds `r` times the identity to the Dirichlet matrix. -/
theorem dirichletMatrix_add (S : Finset V) (m r : ℝ) :
    G.dirichletMatrix S (m + r) = G.dirichletMatrix S m + r • 1 := by
  ext x y
  rcases eq_or_ne x y with rfl | h
  · simp [add_assoc]
  · simp [dirichletMatrix_apply_of_ne S _ h, h]

/-- The Dirichlet matrix applied to the restriction of a function `u` that vanishes outside `S` is
the restriction of `(m - Δ) u`. -/
theorem dirichletMatrix_mulVec_restrict (S : Finset V) (m : ℝ) {u : V → ℝ}
    (hu : ∀ x ∉ S, u x = 0) (x : S) :
    (G.dirichletMatrix S m *ᵥ fun y : S ↦ u y) x =
      (G.degree (x : V) + m) * u x - ∑ y ∈ G.neighborFinset x, u y := by
  rw [dirichletMatrix_def, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  congr 1
  simp only [mulVec, dotProduct, submatrix_apply, adjMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [sum_coe_sort S fun y ↦ if G.Adj (x : V) y then u y else 0, ← sum_filter]
  refine sum_subset_zero_on_sdiff (fun y hy ↦ ?_) (fun y hy ↦ hu y fun hyS ↦ ?_) fun _ _ ↦ rfl
  · simpa using (mem_filter.1 hy).2
  · rw [Finset.mem_sdiff, mem_neighborFinset, mem_filter] at hy
    exact hy.2 ⟨hyS, hy.1⟩

/-- **Positivity of the massive Dirichlet matrix.** On every locally finite graph the matrix
`m - Δ_S` is positive definite for `m > 0`, since it is strictly diagonally dominant. -/
theorem posDef_dirichletMatrix_of_pos (hm : 0 < m) (S : Finset V) :
    (G.dirichletMatrix S m).PosDef := by
  refine (isHermitian_dirichletMatrix S m).posDef_of_sum_row_lt_diag fun x ↦ ?_
  have hrow : ∑ y ∈ univ.erase x, ‖G.dirichletMatrix S m x y‖ ≤ G.degree (x : V) := by
    calc _ = ∑ y ∈ univ.erase x, G.adjMatrix ℝ (x : V) y := by
          refine sum_congr rfl fun y hy ↦ ?_
          rw [dirichletMatrix_apply_of_ne S m (ne_of_mem_erase hy).symm, norm_neg, adjMatrix_apply]
          split_ifs <;> simp
      _ ≤ ∑ y : S, G.adjMatrix ℝ (x : V) y :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun y _ _ ↦ by
            rw [adjMatrix_apply]; split_ifs <;> simp
      _ = #{y ∈ S | G.Adj x y} := by
          rw [sum_coe_sort S fun y ↦ G.adjMatrix ℝ (x : V) y]
          simp [adjMatrix_apply]
      _ ≤ G.degree (x : V) := by
          rw [← card_neighborFinset_eq_degree]
          exact_mod_cast card_le_card fun y hy ↦ by simpa using (mem_filter.1 hy).2
  refine hrow.trans_lt ?_
  rw [dirichletMatrix_apply_self]
  simpa using hm

/-- The Dirichlet matrix `m - Δ_S` of a locally finite graph is positive semidefinite for
`m ≥ 0`. -/
theorem posSemidef_dirichletMatrix (hm : 0 ≤ m) (S : Finset V) :
    (G.dirichletMatrix S m).PosSemidef := by
  -- Let an added mass tend to zero.
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_dirichletMatrix S m) fun v ↦ ?_
  have hlim : Tendsto (fun r : ℝ ↦ star v ⬝ᵥ G.dirichletMatrix S (m + r) *ᵥ v) (𝓝[>] 0)
      (𝓝 (star v ⬝ᵥ G.dirichletMatrix S m *ᵥ v)) := by
    simp only [dirichletMatrix_add, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul]
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (posDef_dirichletMatrix_of_pos (add_pos_of_nonneg_of_pos hm hr)
    S).posSemidef.dotProduct_mulVec_nonneg v

/-- On an infinite connected locally finite graph the matrix `m - Δ_S`, `m ≥ 0`, has trivial kernel:
a vector in the kernel, extended by zero, is a decaying solution of `(m - Δ) u = 0` on `S`. -/
private theorem eq_zero_of_dirichletMatrix_mulVec_eq_zero [Infinite V] (hG : G.Connected)
    (hm : 0 ≤ m) {S : Finset V} {v : S → ℝ} (hv : G.dirichletMatrix S m *ᵥ v = 0) : v = 0 := by
  set u : V → ℝ := fun x ↦ if h : x ∈ S then v ⟨x, h⟩ else 0
  have hu0 (x : V) (hx : x ∉ S) : u x = 0 := by simp [u, hx]
  have huv : (fun y : S ↦ u y) = v := by ext y; simp [u]
  have hulim : Tendsto u cofinite (𝓝 0) := tendsto_const_nhds.congr' <| by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with x hx
    exact (hu0 x (by simpa using hx)).symm
  have hsol (x : V) (hx : x ∈ S) :
      (G.degree x + m) * u x - ∑ y ∈ G.neighborFinset x, u y = 0 := by
    rw [← dirichletMatrix_mulVec_restrict S m hu0 ⟨x, hx⟩, huv]
    exact congrFun hv ⟨x, hx⟩
  have h₁ : 0 ≤ u := nonneg_of_sum_neighborFinset_le hG hm hulim (S := S)
    (fun x hx ↦ (sub_eq_zero.1 (hsol x hx)).ge) fun x hx ↦ (hu0 x hx).ge
  have h₂ : 0 ≤ -u := nonneg_of_sum_neighborFinset_le hG hm
    (by have h := hulim.neg; rw [neg_zero] at h; exact h) (S := S)
    (fun x hx ↦ by simp [sub_eq_zero.1 (hsol x hx)]) fun x hx ↦ by simp [hu0 x hx]
  have hu : u = 0 := le_antisymm (neg_nonneg.1 h₂) h₁
  rw [← huv, hu]
  ext y
  rw [Pi.zero_apply, Pi.zero_apply]

/-- **Positivity of the Dirichlet matrix.** On an infinite connected locally finite graph the matrix
`m - Δ_S` is positive definite for every finite set `S` and every `m ≥ 0`, including `m = 0`. For
`m > 0` see also `SimpleGraph.posDef_dirichletMatrix_of_pos`, which needs neither hypothesis on the
graph. -/
theorem posDef_dirichletMatrix [Infinite V] (hG : G.Connected) (hm : 0 ≤ m) (S : Finset V) :
    (G.dirichletMatrix S m).PosDef := by
  refine (posSemidef_dirichletMatrix hm S).posDef_iff_isUnit.2 ?_
  rw [← mulVec_injective_iff_isUnit]
  exact (injective_iff_map_eq_zero (G.dirichletMatrix S m).mulVecLin).2 fun v hv ↦
    eq_zero_of_dirichletMatrix_mulVec_eq_zero hG hm hv

/-! ### The Dirichlet Green function -/

variable (G) in
/-- The **Dirichlet Green function** of a finite set `S` of vertices: the inverse of the matrix
`m - Δ_S`, extended by zero to the pairs of vertices that are not both in `S`. -/
noncomputable def dirichletGreen (S : Finset V) (m : ℝ) (x y : V) : ℝ :=
  if h : x ∈ S ∧ y ∈ S then (G.dirichletMatrix S m)⁻¹ ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

/-- Unfolding `SimpleGraph.dirichletGreen`. -/
theorem dirichletGreen_def (S : Finset V) (m : ℝ) (x y : V) :
    G.dirichletGreen S m x y =
      if h : x ∈ S ∧ y ∈ S then (G.dirichletMatrix S m)⁻¹ ⟨x, h.1⟩ ⟨y, h.2⟩ else 0 := (rfl)

/-- On `S` the Dirichlet Green function is the inverse matrix of `m - Δ_S`. -/
@[simp]
theorem dirichletGreen_coe_coe (S : Finset V) (m : ℝ) (x y : S) :
    G.dirichletGreen S m x y = (G.dirichletMatrix S m)⁻¹ x y := by
  simp [dirichletGreen_def]

@[simp]
theorem dirichletGreen_of_notMem_left {S : Finset V} {x : V} (hx : x ∉ S) (m : ℝ) (y : V) :
    G.dirichletGreen S m x y = 0 := by
  simp [dirichletGreen_def, hx]

@[simp]
theorem dirichletGreen_of_notMem_right {S : Finset V} {y : V} (hy : y ∉ S) (m : ℝ) (x : V) :
    G.dirichletGreen S m x y = 0 := by
  simp [dirichletGreen_def, hy]

/-- The Dirichlet Green function is symmetric. -/
theorem dirichletGreen_comm (S : Finset V) (m : ℝ) (x y : V) :
    G.dirichletGreen S m x y = G.dirichletGreen S m y x := by
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · lift x to S using hx
      lift y to S using hy
      rw [dirichletGreen_coe_coe, dirichletGreen_coe_coe,
        ← transpose_apply (G.dirichletMatrix S m)⁻¹, transpose_nonsing_inv,
        (isSymm_dirichletMatrix S m).eq]
    · rw [dirichletGreen_of_notMem_right hy, dirichletGreen_of_notMem_left hy]
  · rw [dirichletGreen_of_notMem_left hx, dirichletGreen_of_notMem_right hx]

/-- The Dirichlet Green function vanishes outside a finite set. -/
theorem tendsto_dirichletGreen_cofinite (S : Finset V) (m : ℝ) (y : V) :
    Tendsto (fun x ↦ G.dirichletGreen S m x y) cofinite (𝓝 0) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with x hx
    exact (dirichletGreen_of_notMem_left (by simpa using hx) m y).symm

/-- On every locally finite graph the Dirichlet Green function is nonnegative for `m ≥ 0`. -/
theorem dirichletGreen_nonneg (hm : 0 ≤ m) (S : Finset V) (x y : V) :
    0 ≤ G.dirichletGreen S m x y := by
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · lift x to S using hx
      lift y to S using hy
      rw [dirichletGreen_coe_coe]
      exact (posSemidef_dirichletMatrix hm S).inv_apply_nonneg_of_offDiag_nonpos
        (fun _ _ ↦ dirichletMatrix_apply_nonpos_of_ne S m) _ _
    · rw [dirichletGreen_of_notMem_right hy]
  · rw [dirichletGreen_of_notMem_left hx]

section Infinite

variable [Infinite V] (hG : G.Connected) (hm : 0 ≤ m)
include hG hm

/-- **The equation of the Dirichlet Green function**: `(m - Δ) G_S(·, y) = δ_y` on `S`, for
`y ∈ S`. -/
theorem add_mul_dirichletGreen_sub_sum_neighborFinset_eq_ite {S : Finset V} {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) :
    (G.degree x + m) * G.dirichletGreen S m x y -
      ∑ z ∈ G.neighborFinset x, G.dirichletGreen S m z y = if x = y then 1 else 0 := by
  lift x to S using hx
  lift y to S using hy
  rw [← dirichletMatrix_mulVec_restrict S m (fun z hz ↦ dirichletGreen_of_notMem_left hz m y) x]
  have hunit : IsUnit (G.dirichletMatrix S m).det :=
    (isUnit_iff_isUnit_det _).1 (posDef_dirichletMatrix hG hm S).isUnit
  have h := congrFun (congrFun (mul_nonsing_inv _ hunit) x) y
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [mulVec, dotProduct, dirichletGreen_coe_coe, h, Subtype.ext_iff]

/-- **Comparison with supersolutions.** If `H ≥ 0` tends to `0` at infinity and `(m - Δ) H ≥ δ_y` on
`S`, then `G_S(x, y) ≤ H x`. -/
theorem dirichletGreen_le_of_le {S : Finset V} {y : V} {H : V → ℝ} (hH0 : 0 ≤ H)
    (hlim : Tendsto H cofinite (𝓝 0))
    (hH : ∀ x ∈ S, (if x = y then 1 else 0) ≤
      (G.degree x + m) * H x - ∑ z ∈ G.neighborFinset x, H z) (x : V) :
    G.dirichletGreen S m x y ≤ H x := by
  by_cases hy : y ∈ S
  swap
  · rw [dirichletGreen_of_notMem_right hy]
    exact hH0 x
  refine sub_nonneg.1 (nonneg_of_sum_neighborFinset_le hG hm (S := S)
    (u := fun x ↦ H x - G.dirichletGreen S m x y)
    (by simpa using hlim.sub (tendsto_dirichletGreen_cofinite S m y)) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) x)
  · rw [sum_sub_distrib]
    linarith [hH z hz, add_mul_dirichletGreen_sub_sum_neighborFinset_eq_ite hG hm hz hy]
  · simpa [dirichletGreen_of_notMem_left hz] using hH0 z

/-- **Monotonicity in the volume.** The Dirichlet Green function `G_S(x, y)` is non-decreasing in
the finite set `S`. -/
theorem dirichletGreen_mono (x y : V) : Monotone fun S ↦ G.dirichletGreen S m x y := by
  intro S T hST
  by_cases hy : y ∈ S
  · exact dirichletGreen_le_of_le hG hm (fun z ↦ dirichletGreen_nonneg hm T z y)
      (tendsto_dirichletGreen_cofinite T m y)
      (fun z hz ↦ (add_mul_dirichletGreen_sub_sum_neighborFinset_eq_ite hG hm
        (hST hz) (hST hy)).ge) x
  · simpa [dirichletGreen_of_notMem_right hy] using dirichletGreen_nonneg hm T x y

/-- **Convergence of the Dirichlet Green functions.** If `H` tends to `0` at infinity and satisfies
`(m - Δ) H = δ_y`, then `G_S(x, y)` converges to `H x` as the finite set `S` increases to `V`. -/
theorem tendsto_dirichletGreen {y : V} {H : V → ℝ} (hlim : Tendsto H cofinite (𝓝 0))
    (hH : ∀ x, (G.degree x + m) * H x - ∑ z ∈ G.neighborFinset x, H z = if x = y then 1 else 0)
    (x : V) : Tendsto (fun S ↦ G.dirichletGreen S m x y) atTop (𝓝 (H x)) := by
  have hH0 : 0 ≤ H := nonneg_of_sum_neighborFinset_le hG hm (S := Set.univ) hlim
    (fun x _ ↦ by
      have h : (0 : ℝ) ≤ if x = y then 1 else 0 := by split_ifs <;> simp
      linarith [hH x]) (by simp)
  have hle (S : Finset V) (x : V) : G.dirichletGreen S m x y ≤ H x :=
    dirichletGreen_le_of_le hG hm hH0 hlim (fun z _ ↦ (hH z).ge) x
  -- The monotone limit `L` solves the same equation and is squeezed between `0` and `H`.
  set L : V → ℝ := fun x ↦ ⨆ S, G.dirichletGreen S m x y
  have hL (x : V) : Tendsto (fun S ↦ G.dirichletGreen S m x y) atTop (𝓝 (L x)) :=
    tendsto_atTop_ciSup (dirichletGreen_mono hG hm x y) ⟨H x, Set.forall_mem_range.2 (hle · x)⟩
  have hL0 (x : V) : 0 ≤ L x := ge_of_tendsto' (hL x) fun S ↦ dirichletGreen_nonneg hm S x y
  have hLH (x : V) : L x ≤ H x := le_of_tendsto' (hL x) (hle · x)
  have hLeq (x : V) :
      (G.degree x + m) * L x - ∑ z ∈ G.neighborFinset x, L z = if x = y then 1 else 0 := by
    refine tendsto_nhds_unique (((hL x).const_mul _).sub (tendsto_finsetSum _ fun z _ ↦ hL z))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop {x, y}] with S hS
    exact (add_mul_dirichletGreen_sub_sum_neighborFinset_eq_ite hG hm
      (hS (by simp)) (hS (by simp))).symm
  have : L = H := eq_of_sum_neighborFinset_eq hG hm (squeeze_zero hL0 hLH hlim) hlim fun x ↦ by
    rw [hLeq, hH]
  exact this ▸ hL x

end Infinite

end SimpleGraph
