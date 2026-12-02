/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.Polyhedron.Extreme
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Integral vertices of polyhedra of totally unimodular matrices

For a matrix `A` with rows indexed by `m` and columns by `n`, both finite, and a vector `b`, this
file studies the vertices of the polyhedron `{x | A x ≤ b}` in `n → 𝕜`, that is its extreme
points (`Set.extremePoints`). A row `i` is *tight* at a point `z` when `(A z) i = b i`.

* **Vertex criterion.** A point `z` of the polyhedron is a vertex exactly when the only vector
  annihilated by every row tight at `z` is `0`: the tight rows have rank `|n|`. This is the
  matrix form of `TauCeti.mem_extremePoints_polyhedron_iff`.
* **Integrality of vertices.** If `A` is an integer matrix which is totally unimodular
  (`Matrix.IsTotallyUnimodular`: every square submatrix has determinant `0`, `1` or `-1`) and `b`
  is an integer vector, every vertex of `{x | A x ≤ b}` has integer coordinates. By the criterion,
  `|n|` of the rows tight at a vertex `z` form a nonsingular square submatrix `B`, whose
  determinant is then `±1`; `z` solves `B z = b'` for the corresponding part `b'` of `b`, so by
  Cramer's rule `z = B⁻¹ b'` is an integer vector.
* **Integral optima.** If moreover a linear function `x ↦ c ⬝ᵥ x` attains its maximum over the
  real polyhedron, it attains it at an integer point. Cutting the polyhedron down by the box
  `⌊x₀⌋ ≤ x ≤ ⌈x₀⌉` around a maximiser `x₀` gives a compact polyhedron, still cut out by a totally
  unimodular matrix (`Matrix.IsTotallyUnimodular.fromRows_unitlike`) and an integer vector, on
  which the linear function is maximised at a vertex (`IsCompact.exists_mem_extremePoints_isMaxOn`),
  an integer point.

Without total unimodularity the vertices may be fractional: for the rows `x₁ + x₂ ≤ 1`,
`x₁ - x₂ ≤ 0`, `-x₁ ≤ 0`, `-x₂ ≤ 0`, whose first two form a submatrix of determinant `-2`, the
point `(1/2, 1/2)` is a vertex. Integrality of `b` is needed too: `x ≤ 1/2` has the vertex `1/2`.

## Main results

* `Matrix.mem_extremePoints_iff_forall_tight`: the vertex criterion.
* `Matrix.IsTotallyUnimodular.integral_of_mem_extremePoints`: integrality of vertices.
* `Matrix.IsTotallyUnimodular.exists_integral_isMaxOn`: integral optima.

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, 2017, Theorem 2.2
  (the vertex criterion), Theorem 8.1 (integrality of vertices) and Corollary 8.1a (integral
  optima).
* A. J. Hoffman and J. B. Kruskal, *Integral boundary points of convex polyhedra*, in *Linear
  Inequalities and Related Systems*, Annals of Mathematics Studies 38, Princeton University Press,
  1956, 223–246.
-/

public section

open Set

namespace Matrix

variable {m n 𝕜 : Type*} [Finite m] [Fintype n]

section Field

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **Vertices of `{x | A x ≤ b}`.** A point `z` with `A z ≤ b` is a vertex of the polyhedron
`{x | A x ≤ b}` exactly when the only vector `c` with `(A c) i = 0` for every row `i` tight at `z`
is `c = 0`. -/
theorem mem_extremePoints_iff_forall_tight {A : Matrix m n 𝕜} {b : m → 𝕜} {z : n → 𝕜}
    (hz : A *ᵥ z ≤ b) :
    z ∈ extremePoints 𝕜 {x | A *ᵥ x ≤ b} ↔
      ∀ c : n → 𝕜, (∀ i, (A *ᵥ z) i = b i → (A *ᵥ c) i = 0) → c = 0 := by
  -- `{x | A x ≤ b}` is the polyhedron cut out by the half-spaces `-b i ≤ -(A x) i`.
  set f : m → Module.Dual 𝕜 (n → 𝕜) := fun i => -(LinearMap.proj i ∘ₗ A.mulVecLin)
  have hP : {x | A *ᵥ x ≤ b} = TauCeti.polyhedron f (-b) := by
    ext x
    simp [f, Pi.le_def]
  rw [hP, TauCeti.mem_extremePoints_polyhedron_iff]
  simp [f, ← hP, hz]

/-- **Integrality of vertices.** If `A` is a totally unimodular integer matrix and `b` an integer
vector, every vertex of the polyhedron `{x | A x ≤ b}` over a linearly ordered field has integer
coordinates. -/
theorem IsTotallyUnimodular.integral_of_mem_extremePoints {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) {b : m → ℤ} {z : n → 𝕜}
    (hz : z ∈ extremePoints 𝕜 {x | A.map ((↑) : ℤ → 𝕜) *ᵥ x ≤ fun i => (b i : 𝕜)}) :
    ∀ j, ∃ k : ℤ, z j = k := by
  classical
  set A' := A.map ((↑) : ℤ → 𝕜)
  have hker := (mem_extremePoints_iff_forall_tight hz.1).1 hz
  -- The rows tight at `z`.
  let T := {i // (A' *ᵥ z) i = b i}
  -- The tight rows have no common nonzero kernel vector, so their columns are independent and
  -- some `|n|` of the tight rows form a nonsingular square submatrix.
  have hli : LinearIndependent 𝕜 (A'.submatrix ((↑) : T → m) id)ᵀ.row := by
    rw [row_transpose, ← mulVec_injective_iff]
    intro u v huv
    refine sub_eq_zero.1 (hker _ fun i hi => ?_)
    have := congrFun huv ⟨i, hi⟩
    simpa [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using this
  obtain ⟨e, he⟩ := linearIndependent_row_iff_exists_det_submatrix_ne_zero.1 hli
  -- The integer square submatrix `B` on these rows has determinant `±1`.
  set B := A.submatrix (fun k => (e k : m)) id
  have hBdet : (B.map ((↑) : ℤ → 𝕜)).det ≠ 0 := by
    have hT : (A'.submatrix ((↑) : T → m) id)ᵀ.submatrix id e = (B.map ((↑) : ℤ → 𝕜))ᵀ := by
      ext; simp [A', B]
    rwa [hT, det_transpose] at he
  have hunit : IsUnit B.det := by
    have hB₀ : B.det ≠ 0 := fun h => hBdet (by rw [← Int.cast_det, h, Int.cast_zero])
    obtain ⟨s, hs⟩ : B.det ∈ range SignType.cast :=
      (isTotallyUnimodular_iff_fintype A).1 hA n _ id
    rw [← hs] at hB₀ ⊢
    rcases s with _ | _ | _
    · exact absurd rfl hB₀
    · simp
    · simp
  -- On these rows `z` solves `B z = b`, so by Cramer's rule it is the integer vector `B⁻¹ b`.
  set v : n → ℤ := fun k => b (e k)
  have hBz : B.map ((↑) : ℤ → 𝕜) *ᵥ z = fun k => (v k : 𝕜) := funext fun k => by
    simpa [A', B, v, mulVec, dotProduct] using (e k).property
  have hzB : z = fun j => ((B⁻¹ *ᵥ v) j : 𝕜) := by
    refine mulVec_injective_of_det_ne_zero hBdet (hBz.trans ?_)
    rw [map_intCast_mulVec, mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
  exact fun j => ⟨(B⁻¹ *ᵥ v) j, congrFun hzB j⟩

end Field

/-- **Integral optima.** Let `A` be a totally unimodular integer matrix and `b` an integer vector.
If the linear function `x ↦ c ⬝ᵥ x` attains its maximum over the real polyhedron
`{x | A x ≤ b}` at some point `x₀` of it, then it also attains it at a point of the polyhedron
with integer coordinates. -/
theorem IsTotallyUnimodular.exists_integral_isMaxOn {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) {b : m → ℤ} {c : n → ℝ} {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ {x | A.map ((↑) : ℤ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ)})
    (hmax : IsMaxOn (c ⬝ᵥ ·) {x | A.map ((↑) : ℤ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ)} x₀) :
    ∃ x ∈ {x | A.map ((↑) : ℤ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ)}, (∀ j, ∃ k : ℤ, x j = k) ∧
      IsMaxOn (c ⬝ᵥ ·) {x | A.map ((↑) : ℤ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ)} x := by
  classical
  -- Cut the polyhedron down by the box `⌊x₀⌋ ≤ x ≤ ⌈x₀⌉`, adding the rows `-eⱼ` and `eⱼ`.
  set D : Matrix (m ⊕ (n ⊕ n)) n ℤ := fromRows A (fromRows (-1) 1)
  set d : m ⊕ (n ⊕ n) → ℤ := Sum.elim b (Sum.elim (fun j => -⌊x₀ j⌋) fun j => ⌈x₀ j⌉)
  set Q := {x | D.map ((↑) : ℤ → ℝ) *ᵥ x ≤ fun i => (d i : ℝ)}
  have hD : D.IsTotallyUnimodular := hA.fromRows_unitlike fun _ i => by
    rcases i with j | j
    · exact ⟨j, .neg, funext fun k => by by_cases h : j = k <;> simp [h]⟩
    · exact ⟨j, .pos, funext fun k => by by_cases h : j = k <;> simp [h]⟩
  have hmemQ (x : n → ℝ) : x ∈ Q ↔ (A.map ((↑) : ℤ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ)) ∧
      (∀ j, (⌊x₀ j⌋ : ℝ) ≤ x j) ∧ ∀ j, x j ≤ ⌈x₀ j⌉ := by
    simp [Q, D, d, fromRows_map, Pi.le_def, Sum.forall, Matrix.map_neg, neg_mulVec]
  -- `Q` is compact and contains `x₀`.
  have hQ : IsCompact Q := by
    have hclosed : IsClosed Q :=
      isClosed_le (continuous_const.matrix_mulVec continuous_id) continuous_const
    refine (isCompact_Icc (a := fun j => (⌊x₀ j⌋ : ℝ)) (b := fun j => (⌈x₀ j⌉ : ℝ)))
      |>.of_isClosed_subset hclosed fun x hx => ?_
    have := (hmemQ x).1 hx
    exact ⟨this.2.1, this.2.2⟩
  have hx₀Q : x₀ ∈ Q := (hmemQ x₀).2 ⟨hx₀, fun j => Int.floor_le _, fun j => Int.le_ceil _⟩
  -- The linear function attains its maximum on `Q` at a vertex of `Q`, which is integral.
  obtain ⟨x, hx, hxmax⟩ := hQ.exists_mem_extremePoints_isMaxOn ⟨x₀, hx₀Q⟩
    (LinearMap.toContinuousLinearMap (dotProductEquiv ℝ n c))
  have hxQ := (hmemQ x).1 hx.1
  refine ⟨x, hxQ.1, hD.integral_of_mem_extremePoints hx, fun y hy => ?_⟩
  have := hxmax hx₀Q
  simp only [mem_ofPred_eq, LinearMap.coe_toContinuousLinearMap', dotProductEquiv_apply_apply]
    at this ⊢
  exact (hmax hy).trans this

end Matrix
