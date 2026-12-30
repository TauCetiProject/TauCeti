/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.Convex.Polyhedron.Extreme
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.Analysis.Convex.KreinMilman
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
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
  determinant is then `±1` (`Matrix.IsTotallyUnimodular.isUnit_det_submatrix`); `z` solves
  `B z = b'` for the corresponding part `b'` of `b`, so by Cramer's rule
  (`Matrix.map_intCast_mulVec_eq_intCast_iff`) `z = B⁻¹ b'` is an integer vector.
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
* `Matrix.exists_det_submatrix_ne_zero_of_mem_extremePoints`: at a vertex, `|n|` of the tight rows
  form a nonsingular square submatrix.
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

omit [Finite m] in
/-- The set `{x | A x ≤ b}` is the polyhedron cut out by the half-spaces `-b i ≤ -(A x) i`. -/
theorem setOf_mulVec_le_eq_polyhedron (A : Matrix m n 𝕜) (b : m → 𝕜) :
    {x | A *ᵥ x ≤ b} = TauCeti.polyhedron (fun i ↦ -(LinearMap.proj i ∘ₗ A.mulVecLin)) (-b) := by
  ext x
  simp [Pi.le_def]

/-- **Vertices of `{x | A x ≤ b}`.** A point `z` with `A z ≤ b` is a vertex of the polyhedron
`{x | A x ≤ b}` exactly when the only vector `c` with `(A c) i = 0` for every row `i` tight at `z`
is `c = 0`. -/
theorem mem_extremePoints_iff_forall_tight {A : Matrix m n 𝕜} {b : m → 𝕜} {z : n → 𝕜}
    (hz : A *ᵥ z ≤ b) :
    z ∈ extremePoints 𝕜 {x | A *ᵥ x ≤ b} ↔
      ∀ c : n → 𝕜, (∀ i, (A *ᵥ z) i = b i → (A *ᵥ c) i = 0) → c = 0 := by
  rw [setOf_mulVec_le_eq_polyhedron, TauCeti.mem_extremePoints_polyhedron_iff]
  simp [← setOf_mulVec_le_eq_polyhedron, hz]

/-- **A nonsingular tight system at a vertex.** At a vertex `z` of `{x | A x ≤ b}`, some `|n|` of
the rows tight at `z` form a nonsingular square submatrix of `A`. -/
theorem exists_det_submatrix_ne_zero_of_mem_extremePoints [DecidableEq n] {A : Matrix m n 𝕜}
    {b : m → 𝕜} {z : n → 𝕜} (hz : z ∈ extremePoints 𝕜 {x | A *ᵥ x ≤ b}) :
    ∃ e : n → m, (∀ k, (A *ᵥ z) (e k) = b (e k)) ∧ (A.submatrix e id).det ≠ 0 := by
  have hker := (mem_extremePoints_iff_forall_tight hz.1).1 hz
  let T := {i // (A *ᵥ z) i = b i}
  -- The tight rows have no common nonzero kernel vector, so their columns are independent.
  have hli : LinearIndependent 𝕜 (A.submatrix ((↑) : T → m) id)ᵀ.row := by
    rw [row_transpose, ← mulVec_injective_iff]
    intro u v huv
    refine sub_eq_zero.1 (hker _ fun i hi => ?_)
    rw [mulVec_sub, Pi.sub_apply, sub_eq_zero]
    exact congrFun huv ⟨i, hi⟩
  obtain ⟨e, he⟩ := linearIndependent_row_iff_exists_det_submatrix_ne_zero.1 hli
  refine ⟨fun k => e k, fun k => (e k).property, ?_⟩
  rwa [transpose_submatrix, submatrix_submatrix, ← det_transpose, transpose_submatrix] at he

/-- **Integrality of vertices.** If `A` is a totally unimodular integer matrix and `b` an integer
vector, every vertex of the polyhedron `{x | A x ≤ b}` over a linearly ordered field has integer
coordinates. -/
theorem IsTotallyUnimodular.integral_of_mem_extremePoints {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) {b : m → ℤ} {z : n → 𝕜}
    (hz : z ∈ extremePoints 𝕜 {x | A.map ((↑) : ℤ → 𝕜) *ᵥ x ≤ fun i => (b i : 𝕜)}) :
    ∀ j, ∃ k : ℤ, z j = k := by
  classical
  -- Some `|n|` of the rows tight at `z` form a nonsingular square submatrix `B`, whose determinant
  -- is `±1`.
  obtain ⟨e, he, hdet⟩ := exists_det_submatrix_ne_zero_of_mem_extremePoints hz
  set B := A.submatrix e id
  have hunit : IsUnit B.det :=
    hA.isUnit_det_submatrix (det_submatrix_ne_zero_of_map (Int.castRingHom 𝕜) hdet)
  -- On these rows `z` solves `B z = b`, so by Cramer's rule it is the integer vector `B⁻¹ b`.
  set v : n → ℤ := fun k => b (e k)
  have hBz : B.map ((↑) : ℤ → 𝕜) *ᵥ z = fun k => (v k : 𝕜) := funext fun k => by
    simpa [B, v, mulVec, dotProduct] using he k
  have hzB := (map_intCast_mulVec_eq_intCast_iff hunit).1 hBz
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
