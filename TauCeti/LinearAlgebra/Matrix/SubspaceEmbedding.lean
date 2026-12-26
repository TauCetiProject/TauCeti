/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import TauCeti.Data.Matrix.DotProduct

/-!
# Subspace embeddings and sketch-and-solve

A `k × d` real matrix `S` is an `ε`-subspace embedding of a subspace `V` of `ℝ^d` when it
multiplies the squared Euclidean norm of every vector of `V` by a factor in `[1 - ε, 1 + ε]`:
`(1 - ε) ‖y‖² ≤ ‖Sy‖² ≤ (1 + ε) ‖y‖²` for `y ∈ V`. This is the property of a sketching matrix
that makes a least-squares problem solvable on the sketched data: if `S` is an `ε`-subspace
embedding, with `ε < 1`, of the span of the columns of `A` and of `b`, then every minimiser of
the sketched residual `‖S(Ax - b)‖²` over a set `C` is, up to the factor `(1 + ε) / (1 - ε)`, a
minimiser of the true residual `‖Ax - b‖²` over `C`.

## Main definitions

* `Matrix.IsSubspaceEmbedding S V ε`: the matrix `S` is an `ε`-subspace embedding of the
  subspace `V`.

## Main results

* `Matrix.isSubspaceEmbedding_iff_abs_sub_le`: the two-sided bound is the bound
  `|‖Sy‖² - ‖y‖²| ≤ ε ‖y‖²` on the distortion of each squared norm.
* `Matrix.isSubspaceEmbedding_of_transpose_mul_self_eq_one`: a matrix with orthonormal columns
  is an `ε`-subspace embedding of every subspace for every `ε ≥ 0`.
* `Matrix.isSubspaceEmbedding_zero_iff`: the zero matrix is an `ε`-subspace embedding of `V`
  exactly when `V = ⊥` or `1 ≤ ε`.
* `Matrix.IsSubspaceEmbedding.dotProduct_self_le_of_mulVec_le`: for `ε < 1`, if `u` and `v` lie
  in `V` and `‖Su‖² ≤ ‖Sv‖²`, then `‖u‖² ≤ ((1 + ε) / (1 - ε)) ‖v‖²`.
* `Matrix.IsSubspaceEmbedding.sketch_and_solve`: if `S` is an `ε`-subspace embedding, `ε < 1`,
  of the span of the columns of `A` and of `b`, and `x₀` minimises `‖S(Ax - b)‖²` over a set `C`,
  then `‖Ax₀ - b‖² ≤ ((1 + ε) / (1 - ε)) ‖Ax - b‖²` for every `x ∈ C`.

Squared Euclidean norms are written `y ⬝ᵥ y`, as dot products, so that no norm on `n → ℝ` is
involved; the sup norm that Mathlib puts on `n → ℝ` is never used. The bound of sketch-and-solve
is on squared residuals; it does not ask `x₀` to lie in `C`.

## References

* D. P. Woodruff, *Sketching as a Tool for Numerical Linear Algebra*, Foundations and Trends in
  Theoretical Computer Science 10 (2014), 1–157: Definition 1 (p. 10) for subspace embeddings of
  the column space of a matrix, and the proof of Theorem 21 and Corollary 22 (p. 32) for
  sketch-and-solve regression, unconstrained and constrained. There the conclusion is stated with
  the factor `1 + ε` on norms, after rescaling `ε`; the factor `(1 + ε) / (1 - ε)` on squared
  norms proved here is the one the argument gives without rescaling.
-/

public section

open scoped Matrix

namespace Matrix

variable {m n p : Type*} [Fintype m] [Fintype n]

/-- The real matrix `S` is an `ε`-subspace embedding of the subspace `V` when it multiplies the
squared Euclidean norm of every vector of `V` by a factor in `[1 - ε, 1 + ε]`:
`(1 - ε) ‖y‖² ≤ ‖Sy‖² ≤ (1 + ε) ‖y‖²` for every `y ∈ V`. -/
def IsSubspaceEmbedding (S : Matrix m n ℝ) (V : Submodule ℝ (n → ℝ)) (ε : ℝ) : Prop :=
  ∀ y ∈ V, (1 - ε) * (y ⬝ᵥ y) ≤ (S *ᵥ y) ⬝ᵥ (S *ᵥ y) ∧ (S *ᵥ y) ⬝ᵥ (S *ᵥ y) ≤ (1 + ε) * (y ⬝ᵥ y)

variable {S : Matrix m n ℝ} {V W : Submodule ℝ (n → ℝ)} {ε δ : ℝ}

/-- Unfolding lemma for `Matrix.IsSubspaceEmbedding`. -/
theorem isSubspaceEmbedding_iff :
    S.IsSubspaceEmbedding V ε ↔ ∀ y ∈ V, (1 - ε) * (y ⬝ᵥ y) ≤ (S *ᵥ y) ⬝ᵥ (S *ᵥ y) ∧
      (S *ᵥ y) ⬝ᵥ (S *ᵥ y) ≤ (1 + ε) * (y ⬝ᵥ y) :=
  Iff.rfl

/-- A matrix is an `ε`-subspace embedding of `V` exactly when it changes the squared norm of
every vector `y` of `V` by at most `ε ‖y‖²`. -/
theorem isSubspaceEmbedding_iff_abs_sub_le :
    S.IsSubspaceEmbedding V ε ↔ ∀ y ∈ V, |(S *ᵥ y) ⬝ᵥ (S *ᵥ y) - y ⬝ᵥ y| ≤ ε * (y ⬝ᵥ y) := by
  refine forall₂_congr fun y _ ↦ ?_
  rw [abs_sub_le_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

namespace IsSubspaceEmbedding

/-- The lower bound of a subspace embedding: `(1 - ε) ‖y‖² ≤ ‖Sy‖²` for `y ∈ V`. -/
theorem one_sub_mul_le (h : S.IsSubspaceEmbedding V ε) {y : n → ℝ} (hy : y ∈ V) :
    (1 - ε) * (y ⬝ᵥ y) ≤ (S *ᵥ y) ⬝ᵥ (S *ᵥ y) :=
  (h y hy).1

/-- The upper bound of a subspace embedding: `‖Sy‖² ≤ (1 + ε) ‖y‖²` for `y ∈ V`. -/
theorem le_one_add_mul (h : S.IsSubspaceEmbedding V ε) {y : n → ℝ} (hy : y ∈ V) :
    (S *ᵥ y) ⬝ᵥ (S *ᵥ y) ≤ (1 + ε) * (y ⬝ᵥ y) :=
  (h y hy).2

/-- A subspace embedding changes the squared norm of `y ∈ V` by at most `ε ‖y‖²`. -/
theorem abs_sub_le (h : S.IsSubspaceEmbedding V ε) {y : n → ℝ} (hy : y ∈ V) :
    |(S *ᵥ y) ⬝ᵥ (S *ᵥ y) - y ⬝ᵥ y| ≤ ε * (y ⬝ᵥ y) :=
  isSubspaceEmbedding_iff_abs_sub_le.1 h y hy

/-- An `ε`-subspace embedding of `V` is a `δ`-subspace embedding of every smaller subspace `W`
for every `δ ≥ ε`. -/
theorem mono (h : S.IsSubspaceEmbedding V ε) (hWV : W ≤ V) (hεδ : ε ≤ δ) :
    S.IsSubspaceEmbedding W δ := fun y hy ↦ by
  have := dotProduct_self_nonneg y
  have h₁ := h.one_sub_mul_le (hWV hy)
  have h₂ := h.le_one_add_mul (hWV hy)
  constructor <;> nlinarith

/-- **Sketched comparison.** For `ε < 1`, an `ε`-subspace embedding of `V` compares squared
norms of vectors of `V` up to the factor `(1 + ε) / (1 - ε)`: if `u, v ∈ V` and
`‖Su‖² ≤ ‖Sv‖²`, then `‖u‖² ≤ ((1 + ε) / (1 - ε)) ‖v‖²`. -/
theorem dotProduct_self_le_of_mulVec_le (h : S.IsSubspaceEmbedding V ε) (hε : ε < 1)
    {u v : n → ℝ} (hu : u ∈ V) (hv : v ∈ V)
    (huv : (S *ᵥ u) ⬝ᵥ (S *ᵥ u) ≤ (S *ᵥ v) ⬝ᵥ (S *ᵥ v)) :
    u ⬝ᵥ u ≤ (1 + ε) / (1 - ε) * (v ⬝ᵥ v) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hε)]
  linarith [h.one_sub_mul_le hu, h.le_one_add_mul hv]

/-- **Sketch-and-solve.** Let `A` be an `n × p` real matrix, `b ∈ ℝⁿ` and `C` a set of vectors
of `ℝᵖ`. If `S` is an `ε`-subspace embedding, with `ε < 1`, of the span of the columns of `A` and
of `b`, and `x₀` minimises the sketched squared residual `‖S(Ax - b)‖²` over `C`, then
`‖Ax₀ - b‖² ≤ ((1 + ε) / (1 - ε)) ‖Ax - b‖²` for every `x ∈ C`. The vector `x₀` need not lie in
`C`; when it does, it minimises the squared residual `‖Ax - b‖²` over `C` up to the factor
`(1 + ε) / (1 - ε)`. -/
theorem sketch_and_solve [Fintype p] {A : Matrix n p ℝ} {b : n → ℝ}
    (hS : S.IsSubspaceEmbedding (LinearMap.range A.mulVecLin ⊔ Submodule.span ℝ {b}) ε)
    (hε : ε < 1) {C : Set (p → ℝ)} {x₀ : p → ℝ}
    (hmin : IsMinOn (fun x ↦ (S *ᵥ (A *ᵥ x - b)) ⬝ᵥ (S *ᵥ (A *ᵥ x - b))) C x₀) :
    ∀ x ∈ C, (A *ᵥ x₀ - b) ⬝ᵥ (A *ᵥ x₀ - b) ≤
      (1 + ε) / (1 - ε) * ((A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) := by
  have hmem (x : p → ℝ) : A *ᵥ x - b ∈ LinearMap.range A.mulVecLin ⊔ Submodule.span ℝ {b} :=
    Submodule.sub_mem_sup ⟨x, A.mulVecLin_apply x⟩ (Submodule.mem_span_singleton_self b)
  exact fun x hx ↦
    hS.dotProduct_self_le_of_mulVec_le hε (hmem x₀) (hmem x) (isMinOn_iff.1 hmin x hx)

end IsSubspaceEmbedding

@[simp]
theorem isSubspaceEmbedding_bot : S.IsSubspaceEmbedding ⊥ ε := fun y hy ↦ by
  rw [Submodule.mem_bot] at hy
  simp [hy]

/-- A matrix with orthonormal columns, `Sᵀ S = 1`, preserves every squared norm, so it is an
`ε`-subspace embedding of every subspace for every `ε ≥ 0`. -/
theorem isSubspaceEmbedding_of_transpose_mul_self_eq_one [DecidableEq n] (hS : Sᵀ * S = 1)
    (hε : 0 ≤ ε) (V : Submodule ℝ (n → ℝ)) : S.IsSubspaceEmbedding V ε := fun y _ ↦ by
  have hy : (S *ᵥ y) ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ y := by
    rw [← dotProduct_transpose_mulVec, mulVec_mulVec, hS, one_mulVec]
  have := dotProduct_self_nonneg y
  constructor <;> nlinarith

/-- The identity matrix is an `ε`-subspace embedding of every subspace for every `ε ≥ 0`. -/
theorem isSubspaceEmbedding_one [DecidableEq n] (hε : 0 ≤ ε) (V : Submodule ℝ (n → ℝ)) :
    (1 : Matrix n n ℝ).IsSubspaceEmbedding V ε :=
  isSubspaceEmbedding_of_transpose_mul_self_eq_one (by simp) hε V

/-- The zero matrix is an `ε`-subspace embedding of `V` exactly when `V` is the zero subspace or
`ε ≥ 1`. -/
@[simp]
theorem isSubspaceEmbedding_zero_iff :
    (0 : Matrix m n ℝ).IsSubspaceEmbedding V ε ↔ V = ⊥ ∨ 1 ≤ ε := by
  refine ⟨fun h ↦ or_iff_not_imp_left.2 fun hV ↦ ?_, ?_⟩
  · obtain ⟨y, hyV, hy⟩ := (Submodule.ne_bot_iff V).1 hV
    have hpos : 0 < y ⬝ᵥ y := dotProduct_self_pos_iff.2 hy
    have := h.one_sub_mul_le hyV
    rw [zero_mulVec, dotProduct_zero] at this
    nlinarith
  · rintro (rfl | hε)
    · exact isSubspaceEmbedding_bot
    · intro y _
      have := dotProduct_self_nonneg y
      rw [zero_mulVec, dotProduct_zero]
      constructor <;> nlinarith

end Matrix
