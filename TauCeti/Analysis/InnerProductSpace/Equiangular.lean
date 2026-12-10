/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Rank

/-!
# Equiangular families of vectors and their Seidel matrices

A system of lines through the origin of an inner product space is given by a family `x : ι → E`
of unit vectors, one on each line. The family is equiangular with angle `α` over `𝕜`,
`TauCeti.IsEquiangular 𝕜 x α`, when `‖⟪x i, x j⟫_𝕜‖ = α` for all `i ≠ j`; the lines are then
pairwise at the angle `arccos α`.

For a family of a real inner product space, the sign graph `TauCeti.signGraph x` joins `i ≠ j`
when `⟪x i, x j⟫ < 0`. For an equiangular real family, the Gram matrix is `I + α S`, where `S` is
the Seidel matrix of the sign graph (`TauCeti.IsEquiangular.gram_eq`). When `α > 0` this has two
consequences: `S + α⁻¹ I` is a positive multiple of a Gram matrix, hence positive semidefinite, so
every Seidel eigenvalue is at least `-1/α`
(`TauCeti.IsEquiangular.posSemidef_seidelMatrix_add_inv_smul_one`); and the eigenspace of `-1/α`
is the kernel of the Gram matrix, of dimension `n - r` for `n` vectors spanning a subspace of
dimension `r` (`TauCeti.IsEquiangular.finrank_eigenspace_seidelMatrix`). The space need not be
finite-dimensional.

Changing the signs of the vectors indexed by a set `U` changes the sign graph by Seidel switching
with respect to `U` as soon as no inner product between distinct members vanishes
(`TauCeti.signGraph_piecewise_neg`), so the Seidel matrix of a system of lines is determined up to
switching, and its spectrum is determined (`SimpleGraph.charpoly_seidelMatrix_switch`).

## Main definitions

* `TauCeti.IsEquiangular`: a family of unit vectors with all mutual inner products of norm `α`.
* `TauCeti.signGraph`: the graph of negative inner products of a real family.

## Main results

* `TauCeti.IsEquiangular.ne_zero`: a family with more members than the dimension of the space
  has nonzero angle.
* `TauCeti.IsEquiangular.gram_eq`: the Gram matrix of a real equiangular family is `I + α S`.
* `TauCeti.IsEquiangular.posSemidef_seidelMatrix_add_inv_smul_one`: `S + α⁻¹ I` is positive
  semidefinite when `α > 0`.
* `TauCeti.IsEquiangular.finrank_eigenspace_seidelMatrix`: the eigenvalue `-1/α` of `S` has
  multiplicity `n - r`.
* `TauCeti.signGraph_piecewise_neg`: changing signs switches the sign graph.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, §10.6.1.
* P. W. H. Lemmens, J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494–512.
-/

public section

open Matrix Module

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E ι : Type*}

section Equiangular

variable [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A family `x` of vectors is equiangular with angle `α` over `𝕜` when its members are unit
vectors and the inner products of distinct members all have norm `α`. Nothing is required of `α`
for a family with at most one member. -/
structure IsEquiangular (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (x : ι → E) (α : ℝ) :
    Prop where
  /-- The members of an equiangular family are unit vectors. -/
  norm_eq_one (i : ι) : ‖x i‖ = 1
  /-- The inner products of distinct members of an equiangular family have norm `α`. -/
  norm_inner_eq ⦃i j : ι⦄ (hij : i ≠ j) : ‖⟪x i, x j⟫_𝕜‖ = α

variable {x : ι → E} {α : ℝ}

/-- A family is equiangular with angle `α` exactly when its members are unit vectors and the inner
products of distinct members all have norm `α`. -/
theorem isEquiangular_iff :
    IsEquiangular 𝕜 x α ↔ (∀ i, ‖x i‖ = 1) ∧ ∀ ⦃i j⦄, i ≠ j → ‖⟪x i, x j⟫_𝕜‖ = α :=
  ⟨fun h => ⟨h.norm_eq_one, h.norm_inner_eq⟩, fun h => ⟨h.1, h.2⟩⟩

namespace IsEquiangular

/-- The members of an equiangular family have inner product `1` with themselves. -/
theorem inner_self_eq_one (hx : IsEquiangular 𝕜 x α) (i : ι) : ⟪x i, x i⟫_𝕜 = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hx.norm_eq_one, RCLike.ofReal_one, one_pow]

/-- The angle of an equiangular family with two distinct members is nonnegative. -/
theorem nonneg (hx : IsEquiangular 𝕜 x α) {i j : ι} (hij : i ≠ j) : 0 ≤ α :=
  hx.norm_inner_eq hij ▸ norm_nonneg _

/-- The angle of an equiangular family with two distinct members is at most `1`. -/
theorem le_one (hx : IsEquiangular 𝕜 x α) {i j : ι} (hij : i ≠ j) : α ≤ 1 := by
  rw [← hx.norm_inner_eq hij]
  simpa [hx.norm_eq_one] using norm_inner_le_norm (𝕜 := 𝕜) (x i) (x j)

/-- All inner products in an equiangular family with nonzero angle are nonzero. -/
theorem inner_ne_zero (hx : IsEquiangular 𝕜 x α) (hα : α ≠ 0)
    {i j : ι} : ⟪x i, x j⟫_𝕜 ≠ 0 := by
  by_cases hij : i = j
  · rw [hij, hx.inner_self_eq_one]
    exact one_ne_zero
  rw [← norm_ne_zero_iff, hx.norm_inner_eq hij]
  exact hα

/-- Negating the vectors indexed by a set preserves equiangularity and its angle. -/
theorem piecewise_neg (hx : IsEquiangular 𝕜 x α) (U : Set ι) [∀ i, Decidable (i ∈ U)] :
    IsEquiangular 𝕜 (U.piecewise (-x) x) α := by
  constructor
  · intro i
    by_cases hi : i ∈ U <;> simp [Set.piecewise, hi, hx.norm_eq_one]
  · intro i j hij
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
      simpa [Set.piecewise, hi, hj, inner_neg_left, inner_neg_right] using hx.norm_inner_eq hij

end IsEquiangular

/-- An orthonormal family is equiangular with angle `0`. -/
theorem _root_.Orthonormal.isEquiangular (hx : Orthonormal 𝕜 x) : IsEquiangular 𝕜 x 0 :=
  ⟨hx.1, fun _ _ hij => by rw [hx.2 hij, norm_zero]⟩

/-- An equiangular family with more members than the dimension of the space has nonzero
angle. -/
theorem IsEquiangular.ne_zero [Fintype ι] [FiniteDimensional 𝕜 E] (hx : IsEquiangular 𝕜 x α)
    (hn : finrank 𝕜 E < Fintype.card ι) : α ≠ 0 := by
  rintro rfl
  have ho : Orthonormal 𝕜 x := ⟨hx.norm_eq_one, fun i j hij => by simpa using hx.norm_inner_eq hij⟩
  have := ho.linearIndependent.fintype_card_le_finrank
  omega

end Equiangular

section SignGraph

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sign graph of a family of vectors of a real inner product space: two distinct indices are
adjacent when the inner product of the corresponding vectors is negative. -/
def signGraph (x : ι → E) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ⟪x i, x j⟫_ℝ < 0
  symm.symm _ _ h := ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

variable {x : ι → E}

/-- Two indices are adjacent in the sign graph when they are distinct and the inner product of the
corresponding vectors is negative. -/
@[simp, grind =]
theorem signGraph_adj {i j : ι} : (signGraph x).Adj i j ↔ i ≠ j ∧ ⟪x i, x j⟫_ℝ < 0 :=
  Iff.rfl

/-- Adjacency in the sign graph is decidable when equality of indices is, by deciding the sign of
the inner product classically. -/
noncomputable instance instDecidableRelSignGraph [DecidableEq ι] (x : ι → E) :
    DecidableRel (signGraph x).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ⟪x i, x j⟫_ℝ < 0))

/-- Changing the signs of the vectors indexed by `U` switches the sign graph with respect to `U`,
provided no inner product between distinct members of the family vanishes. -/
theorem signGraph_piecewise_neg (U : Set ι) [∀ i, Decidable (i ∈ U)]
    (hx : ∀ ⦃i j⦄, i ≠ j → ⟪x i, x j⟫_ℝ ≠ 0) :
    signGraph (U.piecewise (-x) x) = (signGraph x).switch U := by
  ext i j
  by_cases hij : i = j
  · simp [hij]
  rcases (hx hij).lt_or_gt with h | h <;> by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
    simp [Set.piecewise, hi, hj, hij, h, h.not_gt, inner_neg_left, inner_neg_right]

end SignGraph

section Seidel

variable [DecidableEq ι] {α : ℝ}

section Seminormed

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E}
  [DecidableRel (signGraph x).Adj]

/-- The Gram matrix of an equiangular family of a real inner product space with angle `α` is
`I + α S`, where `S` is the Seidel matrix of the sign graph of the family. -/
theorem IsEquiangular.gram_eq (hx : IsEquiangular ℝ x α) :
    gram ℝ x = 1 + α • (signGraph x).seidelMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [hx.norm_eq_one]
  have h := hx.norm_inner_eq hij
  rw [Real.norm_eq_abs] at h
  rcases lt_or_ge ⟪x i, x j⟫_ℝ 0 with hneg | hnonneg
  · simp [hij, hneg, ← h, abs_of_neg hneg]
  · simp [hij, not_lt.2 hnonneg, ← h, abs_of_nonneg hnonneg]

/-- For an equiangular family of a real inner product space with positive angle `α`, the matrix
`S + α⁻¹ I` is positive semidefinite, where `S` is the Seidel matrix of the sign graph: the
quadratic form of `S` is bounded below by `-1/α` times the squared norm. -/
theorem IsEquiangular.posSemidef_seidelMatrix_add_inv_smul_one (hx : IsEquiangular ℝ x α)
    (hα : 0 < α) : ((signGraph x).seidelMatrix ℝ + α⁻¹ • 1).PosSemidef := by
  have h : (signGraph x).seidelMatrix ℝ + α⁻¹ • 1 = α⁻¹ • gram ℝ x := by
    simp [hx.gram_eq, smul_add, smul_smul, hα.ne', add_comm]
  rw [h]
  exact (posSemidef_gram ℝ x).smul (inv_nonneg.2 hα.le)

variable [Fintype ι]

/-- For an equiangular family of a real inner product space with nonzero angle `α`, the
eigenspace of `-1/α` for the Seidel matrix of the sign graph is the kernel of the Gram matrix. -/
theorem IsEquiangular.eigenspace_seidelMatrix_eq_ker_gram (hx : IsEquiangular ℝ x α)
    (hα : α ≠ 0) :
    Module.End.eigenspace ((signGraph x).seidelMatrix ℝ).mulVecLin (-α⁻¹) =
      LinearMap.ker (gram ℝ x).mulVecLin := by
  ext c
  simp only [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, mulVecLin_apply,
    hx.gram_eq, add_mulVec, one_mulVec, smul_mulVec]
  constructor
  · intro h
    simp [h, smul_smul, hα]
  · intro h
    have := congr(α⁻¹ • $h)
    simpa [smul_add, smul_smul, hα, eq_neg_iff_add_eq_zero, add_comm] using this

end Seminormed

variable [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E}
  [DecidableRel (signGraph x).Adj]

/-- For an equiangular family of `n` vectors of a real inner product space with nonzero angle
`α`, spanning a subspace of dimension `r`, the eigenvalue `-1/α` of the Seidel matrix of the sign
graph has multiplicity `n - r`. -/
theorem IsEquiangular.finrank_eigenspace_seidelMatrix (hx : IsEquiangular ℝ x α) (hα : α ≠ 0) :
    finrank ℝ (Module.End.eigenspace ((signGraph x).seidelMatrix ℝ).mulVecLin (-α⁻¹)) =
      Fintype.card ι - finrank ℝ (Submodule.span ℝ (Set.range x)) := by
  rw [hx.eigenspace_seidelMatrix_eq_ker_gram hα, finrank_ker_mulVecLin_gram]

end Seidel

end TauCeti
