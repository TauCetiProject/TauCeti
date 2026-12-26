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
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.Gram.Rank
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Trace.Idempotent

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

When the family has more members than the dimension `r` of its span and `S` has exactly two
distinct eigenvalues, the Gram matrix is a multiple of an idempotent of rank `r`, and comparing
the traces of the Gram matrix and of its square gives equality in the relative bound,
`n (1 - r α ^ 2) = r (1 - α ^ 2)`
(`TauCeti.IsEquiangular.card_mul_eq_finrank_span_mul_of_ncard_eigenvalues_seidelMatrix_eq_two`).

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
* `TauCeti.IsEquiangular.gram_eq`: the Gram matrix of a real equiangular family is `I + α S`, and
  `TauCeti.IsEquiangular.seidelMatrix_sub_smul_one_eq`,
  `TauCeti.IsEquiangular.seidelMatrix_add_inv_smul_one_eq` express affine shifts of `S` in terms
  of the Gram matrix.
* `TauCeti.IsEquiangular.posSemidef_seidelMatrix_add_inv_smul_one`: `S + α⁻¹ I` is positive
  semidefinite when `α > 0`.
* `TauCeti.IsEquiangular.finrank_eigenspace_seidelMatrix`: the eigenvalue `-1/α` of `S` has
  multiplicity `n - r`.
* `TauCeti.signGraph_piecewise_neg`: changing signs switches the sign graph.
* `TauCeti.IsEquiangular.linearIndependent_norm_inner_sq`: for `α < 1`, the rows of the real
  matrix `(‖⟪x i, x j⟫‖ ^ 2)` are linearly independent, for any index type.
* `TauCeti.IsEquiangular.trace_gram` and `TauCeti.IsEquiangular.trace_gram_mul_gram`: the Gram
  matrix of an equiangular family of `n` vectors has trace `n`, and its square has trace
  `n + n (n - 1) α ^ 2`.
* `TauCeti.IsEquiangular.finrank_span_pos`,
  `TauCeti.IsEquiangular.card_eq_mul_finrank_span_of_gram_mul_gram`, and
  `TauCeti.IsEquiangular.eq_card_div_finrank_span_of_gram_mul_gram`: a nonempty equiangular family
  has span of positive dimension, and `G * G = c • G` implies `n = c * r` and `c = n / r`.
* `TauCeti.IsEquiangular.ne_zero_of_finrank_span_lt_card` and
  `TauCeti.IsEquiangular.hasEigenvalue_seidelMatrix_neg_inv`: a family with more members than
  the dimension of its span has `α ≠ 0`, and `-1/α` is an eigenvalue of `S`.
* `TauCeti.IsEquiangular.card_mul_eq_finrank_span_mul_of_ncard_eigenvalues_seidelMatrix_eq_two`
  and `TauCeti.IsEquiangular.card_mul_eq_of_ncard_eigenvalues_seidelMatrix_eq_two`: two Seidel
  eigenvalues give equality in the relative bound.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, §10.6.1, and
  Proposition 10.6.3, p. 157, for the relative bound.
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

/-- For an equiangular family with angle `α < 1`, the rows of the real matrix of squared norms of
inner products `(‖⟪x i, x j⟫‖ ^ 2)` are linearly independent. -/
theorem linearIndependent_norm_inner_sq (hx : IsEquiangular 𝕜 x α) (hα : α < 1) :
    LinearIndependent ℝ fun i j => ‖⟪x i, x j⟫_𝕜‖ ^ 2 := by
  classical
  -- On a finite set of indices the matrix is `(1 - α ^ 2) I + α ^ 2 J`, which is positive
  -- definite when the family has two distinct members (so that `0 ≤ α < 1`), and is the identity
  -- otherwise.
  rw [linearIndependent_iff_linearIndepOn_finset]
  intro s
  let A : Matrix (s : Set ι) (s : Set ι) ℝ := of fun i j => ‖⟪x i, x j⟫_𝕜‖ ^ 2
  have hA : A.PosDef := by
    by_cases hι : ∃ i j : ι, i ≠ j
    · obtain ⟨i, j, hij⟩ := hι
      have h0 := hx.nonneg hij
      have hA : A = (1 - α ^ 2) • (1 : Matrix (s : Set ι) (s : Set ι) ℝ) +
          α ^ 2 • vecMulVec (fun _ => (1 : ℝ)) (star fun _ => 1) := by
        ext i j
        rcases eq_or_ne i j with rfl | h
        · simp [A, hx.norm_eq_one, vecMulVec_apply]
        · simp [A, h, hx.norm_inner_eq fun e => h (Subtype.ext e), vecMulVec_apply]
      rw [hA]
      exact (PosDef.one.smul (by nlinarith)).add_posSemidef
        ((posSemidef_vecMulVec_self_star _).smul (sq_nonneg α))
    · push Not at hι
      have hA : A = 1 := by
        ext i j
        obtain rfl : i = j := Subtype.ext (hι i j)
        simp [A, hx.norm_eq_one]
      exact hA ▸ PosDef.one
  rw [← linearIndependent_restrict_iff]
  -- Restricting the columns of the rows indexed by `s` gives the rows of `A`.
  have hrow : LinearMap.funLeft ℝ ℝ (Subtype.val : ↥(s : Set ι) → ι) ∘
      (s : Set ι).domRestrict (fun i j => ‖⟪x i, x j⟫_𝕜‖ ^ 2) = A.row := by
    ext i j
    simp [A, LinearMap.funLeft_apply]
  have h := linearIndependent_row_iff_isUnit.2 hA.isUnit
  rw [← hrow] at h
  exact LinearIndependent.of_comp _ h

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

/-- For an equiangular family of a real inner product space with nonzero angle `α`,
`S - ρ I = α⁻¹ (G - (1 + α ρ) I)`. -/
theorem IsEquiangular.seidelMatrix_sub_smul_one_eq (hx : IsEquiangular ℝ x α) (hα : α ≠ 0)
    (ρ : ℝ) :
    (signGraph x).seidelMatrix ℝ - ρ • 1 = α⁻¹ • (gram ℝ x - (1 + α * ρ) • 1) := by
  rw [hx.gram_eq]
  match_scalars <;> field_simp [hα]
  ring

/-- For an equiangular family of a real inner product space with nonzero angle `α`,
`S + α⁻¹ I = α⁻¹ G`. -/
theorem IsEquiangular.seidelMatrix_add_inv_smul_one_eq (hx : IsEquiangular ℝ x α) (hα : α ≠ 0) :
    (signGraph x).seidelMatrix ℝ + α⁻¹ • 1 = α⁻¹ • gram ℝ x := by
  simpa [sub_neg_eq_add, mul_inv_cancel₀ hα] using hx.seidelMatrix_sub_smul_one_eq hα (-α⁻¹)

/-- For an equiangular family of a real inner product space with positive angle `α`, the matrix
`S + α⁻¹ I` is positive semidefinite, where `S` is the Seidel matrix of the sign graph: the
quadratic form of `S` is bounded below by `-1/α` times the squared norm. -/
theorem IsEquiangular.posSemidef_seidelMatrix_add_inv_smul_one (hx : IsEquiangular ℝ x α)
    (hα : 0 < α) : ((signGraph x).seidelMatrix ℝ + α⁻¹ • 1).PosSemidef := by
  rw [hx.seidelMatrix_add_inv_smul_one_eq hα.ne']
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

section Trace

variable [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι] {x : ι → E}
  {α : ℝ}

/-- The Gram matrix of an equiangular family of `n` vectors has trace `n`. -/
theorem IsEquiangular.trace_gram (hx : IsEquiangular 𝕜 x α) :
    (gram 𝕜 x).trace = Fintype.card ι := by
  simp [trace, gram_apply, hx.norm_eq_one]

/-- The square of the Gram matrix of an equiangular family of `n` vectors with angle `α` has
trace `n + n (n - 1) α ^ 2`: the Gram matrix has `n` diagonal entries `1` and `n (n - 1)` other
entries, each of norm `α`. -/
theorem IsEquiangular.trace_gram_mul_gram (hx : IsEquiangular 𝕜 x α) :
    (gram 𝕜 x * gram 𝕜 x).trace =
      (Fintype.card ι : 𝕜) + Fintype.card ι * (Fintype.card ι - 1) * (α : 𝕜) ^ 2 := by
  classical
  have hrow (i : ι) : ∑ j, gram 𝕜 x i j * gram 𝕜 x j i =
      1 + ((Fintype.card ι : 𝕜) - 1) * (α : 𝕜) ^ 2 := by
    have hoff (j : ι) (hj : j ∈ Finset.univ.erase i) :
        gram 𝕜 x i j * gram 𝕜 x j i = (α : 𝕜) ^ 2 := by
      rw [gram_apply, gram_apply, ← inner_conj_symm (x j) (x i)]
      rw [RCLike.mul_conj, hx.norm_inner_eq (Finset.ne_of_mem_erase hj).symm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl hoff]
    simp [gram_apply, hx.norm_eq_one,
      Nat.cast_pred (Fintype.card_pos_iff.mpr ⟨i⟩)]
  simp only [trace, diag_apply, Matrix.mul_apply, hrow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

/-- An equiangular family with more members than the dimension of its span has a nonzero angle:
a family with angle `0` is orthonormal, hence linearly independent. -/
theorem IsEquiangular.ne_zero_of_finrank_span_lt_card (hx : IsEquiangular 𝕜 x α)
    (h : finrank 𝕜 (Submodule.span 𝕜 (Set.range x)) < Fintype.card ι) : α ≠ 0 := by
  rintro rfl
  have ho : Orthonormal 𝕜 x :=
    ⟨hx.norm_eq_one, fun i j hij ↦ norm_eq_zero.mp (hx.norm_inner_eq hij)⟩
  exact h.ne (finrank_span_eq_card ho.linearIndependent)

omit [Fintype ι] in
/-- A nonempty finite equiangular family spans a subspace of positive dimension, since its members
are unit vectors. -/
theorem IsEquiangular.finrank_span_pos [Finite ι] [Nonempty ι] (hx : IsEquiangular 𝕜 x α) :
    0 < finrank 𝕜 (Submodule.span 𝕜 (Set.range x)) := by
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range x)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hne : x i ≠ 0 := fun h ↦ by simpa [h] using hx.norm_eq_one i
  exact finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩, fun h ↦ hne (congrArg Subtype.val h)⟩

end Trace

section IdempotentGram

variable [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι] {x : ι → E} {α : ℝ}

/-- If the Gram matrix of an equiangular family of `n` unit vectors spanning a subspace of
dimension `r` satisfies `G * G = c • G`, then `n = c * r`. -/
theorem IsEquiangular.card_eq_mul_finrank_span_of_gram_mul_gram (hx : IsEquiangular 𝕜 x α) {c : 𝕜}
    (hG : gram 𝕜 x * gram 𝕜 x = c • gram 𝕜 x) :
    (Fintype.card ι : 𝕜) = c * finrank 𝕜 (Submodule.span 𝕜 (Set.range x)) := by
  classical
  -- The trace of an essentially idempotent map is its scalar times the rank of its range.
  have htr := LinearMap.trace_eq_mul_finrank_range (f := (gram 𝕜 x).mulVecLin) (a := c) (by
    rw [Module.End.mul_eq_comp, ← mulVecLin_mul, hG]
    -- `Matrix.mulVecLin` abbreviates `mulVecBilin R R`, so scalar linearity applies.
    exact map_smul (mulVecBilin 𝕜 𝕜) c (gram 𝕜 x))
  rwa [trace_mulVecLin_eq, finrank_range_mulVecLin, rank_gram, hx.trace_gram] at htr

/-- If the Gram matrix of a nonempty equiangular family of `n` unit vectors spanning a subspace of
dimension `r` satisfies `G * G = c • G`, then `c = n / r`. -/
theorem IsEquiangular.eq_card_div_finrank_span_of_gram_mul_gram [Nonempty ι]
    (hx : IsEquiangular 𝕜 x α) {c : 𝕜} (hG : gram 𝕜 x * gram 𝕜 x = c • gram 𝕜 x) :
    c = (Fintype.card ι : 𝕜) / finrank 𝕜 (Submodule.span 𝕜 (Set.range x)) := by
  have hr : (finrank 𝕜 (Submodule.span 𝕜 (Set.range x)) : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr hx.finrank_span_pos.ne'
  exact eq_div_of_mul_eq hr (hx.card_eq_mul_finrank_span_of_gram_mul_gram hG).symm

end IdempotentGram

section RelativeBound

variable [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E}
  {α : ℝ} [DecidableRel (signGraph x).Adj]

/-- For an equiangular family of a real inner product space with angle `α` and more members than
the dimension of its span, `-1/α` is an eigenvalue of the Seidel matrix of the sign graph. -/
theorem IsEquiangular.hasEigenvalue_seidelMatrix_neg_inv (hx : IsEquiangular ℝ x α)
    (h : finrank ℝ (Submodule.span ℝ (Set.range x)) < Fintype.card ι) :
    Module.End.HasEigenvalue (toLin' ((signGraph x).seidelMatrix ℝ)) (-α⁻¹) := by
  rw [toLin'_apply', Module.End.hasEigenvalue_iff]
  intro hbot
  have := hx.finrank_eigenspace_seidelMatrix (hx.ne_zero_of_finrank_span_lt_card h)
  rw [hbot, finrank_bot] at this
  omega

/-- If the Seidel matrix `S` of the sign graph of an equiangular family with more members than
the dimension of its span has exactly two eigenvalues, `-1/α` and `ρ`, then
`(S + α⁻¹ I)(S - ρ I) = 0`, which makes the Gram matrix `G = I + α S` a multiple of an
idempotent: `G * G = (1 + α ρ) • G`. -/
private theorem IsEquiangular.exists_gram_mul_gram_eq_smul (hx : IsEquiangular ℝ x α)
    (h : finrank ℝ (Submodule.span ℝ (Set.range x)) < Fintype.card ι)
    (h2 : {θ : ℝ | Module.End.HasEigenvalue
      (toLin' ((signGraph x).seidelMatrix ℝ)) θ}.ncard = 2) :
    ∃ c : ℝ, gram ℝ x * gram ℝ x = c • gram ℝ x := by
  have hα : α ≠ 0 := hx.ne_zero_of_finrank_span_lt_card h
  set S := (signGraph x).seidelMatrix ℝ
  -- The two eigenvalues are `-α⁻¹` and one other, `ρ`.
  obtain ⟨ρ, hρ, hset⟩ : ∃ ρ, -α⁻¹ ≠ ρ ∧
      {θ : ℝ | Module.End.HasEigenvalue (toLin' S) θ} = {-α⁻¹, ρ} := by
    obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp h2
    have hmem : -α⁻¹ ∈ ({a, b} : Set ℝ) := hset ▸ hx.hasEigenvalue_seidelMatrix_neg_inv h
    rcases hmem with rfl | rfl
    · exact ⟨b, hab, hset⟩
    · exact ⟨a, hab.symm, hset.trans (Set.pair_comm a _)⟩
  -- These are the distinct roots of the characteristic polynomial of `S`.
  have hroots : S.charpoly.roots.toFinset = {-α⁻¹, ρ} := by
    ext θ
    have heigen : θ ∈ S.charpoly.roots.toFinset ↔
        Module.End.HasEigenvalue (toLin' S) θ := by
      simp [Polynomial.mem_roots (charpoly_monic S).ne_zero, toLin'_apply',
        Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin]
    rw [heigen]
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using Set.ext_iff.mp hset θ
  -- A symmetric matrix is annihilated by the product over its distinct eigenvalues.
  have hquad : (S - (-α⁻¹) • 1) * (S - ρ • 1) = 0 := by
    have hS : S.IsHermitian :=
      isHermitian_iff_isSymm.mpr (SimpleGraph.isSymm_seidelMatrix ℝ (signGraph x))
    have h0 := hS.aeval_prod_X_sub_C_roots_toFinset_charpoly_eq_zero
    rw [hroots, Finset.prod_pair hρ] at h0
    simpa [Algebra.algebraMap_eq_smul_one] using h0
  -- Both factors are affine in the Gram matrix `1 + α • S`.
  have h1 : S - (-α⁻¹) • 1 = α⁻¹ • gram ℝ x := by
    simpa [sub_neg_eq_add] using hx.seidelMatrix_add_inv_smul_one_eq hα
  have h2 : S - ρ • 1 = α⁻¹ • (gram ℝ x - (1 + α * ρ) • 1) :=
    hx.seidelMatrix_sub_smul_one_eq hα ρ
  refine ⟨1 + α * ρ, ?_⟩
  rw [h1, h2, smul_mul_smul_comm] at hquad
  simpa [mul_sub, sub_eq_zero, hα] using hquad

/-- **Two Seidel eigenvalues give equality in the relative bound.** Let `x` be an equiangular
family of `n` unit vectors of a real inner product space with angle `α`, spanning a subspace of
dimension `r < n`. If the Seidel matrix of its sign graph has exactly two distinct eigenvalues,
then `n (1 - r α ^ 2) = r (1 - α ^ 2)`. -/
theorem IsEquiangular.card_mul_eq_finrank_span_mul_of_ncard_eigenvalues_seidelMatrix_eq_two
    (hx : IsEquiangular ℝ x α)
    (hn : finrank ℝ (Submodule.span ℝ (Set.range x)) < Fintype.card ι)
    (h2 : {θ : ℝ | Module.End.HasEigenvalue
      (toLin' ((signGraph x).seidelMatrix ℝ)) θ}.ncard = 2) :
    (Fintype.card ι : ℝ) * (1 - finrank ℝ (Submodule.span ℝ (Set.range x)) * α ^ 2) =
      finrank ℝ (Submodule.span ℝ (Set.range x)) * (1 - α ^ 2) := by
  obtain ⟨c, hc⟩ := hx.exists_gram_mul_gram_eq_smul hn h2
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (Nat.zero_le _).trans_lt hn
  -- Taking traces in `G * G = c • G` determines `c`.
  have htr : c * Fintype.card ι =
      Fintype.card ι + Fintype.card ι * (Fintype.card ι - 1) * α ^ 2 := by
    have h := hx.trace_gram_mul_gram
    rwa [hc, trace_smul, hx.trace_gram, smul_eq_mul] at h
  have hc' : c = 1 + (Fintype.card ι - 1) * α ^ 2 :=
    mul_right_cancel₀ hn0.ne' (by rw [htr]; ring)
  have hnd := hx.card_eq_mul_finrank_span_of_gram_mul_gram hc
  rw [hc'] at hnd
  linear_combination hnd

/-- **Two Seidel eigenvalues give equality in the relative bound.** An equiangular family of `n`
unit vectors with angle `α` that spans a real inner product space of dimension `d < n`, and whose
sign graph has a Seidel matrix with exactly two distinct eigenvalues, has
`n (1 - d α ^ 2) = d (1 - α ^ 2)`. -/
theorem IsEquiangular.card_mul_eq_of_ncard_eigenvalues_seidelMatrix_eq_two
    (hx : IsEquiangular ℝ x α) (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (hn : finrank ℝ E < Fintype.card ι)
    (h2 : {θ : ℝ | Module.End.HasEigenvalue
      (toLin' ((signGraph x).seidelMatrix ℝ)) θ}.ncard = 2) :
    (Fintype.card ι : ℝ) * (1 - finrank ℝ E * α ^ 2) = finrank ℝ E * (1 - α ^ 2) := by
  have hrank : finrank ℝ (Submodule.span ℝ (Set.range x)) = finrank ℝ E := by
    rw [hspan, finrank_top]
  rw [← hrank] at hn ⊢
  exact hx.card_mul_eq_finrank_span_mul_of_ncard_eigenvalues_seidelMatrix_eq_two hn h2

end RelativeBound

end TauCeti
