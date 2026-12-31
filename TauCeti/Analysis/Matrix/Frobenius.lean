/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.Bilinear
import TauCeti.Algebra.BigOperators.Group.Finset.Piecewise
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian

/-!
# The Frobenius inner product on matrices

Mathlib's `Matrix.frobeniusSeminormedAddCommGroup` equips `Matrix m n E` with the Frobenius norm
while keeping the topology and uniformity definitionally equal to the product ones. When `E` is an
inner product space over `𝕜`, this file adds the compatible inner product
`⟪A, B⟫_𝕜 = ∑ i, ∑ j, ⟪A i j, B i j⟫_𝕜`; for `E = 𝕜` it is the trace pairing `(Aᴴ * B).trace`.

Like the Frobenius norm itself, the inner product is not a global instance, because there are
several natural norms on matrices. It is registered as a scoped instance in the existing
`Matrix.Norms.Frobenius` namespace, so `open scoped Matrix.Norms.Frobenius` activates the norm
and the inner product together.

## Main declarations

* `Matrix.frobeniusTopologicalSpace` — the topology induced by the Frobenius norm.
* `Matrix.frobeniusTopologicalSpace_eq` — that topology is the entrywise topology on matrices.
* `Matrix.re_trace_mul_conjTranspose_self` — the real trace of `X * Xᴴ` is the sum of the
  squared entry norms, and it vanishes only for `X = 0`
  (`Matrix.re_trace_mul_conjTranspose_self_eq_zero_iff`).
* `Matrix.re_trace_conjTranspose_mul_self` — the real trace of `Xᴴ * X` is the squared
  Frobenius norm of `X`.
* `Matrix.frobeniusInnerProductSpace` — the Frobenius inner product, compatible with
  `Matrix.frobeniusSeminormedAddCommGroup`.
* `Matrix.frobenius_inner_def` — the inner product is the sum of the entrywise inner products.
* `Matrix.frobenius_inner_smul_left` — the inner product is conjugate-linear in its first argument
  for the entrywise scalar action on matrices.
* `Matrix.norm_star_dotProduct_mulVec_le` — the bilinear form `v* H w` is at most `‖v‖ ‖H‖ ‖w‖`.
* `Matrix.frobenius_inner_eq_sum_conj_mul`, `Matrix.frobenius_real_inner_eq_sum_mul` — over `𝕜`
  itself, the inner product is `∑ i, ∑ j, conj (A i j) * B i j`, and over `ℝ` it is
  `∑ i, ∑ j, A i j * B i j`.
* `Matrix.frobenius_inner_eq_trace_conjTranspose_mul` — over `𝕜` itself, the inner product is
  `(Aᴴ * B).trace`.
* `Matrix.frobenius_norm_add_sq_of_mul_conjTranspose_eq_zero` — for matrices with orthogonal rows,
  `‖X + Y‖² = ‖X‖² + ‖Y‖²`.
* `Matrix.frobenius_inner_conjTranspose_mul_left`, `Matrix.frobenius_inner_mul_conjTranspose_left`
  — `⟪Mᴴ * A, B⟫ = ⟪A, M * B⟫` and `⟪A * Mᴴ, B⟫ = ⟪A, B * M⟫` for rectangular `M`, and
  `Matrix.frobenius_inner_conjTranspose_right` — `⟪A, Bᴴ⟫ = conj ⟪Aᴴ, B⟫`.
* `Matrix.frobenius_inner_conjTranspose_mul_self` — `⟪Sᴴ * S, Yᴴ * Y⟫ = ‖S * Yᴴ‖ ^ 2`, so the
  inner product of two positive matrices has non-negative real part.
* `Matrix.frobenius_inner_self_conjTranspose_mul_comm` —
  `⟪G * Xᴴ, (G * Xᴴ)ᴴ⟫ = ⟪Xᴴ * G, (Xᴴ * G)ᴴ⟫`.
* `Matrix.frobenius_norm_half_smul_add_conjTranspose_sq` and
  `Matrix.frobenius_norm_half_smul_sub_conjTranspose_sq` — the squared norms of the Hermitian and
  skew-Hermitian parts of `A` are `(‖A‖² ± Re ⟪A, Aᴴ⟫) / 2`.
* `Matrix.frobenius_real_inner_eq_re_inner` — the real inner product is the real part of the
  scalar inner product, hence is `Re tr(Aᴴ * B)`.
* `Matrix.frobenius_real_inner_one_right` — the real inner product with the identity matrix is
  `Re tr M`.
* `Matrix.frobenius_norm_add_one_sq_sub_norm_sub_one_sq` — `‖M + 1‖² - ‖M - 1‖² = 4 Re tr M`.
* `Matrix.frobenius_norm_unique` — the Frobenius norm of a matrix with a single entry is the norm
  of that entry.
* `Matrix.frobenius_norm_sq_smul_one` — the squared Frobenius norm of the scalar matrix `c • 1` is
  `card n * ‖c‖ ^ 2`.
* `Matrix.IsHermitian.exists_add_orthogonal`: a Hermitian matrix splits into Hermitian parts in a
  subspace stable under the conjugate transpose and orthogonal to it.
* `Matrix.IsHermitian.frobenius_real_inner_eq_zero_of_conjTranspose_eq_neg` — a Hermitian and a
  skew-Hermitian matrix are orthogonal for the real inner product.
* `Matrix.UnitaryGroup.frobenius_inner_mul_left` and
  `Matrix.UnitaryGroup.frobenius_inner_mul_right` — left and right unitary multiplication preserve
  the Frobenius inner product on rectangular matrices. The real versions are
  `Matrix.UnitaryGroup.frobenius_real_inner_mul_left` and
  `Matrix.UnitaryGroup.frobenius_real_inner_mul_right`.
* `Matrix.UnitaryGroup.frobenius_norm_mul_left` and
  `Matrix.UnitaryGroup.frobenius_norm_mul_right` — left and right unitary multiplication preserve
  the Frobenius norm.
* `IsStarProjection.frobenius_norm_sub_mul_sq` — for a star projection `P`,
  `‖X - P X‖² = Re tr (X Xᴴ) - Re tr (P X Xᴴ)`.
* `IsStarProjection.frobenius_norm_mul_le_left` and
  `IsStarProjection.frobenius_norm_mul_le_right` — left and right multiplication by a star
  projection do not increase the Frobenius norm.
* `IsStarProjection.frobenius_norm_sq_eq_add` and
  `IsStarProjection.frobenius_norm_sub_mul_sq_le` — Pythagoras for a star projection `P`,
  `‖X‖² = ‖P * X‖² + ‖X - P * X‖²`, and `‖A - P * B‖² ≤ ‖A - P * A‖² + ‖A - B‖²`.
* `Matrix.frobenius_norm_mul_one_sub_le_norm_lie` and `Matrix.frobenius_norm_mul_one_sub_sub_le` —
  the crossing block `P * A * (1 - P)` of a star projection is bounded by `‖⁅P, A⁆‖`, and moves by
  at most `2 ‖Q - P‖ ‖A‖` when `P` moves to `Q`.
* `IsStarProjection.frobenius_norm_half_smul_sub_conj_eq_norm_lie` — for the reflection
  `U = 2 P - 1` of a star projection `P`, the part `½ (A - U A U)` of `A` crossing `P` has the
  Frobenius norm of `⁅P, A⁆`.
* `Matrix.frobenius_norm_lie_le` — `‖⁅A, B⁆‖ ≤ 2 ‖A‖ ‖B‖`.
  (Adapted from [Tau Ceti PR #50374](https://github.com/TauCetiProject/TauCeti/pull/50374) by
  @sqrt-of-2, at commit `3b96e8da672318d62adcdf5fcd27ec0d5d784083`.)
* `Matrix.norm_trace_mul_le_frobenius_norm_mul` — `‖tr (A * B)‖ ≤ ‖A‖ * ‖B‖` for the Frobenius
  norm, over any seminormed ring; `Matrix.norm_trace_mul_le_sqrt_mul_sqrt` is the same inequality
  with the norms written as square sums, for use together with another norm on matrices;
  `Matrix.norm_trace_list_prod_le_prod_frobenius_norm` — the same bound for a product of at least
  two square matrices; `Matrix.UnitaryGroup.norm_trace_mul_conj_le_frobenius_norm_mul` — the bound
  `‖tr (A * (U * B * Uᴴ))‖ ≤ ‖A‖ * ‖B‖` for a unitary matrix `U`.
* `Matrix.frobenius_norm_le_of_norm_le` and `Matrix.frobenius_norm_of_ite_le` — entrywise
  monotonicity and entrywise masking contraction of the Frobenius norm.
  (The star-projection and entrywise-masking Frobenius bounds are adapted from
  `norm_proj_mul_le` and `norm_entryMask_le` in
  `src/Lib/General/LinearAlgebra/MatricesNearIdentity.lean` of `lsernau/grh-lean`, commit
  `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC.)
* `Matrix.frobenius_norm_mul_le` and `Matrix.frobenius_norm_conjTranspose_mul_diagonal_mul_self_le`
  — submultiplicativity of the Frobenius norm for rectangular matrices over any non-unital
  seminormed ring, and the bound `‖Cᴴ * diagonal d * C‖ ≤ ‖C‖ ^ 2` when left multiplication by
  each `d i` is norm nonincreasing.
* `Matrix.abs_dotProduct_mulVec_le_of_abs_le_mul_map_abs` — a matrix `M` bounded entrywise by
  `γ |Rᵀ| |R|`, where the columns of `R` satisfy `∑ₚ rₚⱼ² ≤ dⱼ`, has quadratic form
  `|wᵀ M w| ≤ γ n ∑ᵢ dᵢ wᵢ²`, by the Cauchy–Schwarz inequality in each row of `R`.
* `Matrix.frobeniusMulCLM` and `Matrix.frobeniusMulRightCLM`: matrix multiplication as a
  continuous bilinear map, and right multiplication by a fixed matrix as a continuous linear map,
  under the Frobenius norm.
* `Matrix.UnitaryGroup.frobenius_inner_conj` and `Matrix.UnitaryGroup.frobenius_real_inner_conj` —
  conjugation preserves the scalar and real inner products, and
  `Matrix.UnitaryGroup.frobenius_norm_conj` — it preserves the norm.
* `Matrix.UnitaryGroup.frobenius_norm_conj_sub_eq_norm_lie` — the displacement under conjugation
  is the Frobenius norm of the commutator.
* `Matrix.frobenius_inner_lie_left` — the adjoint of commutation by `X` is commutation by `Xᴴ`.
* `Matrix.frobenius_norm_sq_eq_sum_submatrix_prod` — the squared Frobenius norm is the sum
  of the squared norms of the rectangular blocks of a product-indexed matrix.
* `Matrix.frobenius_norm_submatrix_equiv` — reindexing rows and columns along equivalences
  preserves the Frobenius norm.
* `Matrix.frobenius_norm_submatrix_le` — selecting rows and columns by injective maps does not
  increase the Frobenius norm.
* `Matrix.frobenius_norm_sq_le_norm_submatrix_sq_add` — for splittings of the rows and of the
  columns in two parts, the squared Frobenius norm is at most the sum of those of the second rows,
  of the second columns and of the block of the first rows and columns.
  (This and `Matrix.frobenius_norm_submatrix_le` are adapted from
  `New.DiscreteSeries.norm_sq_le_rows_add_columns_add_block` and `norm_onBlock_le` in
  `src/New/Appendix/DiscreteSeries/Localization.lean` of
  `leanprover-community/riemann-hypothesis`, commit `bc0e48a9c6`, Apache 2.0, which descends from
  `lsernau/grh-lean`, Copyright 2026 Anthropic, PBC.)
* `Matrix.frobenius_norm_sq_eq_sum_normSq` — the squared complex Frobenius norm is the sum of
  the squared norms of the entries.
* `Matrix.frobenius_norm_sq_conj_unitary` and `Matrix.frobenius_norm_conj_unitary` — conjugation
  `A ↦ Uᴴ * A * U` by a unitary `U` preserves the squared norm and the norm.
* `Matrix.frobenius_norm_sq_of_mem_unitaryGroup`, `Matrix.frobenius_norm_of_mem_unitaryGroup` — a
  unitary matrix has squared norm `card ι` and norm `√(card ι)`.
* `Matrix.frobenius_norm_toBlock_sq_eq_sum_ite` — the squared norm of a block is the sum of the
  squared norms of the entries in its rows and columns.
* `Matrix.frobenius_norm_lie_diagonal_sq_eq_sum_norm_sq` — the squared norm of the commutator
  `⁅diagonal d, A⁆` is `∑ i, ∑ j, ‖d i * A i j - A i j * d j‖ ^ 2`. Over a commutative ring with
  multiplicative norm it is `∑ i, ∑ j, ‖d i - d j‖ ^ 2 * ‖A i j‖ ^ 2`
  (`Matrix.frobenius_norm_lie_diagonal_sq`); for the coordinate projection onto the indices
  satisfying `p` it is the sum of the squared norms of the two off-diagonal blocks of `A`
  (`Matrix.frobenius_norm_lie_diagonal_ite_sq`), equivalently the sum of `‖A i j‖ ^ 2` over the
  pairs `(i, j)` separated by `p` (`Matrix.frobenius_norm_lie_diagonal_ite_sq_eq_sum_ite`).
* `Matrix.re_trace_toBlock_mul_conjTranspose_self` — the real trace of a diagonal block of the
  Gram matrix `A * Aᴴ` is the sum of the squared norms of the blocks of `A` on the same rows.
* `Matrix.frobenius_norm_sq_eq_card_add_of_conjTranspose_mul_self_eq` — if `Aᴴ * A = 1 + Bᴴ * B`,
  the squared Frobenius norm of `A` is its number of columns plus the squared Frobenius norm of `B`.
* `Matrix.abs_apply_le_sqrt_trace_mul_transpose` — each entry of a real matrix is bounded in
  absolute value by the square root of the trace of its Gram matrix `L * Lᵀ`.
* `TauCeti.reTraceForm`, `TauCeti.isSymm_reTraceForm`, `TauCeti.posDef_reTraceForm`: the real
  part `(X, Y) ↦ Re tr(X Yᴴ)` of the trace pairing as a symmetric positive-definite real bilinear
  form, equal to the real Frobenius inner product (`TauCeti.reTraceForm_eq_frobenius_real_inner`)
  and to a sum over the entries (`TauCeti.reTraceForm_eq_sum`). It is positive definite on every
  real subspace (`TauCeti.posDef_reTraceForm_restrict`), and unitary conjugation preserves it
  (`TauCeti.reTraceForm_unitary_conj`).
* `Matrix.frobenius_norm_mul_le_norm_mul_of_posSemidef_conjTranspose_mul_self_sub` and
  `Matrix.PosSemidef.frobenius_norm_sub_one_le_norm_mul_self_sub_one` — if `Aᴴ * A - Bᴴ * B` is
  positive semidefinite, then `‖B * X‖ ≤ ‖A * X‖` in Frobenius norm for rectangular `A`, `B`, `X`;
  in particular, Frobenius closeness to the identity passes to the positive-semidefinite square root
  with the same bound (`‖z - 1‖ ≤ ‖z * z - 1‖`).
  (Adapted from `New.DiscreteSeries.norm_sub_one_le_norm_mul_self_sub_one` in
  `src/New/Appendix/DiscreteSeries/Localization.lean` of `lsernau/grh-lean`, commit `72fead1`,
  Apache 2.0, Copyright 2026 Anthropic, PBC, generalized from `ℂ` and `z - 1` to any `[RCLike 𝕜]`,
  rectangular `A`, `B`, `X`, and `(Aᴴ * A - Bᴴ * B).PosSemidef`.)
* `TauCeti.reTraceForm_skewAdjointPart_of_conjTranspose_eq_neg`: for skew-Hermitian `Y`, the
  pairing of `Y` with the skew-Hermitian part of any matrix `N` is `-Re tr(Y N)`.

## The skew-Hermitian trace metric

The real Frobenius inner product restricts to `-Re tr(XY)` on skew-Hermitian matrices, with
quadratic form the squared Frobenius norm. Conjugation by any unitary matrix preserves this
pairing, and commutation by a skew-Hermitian matrix is skew-adjoint.
The trace-metric convention follows Oh–Tataru, *The hyperbolic Yang–Mills equation for connections
in an arbitrary topological class*, Comm. Math. Phys. 365 (2019), §6.1.
-/

public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace Matrix

/-- The topology underlying the Frobenius norm on finite matrices. -/
protected abbrev frobeniusTopologicalSpace
    (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := α)).toPseudoMetricSpace
    |>.toUniformSpace |>.toTopologicalSpace

/-- The topology of the Frobenius norm is the entrywise topology on matrices.

This holds by `rfl` by design of Mathlib's `Matrix.frobeniusSeminormedAddCommGroup`: it is built
from `PiLp.seminormedAddCommGroupToPi`, which replaces the `L²` uniformity by the product
uniformity, so the induced topology is the product topology, which is Mathlib's topology on
matrices. -/
theorem frobeniusTopologicalSpace_eq (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] :
    Matrix.frobeniusTopologicalSpace m n α = (inferInstance : TopologicalSpace (Matrix m n α)) :=
  rfl

variable {𝕜 E m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The real part of the trace of `X * Xᴴ` is the sum of the squared entry norms. -/
theorem re_trace_mul_conjTranspose_self (X : Matrix m n 𝕜) :
    RCLike.re (Matrix.trace (X * X.conjTranspose)) = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, RCLike.mul_conj]

open scoped ComplexOrder in
/-- The real part of the trace of `X * Xᴴ` vanishes only for `X = 0`. -/
@[simp]
theorem re_trace_mul_conjTranspose_self_eq_zero_iff {X : Matrix m n 𝕜} :
    RCLike.re (X * X.conjTranspose).trace = 0 ↔ X = 0 := by
  rw [← trace_mul_conjTranspose_self_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hc : starRingEnd 𝕜 (X * X.conjTranspose).trace = (X * X.conjTranspose).trace := by
    rw [← RCLike.star_def, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [← RCLike.conj_eq_iff_re.1 hc, h, RCLike.ofReal_zero]

section Def

variable [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The Frobenius inner product `⟪A, B⟫_𝕜 = ∑ i, ∑ j, ⟪A i j, B i j⟫_𝕜` on matrices with entries
in an inner product space, compatible with the Frobenius norm of
`Matrix.frobeniusSeminormedAddCommGroup`. Not declared as a global instance because there are
several natural choices of norm on matrices; it is available through
`open scoped Matrix.Norms.Frobenius`. -/
@[instance_reducible, expose]
def frobeniusInnerProductSpace :
    letI : SeminormedAddCommGroup (Matrix m n E) := frobeniusSeminormedAddCommGroup
    InnerProductSpace 𝕜 (Matrix m n E) :=
  letI : SeminormedAddCommGroup (Matrix m n E) := frobeniusSeminormedAddCommGroup
  { __ := (frobeniusNormedSpace : NormedSpace 𝕜 (Matrix m n E))
    inner A B := ∑ i, ∑ j, ⟪A i j, B i j⟫_𝕜
    norm_sq_eq_re_inner A := by
      rw [frobenius_norm_def, ← Real.rpow_natCast,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp [map_sum]
    conj_inner_symm A B := by simp
    add_left A B C := by simp [inner_add_left, Finset.sum_add_distrib]
    smul_left A B r := by simp [inner_smul_left, Finset.mul_sum] }

namespace Norms.Frobenius

attribute [scoped instance] Matrix.frobeniusInnerProductSpace

end Norms.Frobenius

open scoped Matrix.Norms.Frobenius

/-- The Frobenius inner product is the sum of the entrywise inner products. -/
@[simp]
theorem frobenius_inner_def (A B : Matrix m n E) :
    ⟪A, B⟫_𝕜 = ∑ i, ∑ j, ⟪A i j, B i j⟫_𝕜 :=
  (rfl)

/-- The Frobenius inner product is conjugate-linear in its first argument for the entrywise scalar
action on matrices. -/
theorem frobenius_inner_smul_left (r : 𝕜) (A B : Matrix m n E) :
    ⟪r • A, B⟫_𝕜 = conj r * ⟪A, B⟫_𝕜 := by
  simp [inner_smul_left, Finset.mul_sum]

end Def

open scoped Matrix Matrix.Norms.Frobenius

/-- The squared Frobenius norm is the sum of the squared entry norms. -/
theorem frobenius_norm_sq_eq_sum_norm_sq [SeminormedAddCommGroup E] (A : Matrix m n E) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The squared Frobenius norm is the sum of the squared Frobenius norms of the blocks.
The row and column partitions can have different index types and block sizes. -/
theorem frobenius_norm_sq_eq_sum_submatrix_prod {α A B I J : Type*}
    [SeminormedAddCommGroup α] [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    (M : Matrix (A × I) (B × J) α) :
    ‖M‖ ^ 2 = ∑ a, ∑ b, ‖M.submatrix (Prod.mk a) (Prod.mk b)‖ ^ 2 := by
  simp_rw [frobenius_norm_sq_eq_sum_norm_sq]
  simp only [Fintype.sum_prod_type, submatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Reindexing the rows and columns of a matrix along equivalences preserves its Frobenius
norm. -/
@[simp]
theorem frobenius_norm_submatrix_equiv [SeminormedAddCommGroup E] {m' n' : Type*} [Fintype m']
    [Fintype n'] (A : Matrix m n E) (eₘ : m' ≃ m) (eₙ : n' ≃ n) :
    ‖A.submatrix eₘ eₙ‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq_eq_sum_norm_sq,
    frobenius_norm_sq_eq_sum_norm_sq]
  exact Fintype.sum_equiv eₘ _ _ fun i ↦ Fintype.sum_equiv eₙ _ _ fun j ↦ rfl

/-- Selecting rows and columns by injective maps does not increase the Frobenius norm. -/
theorem frobenius_norm_submatrix_le [SeminormedAddCommGroup E] {m' n' : Type*} [Fintype m']
    [Fintype n'] (A : Matrix m n E) {f : m' → m} {g : n' → n} (hf : Function.Injective f)
    (hg : Function.Injective g) : ‖A.submatrix f g‖ ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq_eq_sum_norm_sq,
    frobenius_norm_sq_eq_sum_norm_sq, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  classical
  exact Finset.sum_le_sum_of_injOn (Prod.map f g) (hf.prodMap hg).injOn
    (Finset.subset_univ _) (fun _ _ ↦ le_rfl) fun _ _ _ ↦ sq_nonneg _

/-- For splittings `e₁ : X₁ ⊕ Y₁ ≃ m` of the rows and `e₂ : X₂ ⊕ Y₂ ≃ n` of the columns, the squared
Frobenius norm of `A` is at most the sum of the squared norms of its rows in `Y₁`, its columns in
`Y₂` and its block on `X₁ × X₂`. The block on `Y₁ × Y₂` is counted twice on the right. -/
theorem frobenius_norm_sq_le_norm_submatrix_sq_add [SeminormedAddCommGroup E]
    {X₁ Y₁ X₂ Y₂ : Type*} [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (e₁ : X₁ ⊕ Y₁ ≃ m) (e₂ : X₂ ⊕ Y₂ ≃ n) (A : Matrix m n E) :
    ‖A‖ ^ 2 ≤ ‖A.submatrix (e₁ ∘ .inr) id‖ ^ 2 + ‖A.submatrix id (e₂ ∘ .inr)‖ ^ 2 +
      ‖A.submatrix (e₁ ∘ .inl) (e₂ ∘ .inl)‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_norm_sq, submatrix_apply, Function.comp_apply, id_eq,
    ← e₁.sum_comp, ← e₂.sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
  have h : 0 ≤ ∑ y : Y₁, ∑ y' : Y₂, ‖A (e₁ (.inr y)) (e₂ (.inr y'))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- **The bilinear form of a matrix is bounded by its Frobenius norm**:
`|v* H w| ≤ ‖v‖ ‖H‖ ‖w‖`, for the Euclidean norms of `v` and `w`. -/
theorem norm_star_dotProduct_mulVec_le (H : Matrix m n 𝕜) (v : m → 𝕜) (w : n → 𝕜) :
    ‖star v ⬝ᵥ (H *ᵥ w)‖ ≤ ‖WithLp.toLp 2 v‖ * ‖H‖ * ‖WithLp.toLp 2 w‖ := by
  -- The bilinear form is the single entry of the product of a row, `H` and a column.
  have h : star v ⬝ᵥ (H *ᵥ w) = (replicateRow Unit (star v) * H * replicateCol Unit w) () () := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, mulVec, Finset.mul_sum,
      Matrix.mul_apply, replicateRow_apply, replicateCol_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have hr : ‖replicateRow Unit (star v)‖ = ‖WithLp.toLp 2 v‖ := by
    rw [frobenius_norm_replicateRow, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Pi.star_apply, norm_star]
  rw [h]
  calc _ ≤ ‖replicateRow Unit (star v) * H * replicateCol Unit w‖ :=
        norm_apply_le_frobenius_norm _ _ _
    _ ≤ ‖replicateRow Unit (star v)‖ * ‖H‖ * ‖replicateCol Unit w‖ :=
        (frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _) (norm_nonneg _))
    _ = ‖WithLp.toLp 2 v‖ * ‖H‖ * ‖WithLp.toLp 2 w‖ := by rw [hr, frobenius_norm_replicateCol]

/-- The quadratic form of a real square matrix is bounded by its Frobenius norm:
`|xᵀ B x| ≤ ‖B‖ xᵀx`. -/
theorem abs_dotProduct_mulVec_le_frobenius_norm_mul (B : Matrix m m ℝ) (x : m → ℝ) :
    |x ⬝ᵥ B *ᵥ x| ≤ ‖B‖ * (x ⬝ᵥ x) := by
  have h := norm_star_dotProduct_mulVec_le B x x
  have hx : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  simp only [star_trivial, Real.norm_eq_abs] at h
  exact h.trans_eq (by rw [← hx]; ring)

/-- The Frobenius inner product of matrices over `𝕜` is `∑ i, ∑ j, conj (A i j) * B i j`. -/
theorem frobenius_inner_eq_sum_conj_mul (A B : Matrix m n 𝕜) :
    ⟪A, B⟫_𝕜 = ∑ i, ∑ j, conj (A i j) * B i j := by
  simp only [frobenius_inner_def, RCLike.inner_apply']

/-- The Frobenius inner product of real matrices is `∑ i, ∑ j, A i j * B i j`. -/
theorem frobenius_real_inner_eq_sum_mul (A B : Matrix m n ℝ) :
    ⟪A, B⟫_ℝ = ∑ i, ∑ j, A i j * B i j := by
  simp only [frobenius_inner_eq_sum_conj_mul, conj_trivial]

/-- The Frobenius inner product of matrices over `𝕜` is the trace of `Aᴴ * B`. -/
theorem frobenius_inner_eq_trace_conjTranspose_mul (A B : Matrix m n 𝕜) :
    ⟪A, B⟫_𝕜 = (Aᴴ * B).trace := by
  simp only [frobenius_inner_eq_sum_conj_mul, trace, diag_apply, Matrix.mul_apply,
    conjTranspose_apply,
    RCLike.star_def]
  exact Finset.sum_comm

/-- The Frobenius inner product of real matrices is the trace of `Aᵀ * B`. -/
theorem frobenius_real_inner_eq_trace_transpose_mul (A B : Matrix m n ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]

/-- **Matrices with orthogonal rows.** If every row of `X` is orthogonal to every row of `Y`, that
is `X * Yᴴ = 0`, then `‖X + Y‖² = ‖X‖² + ‖Y‖²` in the Frobenius norm. -/
theorem frobenius_norm_add_sq_of_mul_conjTranspose_eq_zero {X Y : Matrix m n 𝕜}
    (hXY : X * Yᴴ = 0) : ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  have hYX : Y * Xᴴ = 0 := by simpa using congrArg conjTranspose hXY
  have h : ⟪X, Y⟫_𝕜 = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, trace_mul_comm, hYX, trace_zero]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero X Y h

/-- The real part of the trace of `Mᴴ * M` is the squared Frobenius norm of `M`. -/
theorem re_trace_conjTranspose_mul_self (M : Matrix m n 𝕜) :
    RCLike.re (Mᴴ * M).trace = ‖M‖ ^ 2 := by
  rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq]

/-- Left multiplication by `Mᴴ` in the left argument of the Frobenius inner product is adjoint to
left multiplication by `M` in the right argument. -/
theorem frobenius_inner_conjTranspose_mul_left {l : Type*} [Fintype l] (M : Matrix l m 𝕜)
    (A : Matrix l n 𝕜) (B : Matrix m n 𝕜) : ⟪Mᴴ * A, B⟫_𝕜 = ⟪A, M * B⟫_𝕜 := by
  simp only [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Right multiplication by `Mᴴ` in the left argument of the Frobenius inner product is adjoint to
right multiplication by `M` in the right argument. -/
theorem frobenius_inner_mul_conjTranspose_left {p : Type*} [Fintype p] (M : Matrix n p 𝕜)
    (A : Matrix m p 𝕜) (B : Matrix m n 𝕜) : ⟪A * Mᴴ, B⟫_𝕜 = ⟪A, B * M⟫_𝕜 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc]

/-- The Frobenius inner product against a conjugate transpose is the conjugate of the inner
product of the conjugate transpose against the other matrix. -/
theorem frobenius_inner_conjTranspose_right (A : Matrix n m 𝕜) (B : Matrix m n 𝕜) :
    ⟪A, Bᴴ⟫_𝕜 = conj ⟪Aᴴ, B⟫_𝕜 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_conjTranspose, ← conjTranspose_mul, trace_conjTranspose, trace_mul_comm,
    RCLike.star_def]

/-- The Frobenius inner product of the positive matrices `Sᴴ * S` and `Yᴴ * Y` is the squared
Frobenius norm of `S * Yᴴ`; in particular its real part is non-negative. -/
theorem frobenius_inner_conjTranspose_mul_self {k l : Type*} [Fintype k] [Fintype l]
    (S : Matrix l m 𝕜) (Y : Matrix k m 𝕜) :
    ⟪Sᴴ * S, Yᴴ * Y⟫_𝕜 = (‖S * Yᴴ‖ : 𝕜) ^ 2 := by
  rw [frobenius_inner_conjTranspose_mul_left, ← Matrix.mul_assoc,
    ← frobenius_inner_mul_conjTranspose_left, inner_self_eq_norm_sq_to_K]

/-- Left multiplication by a matrix `U` with orthonormal columns, `Uᴴ * U = 1`, preserves the
Frobenius norm of a possibly rectangular matrix. -/
theorem frobenius_norm_mul_of_conjTranspose_mul_self_eq_one {l : Type*} [Fintype l]
    [DecidableEq m] {U : Matrix l m 𝕜} (hU : Uᴴ * U = 1) (A : Matrix m n 𝕜) :
    ‖U * A‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← re_trace_conjTranspose_mul_self,
    ← re_trace_conjTranspose_mul_self, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

/-- Right multiplication by a matrix `V` with orthonormal rows, `V * Vᴴ = 1`, preserves the
Frobenius norm of a possibly rectangular matrix. -/
theorem frobenius_norm_mul_of_mul_conjTranspose_self_eq_one {p : Type*} [Fintype p]
    [DecidableEq n] {V : Matrix n p 𝕜} (hV : V * Vᴴ = 1) (A : Matrix m n 𝕜) :
    ‖A * V‖ = ‖A‖ := by
  rw [← frobenius_norm_conjTranspose, conjTranspose_mul,
    frobenius_norm_mul_of_conjTranspose_mul_self_eq_one (by rwa [conjTranspose_conjTranspose]),
    frobenius_norm_conjTranspose]

/-- Moving a factor across the Frobenius inner product of a matrix with its conjugate transpose:
`⟪G * Xᴴ, (G * Xᴴ)ᴴ⟫ = ⟪Xᴴ * G, (Xᴴ * G)ᴴ⟫`, both being `⟪G, X * Gᴴ * X⟫`. -/
theorem frobenius_inner_self_conjTranspose_mul_comm (G X : Matrix m n 𝕜) :
    ⟪G * Xᴴ, (G * Xᴴ)ᴴ⟫_𝕜 = ⟪Xᴴ * G, (Xᴴ * G)ᴴ⟫_𝕜 := by
  rw [frobenius_inner_mul_conjTranspose_left, frobenius_inner_conjTranspose_mul_left,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The squared Frobenius norm of the Hermitian part `(A + Aᴴ) / 2` of a square matrix is
`(‖A‖² + Re ⟪A, Aᴴ⟫) / 2`. -/
theorem frobenius_norm_half_smul_add_conjTranspose_sq (A : Matrix n n 𝕜) :
    ‖(1 / 2 : ℝ) • (A + Aᴴ)‖ ^ 2 = (‖A‖ ^ 2 + RCLike.re ⟪A, Aᴴ⟫_𝕜) / 2 := by
  rw [norm_smul, mul_pow, norm_add_sq (𝕜 := 𝕜), frobenius_norm_conjTranspose, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- The squared Frobenius norm of the skew-Hermitian part `(A - Aᴴ) / 2` of a square matrix is
`(‖A‖² - Re ⟪A, Aᴴ⟫) / 2`. -/
theorem frobenius_norm_half_smul_sub_conjTranspose_sq (A : Matrix n n 𝕜) :
    ‖(1 / 2 : ℝ) • (A - Aᴴ)‖ ^ 2 = (‖A‖ ^ 2 - RCLike.re ⟪A, Aᴴ⟫_𝕜) / 2 := by
  rw [norm_smul, mul_pow, norm_sub_sq (𝕜 := 𝕜), frobenius_norm_conjTranspose, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- The Frobenius norm of a matrix with a single entry is the norm of that entry. -/
@[simp]
theorem frobenius_norm_unique [SeminormedAddCommGroup E] [Unique m] [Unique n]
    (A : Matrix m n E) : ‖A‖ = ‖A default default‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq_eq_sum_norm_sq]
  simp

/-- The squared Frobenius norm of the scalar matrix `c • 1` is `card n * ‖c‖ ^ 2`. -/
theorem frobenius_norm_sq_smul_one {R : Type*} [SeminormedRing R] [DecidableEq n] (c : R) :
    ‖c • (1 : Matrix n n R)‖ ^ 2 = Fintype.card n * ‖c‖ ^ 2 := by
  simp [frobenius_norm_sq_eq_sum_norm_sq, Matrix.one_apply, apply_ite]

/-- Each squared entry norm is at most the squared Frobenius norm. -/
theorem norm_apply_sq_le_frobenius_norm_sq [SeminormedAddCommGroup E] (A : Matrix m n E) (i : m)
    (j : n) : ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_frobenius_norm A i j) 2

/-- If `Aᴴ * A = 1 + Bᴴ * B`, then `‖A‖ ^ 2 = card n + ‖B‖ ^ 2` for the Frobenius norm. -/
theorem frobenius_norm_sq_eq_card_add_of_conjTranspose_mul_self_eq {l : Type*} [Fintype l]
    [DecidableEq n] {A : Matrix m n 𝕜} {B : Matrix l n 𝕜} (h : Aᴴ * A = 1 + Bᴴ * B) :
    ‖A‖ ^ 2 = Fintype.card n + ‖B‖ ^ 2 := by
  rw [← re_trace_conjTranspose_mul_self, h, trace_add, trace_one, map_add,
    re_trace_conjTranspose_mul_self, RCLike.natCast_re]

/-- The real Frobenius inner product is the real part of the scalar Frobenius inner product. -/
theorem frobenius_real_inner_eq_re_inner (X Y : Matrix m n 𝕜) :
    ⟪X, Y⟫_ℝ = RCLike.re ⟪X, Y⟫_𝕜 := by
  simp only [frobenius_inner_def, real_inner_eq_re_inner 𝕜, map_sum]

/-- The real Frobenius inner product with the identity matrix is the real part of the trace. -/
theorem frobenius_real_inner_one_right [DecidableEq n] (M : Matrix n n 𝕜) :
    ⟪M, 1⟫_ℝ = RCLike.re M.trace := by
  rw [frobenius_real_inner_eq_re_inner, frobenius_inner_eq_trace_conjTranspose_mul]
  simp [trace_conjTranspose]

/-- `‖M + 1‖² - ‖M - 1‖² = 4 Re tr M` for the Frobenius norm. -/
theorem frobenius_norm_add_one_sq_sub_norm_sub_one_sq [DecidableEq n] (M : Matrix n n 𝕜) :
    ‖M + 1‖ ^ 2 - ‖M - 1‖ ^ 2 = 4 * RCLike.re M.trace := by
  rw [norm_add_sq_real, norm_sub_sq_real, frobenius_real_inner_one_right]
  ring

omit [Fintype m] in
/-- **Hermitian orthogonal splitting.** For a real subspace `V` of the square matrices stable under
the conjugate transpose, a Hermitian matrix `X` splits as `X₁ + Z` with `X₁ ∈ V` and `Z`
orthogonal to `V` for the real trace pairing `re (trace (A * B))`, both Hermitian. -/
theorem IsHermitian.exists_add_orthogonal {X : Matrix n n 𝕜} (hX : X.IsHermitian)
    {V : Submodule ℝ (Matrix n n 𝕜)} (hV : ∀ Y ∈ V, Yᴴ ∈ V) :
    ∃ X₁ ∈ V, X₁.IsHermitian ∧ ∃ Z : Matrix n n 𝕜, Z.IsHermitian ∧ X = X₁ + Z ∧
      ∀ W ∈ V, RCLike.re (Z * W).trace = 0 := by
  obtain ⟨X₀, hX₀, Z₀, hZ₀, hsum⟩ := V.exists_add_mem_mem_orthogonal X
  -- `Z₀ ⊥ V` gives `re (trace (Z₀ * W)) = 0` and `re (trace (Z₀ᴴ * W)) = 0` for `W ∈ V`.
  have horth (W : Matrix n n 𝕜) (hW : W ∈ V) : RCLike.re (Z₀ * W).trace = 0 := by
    have h := Submodule.inner_right_of_mem_orthogonal (hV W hW) hZ₀
    rwa [frobenius_real_inner_eq_re_inner, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_conjTranspose, trace_mul_comm] at h
  have horth' (W : Matrix n n 𝕜) (hW : W ∈ V) : RCLike.re (Z₀ᴴ * W).trace = 0 := by
    have h := Submodule.inner_left_of_mem_orthogonal hW hZ₀
    rwa [frobenius_real_inner_eq_re_inner, frobenius_inner_eq_trace_conjTranspose_mul] at h
  refine ⟨(1 / 2 : ℝ) • (X₀ + X₀ᴴ), V.smul_mem _ (V.add_mem hX₀ (hV _ hX₀)), ?_,
    (1 / 2 : ℝ) • (Z₀ + Z₀ᴴ), ?_, ?_, fun W hW ↦ ?_⟩
  · simp [IsHermitian, conjTranspose_smul, add_comm]
  · simp [IsHermitian, conjTranspose_smul, add_comm]
  · have hX' : X = (1 / 2 : ℝ) • (X + Xᴴ) := by
      rw [hX.eq, ← two_smul ℝ X, smul_smul]
      norm_num
    rw [hX', hsum, conjTranspose_add, ← smul_add]
    congr 1
    abel
  · simp [Matrix.smul_mul, add_mul, trace_smul, RCLike.smul_re, horth W hW, horth' W hW]

/-- A Hermitian matrix and a skew-Hermitian matrix are orthogonal for the real Frobenius inner
product. -/
theorem IsHermitian.frobenius_real_inner_eq_zero_of_conjTranspose_eq_neg {A W : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hW : Wᴴ = -W) : ⟪A, W⟫_ℝ = 0 := by
  rw [frobenius_real_inner_eq_re_inner, frobenius_inner_eq_trace_conjTranspose_mul, hA.eq]
  exact hA.re_trace_mul_eq_zero_of_conjTranspose_eq_neg hW

/-- Left multiplication by a unitary matrix preserves the Frobenius inner product. -/
@[simp↓]
theorem UnitaryGroup.frobenius_inner_mul_left [DecidableEq m]
    (U : Matrix.unitaryGroup m 𝕜) (X Y : Matrix m n 𝕜) :
    ⟪(U : Matrix m m 𝕜) * X, (U : Matrix m m 𝕜) * Y⟫_𝕜 = ⟪X, Y⟫_𝕜 := by
  have hU : (U : Matrix m m 𝕜)ᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using UnitaryGroup.star_mul_self U
  rw [← frobenius_inner_conjTranspose_mul_left, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Right multiplication by a unitary matrix preserves the Frobenius inner product. -/
@[simp↓]
theorem UnitaryGroup.frobenius_inner_mul_right [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) (X Y : Matrix m n 𝕜) :
    ⟪X * (U : Matrix n n 𝕜), Y * (U : Matrix n n 𝕜)⟫_𝕜 = ⟪X, Y⟫_𝕜 := by
  have hU : (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
  rw [← frobenius_inner_mul_conjTranspose_left, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- Left multiplication by a unitary matrix preserves the real Frobenius inner product. -/
@[simp↓]
theorem UnitaryGroup.frobenius_real_inner_mul_left [DecidableEq m]
    (U : Matrix.unitaryGroup m 𝕜) (X Y : Matrix m n 𝕜) :
    ⟪(U : Matrix m m 𝕜) * X, (U : Matrix m m 𝕜) * Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  simp only [frobenius_real_inner_eq_re_inner (𝕜 := 𝕜), UnitaryGroup.frobenius_inner_mul_left]

/-- Right multiplication by a unitary matrix preserves the real Frobenius inner product. -/
@[simp↓]
theorem UnitaryGroup.frobenius_real_inner_mul_right [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) (X Y : Matrix m n 𝕜) :
    ⟪X * (U : Matrix n n 𝕜), Y * (U : Matrix n n 𝕜)⟫_ℝ = ⟪X, Y⟫_ℝ := by
  simp only [frobenius_real_inner_eq_re_inner (𝕜 := 𝕜), UnitaryGroup.frobenius_inner_mul_right]

/-- Left multiplication by a unitary matrix preserves the Frobenius norm. -/
@[simp↓]
theorem UnitaryGroup.frobenius_norm_mul_left [DecidableEq m]
    (U : Matrix.unitaryGroup m 𝕜) (X : Matrix m n 𝕜) : ‖(U : Matrix m m 𝕜) * X‖ = ‖X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, UnitaryGroup.frobenius_real_inner_mul_left]

/-- Right multiplication by a unitary matrix preserves the Frobenius norm. -/
@[simp↓]
theorem UnitaryGroup.frobenius_norm_mul_right [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) (X : Matrix m n 𝕜) : ‖X * (U : Matrix n n 𝕜)‖ = ‖X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, UnitaryGroup.frobenius_real_inner_mul_right]

/-- Unitary conjugation preserves the Frobenius inner product. -/
@[simp↓]
theorem UnitaryGroup.frobenius_inner_conj [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) (X Y : Matrix n n 𝕜) :
    ⟪(U : Matrix n n 𝕜) * X * (U : Matrix n n 𝕜)ᴴ,
      (U : Matrix n n 𝕜) * Y * (U : Matrix n n 𝕜)ᴴ⟫_𝕜 = ⟪X, Y⟫_𝕜 := by
  simpa only [UnitaryGroup.inv_val, star_eq_conjTranspose, UnitaryGroup.frobenius_inner_mul_left]
    using UnitaryGroup.frobenius_inner_mul_right U⁻¹
      ((U : Matrix n n 𝕜) * X) ((U : Matrix n n 𝕜) * Y)

/-- Unitary conjugation preserves the real Frobenius inner product. -/
@[simp↓]
theorem UnitaryGroup.frobenius_real_inner_conj [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) (X Y : Matrix n n 𝕜) :
    ⟪(U : Matrix n n 𝕜) * X * (U : Matrix n n 𝕜)ᴴ,
      (U : Matrix n n 𝕜) * Y * (U : Matrix n n 𝕜)ᴴ⟫_ℝ = ⟪X, Y⟫_ℝ := by
  simp only [frobenius_real_inner_eq_re_inner (𝕜 := 𝕜), UnitaryGroup.frobenius_inner_conj]

/-- Unitary conjugation preserves the Frobenius norm. -/
@[simp↓]
theorem UnitaryGroup.frobenius_norm_conj [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) (X : Matrix n n 𝕜) :
    ‖(U : Matrix n n 𝕜) * X * (U : Matrix n n 𝕜)ᴴ‖ = ‖X‖ := by
  rw [← star_eq_conjTranspose, ← Unitary.coe_star, UnitaryGroup.frobenius_norm_mul_right,
    UnitaryGroup.frobenius_norm_mul_left]

/-- The Frobenius norm of the difference between `X` and its conjugate by a unitary `U` equals
the Frobenius norm of the commutator of `X` and `U`. -/
theorem UnitaryGroup.frobenius_norm_conj_sub_eq_norm_lie [DecidableEq n]
    (U : unitaryGroup n 𝕜) (X : Matrix n n 𝕜) :
    ‖(U : Matrix n n 𝕜) * X * (U : Matrix n n 𝕜)ᴴ - X‖ = ‖⁅X, (U : Matrix n n 𝕜)⁆‖ := by
  have hU : (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp U.property
  have heq : (U : Matrix n n 𝕜) * X * (U : Matrix n n 𝕜)ᴴ - X =
      ⁅(U : Matrix n n 𝕜), X⁆ * (U : Matrix n n 𝕜)ᴴ := by
    rw [Ring.lie_def, sub_mul, Matrix.mul_assoc X, hU, mul_one]
  rw [heq, ← star_eq_conjTranspose, ← UnitaryGroup.inv_val,
    UnitaryGroup.frobenius_norm_mul_right]
  simp only [Ring.lie_def, norm_sub_rev]

/-- The Frobenius inner product with a skew-Hermitian first argument is `-tr(XY)`. -/
theorem frobenius_inner_eq_neg_trace_mul_of_conjTranspose_eq_neg {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X) (Y : Matrix n n 𝕜) : ⟪X, Y⟫_𝕜 = -(X * Y).trace := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, hX, neg_mul, trace_neg]

/-- The real Frobenius inner product with a skew-Hermitian first argument is `-Re tr(XY)`. -/
theorem frobenius_real_inner_eq_neg_re_trace_mul_of_conjTranspose_eq_neg {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X) (Y : Matrix n n 𝕜) : ⟪X, Y⟫_ℝ = -RCLike.re (X * Y).trace := by
  rw [frobenius_real_inner_eq_re_inner,
    frobenius_inner_eq_neg_trace_mul_of_conjTranspose_eq_neg hX, map_neg]

/-- For a skew-Hermitian matrix `X`, `-tr(X²)` is its squared Frobenius norm in `𝕜`. -/
theorem neg_trace_mul_self_eq_frobenius_norm_sq_of_conjTranspose_eq_neg {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X) : -(X * X).trace = (‖X‖ : 𝕜) ^ 2 := by
  rw [← frobenius_inner_eq_neg_trace_mul_of_conjTranspose_eq_neg hX, inner_self_eq_norm_sq_to_K]

/-- On skew-Hermitian matrices the trace metric has the squared Frobenius norm as its quadratic
form, hence is positive definite. -/
theorem neg_re_trace_mul_self_eq_frobenius_norm_sq_of_conjTranspose_eq_neg {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X) : -RCLike.re (X * X).trace = ‖X‖ ^ 2 := by
  rw [← map_neg, neg_trace_mul_self_eq_frobenius_norm_sq_of_conjTranspose_eq_neg hX,
    RCLike.re_ofReal_pow]

/-- Commutation by `Xᴴ` is adjoint to commutation by `X` for the Frobenius inner product. -/
theorem frobenius_inner_lie_left (X Y Z : Matrix n n 𝕜) :
    ⟪⁅X, Y⁆, Z⟫_𝕜 = ⟪Y, ⁅Xᴴ, Z⁆⟫_𝕜 := by
  simp only [Ring.lie_def, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_sub, conjTranspose_mul, sub_mul, mul_sub, trace_sub, Matrix.mul_assoc]
  rw [← trace_mul_cycle' Yᴴ Z Xᴴ]

/-- Commutation by a skew-Hermitian matrix is skew-adjoint for the Frobenius inner product. -/
theorem frobenius_inner_lie_of_conjTranspose_eq_neg {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X) (Y Z : Matrix n n 𝕜) : ⟪⁅X, Y⁆, Z⟫_𝕜 = -⟪Y, ⁅X, Z⁆⟫_𝕜 := by
  rw [frobenius_inner_lie_left, hX, ← inner_neg_right]
  congr 1
  simp only [Ring.lie_def, neg_mul, mul_neg, neg_sub_neg, neg_sub]

/-- Commutation by a skew-Hermitian matrix is skew-adjoint for the real Frobenius inner
product. -/
theorem frobenius_real_inner_lie_of_conjTranspose_eq_neg {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X) (Y Z : Matrix n n 𝕜) : ⟪⁅X, Y⁆, Z⟫_ℝ = -⟪Y, ⁅X, Z⁆⟫_ℝ := by
  simp only [frobenius_real_inner_eq_re_inner (𝕜 := 𝕜),
    frobenius_inner_lie_of_conjTranspose_eq_neg hX, map_neg]

/-- The squared Frobenius norm of a complex matrix is the sum of its entrywise squared norms. -/
theorem frobenius_norm_sq_eq_sum_normSq (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (A i j) := by
  simpa only [Complex.normSq_eq_norm_sq] using A.frobenius_norm_sq_eq_sum_norm_sq

/-- Conjugation `A ↦ Uᴴ * A * U` by a unitary matrix `U` preserves the Frobenius norm. -/
@[simp↓]
theorem frobenius_norm_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A : Matrix ι ι 𝕜) (hU : U ∈ Matrix.unitaryGroup ι 𝕜) :
    ‖Uᴴ * A * U‖ = ‖A‖ := by
  simpa only [UnitaryGroup.inv_val, Subtype.coe_mk, star_eq_conjTranspose,
    conjTranspose_conjTranspose] using
    UnitaryGroup.frobenius_norm_conj (⟨U, hU⟩ : Matrix.unitaryGroup ι 𝕜)⁻¹ A

/-- Unitary conjugation preserves the squared Frobenius norm. -/
theorem frobenius_norm_sq_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A : Matrix ι ι 𝕜) (hU : U ∈ Matrix.unitaryGroup ι 𝕜) :
    ‖Uᴴ * A * U‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [frobenius_norm_conj_unitary U A hU]

/-- A unitary matrix has squared Frobenius norm `card ι`. -/
theorem frobenius_norm_sq_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι 𝕜) (hU : U ∈ Matrix.unitaryGroup ι 𝕜) :
    ‖U‖ ^ 2 = Fintype.card ι := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) U
  rw [frobenius_inner_eq_trace_conjTranspose_mul, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.mp hU, trace_one] at h
  exact_mod_cast h.symm

/-- A unitary matrix has Frobenius norm `√(card ι)`. -/
theorem frobenius_norm_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι 𝕜) (hU : U ∈ Matrix.unitaryGroup ι 𝕜) :
    ‖U‖ = √(Fintype.card ι) := by
  rw [← frobenius_norm_sq_of_mem_unitaryGroup U hU, Real.sqrt_sq (norm_nonneg U)]

/-- The squared Frobenius norm of the commutator of a diagonal matrix `diagonal d` with `A` is
the sum of the squared norms of its entries `d i * A i j - A i j * d j`. -/
theorem frobenius_norm_lie_diagonal_sq_eq_sum_norm_sq {K : Type*} [NonUnitalSeminormedRing K]
    [DecidableEq n] (d : n → K) (A : Matrix n n K) :
    ‖⁅diagonal d, A⁆‖ ^ 2 = ∑ i, ∑ j, ‖d i * A i j - A i j * d j‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_norm_sq, Ring.lie_def, Matrix.sub_apply, diagonal_mul,
    mul_diagonal]

/-- The squared Frobenius norm of the commutator of a diagonal matrix `diagonal d` with `A` is
the sum of `‖d i - d j‖ ^ 2 * ‖A i j‖ ^ 2`. -/
theorem frobenius_norm_lie_diagonal_sq {K : Type*} [NonUnitalSeminormedCommRing K]
    [NormMulClass K] [DecidableEq n] (d : n → K) (A : Matrix n n K) :
    ‖⁅diagonal d, A⁆‖ ^ 2 = ∑ i, ∑ j, ‖d i - d j‖ ^ 2 * ‖A i j‖ ^ 2 := by
  simp only [frobenius_norm_lie_diagonal_sq_eq_sum_norm_sq, mul_comm (A _ _), ← sub_mul,
    norm_mul, mul_pow]

/-- The squared Frobenius norm of the block of `A` on rows `p` and columns `q` is the sum of the
squared norms of the entries of `A` in these rows and columns. -/
theorem frobenius_norm_toBlock_sq_eq_sum_ite [SeminormedAddCommGroup E] (A : Matrix m n E)
    (p : m → Prop) (q : n → Prop) [DecidablePred p] [DecidablePred q] :
    ‖A.toBlock p q‖ ^ 2 = ∑ i, ∑ j, if p i ∧ q j then ‖A i j‖ ^ 2 else 0 := by
  rw [frobenius_norm_sq_eq_sum_norm_sq]
  -- Sums over the subtypes `{i // p i}` and `{j // q j}` as sums over all indices that vanish
  -- off `p` and `q`.
  refine (Finset.sum_congr_set {i | p i} _ _ (fun i hi ↦ ?_) fun i hi ↦ ?_).symm
  · exact Finset.sum_congr_set {j | q j} _ _ (fun j hj ↦ by simp [hi.out, hj.out])
      fun j hj ↦ by simp [hi.out, show ¬q j from hj]
  · simp [show ¬p i from hi]

/-- The squared Frobenius norm of the commutator of `A` with the coordinate projection onto the
indices satisfying `p` is the sum of the squared Frobenius norms of the two off-diagonal blocks
of `A`. -/
theorem frobenius_norm_lie_diagonal_ite_sq {K : Type*} [SeminormedRing K] [DecidableEq n]
    (A : Matrix n n K) (p : n → Prop) [DecidablePred p] :
    ‖⁅diagonal fun i ↦ if p i then (1 : K) else 0, A⁆‖ ^ 2 =
      ‖A.toBlock p fun i ↦ ¬p i‖ ^ 2 + ‖A.toBlock (fun i ↦ ¬p i) p‖ ^ 2 := by
  rw [frobenius_norm_lie_diagonal_sq_eq_sum_norm_sq, frobenius_norm_toBlock_sq_eq_sum_ite,
    frobenius_norm_toBlock_sq_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : p i <;> by_cases hj : p j <;> simp [hi, hj]

/-- The squared Frobenius norm of the commutator of `A` with the coordinate projection onto the
indices satisfying `p` is the sum of `‖A i j‖ ^ 2` over the pairs `(i, j)` separated by `p`. -/
theorem frobenius_norm_lie_diagonal_ite_sq_eq_sum_ite {K : Type*} [SeminormedRing K]
    [DecidableEq n] (A : Matrix n n K) (p : n → Prop) [DecidablePred p] :
    ‖⁅diagonal fun i ↦ if p i then (1 : K) else 0, A⁆‖ ^ 2 =
      ∑ i, ∑ j, if p i ↔ p j then 0 else ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_lie_diagonal_sq_eq_sum_norm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : p i <;> by_cases hj : p j <;> simp [hi, hj]

/-- The real part of the trace of the diagonal block on the rows `p` of the Gram matrix `A * Aᴴ`
is the sum of the squared Frobenius norms of the blocks of `A` on the rows `p` and the columns in
`q` and not in `q`. -/
theorem re_trace_toBlock_mul_conjTranspose_self (A : Matrix m n 𝕜) (p : m → Prop) (q : n → Prop)
    [DecidablePred p] [DecidablePred q] :
    RCLike.re ((A * Aᴴ).toBlock p p).trace =
      ‖A.toBlock p q‖ ^ 2 + ‖A.toBlock p fun j ↦ ¬q j‖ ^ 2 := by
  rw [toBlock_mul_eq_add p q p A Aᴴ]
  simp only [toBlock, ← conjTranspose_submatrix, trace_add, map_add,
    re_trace_mul_conjTranspose_self, ← frobenius_norm_sq_eq_sum_norm_sq]

/-- If transposing an entry across a coordinate cut preserves its norm, the squared Frobenius
norm of the commutator with the coordinate projection is twice the sum of squared entry norms
in the block with rows outside the cut and columns inside it. -/
theorem frobenius_norm_lie_diagonal_ite_sq_eq_two_mul_sum {K : Type*} [SeminormedRing K]
    [DecidableEq n] (A : Matrix n n K) (s : Finset n)
    (h : ∀ i ∈ s, ∀ j ∈ sᶜ, ‖A i j‖ = ‖A j i‖) :
    ‖⁅diagonal fun i ↦ if i ∈ s then (1 : K) else 0, A⁆‖ ^ 2 =
      2 * ∑ i ∈ s, ∑ j ∈ sᶜ, ‖A j i‖ ^ 2 := by
  rw [frobenius_norm_lie_diagonal_ite_sq]
  simp only [frobenius_norm_toBlock_sq_eq_sum_ite]
  rw [Finset.sum_comm (f := fun j i ↦ if j ∉ s ∧ i ∈ s then ‖A j i‖ ^ 2 else 0), two_mul]
  simp_rw [and_comm (a := _ ∉ s), ← Finset.mem_compl,
    Finset.sum_sum_ite_mem_and_mem]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦
    Finset.sum_congr rfl fun j hj ↦ by rw [h i hi j hj]

open scoped Matrix.Norms.Frobenius in
/-- Each entry of a real matrix is bounded in absolute value by the square root of the trace of
its Gram matrix `L * Lᵀ`. -/
theorem abs_apply_le_sqrt_trace_mul_transpose (L : Matrix m n ℝ) (i : m) (j : n) :
    |L i j| ≤ √(L * Lᵀ).trace := by
  rw [← Real.norm_eq_abs]
  refine (norm_apply_le_frobenius_norm L i j).trans (le_of_eq ?_)
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp [trace, Matrix.mul_apply, sq]

/-- Entrywise monotonicity of the Frobenius norm. -/
theorem frobenius_norm_le_of_norm_le [SeminormedAddCommGroup E] {A B : Matrix m n E}
    (h : ∀ i j, ‖A i j‖ ≤ ‖B i j‖) : ‖A‖ ≤ ‖B‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq_eq_sum_norm_sq,
    frobenius_norm_sq_eq_sum_norm_sq]
  gcongr
  exact h _ _

/-- A matrix bounded entrywise by `c |A| |B|` has Frobenius norm at most `c ‖A‖ ‖B‖`.
The constant need not be nonnegative when the matrix has no entries. -/
theorem frobenius_norm_le_of_abs_le_mul_map_abs {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p]
    {M : Matrix m p ℝ} {A : Matrix m n ℝ} {B : Matrix n p ℝ} {c : ℝ}
    (hc : Nonempty m → Nonempty p → 0 ≤ c)
    (h : ∀ i j, |M i j| ≤ c * (A.map abs * B.map abs) i j) : ‖M‖ ≤ c * ‖A‖ * ‖B‖ := by
  rcases isEmpty_or_nonempty m with hm | hm
  · rw [Subsingleton.elim M 0, Subsingleton.elim A 0, norm_zero, norm_zero, mul_zero, zero_mul]
  rcases isEmpty_or_nonempty p with hp | hp
  · rw [Subsingleton.elim M 0, Subsingleton.elim B 0, norm_zero, norm_zero, mul_zero]
  have hc := hc hm hp
  have hprod := Matrix.mul_apply_nonneg (A := A.map abs) (B := B.map abs)
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
  calc ‖M‖ ≤ ‖c • (A.map abs * B.map abs)‖ :=
        frobenius_norm_le_of_norm_le fun i j ↦ by
          rw [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_of_nonneg
            (mul_nonneg hc (hprod i j))]
          exact h i j
    _ = c * ‖A.map abs * B.map abs‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc]
    _ ≤ c * (‖A.map abs‖ * ‖B.map abs‖) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_mul _ _) hc
    _ = c * ‖A‖ * ‖B‖ := by
        rw [frobenius_norm_map_eq A _ norm_abs_eq_norm,
          frobenius_norm_map_eq B _ norm_abs_eq_norm,
          mul_assoc]

/-- A matrix `M` bounded entrywise by `γ |Rᵀ| |R|`, where the columns of `R` satisfy
`∑ₚ rₚⱼ² ≤ dⱼ`, has quadratic form `|wᵀ M w| ≤ γ n ∑ᵢ dᵢ wᵢ²`, with `n` the number of columns. -/
theorem abs_dotProduct_mulVec_le_of_abs_le_mul_map_abs {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι ι ℝ} {R : Matrix κ ι ℝ} {γ : ℝ} {d : ι → ℝ} (hγ : 0 ≤ γ)
    (hM : ∀ i j, |M i j| ≤ γ * (Rᵀ.map abs * R.map abs) i j)
    (hcol : ∀ j, ∑ p, R p j ^ 2 ≤ d j) (w : ι → ℝ) :
    |w ⬝ᵥ (M *ᵥ w)| ≤ γ * Fintype.card ι * ∑ i, d i * w i ^ 2 := by
  have hd (i : ι) : 0 ≤ d i := (Finset.sum_nonneg fun p _ ↦ sq_nonneg (R p i)).trans (hcol i)
  set S := ∑ i, d i * w i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)
  -- `|wᵀ M w| ≤ γ ∑ₚ (∑ᵢ |rₚᵢ| |wᵢ|)²`
  have h₁ : |w ⬝ᵥ (M *ᵥ w)| ≤ γ * ∑ p, (∑ i, |R p i| * |w i|) ^ 2 := by
    calc |w ⬝ᵥ (M *ᵥ w)| ≤ ∑ i, ∑ j, |w i| * (γ * ∑ p, |R p i| * |R p j|) * |w j| := by
          simp only [dotProduct, mulVec]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul]
          refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans
            ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have := hM i j
          simp only [Matrix.mul_apply, transpose_apply, map_apply] at this
          rw [abs_mul, ← mul_assoc]
          gcongr
      _ = γ * ∑ p, (∑ i, |R p i| * |w i|) ^ 2 := by
          simp only [sq, Finset.mul_sum, Finset.sum_mul]
          refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  -- Cauchy–Schwarz in each row: `(∑ᵢ |rₚᵢ| |wᵢ|)² ≤ (∑ᵢ rₚᵢ² / dᵢ) S`; a column with `dᵢ = 0`
  -- vanishes
  have h₂ (p : κ) : (∑ i, |R p i| * |w i|) ^ 2 ≤ (∑ i, R p i ^ 2 / d i) * S := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ ↦ div_nonneg (sq_nonneg _) (hd i))
      (fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)) fun i _ ↦ ?_
    rw [mul_pow, sq_abs, sq_abs]
    rcases (hd i).eq_or_lt with h0 | hpos
    · have hR : R p i ^ 2 ≤ 0 := h0 ▸
        (Finset.single_le_sum (fun q _ ↦ sq_nonneg (R q i)) (Finset.mem_univ p)).trans (hcol i)
      rw [← h0]
      nlinarith [sq_nonneg (R p i), sq_nonneg (w i)]
    · exact le_of_eq (by field_simp [hpos.ne'])
  -- the column bounds: `∑ₚ ∑ᵢ rₚᵢ² / dᵢ ≤ n`
  have h₃ : ∑ p, ∑ i, R p i ^ 2 / d i ≤ Fintype.card ι := by
    rw [Finset.sum_comm]
    calc ∑ i, ∑ p, R p i ^ 2 / d i ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [← Finset.sum_div]
          exact div_le_one_of_le₀ (hcol i) (hd i)
      _ = Fintype.card ι := by simp
  calc |w ⬝ᵥ (M *ᵥ w)| ≤ γ * ∑ p, (∑ i, |R p i| * |w i|) ^ 2 := h₁
    _ ≤ γ * ((∑ p, ∑ i, R p i ^ 2 / d i) * S) := by
        rw [Finset.sum_mul]
        gcongr with p
        exact h₂ p
    _ ≤ γ * (Fintype.card ι * S) := by gcongr
    _ = γ * Fintype.card ι * S := by ring

/-- The squared Frobenius norm is the sum of the squared Euclidean norms of the columns. -/
theorem frobenius_norm_sq_eq_sum_norm_col_sq [SeminormedAddCommGroup E] (A : Matrix m n E) :
    ‖A‖ ^ 2 = ∑ j, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_norm_sq, PiLp.norm_sq_eq_of_L2, col_apply]
  exact Finset.sum_comm

/-- Columnwise comparison of Frobenius norms: if every column of `A` has Euclidean norm at most
`c` times that of the same column of `B`, then `‖A‖ ≤ c * ‖B‖`. No sign condition on `c` is
needed: for `c < 0` the hypothesis forces `‖A‖ = ‖B‖ = 0`. -/
theorem frobenius_norm_le_of_forall_norm_col_le [SeminormedAddCommGroup E] {A B : Matrix m n E}
    {c : ℝ} (h : ∀ j, ‖WithLp.toLp 2 (A.col j)‖ ≤ c * ‖WithLp.toLp 2 (B.col j)‖) :
    ‖A‖ ≤ c * ‖B‖ := by
  rcases le_or_gt 0 c with hc | hc
  · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)), mul_pow,
      frobenius_norm_sq_eq_sum_norm_col_sq, frobenius_norm_sq_eq_sum_norm_col_sq, Finset.mul_sum]
    gcongr with j
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h j) 2
  · have hcol : ∀ j, ‖WithLp.toLp 2 (A.col j)‖ = 0 ∧ ‖WithLp.toLp 2 (B.col j)‖ = 0 := fun j ↦ by
      have := h j
      constructor <;> nlinarith [norm_nonneg (WithLp.toLp 2 (A.col j)),
        norm_nonneg (WithLp.toLp 2 (B.col j))]
    have hA : ‖A‖ ^ 2 = 0 := by simp [frobenius_norm_sq_eq_sum_norm_col_sq, hcol]
    have hB : ‖B‖ ^ 2 = 0 := by simp [frobenius_norm_sq_eq_sum_norm_col_sq, hcol]
    rw [pow_eq_zero_iff two_ne_zero] at hA hB
    simp [hA, hB]

/-- Zeroing out any subset of entries of a matrix does not increase its Frobenius norm. -/
theorem frobenius_norm_of_ite_le [SeminormedAddCommGroup E] (r : m → n → Prop) [DecidableRel r]
    (X : Matrix m n E) : ‖Matrix.of fun i j ↦ if r i j then X i j else 0‖ ≤ ‖X‖ :=
  frobenius_norm_le_of_norm_le fun i j ↦ by by_cases hij : r i j <;> simp [hij]

/-- Submultiplicativity of the Frobenius norm for rectangular matrices over any non-unital
seminormed ring. -/
theorem frobenius_norm_mul_le {K k : Type*} [Fintype k] [NonUnitalSeminormedRing K]
    (P : Matrix m k K) (Q : Matrix k n K) : ‖P * Q‖ ≤ ‖P‖ * ‖Q‖ := by
  have h_entry (i : m) (j : n) :
      ‖(P * Q) i j‖ ^ 2 ≤ (∑ r : k, ‖P i r‖ ^ 2) * ∑ r : k, ‖Q r j‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun r _ ↦ norm_mul_le _ _
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    frobenius_norm_sq_eq_sum_norm_sq]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h_entry i j) ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j r ↦ ‖Q r j‖ ^ 2), ← frobenius_norm_sq_eq_sum_norm_sq,
    ← frobenius_norm_sq_eq_sum_norm_sq]

/-- If left multiplication by each diagonal coefficient is norm nonincreasing, then the
Frobenius norm of `Cᴴ * diagonal d * C` is at most the squared Frobenius norm of `C`. -/
theorem frobenius_norm_conjTranspose_mul_diagonal_mul_self_le {K : Type*} [DecidableEq m]
    [NonUnitalSeminormedRing K] [StarAddMonoid K] [NormedStarGroup K]
    {d : m → K} (hd : ∀ i x, ‖d i * x‖ ≤ ‖x‖) (C : Matrix m n K) :
    ‖Cᴴ * Matrix.diagonal d * C‖ ≤ ‖C‖ ^ 2 := by
  have h_diag : ‖Matrix.diagonal d * C‖ ≤ ‖C‖ :=
    frobenius_norm_le_of_norm_le fun i j ↦ by
      simpa only [diagonal_mul] using hd i (C i j)
  rw [Matrix.mul_assoc]
  exact (frobenius_norm_mul_le _ _).trans <| by
    rw [frobenius_norm_conjTranspose, sq]
    gcongr

/-- **Pythagoras for the Frobenius norm**: a star projection `P` splits a matrix `X` into the
orthogonal parts `P * X` and `X - P * X`. -/
theorem _root_.IsStarProjection.frobenius_norm_sq_eq_add {P : Matrix m m 𝕜}
    (hP : IsStarProjection P) (X : Matrix m n 𝕜) :
    ‖X‖ ^ 2 = ‖P * X‖ ^ 2 + ‖X - P * X‖ ^ 2 := by
  have hP' : Pᴴ = P := hP.isSelfAdjoint
  have h : (P * X)ᴴ * (P * X) + (X - P * X)ᴴ * (X - P * X) = Xᴴ * X := by
    simp only [conjTranspose_sub, conjTranspose_mul, hP', Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P X, hP.isIdempotentElem.eq]
    abel
  rw [← re_trace_conjTranspose_mul_self, ← re_trace_conjTranspose_mul_self,
    ← re_trace_conjTranspose_mul_self, ← map_add, ← trace_add, h]

/-- For a star projection `P`, the squared Frobenius distance from `X` to its projection is
`‖X - P X‖² = Re tr (X Xᴴ) - Re tr (P X Xᴴ)`. -/
theorem _root_.IsStarProjection.frobenius_norm_sub_mul_sq {P : Matrix m m 𝕜}
    (hP : IsStarProjection P) (X : Matrix m n 𝕜) :
    ‖X - P * X‖ ^ 2 = RCLike.re (X * Xᴴ).trace - RCLike.re (P * (X * Xᴴ)).trace := by
  have hP' : Pᴴ = P := hP.isSelfAdjoint
  have hX : ‖X‖ ^ 2 = RCLike.re (X * Xᴴ).trace := by
    rw [← re_trace_conjTranspose_mul_self, trace_mul_comm]
  have hPX : ‖P * X‖ ^ 2 = RCLike.re (P * (X * Xᴴ)).trace := by
    rw [← re_trace_conjTranspose_mul_self, conjTranspose_mul, hP', Matrix.mul_assoc,
      ← Matrix.mul_assoc P P X, hP.isIdempotentElem.eq, trace_mul_comm, Matrix.mul_assoc]
  linarith [hP.frobenius_norm_sq_eq_add X]

/-- Left multiplication by a star projection does not increase the Frobenius norm. -/
theorem _root_.IsStarProjection.frobenius_norm_mul_le_left {P : Matrix m m 𝕜}
    (hP : IsStarProjection P) (X : Matrix m n 𝕜) : ‖P * X‖ ≤ ‖X‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hP.frobenius_norm_sq_eq_add X]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Right multiplication by a star projection does not increase the Frobenius norm. -/
theorem _root_.IsStarProjection.frobenius_norm_mul_le_right {P : Matrix n n 𝕜}
    (hP : IsStarProjection P) (X : Matrix m n 𝕜) : ‖X * P‖ ≤ ‖X‖ := by
  have hP' : Pᴴ = P := hP.isSelfAdjoint
  calc ‖X * P‖ = ‖(X * P)ᴴ‖ := (frobenius_norm_conjTranspose (X * P)).symm
    _ = ‖P * Xᴴ‖ := by rw [conjTranspose_mul, hP']
    _ ≤ ‖Xᴴ‖ := hP.frobenius_norm_mul_le_left Xᴴ
    _ = ‖X‖ := frobenius_norm_conjTranspose X

/-- For a star projection `P`, the squared Frobenius distance from `A` to `P * B` is at most the
squared distance from `A` to `P * A` plus the squared distance from `A` to `B`. -/
theorem _root_.IsStarProjection.frobenius_norm_sub_mul_sq_le {P : Matrix m m 𝕜}
    (hP : IsStarProjection P) (A B : Matrix m n 𝕜) :
    ‖A - P * B‖ ^ 2 ≤ ‖A - P * A‖ ^ 2 + ‖A - B‖ ^ 2 := by
  have h1 : P * (A - P * B) = P * (A - B) := by
    rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, hP.isIdempotentElem.eq]
  have h2 : A - P * B - P * (A - B) = A - P * A := by
    rw [Matrix.mul_sub]
    abel
  rw [hP.frobenius_norm_sq_eq_add (A - P * B), h1, h2, add_comm]
  gcongr
  exact hP.frobenius_norm_mul_le_left _

/-- For a star projection `P`, the off-diagonal block `P * A * (1 - P)` has Frobenius norm at
most `‖⁅P, A⁆‖`. -/
theorem frobenius_norm_mul_one_sub_le_norm_lie [DecidableEq n] (P A : Matrix n n 𝕜)
    (hP : IsStarProjection P) :
    ‖P * A * (1 - P)‖ ≤ ‖⁅P, A⁆‖ := by
  have h : P * ⁅P, A⁆ = P * A * (1 - P) := by
    simp only [Ring.lie_def, mul_sub, mul_one, ← Matrix.mul_assoc, hP.isIdempotentElem.eq]
  rw [← h]
  exact hP.frobenius_norm_mul_le_left _

/-- For star projections `P` and `Q`, the off-diagonal blocks `Q * A * (1 - Q)` and
`P * A * (1 - P)` differ by at most `2 ‖Q - P‖ ‖A‖` in the Frobenius norm. -/
theorem frobenius_norm_mul_one_sub_sub_le [DecidableEq n] (P Q A : Matrix n n 𝕜)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ‖Q * A * (1 - Q) - P * A * (1 - P)‖ ≤ 2 * ‖Q - P‖ * ‖A‖ := by
  have h : Q * A * (1 - Q) - P * A * (1 - P) = (Q - P) * (A * (1 - Q)) + (P * A) * (P - Q) := by
    noncomm_ring
  rw [h]
  calc
    _ ≤ ‖(Q - P) * (A * (1 - Q))‖ + ‖(P * A) * (P - Q)‖ := norm_add_le _ _
    _ ≤ ‖Q - P‖ * ‖A * (1 - Q)‖ + ‖P * A‖ * ‖P - Q‖ := by
      gcongr <;> apply frobenius_norm_mul
    _ ≤ ‖Q - P‖ * ‖A‖ + ‖A‖ * ‖P - Q‖ := by
      gcongr
      · exact hQ.one_sub.frobenius_norm_mul_le_right A
      · exact hP.frobenius_norm_mul_le_left A
    _ = _ := by rw [norm_sub_rev P Q]; ring

/-- For a star projection `Q` and the reflection `U = 2 Q - 1`, the part `½ (A - U A U)` of `A`
that crosses `Q` is `-[Q, A] U`, so its Frobenius norm is that of the commutator `[Q, A]`. -/
theorem _root_.IsStarProjection.frobenius_norm_half_smul_sub_conj_eq_norm_lie [DecidableEq n]
    {Q : Matrix n n 𝕜} (hQ : IsStarProjection Q) (A : Matrix n n 𝕜) :
    ‖(2⁻¹ : 𝕜) • (A - (2 * Q - 1) * A * (2 * Q - 1))‖ = ‖⁅Q, A⁆‖ := by
  let U : unitaryGroup n 𝕜 := ⟨2 * Q - 1, hQ.two_mul_sub_one_mem_unitary⟩
  have hUh : (U : Matrix n n 𝕜)ᴴ = (U : Matrix n n 𝕜) :=
    (star_eq_conjTranspose (U : Matrix n n 𝕜)).symm.trans
      hQ.isSelfAdjoint.two_mul_sub_one.star_eq
  have hlie : ⁅A, (U : Matrix n n 𝕜)⁆ = (-2 : 𝕜) • ⁅Q, A⁆ := by
    rw [Ring.lie_def, Ring.lie_def, neg_smul, two_smul]
    simp only [U]
    noncomm_ring
  rw [norm_smul, norm_inv, RCLike.norm_ofNat, norm_sub_rev,
    show (2 * Q - 1) * A * (2 * Q - 1) - A = (U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ - A by
      rw [hUh],
    UnitaryGroup.frobenius_norm_conj_sub_eq_norm_lie U A, hlie, norm_smul, norm_neg,
    RCLike.norm_ofNat]
  ring

/-- The commutator `⁅A, B⁆` has Frobenius norm at most `2 ‖A‖ ‖B‖`. -/
theorem frobenius_norm_lie_le {K : Type*} [NonUnitalSeminormedRing K] (A B : Matrix n n K) :
    ‖⁅A, B⁆‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [Ring.lie_def]
  calc
    _ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ :=
      add_le_add (frobenius_norm_mul_le _ _) (frobenius_norm_mul_le _ _)
    _ = _ := by ring

/-- The trace of a product is bounded by the product of the Frobenius norms of the factors, over
any seminormed ring: the triangle inequality followed by the Cauchy–Schwarz inequality. -/
theorem norm_trace_mul_le_frobenius_norm_mul {R : Type*} [NonUnitalSeminormedRing R]
    (A : Matrix m n R) (B : Matrix n m R) : ‖(A * B).trace‖ ≤ ‖A‖ * ‖B‖ := by
  have hA : ‖A‖ = √(∑ i, ∑ j, ‖A i j‖ ^ 2) := by
    rw [← frobenius_norm_sq_eq_sum_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hB : ‖B‖ = √(∑ i, ∑ j, ‖B j i‖ ^ 2) := by
    rw [Finset.sum_comm, ← frobenius_norm_sq_eq_sum_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  calc ‖(A * B).trace‖ ≤ ∑ i, ∑ j, ‖A i j‖ * ‖B j i‖ := by
        simp only [trace, diag]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _))
    _ ≤ ‖A‖ * ‖B‖ := by
        rw [hA, hB]
        simpa only [Finset.univ_product_univ, Fintype.sum_prod_type] using
          Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ ×ˢ Finset.univ)
            (fun p : m × n ↦ ‖A p.1 p.2‖) (fun p ↦ ‖B p.2 p.1‖)

/-- The trace of a product is bounded by the product of the Frobenius norms of the factors, with
these norms written as square sums. The statement involves no norm on matrices, so it can be used
together with the operator norm. -/
theorem norm_trace_mul_le_sqrt_mul_sqrt {R : Type*} [NonUnitalSeminormedRing R]
    (A : Matrix m n R) (B : Matrix n m R) :
    ‖(A * B).trace‖ ≤ √(∑ i, ∑ j, ‖A i j‖ ^ 2) * √(∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  simpa only [← frobenius_norm_sq_eq_sum_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
    norm_trace_mul_le_frobenius_norm_mul A B

/-- The trace of the product of a matrix `A` and a unitary conjugate of a matrix `B` is bounded by
the product of the Frobenius norms of `A` and `B`. -/
theorem UnitaryGroup.norm_trace_mul_conj_le_frobenius_norm_mul [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) (A B : Matrix n n 𝕜) :
    ‖(A * ((U : Matrix n n 𝕜) * B * (U : Matrix n n 𝕜)ᴴ)).trace‖ ≤ ‖A‖ * ‖B‖ :=
  (norm_trace_mul_le_frobenius_norm_mul _ _).trans_eq (by rw [UnitaryGroup.frobenius_norm_conj])

/-- The trace of a product of at least two square matrices is bounded by the product of the
Frobenius norms of the factors, over any seminormed ring. For a single matrix this fails: the real
`n × n` identity matrix has trace `n` and Frobenius norm `√n`. -/
theorem norm_trace_list_prod_le_prod_frobenius_norm {R : Type*} [SeminormedRing R] [DecidableEq n]
    {l : List (Matrix n n R)} (hl : 2 ≤ l.length) : ‖l.prod.trace‖ ≤ (l.map norm).prod := by
  let : SeminormedRing (Matrix n n R) :=
    { frobeniusSeminormedAddCommGroup, Matrix.instRing with norm_mul_le := frobenius_norm_mul_le }
  match l with
  | [] | [_] => simp at hl
  | A :: B :: l =>
    rw [List.prod_cons, List.map_cons, List.prod_cons (a := ‖A‖)]
    exact (norm_trace_mul_le_frobenius_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (List.norm_prod_le' (List.cons_ne_nil B l)) (norm_nonneg A))

end Matrix

namespace TauCeti

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

variable (𝕜 m n : Type*) [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The real bilinear form `(X, Y) ↦ Re tr(X Yᴴ)` on `m × n` matrices over `𝕜`. -/
def reTraceForm : LinearMap.BilinForm ℝ (Matrix m n 𝕜) :=
  LinearMap.mk₂ ℝ (fun X Y ↦ RCLike.re (X * Yᴴ).trace)
    (fun X X' Y ↦ by rw [Matrix.add_mul, trace_add, map_add])
    (fun r X Y ↦ by rw [Matrix.smul_mul, trace_smul, RCLike.smul_re, smul_eq_mul])
    (fun X Y Y' ↦ by rw [conjTranspose_add, Matrix.mul_add, trace_add, map_add])
    (fun r X Y ↦ by
      rw [conjTranspose_smul, star_trivial, Matrix.mul_smul, trace_smul, RCLike.smul_re,
        smul_eq_mul])

variable {𝕜 m n}

/-- The value of `reTraceForm`. -/
@[simp]
theorem reTraceForm_apply (X Y : Matrix m n 𝕜) :
    reTraceForm 𝕜 m n X Y = RCLike.re (X * Yᴴ).trace :=
  (rfl)

/-- The bundled real trace pairing agrees with the real Frobenius inner product. -/
theorem reTraceForm_eq_frobenius_real_inner (X Y : Matrix m n 𝕜) :
    reTraceForm 𝕜 m n X Y = ⟪X, Y⟫_ℝ := by
  rw [reTraceForm_apply, real_inner_comm, frobenius_real_inner_eq_re_inner,
    frobenius_inner_eq_trace_conjTranspose_mul, trace_mul_comm]

/-- `Re tr(X Yᴴ)` in matrix entries: `∑ i, ∑ j, Re (conj (X i j) * Y i j)`. -/
theorem reTraceForm_eq_sum (X Y : Matrix m n 𝕜) :
    reTraceForm 𝕜 m n X Y = ∑ i, ∑ j, RCLike.re (conj (X i j) * Y i j) := by
  rw [reTraceForm_eq_frobenius_real_inner, frobenius_real_inner_eq_re_inner,
    frobenius_inner_eq_sum_conj_mul]
  simp only [map_sum]

variable (𝕜 m n) in
/-- `Re tr(X Yᴴ)` is symmetric in `X` and `Y`. -/
theorem isSymm_reTraceForm : (reTraceForm 𝕜 m n).IsSymm := by
  refine ⟨fun X Y ↦ ?_⟩
  rw [reTraceForm_apply, reTraceForm_apply, ← RCLike.conj_re, starRingEnd_apply,
    ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

variable (𝕜 m n) in
/-- `Re tr(X Xᴴ)` is positive for `X ≠ 0`. -/
theorem posDef_reTraceForm : (reTraceForm 𝕜 m n).toQuadraticMap.PosDef := by
  intro X hX
  rw [LinearMap.BilinMap.toQuadraticMap_apply, reTraceForm_apply,
    re_trace_mul_conjTranspose_self]
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    exact hX (Matrix.ext h)
  exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ by positivity)
      ⟨j, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hij) 2⟩⟩

/-- `Re tr(X Yᴴ)` is positive definite on every real subspace of matrices. -/
theorem posDef_reTraceForm_restrict (t : Submodule ℝ (Matrix m n 𝕜)) :
    ((reTraceForm 𝕜 m n).restrict t).toQuadraticMap.PosDef := fun X hX ↦
  posDef_reTraceForm 𝕜 m n X (Submodule.coe_eq_zero.not.mpr hX)

/-- Unitary conjugation preserves `Re tr(X Yᴴ)`. -/
@[simp↓]
theorem reTraceForm_unitary_conj [DecidableEq n] (U : unitaryGroup n 𝕜) (X Y : Matrix n n 𝕜) :
    reTraceForm 𝕜 n n ((U : Matrix n n 𝕜) * X * (U : Matrix n n 𝕜)ᴴ)
      ((U : Matrix n n 𝕜) * Y * (U : Matrix n n 𝕜)ᴴ) = reTraceForm 𝕜 n n X Y := by
  simp only [reTraceForm_eq_frobenius_real_inner, UnitaryGroup.frobenius_real_inner_conj]

/-- For a skew-Hermitian matrix `Y` and any square matrix `N`, the pairing `Re tr(X Yᴴ)` of the
skew-Hermitian part of `N` with `Y` is `-Re tr(Y N)`. -/
theorem reTraceForm_skewAdjointPart_of_conjTranspose_eq_neg {Y : Matrix n n 𝕜} (hY : Yᴴ = -Y)
    (N : Matrix n n 𝕜) :
    reTraceForm 𝕜 n n (skewAdjointPart ℝ N : Matrix n n 𝕜) Y = -RCLike.re (Y * N).trace := by
  -- `Re tr(Nᴴ Y) = Re tr((Nᴴ Y)ᴴ) = -Re tr(Y N)`.
  have htr : RCLike.re (star N * Y).trace = -RCLike.re (Y * N).trace := by
    rw [← RCLike.conj_re, starRingEnd_apply, ← trace_conjTranspose]
    simp [hY, star_eq_conjTranspose]
  simp [skewAdjointPart_apply_coe, hY, htr, trace_mul_comm N]
  ring

end TauCeti

namespace Matrix

open scoped ComplexOrder Matrix.Norms.Frobenius

/-- If `Aᴴ * A - Bᴴ * B` is positive semidefinite, then `‖B * X‖ ≤ ‖A * X‖` in Frobenius norm for
any rectangular matrix `X`. -/
theorem frobenius_norm_mul_le_norm_mul_of_posSemidef_conjTranspose_mul_self_sub
    {p q n m 𝕜 : Type*} [Fintype p] [Fintype q] [Fintype n] [Fintype m] [RCLike 𝕜]
    (X : Matrix n m 𝕜) {A : Matrix p n 𝕜} {B : Matrix q n 𝕜}
    (hAB : (Aᴴ * A - Bᴴ * B).PosSemidef) :
    ‖B * X‖ ≤ ‖A * X‖ := by
  have h_pos : (Xᴴ * (Aᴴ * A - Bᴴ * B) * X).PosSemidef := hAB.conjTranspose_mul_mul_same X
  have h_diff : Xᴴ * (Aᴴ * A - Bᴴ * B) * X = (A * X)ᴴ * (A * X) - (B * X)ᴴ * (B * X) := by
    simp only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have h_trace : 0 ≤ ‖A * X‖ ^ 2 - ‖B * X‖ ^ 2 := by
    simpa only [h_diff, trace_sub, map_sub, re_trace_conjTranspose_mul_self] using
      (RCLike.nonneg_iff.mp h_pos.trace_nonneg).1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp h_trace)

/-- A positive-semidefinite matrix `z` over an `RCLike` field is at least as close to `1` as
`z * z` in Frobenius norm: `‖z - 1‖ ≤ ‖z * z - 1‖`. Thus Frobenius closeness to the identity
passes to the positive-semidefinite square root with the same bound. -/
theorem PosSemidef.frobenius_norm_sub_one_le_norm_mul_self_sub_one {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {z : Matrix n n 𝕜} (hz : z.PosSemidef) :
    ‖z - 1‖ ≤ ‖z * z - 1‖ := by
  have h_gram : (1 + z)ᴴ * (1 + z) - (1 : Matrix n n 𝕜)ᴴ * 1 = zᴴ * z + (z + zᴴ) := by
    simp only [conjTranspose_add, conjTranspose_one]
    noncomm_ring
  have hAB : ((1 + z)ᴴ * (1 + z) - (1 : Matrix n n 𝕜)ᴴ * 1).PosSemidef := by
    rw [h_gram]
    exact (posSemidef_conjTranspose_mul_self z).add (hz.add hz.conjTranspose)
  rw [mul_self_sub_one z, add_comm z 1]
  simpa only [Matrix.one_mul] using
    (z - 1).frobenius_norm_mul_le_norm_mul_of_posSemidef_conjTranspose_mul_self_sub hAB

section MulCLM

variable (𝕜 : Type*) {R l m n : Type*} [NontriviallyNormedField 𝕜] [SeminormedRing R]
  [NormedAlgebra 𝕜 R] [Fintype l] [Fintype m] [Fintype n]

/-- Matrix multiplication as a continuous bilinear map under the Frobenius norm. -/
def frobeniusMulCLM : Matrix l m R →L[𝕜] Matrix m n R →L[𝕜] Matrix l n R :=
  (mulLinearMap 𝕜).mkContinuous₂ 1 fun A B ↦ by
    rw [one_mul]
    exact frobenius_norm_mul_le A B

/-- The value of `Matrix.frobeniusMulCLM`. -/
@[simp]
theorem frobeniusMulCLM_apply (A : Matrix l m R) (B : Matrix m n R) :
    frobeniusMulCLM 𝕜 A B = A * B :=
  (rfl)

/-- Right multiplication by `X` as a continuous linear map under the Frobenius norm. -/
def frobeniusMulRightCLM (X : Matrix m n R) : Matrix l m R →L[𝕜] Matrix l n R :=
  ContinuousLinearMap.flipₗᵢ' _ _ _ _ _ (frobeniusMulCLM 𝕜) X

/-- The value of `Matrix.frobeniusMulRightCLM`. -/
@[simp]
theorem frobeniusMulRightCLM_apply (X : Matrix m n R) (A : Matrix l m R) :
    frobeniusMulRightCLM 𝕜 X A = A * X :=
  frobeniusMulCLM_apply 𝕜 A X

end MulCLM

end Matrix
