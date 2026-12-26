/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor.Basic
import Mathlib.Algebra.Order.Star.Rat
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# The Gram matrix of a Weyl module

Let `R` be a commutative ring, `μ` a Young diagram, and `n ≥ μ.colLen 0`. The Weyl module is
`R ^ BoundedSSYT N μ`, dual to the standard bideterminant basis of the dual Weyl module, and a
matrix acts on it through its Schur matrix (`TauCeti.DualWeylModule.schurMatrix`). This file puts
an integral, symmetric and contravariant form on the Weyl module, built from the tensor embedding
`ι = TauCeti.DualWeylModule.tensorEmbedding R N μ`; it is positive definite over the commutative
star rings with a translation-invariant partial order in which `0 < star x * x` for `x ≠ 0`.

**The Gram matrix.** The **Weyl kernel** `K(x, y)` of two `N × n` matrices is the product over the
columns `j` of `μ` of the leading `μ.colLen j` minors of `yᵀ * x`. By the Cauchy–Binet formula it
is `∑ S, Π_S(x) * Π_S(y)`, the sum over the column-strict fillings `S` of `μ` of the products of
the values of their bideterminants; expanding each `Π_S` in the standard basis gives
`K(x, y) = ev_x ⬝ᵥ (G *ᵥ ev_y)` for the **Gram matrix** `G = ιᵀ * ι`
(`TauCeti.DualWeylModule.gramMatrix R N μ`), `ev_x` the values of the standard bideterminants at
`x` (`TauCeti.DualWeylModule.evalVector`). Over an infinite integral domain, `ℤ` for instance,
`G` is the only matrix with this property. It is symmetric, and positive definite over `ℤ`, `ℚ`,
`ℝ` and `ℂ`: indeed over every commutative star ring with a translation-invariant partial order in
which `0 < star x * x` for every nonzero `x`.

**Contravariance.** The Gram matrix defines the symmetric bilinear pairing
`⟨v, w⟩ = v ⬝ᵥ (G *ᵥ w)` on the Weyl module; over `ℂ` this is the bilinear form, not the
positive definite Hermitian form `star v ⬝ᵥ (G *ᵥ w)`. For this pairing the action of a matrix `g`
and that of its transpose `gᵀ` are adjoint, `⟨v, S(g) *ᵥ w⟩ = ⟨S(gᵀ) *ᵥ v, w⟩`, that is
`G * S(g) = S(gᵀ)ᵀ * G`, for rectangular `g` too.

## Main definitions

* `TauCeti.DualWeylModule.weylKernel μ hμ x y`: the Weyl kernel.
* `TauCeti.DualWeylModule.gramMatrix R N μ`: the Gram matrix `ιᵀ * ι`.

## Main results

* `TauCeti.DualWeylModule.weylKernel_eq_sum`: the Cauchy–Binet expansion of the Weyl kernel.
* `TauCeti.DualWeylModule.weylKernel_eq_mul_of_rowLen_eq_add`: the Weyl kernel is multiplicative
  under row-wise addition of Young diagrams.
* `TauCeti.DualWeylModule.weylKernel_map`: the Weyl kernel commutes with base change.
* `TauCeti.DualWeylModule.weylKernel_eq_dotProduct_gramMatrix_mulVec` and
  `TauCeti.DualWeylModule.gramMatrix_eq_iff`: the Gram matrix expands the Weyl kernel and is the
  only matrix that expands the Weyl kernel over an infinite integral domain.
* `TauCeti.DualWeylModule.star_evalVector_dotProduct_gramMatrix_mulVec_eq_weylKernel`: over a
  commutative star ring, the star-Gram pairing of `ev_x` and `ev_y` is the Weyl kernel
  `K(conj x, y)`.
* `TauCeti.DualWeylModule.gramMatrix_map`: the Gram matrix is integral.
* `TauCeti.DualWeylModule.isSymm_gramMatrix` and `TauCeti.DualWeylModule.transpose_gramMatrix`:
  the Gram matrix is symmetric.
* `TauCeti.DualWeylModule.posSemidef_gramMatrix`: the Gram matrix is positive semidefinite over
  every commutative star-ordered ring (in particular over `ℝ` and `ℂ`).
* `TauCeti.DualWeylModule.posDef_gramMatrix`: the Gram matrix is positive definite over every
  commutative star ring with a translation-invariant partial order in which `0 < star x * x` for
  every nonzero `x`, for instance `ℤ`, `ℚ`, `ℝ` and `ℂ`.
* `TauCeti.DualWeylModule.star_dotProduct_gramMatrix_mulVec_eq_sum_normSq`: over `ℂ`, the Gram
  pairing `star w ⬝ᵥ G *ᵥ w` equals `∑ k, Complex.normSq ((ι *ᵥ w) k)`.
* `TauCeti.DualWeylModule.gramMatrix_mul_schurMatrix`: `G * S(g) = S(gᵀ)ᵀ * G`.
* `TauCeti.DualWeylModule.conjTranspose_schurMatrix_mul_gramMatrix_mul_schurMatrix` and
  `TauCeti.DualWeylModule.star_dotProduct_gramMatrix_mulVec_schurMatrix_mulVec`: star-adjoint
  formula `S(w)ᴴ * G * S(z) = G * S(wᴴ * z)` and star-Gram norm preservation when `ιᴴ * ι = 1`.
* `TauCeti.DualWeylModule.weylKernel_eq_det_pow_mul` and
  `TauCeti.DualWeylModule.gramMatrix_eq_submatrix`: full columns of height `N` split off from
  the Weyl kernel as `det (yᵀ * x) ^ d` and reindex the Gram matrix via `fullColumnsEquiv`.
* `TauCeti.DualWeylModule.det_gramMatrix_eq_intCast`,
  `TauCeti.DualWeylModule.det_gramMatrix_ne_zero`, and
  `TauCeti.DualWeylModule.det_gramMatrix_mem_nonZeroDivisors`: `det G` is the cast of the integer
  Gram determinant, is nonzero in characteristic zero, and is a non-zero-divisor over every
  torsion-free commutative ring.
* `TauCeti.DualWeylModule.gramMatrix_apply_highestWeight`,
  `TauCeti.DualWeylModule.gramMatrix_highestWeight_apply`,
  `TauCeti.DualWeylModule.col_gramMatrix_highestWeight`, and
  `TauCeti.DualWeylModule.row_gramMatrix_highestWeight`: the highest-weight column and row of the
  Weyl Gram matrix are the standard basis vector `Pi.single (BoundedSSYT.highestWeight μ hN) 1`.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003): the contravariant form on Weyl modules.

The construction of the Gram matrix as `ιᵀ * ι` through the Cauchy–Binet expansion of the kernel,
and the derivation of its properties from it, follow the route of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), which proves
these statements in `src/Lib/GLn/SchurModule/WeylKernel.lean` (`New.weylKernel`, `New.weylGram`,
`New.fillingMatrix_transpose_mul_self`, `New.weylGramOver_posDef`, `New.weylGramOver_mul_schur`),
where it is set up for the semi-invariants of a Borel subgroup and a basis that is not identified
with the semistandard tableaux.
-/

public section

open MvPolynomial Matrix Finset Set.powersetCard

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R] {N N' n : ℕ} {μ : YoungDiagram}

/-! ### The Weyl kernel -/

variable (μ) in
/-- The **Weyl kernel** of two `N × n` matrices `x` and `y`, `n ≥ μ.colLen 0`: the product over the
columns `j` of `μ` of the leading `μ.colLen j` minors of the `n × n` matrix `yᵀ * x`. -/
noncomputable def weylKernel (hμ : μ.colLen 0 ≤ n) (x y : Matrix (Fin N) (Fin n) R) : R :=
  ∏ j : Fin (μ.rowLen 0), ((yᵀ * x).submatrix
    (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))
    (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))).det

theorem weylKernel_def (hμ : μ.colLen 0 ≤ n) (x y : Matrix (Fin N) (Fin n) R) :
    weylKernel μ hμ x y = ∏ j : Fin (μ.rowLen 0), ((yᵀ * x).submatrix
      (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))
      (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))).det :=
  (rfl)

/-- **Base change.** The Weyl kernel commutes with every homomorphism of commutative rings
`φ : R → S`, applied entrywise to both matrices. -/
theorem weylKernel_map {S : Type*} [CommRing S] (φ : R →+* S) (hμ : μ.colLen 0 ≤ n)
    (x y : Matrix (Fin N) (Fin n) R) :
    weylKernel μ hμ (x.map φ) (y.map φ) = φ (weylKernel μ hμ x y) := by
  simp only [weylKernel_def, map_prod, RingHom.map_det, RingHom.mapMatrix_apply, ← transpose_map,
    ← Matrix.map_mul, submatrix_map]

/-- **The Cauchy–Binet expansion of the Weyl kernel**: `K(x, y) = ∑ S, Π_S(x) * Π_S(y)`, the sum
over the column-strict fillings of `μ`. -/
theorem weylKernel_eq_sum (hμ : μ.colLen 0 ≤ n) (x y : Matrix (Fin N) (Fin n) R) :
    weylKernel μ hμ x y = ∑ S : ColumnStrictFilling N μ,
      eval (fun p ↦ x p.1 p.2) (bideterminant R μ hμ S.filling) *
        eval (fun p ↦ y p.1 p.2) (bideterminant R μ hμ S.filling) := by
  have hj (j : Fin (μ.rowLen 0)) : ((yᵀ * x).submatrix
      (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))
      (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))).det =
      ∑ T : Set.powersetCard (Fin N) (μ.colLen j),
        (x.submatrix (ofFinEmbEquiv.symm T)
          (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))).det *
        (y.submatrix (ofFinEmbEquiv.symm T)
          (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))).det := by
    rw [det_submatrix_mul_eq_sum]
    exact Finset.sum_congr rfl fun T _ ↦ by rw [← transpose_submatrix, det_transpose, mul_comm]
  simp only [weylKernel_def, hj, prod_univ_sum, Fintype.piFinset_univ,
    eval_bideterminant_filling, prod_mul_distrib]

/-- **Multiplicativity of the Weyl kernel.** If `ν` is the row-wise sum of `μ` and `μ'`, then
`weylKernel ν hν x y = weylKernel μ hμ x y * weylKernel μ' hμ' x y`. -/
theorem weylKernel_eq_mul_of_rowLen_eq_add {μ' ν : YoungDiagram}
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    (hν : ν.colLen 0 ≤ n) (x y : Matrix (Fin N) (Fin n) R) :
    weylKernel ν hν x y =
      weylKernel μ ((YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0).trans hν) x y *
        weylKernel μ' ((YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0).trans hν) x y := by
  obtain ⟨e, he, he'⟩ := YoungDiagram.exists_equiv_colLen_of_rowLen_eq_add h
  have hdet {a b : ℕ} (hab : a = b) (ha : a ≤ n) (hb : b ≤ n) :
      ((yᵀ * x).submatrix (Fin.castLE ha) (Fin.castLE ha)).det =
        ((yᵀ * x).submatrix (Fin.castLE hb) (Fin.castLE hb)).det := by
    subst hab
    rfl
  rw [weylKernel_def, weylKernel_def, weylKernel_def, ← e.prod_comp, Fintype.prod_sum_type]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun j _ ↦ hdet (he j) _ _)
    (Finset.prod_congr rfl fun j _ ↦ hdet (he' j) _ _)

/-! ### The Gram matrix -/

variable (R N μ) in
/-- The **Gram matrix** of the Weyl module, `ιᵀ * ι` for the tensor embedding `ι`: the matrix of
the coefficients of the expansion of the Weyl kernel in the standard bideterminants
(`TauCeti.DualWeylModule.weylKernel_eq_dotProduct_gramMatrix_mulVec`). -/
noncomputable def gramMatrix : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R :=
  (tensorEmbedding R N μ)ᵀ * tensorEmbedding R N μ

theorem gramMatrix_def : gramMatrix R N μ = (tensorEmbedding R N μ)ᵀ * tensorEmbedding R N μ :=
  (rfl)

/-- **Base change.** The Gram matrix commutes with every homomorphism of commutative rings
`φ : R → S`, applied entrywise. In particular its entries are integers: it is the image of the
Gram matrix over `ℤ`. -/
theorem gramMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) :
    (gramMatrix R N μ).map φ = gramMatrix S N μ := by
  rw [gramMatrix_def, gramMatrix_def, Matrix.map_mul, transpose_map, tensorEmbedding_map]

/-- **The Gram matrix expands the Weyl kernel**: `K(x, y) = ev_x ⬝ᵥ (G *ᵥ ev_y)`, with `ev_x` the
values of the standard bideterminants at `x`. -/
theorem weylKernel_eq_dotProduct_gramMatrix_mulVec (hμ : μ.colLen 0 ≤ n)
    (x y : Matrix (Fin N) (Fin n) R) :
    weylKernel μ hμ x y = evalVector μ hμ x ⬝ᵥ (gramMatrix R N μ *ᵥ evalVector μ hμ y) := by
  rw [weylKernel_eq_sum, gramMatrix_def, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  simp only [← tensorEmbedding_mulVec_evalVector_apply hμ, dotProduct]

/-- **The star-Gram pairing of evaluation vectors**: over a commutative star ring,
`star ev_x ⬝ᵥ (G *ᵥ ev_y)` is the Weyl kernel `K(conj x, y)`, with `conj` applied entrywise. -/
theorem star_evalVector_dotProduct_gramMatrix_mulVec_eq_weylKernel [StarRing R]
    (hμ : μ.colLen 0 ≤ n) (x y : Matrix (Fin N) (Fin n) R) :
    star (evalVector μ hμ x) ⬝ᵥ (gramMatrix R N μ *ᵥ evalVector μ hμ y) =
      weylKernel μ hμ (x.map (starRingEnd R)) y := by
  rw [weylKernel_eq_dotProduct_gramMatrix_mulVec, evalVector_map]
  -- Star on a function is pointwise application of `starRingEnd`.
  rfl

variable (R N) in
/-- The Gram matrix of the empty shape is the `1 × 1` identity matrix. -/
@[simp]
theorem gramMatrix_bot : gramMatrix R N ⊥ = 1 := by
  -- Both tableaux are the unique one of the empty shape; evaluate the kernel identity there.
  ext T U
  rw [Unique.eq_default T, Unique.eq_default U, one_apply_eq]
  have hm : (⊥ : YoungDiagram).colLen 0 ≤ 0 := by simp [YoungDiagram.colLen_bot]
  have hk := weylKernel_eq_dotProduct_gramMatrix_mulVec (R := R) (N := N) hm 0 0
  simpa [weylKernel_def, YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot, evalVector_apply,
    bideterminant_eq_one_of_colLen_eq_zero, dotProduct, mulVec] using hk.symm

/-- **Uniqueness of the Gram matrix.** Over an infinite integral domain, for instance `ℤ`, the
Gram matrix is the only matrix `A` with `K(x, y) = ev_x ⬝ᵥ (A *ᵥ ev_y)` for all `N × n` matrices
`x` and `y`: the evaluation vectors span the Weyl module over the field of fractions. -/
theorem gramMatrix_eq_iff [IsDomain R] [Infinite R] (hμ : μ.colLen 0 ≤ n)
    {A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R} :
    gramMatrix R N μ = A ↔ ∀ x y : Matrix (Fin N) (Fin n) R,
      weylKernel μ hμ x y = evalVector μ hμ x ⬝ᵥ (A *ᵥ evalVector μ hμ y) := by
  refine ⟨fun h x y ↦ h ▸ weylKernel_eq_dotProduct_gramMatrix_mulVec hμ x y, fun h ↦ ?_⟩
  exact Matrix.eq_of_dotProduct_mulVec_eq_of_span_range_comp (IsFractionRing.injective R _)
    (span_range_algebraMap_evalVector_eq_top hμ) fun x y ↦ by
      rw [← weylKernel_eq_dotProduct_gramMatrix_mulVec hμ x y, h x y]

/-- **The Gram matrix is positive definite** over every commutative star ring with a
translation-invariant partial order in which `star x * x` is positive for every nonzero `x`: over
`ℤ`, `ℚ` and `ℝ` (`mul_self_pos`), over `ℂ` and every commutative star-ordered ring with a proper
star (`star_mul_self_pos_iff`), and over commutative ordered rings that are not star-ordered, such
as `ℤ[X]` ordered by the sign of the leading coefficient. It is `ιᴴ * ι` for the injective `ι`,
whose entries are integers (`Matrix.PosDef.conjTranspose_mul_self_of_star_mul_self_pos`). -/
theorem posDef_gramMatrix [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R]
    (h : ∀ x : R, x ≠ 0 → 0 < star x * x) : (gramMatrix R N μ).PosDef := by
  rw [gramMatrix_def, ← conjTranspose_tensorEmbedding]
  exact PosDef.conjTranspose_mul_self_of_star_mul_self_pos h _ tensorEmbedding_mulVec_injective

/-- The Gram matrix is positive semidefinite over every commutative star-ordered ring
(in particular over `ℝ` and `ℂ`). -/
theorem posSemidef_gramMatrix [PartialOrder R] [StarRing R] [StarOrderedRing R] :
    (gramMatrix R N μ).PosSemidef := by
  rw [gramMatrix_def, ← conjTranspose_tensorEmbedding]
  exact posSemidef_conjTranspose_mul_self _

/-- Over `ℂ`, the Gram pairing `star w ⬝ᵥ G_μ *ᵥ w` equals the sum of squared norms of the entries
of `tensorEmbedding ℂ N μ *ᵥ w`. -/
theorem star_dotProduct_gramMatrix_mulVec_eq_sum_normSq (w : BoundedSSYT N μ → ℂ) :
    star w ⬝ᵥ gramMatrix ℂ N μ *ᵥ w =
      ((∑ k, Complex.normSq ((tensorEmbedding ℂ N μ *ᵥ w) k) : ℝ) : ℂ) := by
  rw [gramMatrix_def, ← mulVec_mulVec, dotProduct_mulVec, ← conjTranspose_tensorEmbedding,
    ← star_mulVec, dotProduct]
  simp [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.ofRealHom_eq_coe,
    ← map_sum]

/-- **The Gram form makes a matrix and its transpose adjoint**: `G * S(g) = S(gᵀ)ᵀ * G` for every
rectangular matrix `g : Matrix (Fin N') (Fin N) R`. Equivalently, for the symmetric bilinear
pairings `⟨v, w⟩ = v ⬝ᵥ (G *ᵥ w)` defined by the Gram matrices in `N'` and in `N` letters (bilinear,
without complex conjugation), `S(g)` and `S(gᵀ)` are adjoint:
`⟨v, S(g) *ᵥ w⟩ = ⟨S(gᵀ) *ᵥ v, w⟩`. -/
theorem gramMatrix_mul_schurMatrix (g : Matrix (Fin N') (Fin N) R) :
    gramMatrix R N' μ * schurMatrix μ g = (schurMatrix μ gᵀ)ᵀ * gramMatrix R N μ := by
  -- The intertwining identity at `gᵀ`, transposed: `S(gᵀ)ᵀ * ιᵀ = ιᵀ * Λ(g)`.
  have hgT : (schurMatrix μ gᵀ)ᵀ * (tensorEmbedding R N μ)ᵀ =
      (tensorEmbedding R N' μ)ᵀ * tensorCompound μ g := by
    rw [← transpose_mul, tensorEmbedding_mul_schurMatrix, transpose_mul, tensorCompound_transpose,
      transpose_transpose]
  calc gramMatrix R N' μ * schurMatrix μ g
      = (tensorEmbedding R N' μ)ᵀ * (tensorEmbedding R N' μ * schurMatrix μ g) := by
        rw [gramMatrix_def, Matrix.mul_assoc]
    _ = (tensorEmbedding R N' μ)ᵀ * (tensorCompound μ g * tensorEmbedding R N μ) := by
        rw [tensorEmbedding_mul_schurMatrix]
    _ = (tensorEmbedding R N' μ)ᵀ * tensorCompound μ g * tensorEmbedding R N μ := by
        rw [Matrix.mul_assoc]
    _ = (schurMatrix μ gᵀ)ᵀ * (tensorEmbedding R N μ)ᵀ * tensorEmbedding R N μ := by
        rw [hgT]
    _ = (schurMatrix μ gᵀ)ᵀ * gramMatrix R N μ := by
        rw [gramMatrix_def, Matrix.mul_assoc]

/-- Adjoint formula for rectangular Schur matrices over a commutative star ring:
`(schurMatrix μ w)ᴴ * gramMatrix R N μ * schurMatrix μ z =
gramMatrix R N₁ μ * schurMatrix μ (wᴴ * z)`. -/
theorem conjTranspose_schurMatrix_mul_gramMatrix_mul_schurMatrix [StarRing R] {N₁ N₂ : ℕ}
    (w : Matrix (Fin N) (Fin N₁) R) (z : Matrix (Fin N) (Fin N₂) R) :
    (schurMatrix μ w)ᴴ * gramMatrix R N μ * schurMatrix μ z =
      gramMatrix R N₁ μ * schurMatrix μ (wᴴ * z) := by
  have hwT : wᴴᵀ = w.map (starRingEnd R) := by
    ext i j
    simp [Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.map_apply, starRingEnd_apply]
  have hw : (schurMatrix μ w)ᴴ = (schurMatrix μ wᴴᵀ)ᵀ := by
    rw [hwT, schurMatrix_map]
    ext i j
    simp [Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.map_apply, starRingEnd_apply]
  rw [hw, ← gramMatrix_mul_schurMatrix (R := R) (μ := μ) wᴴ, Matrix.mul_assoc, schurMatrix_mul]

/-- If `ιᴴ * ι = 1`, then `schurMatrix μ ι` preserves the star-Gram pairing:
`star (schurMatrix μ ι *ᵥ v) ⬝ᵥ gramMatrix R N μ *ᵥ (schurMatrix μ ι *ᵥ v) =
star v ⬝ᵥ gramMatrix R N₁ μ *ᵥ v`. -/
theorem star_dotProduct_gramMatrix_mulVec_schurMatrix_mulVec [StarRing R] {N₁ : ℕ}
    {ι : Matrix (Fin N) (Fin N₁) R} (hι : ιᴴ * ι = 1) (v : BoundedSSYT N₁ μ → R) :
    star (schurMatrix μ ι *ᵥ v) ⬝ᵥ gramMatrix R N μ *ᵥ (schurMatrix μ ι *ᵥ v) =
      star v ⬝ᵥ gramMatrix R N₁ μ *ᵥ v := by
  classical
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    conjTranspose_schurMatrix_mul_gramMatrix_mul_schurMatrix, hι, schurMatrix_one, Matrix.mul_one]

/-- **Full columns of the Weyl kernel.** If `ν` is `μ` with `d` columns of full height `N`
prepended, then `weylKernel ν hν x y = (yᵀ * x).det ^ d * weylKernel μ hμ x y` for square
`N × N` matrices `x` and `y`. -/
theorem weylKernel_eq_det_pow_mul {ν : YoungDiagram} {d : ℕ}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) (x y : Matrix (Fin N) (Fin N) R) :
    weylKernel ν hν x y = (yᵀ * x).det ^ d * weylKernel μ hμ x y := by
  rw [weylKernel_def, weylKernel_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simp [YoungDiagram.rowLen_eq_zero_iff.mpr hν, YoungDiagram.rowLen_eq_zero_iff.mpr hμ]
  · have hrow : ν.rowLen 0 = d + μ.rowLen 0 := by rw [h 0 hN0, add_comm]
    let f (τ : YoungDiagram) (hτ : τ.colLen 0 ≤ N) (j : ℕ) : R :=
      ((yᵀ * x).submatrix
        (Fin.castLE ((τ.colLen_anti 0 j (Nat.zero_le _)).trans hτ))
        (Fin.castLE ((τ.colLen_anti 0 j (Nat.zero_le _)).trans hτ))).det
    have hf (j c : ℕ) (hc : ν.colLen j = c) (hcN : c ≤ N) :
        f ν hν j = ((yᵀ * x).submatrix (Fin.castLE hcN) (Fin.castLE hcN)).det := by
      dsimp only [f]
      rw [← det_reindex_self (finCongr hc)]
      refine congrArg Matrix.det ?_
      ext a b
      simp [Fin.castLE, finCongr]
    rw [Fin.prod_univ_eq_prod_range (f ν hν) (ν.rowLen 0),
      Fin.prod_univ_eq_prod_range (f μ hμ) (μ.rowLen 0), hrow, Finset.prod_range_add]
    congr 1
    · calc ∏ j ∈ Finset.range d, f ν hν j
          = ∏ _j ∈ Finset.range d, (yᵀ * x).det := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hc : ν.colLen j = N :=
              YoungDiagram.colLen_eq_of_rowLen_eq_add hν h (Finset.mem_range.mp hj)
            rw [hf j N hc le_rfl]
            refine congrArg Matrix.det ?_
            ext a b
            simp
        _ = (yᵀ * x).det ^ d := by rw [Finset.prod_const, Finset.card_range]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hc : ν.colLen (d + j) = μ.colLen j := by
        rw [add_comm]
        exact YoungDiagram.colLen_add_of_rowLen_eq_add hμ hν h j
      exact hf (d + j) (μ.colLen j) hc ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ)

/-- **Full columns of the Gram matrix.** If `ν` is `μ` with `d` columns of full height `N`
prepended, then `gramMatrix R N ν` is `gramMatrix R N μ` reindexed by deleting the full columns
(`TauCeti.BoundedSSYT.fullColumnsEquiv`). -/
theorem gramMatrix_eq_submatrix {ν : YoungDiagram} {d : ℕ}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) :
    gramMatrix R N ν = (gramMatrix R N μ).submatrix
      (BoundedSSYT.fullColumnsEquiv hμ hν h) (BoundedSSYT.fullColumnsEquiv hμ hν h) := by
  let e := BoundedSSYT.fullColumnsEquiv hμ hν h
  suffices hZ : gramMatrix ℤ N ν = (gramMatrix ℤ N μ).submatrix e e by
    rw [← gramMatrix_map (Int.castRingHom R), hZ, ← submatrix_map, gramMatrix_map]
  refine (gramMatrix_eq_iff (R := ℤ) (N := N) (n := N) hν).mpr fun x y ↦ ?_
  have hev (z : Matrix (Fin N) (Fin N) ℤ) (T : BoundedSSYT N ν) :
      evalVector ν hν z T = z.det ^ d * evalVector μ hμ z (e T) := by
    simpa [e] using evalVector_eq_det_pow_mul_evalVector_fullColumnsEquiv hμ hν h le_rfl z T
  calc weylKernel ν hν x y
      = (yᵀ * x).det ^ d * (evalVector μ hμ x ⬝ᵥ (gramMatrix ℤ N μ *ᵥ evalVector μ hμ y)) := by
        rw [weylKernel_eq_det_pow_mul hμ hν h, weylKernel_eq_dotProduct_gramMatrix_mulVec]
    _ = evalVector ν hν x ⬝ᵥ ((gramMatrix ℤ N μ).submatrix e e *ᵥ evalVector ν hν y) := by
        simp only [dotProduct, mulVec, submatrix_apply, hev, det_mul, det_transpose, mul_pow,
          Finset.mul_sum]
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        ring

/-- The determinant of `gramMatrix R N μ` is the integer cast of the determinant of
`gramMatrix ℤ N μ`. -/
theorem det_gramMatrix_eq_intCast (N : ℕ) (μ : YoungDiagram) [DecidableEq (BoundedSSYT N μ)] :
    (gramMatrix R N μ).det = ((gramMatrix ℤ N μ).det : R) := by
  rw [← gramMatrix_map (Int.castRingHom R), ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    Int.coe_castRingHom]

/-- In characteristic zero, the Gram matrix has nonzero determinant. -/
theorem det_gramMatrix_ne_zero [CharZero R] (N : ℕ) (μ : YoungDiagram)
    [DecidableEq (BoundedSSYT N μ)] : (gramMatrix R N μ).det ≠ 0 := by
  have hQ : (gramMatrix ℚ N μ).det ≠ 0 :=
    (posDef_gramMatrix (R := ℚ) (N := N) (μ := μ) fun x hx ↦ mul_self_pos.mpr hx).det_pos.ne'
  have hZ : (gramMatrix ℤ N μ).det ≠ 0 := by
    intro hdet
    apply hQ
    rw [det_gramMatrix_eq_intCast, hdet, Int.cast_zero]
  rw [det_gramMatrix_eq_intCast]
  exact Int.cast_ne_zero.mpr hZ

/-- Over any torsion-free commutative ring, the determinant of `gramMatrix R N μ` is a
non-zero-divisor. -/
theorem det_gramMatrix_mem_nonZeroDivisors [IsAddTorsionFree R] (N : ℕ) (μ : YoungDiagram)
    [DecidableEq (BoundedSSYT N μ)] : (gramMatrix R N μ).det ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  rw [det_gramMatrix_eq_intCast, ← zsmul_eq_mul] at hx
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (det_gramMatrix_ne_zero N μ)).mp hx

/-- The Gram matrix `gramMatrix R N μ` is symmetric. -/
theorem isSymm_gramMatrix : (gramMatrix R N μ).IsSymm := by
  rw [gramMatrix_def]
  exact Matrix.isSymm_transpose_mul_self _

/-- The transpose of `gramMatrix R N μ` is `gramMatrix R N μ`. -/
@[simp]
theorem transpose_gramMatrix : (gramMatrix R N μ)ᵀ = gramMatrix R N μ :=
  isSymm_gramMatrix.eq

/-- The highest-weight column of `gramMatrix R N μ` is the standard basis vector at
`BoundedSSYT.highestWeight μ hN`, over every commutative ring `R`. -/
@[simp]
theorem gramMatrix_apply_highestWeight [DecidableEq (BoundedSSYT N μ)] (hN : μ.colLen 0 ≤ N)
    (U : BoundedSSYT N μ) :
    gramMatrix R N μ U (BoundedSSYT.highestWeight μ hN) =
      if U = BoundedSSYT.highestWeight μ hN then 1 else 0 := by
  suffices hℤ : gramMatrix ℤ N μ U (BoundedSSYT.highestWeight μ hN) =
      if U = BoundedSSYT.highestWeight μ hN then 1 else 0 by
    have hmap := congrArg (Int.castRingHom R) hℤ
    simpa only [← gramMatrix_map (Int.castRingHom R), Matrix.map_apply,
      apply_ite (Int.castRingHom R), map_one, map_zero] using hmap
  have hℚ : gramMatrix ℚ N μ U (BoundedSSYT.highestWeight μ hN) =
      if U = BoundedSSYT.highestWeight μ hN then 1 else 0 := by
    let T₀ := BoundedSSYT.highestWeight μ hN
    have hker (x : Matrix (Fin N) (Fin N) ℚ) :
        weylKernel μ hN x (1 : Matrix (Fin N) (Fin N) ℚ) = evalVector μ hN x T₀ := by
      rw [weylKernel_def, evalVector_apply, bideterminant_eq_prod_range ℚ (hK := le_rfl), map_prod,
        ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Matrix.transpose_one, Matrix.one_mul, eval_columnMinor]
      congr 1; ext a b
      simp only [Matrix.submatrix_apply]
      congr 1
      exact Fin.ext (val_ssytFilling_highestWeight μ hN _).symm
    let d := gramMatrix ℚ N μ *ᵥ Pi.single T₀ 1 - Pi.single T₀ 1
    have horth (x : Matrix (Fin N) (Fin N) ℚ) : evalVector μ hN x ⬝ᵥ d = 0 := by
      simp only [d, dotProduct_sub, dotProduct_single, mul_one]
      rw [← evalVector_one_eq_single_highestWeight (R := ℚ) hN,
        ← weylKernel_eq_dotProduct_gramMatrix_mulVec, hker, sub_self]
    have hd := eq_zero_of_dotProduct_evalVector_eq_zero hN (r := d)
      (fun x ↦ by rw [dotProduct_comm]; exact horth x)
    simpa [d, Matrix.mulVec_single, Pi.single_apply, sub_eq_zero] using congrFun hd U
  rw [← gramMatrix_map (Int.castRingHom ℚ), Matrix.map_apply] at hℚ
  exact Int.cast_injective (by simpa [apply_ite (Int.castRingHom ℚ)] using hℚ)

/-- The highest-weight column of `gramMatrix R N μ` is the standard basis vector
`Pi.single (BoundedSSYT.highestWeight μ hN) 1` over every commutative ring `R`. -/
@[simp]
theorem col_gramMatrix_highestWeight [DecidableEq (BoundedSSYT N μ)] (hN : μ.colLen 0 ≤ N) :
    (gramMatrix R N μ).col (BoundedSSYT.highestWeight μ hN) =
      Pi.single (BoundedSSYT.highestWeight μ hN) (1 : R) := by
  ext U
  simp [Matrix.col_apply, Pi.single_apply]

/-- The highest-weight row of `gramMatrix R N μ` is the standard basis vector at
`BoundedSSYT.highestWeight μ hN`, over every commutative ring `R`. -/
@[simp]
theorem gramMatrix_highestWeight_apply [DecidableEq (BoundedSSYT N μ)] (hN : μ.colLen 0 ≤ N)
    (U : BoundedSSYT N μ) :
    gramMatrix R N μ (BoundedSSYT.highestWeight μ hN) U =
      if U = BoundedSSYT.highestWeight μ hN then 1 else 0 := by
  rw [isSymm_gramMatrix.apply, gramMatrix_apply_highestWeight]

/-- The highest-weight row of `gramMatrix R N μ` is the standard basis vector
`Pi.single (BoundedSSYT.highestWeight μ hN) 1` over every commutative ring `R`. -/
@[simp]
theorem row_gramMatrix_highestWeight [DecidableEq (BoundedSSYT N μ)] (hN : μ.colLen 0 ≤ N) :
    (gramMatrix R N μ).row (BoundedSSYT.highestWeight μ hN) =
      Pi.single (BoundedSSYT.highestWeight μ hN) (1 : R) := by
  ext U
  simp [Matrix.row_apply, Pi.single_apply]

end DualWeylModule

end TauCeti
