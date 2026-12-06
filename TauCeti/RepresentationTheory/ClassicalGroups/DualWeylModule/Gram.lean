/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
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
  `TauCeti.DualWeylModule.gramMatrix_eq_iff`: the Gram matrix expands the Weyl kernel, and is the
  only matrix that does over an infinite integral domain.
* `TauCeti.DualWeylModule.gramMatrix_map`: the Gram matrix is integral.
* `TauCeti.DualWeylModule.isSymm_gramMatrix` and `TauCeti.DualWeylModule.transpose_gramMatrix`:
  the Gram matrix is symmetric.
* `TauCeti.DualWeylModule.posDef_gramMatrix`: the Gram matrix is positive definite over every
  commutative star ring with a translation-invariant partial order in which `0 < star x * x` for
  every nonzero `x`, for instance `ℤ`, `ℚ`, `ℝ` and `ℂ`.
* `TauCeti.DualWeylModule.star_dotProduct_gramMatrix_mulVec_eq_sum_normSq`: over `ℂ`, the Gram
  pairing `star w ⬝ᵥ G *ᵥ w` equals `∑ k, Complex.normSq ((ι *ᵥ w) k)`.
* `TauCeti.DualWeylModule.gramMatrix_mul_schurMatrix`: `G * S(g) = S(gᵀ)ᵀ * G`.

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

/-- **Uniqueness of the Gram matrix.** Over an infinite integral domain, for instance `ℤ`, the
Gram matrix is the only matrix `A` with `K(x, y) = ev_x ⬝ᵥ (A *ᵥ ev_y)` for all `N × n` matrices
`x` and `y`: the evaluation vectors span the Weyl module over the field of fractions. -/
theorem gramMatrix_eq_iff [IsDomain R] [Infinite R] (hμ : μ.colLen 0 ≤ n)
    {A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R} :
    gramMatrix R N μ = A ↔ ∀ x y : Matrix (Fin N) (Fin n) R,
      weylKernel μ hμ x y = evalVector μ hμ x ⬝ᵥ (A *ᵥ evalVector μ hμ y) := by
  classical
  refine ⟨fun h x y ↦ h ▸ weylKernel_eq_dotProduct_gramMatrix_mulVec hμ x y, fun h ↦ ?_⟩
  let φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  -- The evaluations at the points with coordinates in `R` span the Weyl module over the field
  -- of fractions, and each of them is the image of an evaluation vector over `R`.
  have hspan := span_range_evalVector_eq_top (N := N) μ hμ
    (s := fun _ ↦ Set.range φ) (fun _ ↦ Set.infinite_range_of_injective hφ) (g := 1) one_ne_zero
  have hv (x : {x ∈ Set.pi Set.univ fun _ : Fin N × Fin n ↦ Set.range φ |
      eval x (1 : MvPolynomial (Fin N × Fin n) (FractionRing R)) ≠ 0}) :
      ∃ x' : Matrix (Fin N) (Fin n) R,
        evalVector μ hμ (Matrix.of fun a b ↦ x.val (a, b)) = φ ∘ evalVector μ hμ x' := by
    obtain ⟨x', hx'⟩ : x.val ∈ Set.range (Pi.map fun _ : Fin N × Fin n ↦ φ) := by
      rw [Set.range_piMap]
      exact x.prop.1
    have hx : (Matrix.of fun a b ↦ x.val (a, b)) = (Matrix.of fun a b ↦ x' (a, b)).map φ := by
      ext a b
      rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, ← hx', Pi.map_apply]
    exact ⟨Matrix.of fun a b ↦ x' (a, b), by rw [hx, evalVector_map]⟩
  suffices hA : (A - gramMatrix R N μ).map φ = 0 by
    rw [eq_comm, ← sub_eq_zero]
    exact (Matrix.map_injective hφ) (hA.trans (Matrix.map_zero φ (map_zero φ)).symm)
  refine (Matrix.toLinearMap₂' (FractionRing R)).injective (LinearMap.ext_on_range hspan
    fun x ↦ LinearMap.ext_on_range hspan fun y ↦ ?_)
  obtain ⟨x', hx'⟩ := hv x
  obtain ⟨y', hy'⟩ := hv y
  have hD : evalVector μ hμ x' ⬝ᵥ ((A - gramMatrix R N μ) *ᵥ evalVector μ hμ y') = 0 := by
    rw [sub_mulVec, dotProduct_sub, ← h, ← weylKernel_eq_dotProduct_gramMatrix_mulVec, sub_self]
  have hmap : (A - gramMatrix R N μ).map φ *ᵥ (φ ∘ evalVector μ hμ y') =
      φ ∘ ((A - gramMatrix R N μ) *ᵥ evalVector μ hμ y') :=
    funext fun T ↦ (RingHom.map_mulVec φ _ _ T).symm
  simp only [hx', hy', toLinearMap₂'_apply', map_zero, LinearMap.zero_apply]
  rw [hmap, ← RingHom.map_dotProduct, hD, map_zero]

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
    _ = (schurMatrix μ gᵀ)ᵀ * (tensorEmbedding R N μ)ᵀ * tensorEmbedding R N μ := by
        rw [hgT, Matrix.mul_assoc]
    _ = (schurMatrix μ gᵀ)ᵀ * gramMatrix R N μ := by
        rw [gramMatrix_def, Matrix.mul_assoc]

/-- The Gram matrix `gramMatrix R N μ` is symmetric. -/
theorem isSymm_gramMatrix : (gramMatrix R N μ).IsSymm := by
  rw [gramMatrix_def]
  exact Matrix.isSymm_transpose_mul_self _

/-- The transpose of `gramMatrix R N μ` is `gramMatrix R N μ`. -/
@[simp]
theorem transpose_gramMatrix : (gramMatrix R N μ)ᵀ = gramMatrix R N μ :=
  isSymm_gramMatrix.eq

end DualWeylModule

end TauCeti
