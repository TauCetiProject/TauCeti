/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.Quotient.Basic
import TauCeti.Data.Matrix.DotProduct.Pi
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Slice
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Kronecker product of a finite family of matrices

This file defines `Matrix.kroneckerPi`, the Kronecker product of a finite family of matrices
`A : ∀ s : S, Matrix (a s) (b s) R`, with entries `(β, α) ↦ ∏ s, A s (β s) (α s)`, and records
its compatibility with matrix multiplication, action and pairings on pure coordinate tensors,
the identity matrix, entrywise homomorphisms, transpose, conjugate transpose, single-factor
coordinate updates and slicing, and the binary Kronecker product `⊗ₖ`.

## Main definitions

* `Matrix.kroneckerPi`: the Kronecker product of a finite family of matrices indexed by `S`.
* `Matrix.kroneckerPiHom`: the Kronecker product of a finite family of matrix representations of a
  monoid.

## Main results

* `Matrix.kroneckerPi_apply`: entry formula for `Matrix.kroneckerPi`.
* `Matrix.kroneckerPi_mul`: `kroneckerPi` preserves matrix multiplication.
* `Matrix.kroneckerPi_mulVec_prod`: `kroneckerPi` acts factorwise on pure coordinate tensors.
* `Matrix.prod_dotProduct_kroneckerPi_mulVec_prod`: the corresponding pairing factors.
* `Matrix.kroneckerPi_one`: `kroneckerPi` of identity matrices is the identity matrix.
* `Matrix.kroneckerPi_diagonal`: `kroneckerPi` of diagonal matrices is diagonal.
* `Matrix.trace_kroneckerPi`: the trace of `kroneckerPi` is the product of the factor traces.
* `Matrix.kroneckerPi_smul`: scalar multiples pull out of `kroneckerPi` as the product of the
  scalars.
* `Matrix.det_kroneckerPi_sub_ne_zero`: subtracting a matrix that is highly divisible by a prime
  `p` from a Kronecker product of square matrices with nonzero determinants leaves the determinant
  nonzero.
* `Matrix.map_kroneckerPi`: entrywise monoid homomorphisms push inside `kroneckerPi`.
* `Matrix.transpose_kroneckerPi`: transpose pushes inside `kroneckerPi`.
* `Matrix.conjTranspose_kroneckerPi`: conjugate transpose pushes inside `kroneckerPi`.
* `Matrix.conjTranspose_kroneckerPi_mul_mul` and
  `Matrix.star_dotProduct_kroneckerPi_mulVec_of_conjTranspose_mul_mul`: sesquilinear triple
  products and Hermitian-form preservation factor coordinatewise through `kroneckerPi`.
* `Matrix.kroneckerPi_submatrix`: taking a submatrix of each factor commutes with `kroneckerPi`.
* `Matrix.kroneckerPi_one_submatrix_mulVec`: the Kronecker product of the matrices of maps of
  indices acts by reading coordinates through these maps.
* `Matrix.kroneckerPi_unique`: over a `Unique` index type, `kroneckerPi A` is the submatrix of
  `A default` along `Equiv.piUnique`.
* `Matrix.kroneckerPi_surjective_of_unique`: over a `Unique` index type, every matrix is a
  Kronecker product.
* `Matrix.reindex_kroneckerPi`: reindexing `kroneckerPi` along `Equiv.piCongrRight` pushes
  inside `kroneckerPi`.
* `Matrix.mul_kroneckerPi_update_one_apply`, `Matrix.kroneckerPi_update_one_mul_apply`,
  `Matrix.mul_kroneckerPi_update_one_eq_slice_mul_apply`,
  `Matrix.kroneckerPi_update_one_mul_eq_mul_slice_apply`,
  `Matrix.mul_kroneckerPi_update_one_eq_iff_slice`, `Matrix.exists_kroneckerPi_ne_zero`, and
  `Matrix.exists_eq_smul_kroneckerPi_of_slice`: right/left multiplication and intertwining by
  a single-factor `kroneckerPi` equal to `1` away from `s₀` act entrywise and slicewise along the
  `s₀`-th coordinate, and over a commutative group with zero `[CommGroupWithZero R]` a matrix whose
  coordinate slices are scalar multiples of factors `B s` is a scalar multiple of `kroneckerPi B`.
* `Matrix.reindex_kroneckerPi_finTwo`: reindexing a two-factor `kroneckerPi` by `piFinTwoEquiv`
  recovers the binary Kronecker product `A 0 ⊗ₖ A 1`.
* `Matrix.kroneckerPi_mul_kroneckerPi_eq_of_forall`: Kronecker products of commuting squares
  commute; in particular Kronecker products of intertwiners intertwine the Kronecker products.
* `Matrix.exists_linearEquiv_vecMul_kroneckerPi_eq`: right multiplication by the Kronecker product
  of invertible local intertwiners is a linear isomorphism of coordinate vectors intertwining right
  multiplication by the Kronecker products.
* `Matrix.kroneckerPi_mulVec_comp_funUnique` and
  `Matrix.star_comp_funUnique_dotProduct_kroneckerPi_mulVec_comp_funUnique`: over a `Unique`
  index type, `kroneckerPi A` acts and pairs as the single factor `A default`.
* `Matrix.kroneckerPi_mulVec_comp_sum`: when the index set is split into two parts, so that the
  coordinate vectors are matrices `X`, `kroneckerPi A` sends `X` to `B * X * Cᵀ`, where `B` and `C`
  are the Kronecker products of the two parts of `A`.
* `PiTensorProduct.toMatrix_map`: in the product bases, the matrix of a tensor product of linear
  maps is the `kroneckerPi` of their matrices.

## Provenance

`Matrix.kroneckerPi`, `Matrix.kroneckerPi_mul`, `Matrix.kroneckerPi_one`, and
`Matrix.map_kroneckerPi` are adapted from `kroneckerPi`, `kroneckerPi_mul`, `kroneckerPi_one`,
and `kroneckerPi_map` in `grh/src/Lib/General/Groups/BesselGroups.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Groups/BesselGroups.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `[CommRing R]` and
`Type`-valued index families to `[CommMonoid R]` / `[CommMonoidWithZero R]` / `[CommSemiring R]`,
`[MonoidHomClass F R R']`, and universe-polymorphic `a b c : S → Type*`, and extended with
`kroneckerPi_apply`, `transpose_kroneckerPi`, `conjTranspose_kroneckerPi`, `reindex_kroneckerPi`,
and `reindex_kroneckerPi_finTwo`.

`Matrix.kroneckerPi_mul_kroneckerPi_eq_of_forall` and
`Matrix.exists_linearEquiv_vecMul_kroneckerPi_eq` are adapted from
`New.Filling.Fits.exists_weylBesselEquiv` in `src/New/Spanning/Unfolding/PoincareSeries.lean` of
the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from lsernau/grh-lean). There the local intertwiners are those between the Bessel systems
and the Schur matrices at the infinite places; here they are arbitrary.
-/

public section

open scoped Kronecker Matrix

namespace Matrix

variable {S : Type*} [Fintype S] {a b c : S → Type*}

/-- The Kronecker product of a finite family of matrices `A s`: the entry at `(β, α)` is the
product over `s` of the entries of `A s` at `(β s, α s)`. -/
def kroneckerPi {R : Type*} [CommMonoid R] (A : ∀ s : S, Matrix (a s) (b s) R) :
    Matrix (∀ s : S, a s) (∀ s : S, b s) R :=
  Matrix.of fun β α ↦ ∏ s : S, A s (β s) (α s)

/-- Each entry `(β, α)` of `kroneckerPi A` is the product over `s` of the corresponding entries
`A s (β s) (α s)` of the factor matrices. -/
@[simp]
theorem kroneckerPi_apply {R : Type*} [CommMonoid R] (A : ∀ s : S, Matrix (a s) (b s) R)
    (β : ∀ s : S, a s) (α : ∀ s : S, b s) :
    kroneckerPi A β α = ∏ s : S, A s (β s) (α s) := by
  rw [kroneckerPi, Matrix.of_apply]

/-- The Kronecker product of two Kronecker products over `S` is the Kronecker product over `S` of
the factorwise Kronecker products, after splitting families of pairs into pairs of families. -/
theorem kroneckerPi_kronecker_kroneckerPi {R : Type*} [CommMonoid R] {d : S → Type*}
    (A : ∀ s, Matrix (a s) (b s) R) (B : ∀ s, Matrix (c s) (d s) R) :
    kroneckerPi A ⊗ₖ kroneckerPi B = (kroneckerPi fun s ↦ A s ⊗ₖ B s).submatrix
      (Equiv.arrowProdEquivProdArrow S a c).symm (Equiv.arrowProdEquivProdArrow S b d).symm := by
  ext ⟨p, q⟩ ⟨u, v⟩
  simp [kroneckerPi_apply, Finset.prod_mul_distrib]

/-- The Kronecker product of a finite family of matrix products is the product of their Kronecker
products. -/
theorem kroneckerPi_mul {R : Type*} [CommSemiring R] [DecidableEq S]
    [∀ s : S, Fintype (b s)] (A : ∀ s : S, Matrix (a s) (b s) R)
    (B : ∀ s : S, Matrix (b s) (c s) R) :
    kroneckerPi (fun s : S ↦ A s * B s) = kroneckerPi A * kroneckerPi B := by
  ext β α
  simpa only [kroneckerPi_apply, Matrix.mul_apply, dotProduct] using
    (prod_dotProduct_prod (fun s ↦ A s (β s)) fun s j ↦ B s j (α s)).symm

/-- A Kronecker product acts on a pure tensor by acting in each coordinate factor. -/
theorem kroneckerPi_mulVec_prod {R : Type*} [CommSemiring R] [DecidableEq S] [∀ s, Fintype (b s)]
    (A : ∀ s, Matrix (a s) (b s) R) (v : ∀ s, b s → R) :
    kroneckerPi A *ᵥ (fun j ↦ ∏ s, v s (j s)) = fun j ↦ ∏ s, (A s *ᵥ v s) (j s) := by
  funext j
  simp only [mulVec, kroneckerPi_apply]
  exact prod_dotProduct_prod (fun s ↦ A s (j s)) v

/-- The pairing of two pure tensors for a Kronecker product of matrices is the product of
    the factor pairings. -/
theorem prod_dotProduct_kroneckerPi_mulVec_prod {R : Type*} [CommSemiring R] [DecidableEq S]
    [∀ s, Fintype (a s)] [∀ s, Fintype (b s)] (A : ∀ s, Matrix (a s) (b s) R)
    (u : ∀ s, a s → R) (v : ∀ s, b s → R) :
    (fun j ↦ ∏ s, u s (j s)) ⬝ᵥ (kroneckerPi A *ᵥ (fun j ↦ ∏ s, v s (j s))) =
      ∏ s, u s ⬝ᵥ (A s *ᵥ v s) := by
  rw [kroneckerPi_mulVec_prod]
  exact prod_dotProduct_prod u fun s ↦ A s *ᵥ v s

/-- After a ring map `σ`, the conjugated pairing of a pure tensor with itself for a Kronecker
    product of matrices is the product of the conjugated factor pairings. -/
theorem star_comp_prod_dotProduct_kroneckerPi_mulVec_comp_prod {R T : Type*} [CommSemiring R]
    [CommSemiring T] [StarMul T] [DecidableEq S] [∀ s, Fintype (a s)] (σ : R →+* T)
    (G : ∀ s, Matrix (a s) (a s) T) (v : ∀ s, a s → R) :
    star (σ ∘ fun j ↦ ∏ s, v s (j s)) ⬝ᵥ (kroneckerPi G *ᵥ (σ ∘ fun j ↦ ∏ s, v s (j s))) =
      ∏ s, star (σ ∘ v s) ⬝ᵥ (G s *ᵥ (σ ∘ v s)) := by
  have hσ : (σ ∘ fun j : ∀ s, a s ↦ ∏ s, v s (j s)) = fun j ↦ ∏ s, (σ ∘ v s) (j s) := by
    funext j
    exact map_prod σ _ _
  have hstar : star (fun j : ∀ s, a s ↦ ∏ s, (σ ∘ v s) (j s)) =
      fun j ↦ ∏ s, star (σ ∘ v s) (j s) := by
    funext j
    simp only [Pi.star_apply, star_prod]
  rw [hσ, hstar, prod_dotProduct_kroneckerPi_mulVec_prod]

/-- The Kronecker product of identity matrices is the identity matrix. -/
@[simp]
theorem kroneckerPi_one {R : Type*} [CommMonoidWithZero R] [∀ s : S, DecidableEq (a s)] :
    kroneckerPi (fun s : S ↦ (1 : Matrix (a s) (a s) R)) = 1 := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ,
    forall_const, ← funext_iff]

/-- The Kronecker product of a finite family of matrix representations of a monoid, as a
representation of the monoid. -/
def kroneckerPiHom {H R : Type*} [Monoid H] [CommSemiring R] [DecidableEq S]
    [∀ s, Fintype (a s)] [∀ s, DecidableEq (a s)] (G : ∀ s, H →* Matrix (a s) (a s) R) :
    H →* Matrix (∀ s, a s) (∀ s, a s) R where
  toFun δ := kroneckerPi fun s ↦ G s δ
  map_one' := by simp only [map_one, kroneckerPi_one]
  map_mul' δ ε := by simp only [map_mul, kroneckerPi_mul]

@[simp]
theorem kroneckerPiHom_apply {H R : Type*} [Monoid H] [CommSemiring R] [DecidableEq S]
    [∀ s, Fintype (a s)] [∀ s, DecidableEq (a s)] (G : ∀ s, H →* Matrix (a s) (a s) R) (δ : H) :
    kroneckerPiHom G δ = kroneckerPi fun s ↦ G s δ :=
  (rfl)

/-- The Kronecker product of diagonal matrices is diagonal, with diagonal entries given by the
product of the factor diagonal entries. -/
@[simp]
theorem kroneckerPi_diagonal {R : Type*} [CommMonoidWithZero R] [∀ s : S, DecidableEq (a s)]
    (d : ∀ s : S, a s → R) :
    kroneckerPi (fun s : S ↦ Matrix.diagonal (d s)) =
      Matrix.diagonal fun v : ∀ s : S, a s ↦ ∏ s : S, d s (v s) := by
  ext β α
  by_cases h : β = α
  · subst h
    simp [kroneckerPi_apply]
  · obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp h
    rw [Matrix.diagonal_apply_ne _ h, kroneckerPi_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [Matrix.diagonal_apply_ne _ hs₀])

/-- The trace of a Kronecker product of square matrices is the product of the factor traces. -/
@[simp]
theorem trace_kroneckerPi {R : Type*} [CommSemiring R] [DecidableEq S] [∀ s : S, Fintype (a s)]
    (A : ∀ s : S, Matrix (a s) (a s) R) :
    Matrix.trace (kroneckerPi A) = ∏ s : S, Matrix.trace (A s) := by
  simp only [Matrix.trace, Matrix.diag, kroneckerPi_apply, Fintype.prod_sum]

/-- Scalar multiples pull out of `kroneckerPi` as the product of the scalars. -/
@[simp]
theorem kroneckerPi_smul {M R : Type*} [CommMonoid M] [CommMonoid R] [MulAction M R]
    [IsScalarTower M R R] (c : S → M) (A : ∀ s : S, Matrix (a s) (b s) R) :
    kroneckerPi (fun s : S ↦ c s • A s) = (∏ s : S, c s) • kroneckerPi A := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.smul_apply, Finset.prod_smul]

/-- Let `p` be a prime of a commutative domain and `det (A s) = p ^ e s * u s` with `p ∤ u s` for
every `s`. The Kronecker product of the `A s` minus a matrix whose entries are divisible by
`p ^ (∑ s, e s + 1)` has nonzero determinant: multiplied by the Kronecker product of the adjugates
of the `A s`, it is `p ^ ∑ s, e s` times a matrix congruent to the scalar matrix `∏ s, u s`
modulo `p`. -/
theorem det_kroneckerPi_sub_ne_zero {R : Type*} [CommRing R] [IsDomain R] [DecidableEq S]
    [∀ s, Fintype (a s)] [∀ s, DecidableEq (a s)] {p : R} (hp : Prime p)
    {A : ∀ s, Matrix (a s) (a s) R} {e : S → ℕ} {u : S → R} (hu : ∀ s, ¬ p ∣ u s)
    (hA : ∀ s, (A s).det = p ^ e s * u s) {G : Matrix (∀ s, a s) (∀ s, a s) R}
    (hG : ∀ i j, p ^ (∑ s, e s + 1) ∣ G i j) : (kroneckerPi A - G).det ≠ 0 := by
  set adj := kroneckerPi fun s ↦ (A s).adjugate
  have hadj : adj * kroneckerPi A = (p ^ (∑ s, e s) * ∏ s, u s) • 1 := by
    rw [← kroneckerPi_mul]
    simp only [adjugate_mul, hA, kroneckerPi_smul, kroneckerPi_one, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  have hdvd (i j : ∀ s, a s) : p ^ (∑ s, e s) * p ∣ (adj * G) i j := by
    rw [← pow_succ, Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hG k j) _
  choose W hW using hdvd
  have hmul : adj * (kroneckerPi A - G) = p ^ (∑ s, e s) • ((∏ s, u s) • 1 - p • of W) := by
    rw [mul_sub, hadj]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, of_apply, hW, smul_eq_mul]
    ring
  -- Modulo `p` the matrix `(∏ s, u s) • 1 - p • W` is the scalar matrix `∏ s, u s`.
  have hdet : ((∏ s, u s) • (1 : Matrix (∀ s, a s) (∀ s, a s) R) - p • of W).det ≠ 0 := by
    intro h0
    have hmap : ((∏ s, u s) • (1 : Matrix (∀ s, a s) (∀ s, a s) R) - p • of W).map
        (Ideal.Quotient.mk (Ideal.span {p})) =
          Ideal.Quotient.mk (Ideal.span {p}) (∏ s, u s) • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have h := congrArg (Ideal.Quotient.mk (Ideal.span {p})) h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, det_smul, det_one, mul_one, ← map_pow,
      map_zero, Ideal.Quotient.eq_zero_iff_dvd] at h
    obtain ⟨s, -, hs⟩ := (hp.dvd_finsetProd_iff _).1 (hp.dvd_of_dvd_pow h)
    exact hu s hs
  intro h0
  have h := congrArg det hmul
  rw [det_mul, h0, mul_zero, det_smul] at h
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)) hdet h.symm

/-- Entrywise monoid homomorphisms push inside `kroneckerPi`. -/
@[simp]
theorem map_kroneckerPi {R R' F : Type*} [CommMonoid R] [CommMonoid R']
    [FunLike F R R'] [MonoidHomClass F R R'] (A : ∀ s : S, Matrix (a s) (b s) R) (φ : F) :
    (kroneckerPi A).map φ = kroneckerPi fun s : S ↦ (A s).map φ := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.map_apply, map_prod]

/-- Transpose pushes inside `kroneckerPi`. -/
@[simp]
theorem transpose_kroneckerPi {R : Type*} [CommMonoid R] (A : ∀ s : S, Matrix (a s) (b s) R) :
    (kroneckerPi A)ᵀ = kroneckerPi fun s : S ↦ (A s)ᵀ := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.transpose_apply]

/-- Conjugate transpose pushes inside `kroneckerPi`. -/
@[simp]
theorem conjTranspose_kroneckerPi {R : Type*} [CommMonoid R] [StarMul R]
    (A : ∀ s : S, Matrix (a s) (b s) R) :
    (kroneckerPi A)ᴴ = kroneckerPi fun s : S ↦ (A s)ᴴ := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.conjTranspose_apply, star_prod]

/-- A sesquilinear triple product of Kronecker products is the Kronecker product of the factor
triple products. -/
theorem conjTranspose_kroneckerPi_mul_mul {R : Type*} [CommSemiring R] [StarRing R]
    [DecidableEq S] [∀ s : S, Fintype (a s)]
    (A : ∀ s : S, Matrix (a s) (b s) R) (G : ∀ s : S, Matrix (a s) (a s) R)
    (B : ∀ s : S, Matrix (a s) (c s) R) :
    (kroneckerPi A)ᴴ * kroneckerPi G * kroneckerPi B =
      kroneckerPi fun s : S ↦ (A s)ᴴ * G s * B s := by
  rw [conjTranspose_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul]

/-- If each factor `A s` intertwines the Hermitian forms `G s` and `G' s`, then `kroneckerPi A`
intertwines `kroneckerPi G` and `kroneckerPi G'`. -/
theorem star_dotProduct_kroneckerPi_mulVec_of_conjTranspose_mul_mul {R : Type*}
    [CommSemiring R] [StarRing R] [DecidableEq S]
    [∀ s : S, Fintype (a s)] [∀ s : S, Fintype (b s)]
    {A : ∀ s : S, Matrix (a s) (b s) R} {G : ∀ s : S, Matrix (a s) (a s) R}
    {G' : ∀ s : S, Matrix (b s) (b s) R} (h : ∀ s, (A s)ᴴ * G s * A s = G' s)
    (v w : (∀ s : S, b s) → R) :
    star (kroneckerPi A *ᵥ v) ⬝ᵥ (kroneckerPi G *ᵥ (kroneckerPi A *ᵥ w)) =
      star v ⬝ᵥ (kroneckerPi G' *ᵥ w) := by
  rw [← Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec, conjTranspose_kroneckerPi_mul_mul]
  simp only [h]

/-- Taking a submatrix of each factor commutes with `kroneckerPi`. -/
theorem kroneckerPi_submatrix {R : Type*} [CommMonoid R] {a' b' : S → Type*}
    (e : ∀ s : S, a' s → a s) (f : ∀ s : S, b' s → b s) (A : ∀ s : S, Matrix (a s) (b s) R) :
    kroneckerPi (fun s : S ↦ (A s).submatrix (e s) (f s)) =
      (kroneckerPi A).submatrix (fun T s ↦ e s (T s)) (fun T s ↦ f s (T s)) := by
  ext α β
  simp [kroneckerPi_apply]

/-- The Kronecker product of the matrices of maps `f s`, that is of the identity matrices with rows
read through `f s`, acts on a vector by reading its coordinates through the maps `f s`. -/
theorem kroneckerPi_one_submatrix_mulVec {R : Type*} [CommSemiring R] [DecidableEq S]
    [∀ s, Fintype (b s)] [∀ s, DecidableEq (b s)] (f : ∀ s, a s → b s) (v : (∀ s, b s) → R) :
    kroneckerPi (fun s ↦ (1 : Matrix (b s) (b s) R).submatrix (f s) id) *ᵥ v =
      fun x ↦ v fun s ↦ f s (x s) := by
  rw [kroneckerPi_submatrix, kroneckerPi_one]
  ext x
  simp [mulVec, dotProduct, Matrix.one_apply]

/-- Over a `Unique` index type `S`, `kroneckerPi A` is the submatrix of `A default` along
`Equiv.piUnique`. -/
theorem kroneckerPi_unique {R : Type*} [CommMonoid R] [Unique S]
    (A : ∀ s : S, Matrix (a s) (b s) R) :
    kroneckerPi A = (A default).submatrix (Equiv.piUnique a) (Equiv.piUnique b) := by
  ext α β
  simp [kroneckerPi_apply]

/-- Over a `Unique` index type, every matrix between the product types is a Kronecker product: of
the family consisting of its reindexing along `Equiv.piUnique`. -/
theorem kroneckerPi_surjective_of_unique {R : Type*} [CommMonoid R] [Unique S] :
    Function.Surjective
      (kroneckerPi : (∀ s : S, Matrix (a s) (b s) R) → Matrix (∀ s, a s) (∀ s, b s) R) :=
  fun M ↦ ⟨uniqueElim (M.submatrix (Equiv.piUnique a).symm (Equiv.piUnique b).symm), by
    rw [kroneckerPi_unique, uniqueElim_default, submatrix_submatrix, Equiv.symm_comp_self,
      Equiv.symm_comp_self, submatrix_id_id]⟩

/-- Reindexing the rows and columns of `kroneckerPi A` along `Equiv.piCongrRight` is the
Kronecker product of the reindexed factor matrices. -/
theorem reindex_kroneckerPi {R : Type*} [CommMonoid R] {a' b' : S → Type*}
    (eₐ : ∀ s : S, a s ≃ a' s) (e_b : ∀ s : S, b s ≃ b' s)
    (A : ∀ s : S, Matrix (a s) (b s) R) :
    Matrix.reindex (Equiv.piCongrRight eₐ) (Equiv.piCongrRight e_b) (kroneckerPi A) =
      kroneckerPi fun s : S ↦ Matrix.reindex (eₐ s) (e_b s) (A s) := by
  ext β α
  simp [kroneckerPi_apply]

/-- Right-multiplying `T` by a Kronecker product that is `1` away from a single factor `s₀` acts
only along the `s₀`-th column coordinate. -/
theorem mul_kroneckerPi_update_one_apply {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    {a b : S → Type*} [∀ s, Fintype (b s)] [∀ s, DecidableEq (b s)]
    (T : Matrix (∀ s, a s) (∀ s, b s) R) (s₀ : S) (M : Matrix (b s₀) (b s₀) R)
    (i : ∀ s, a s) (j : ∀ s, b s) :
    (T * kroneckerPi (Function.update (fun s ↦ (1 : Matrix (b s) (b s) R)) s₀ M)) i j =
      ∑ k : b s₀, T i (Function.update j s₀ k) * M k (j s₀) := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image (Function.update j s₀)))]
  · rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ Function.update_injective j s₀ h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [kroneckerPi_apply]
    rw [Finset.prod_eq_single s₀]
    · simp
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ s₀) h
  · intro x _ hx
    have hne : ∃ s, s ≠ s₀ ∧ x s ≠ j s := by
      by_contra hall
      push Not at hall
      refine hx (Finset.mem_image.mpr ⟨x s₀, Finset.mem_univ _, funext fun s ↦ ?_⟩)
      by_cases hs : s = s₀
      · subst hs; simp
      · simp [hs, (hall s hs).symm]
    obtain ⟨s, hs, hxs⟩ := hne
    rw [kroneckerPi_apply, Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs, hxs]), mul_zero]

/-- Left-multiplying `T` by a Kronecker product that is `1` away from a single factor `s₀` acts
only along the `s₀`-th row coordinate. -/
theorem kroneckerPi_update_one_mul_apply {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    {a b : S → Type*} [∀ s, Fintype (a s)] [∀ s, DecidableEq (a s)]
    (T : Matrix (∀ s, a s) (∀ s, b s) R) (s₀ : S) (L : Matrix (a s₀) (a s₀) R)
    (i : ∀ s, a s) (j : ∀ s, b s) :
    (kroneckerPi (Function.update (fun s ↦ (1 : Matrix (a s) (a s) R)) s₀ L) * T) i j =
      ∑ k : a s₀, L (i s₀) k * T (Function.update i s₀ k) j := by
  have h := mul_kroneckerPi_update_one_apply Tᵀ s₀ Lᵀ j i
  have hkr : (kroneckerPi (Function.update (fun s ↦ (1 : Matrix (a s) (a s) R)) s₀ L))ᵀ =
      kroneckerPi (Function.update (fun s ↦ (1 : Matrix (a s) (a s) R)) s₀ Lᵀ) := by
    rw [transpose_kroneckerPi]
    congr 1
    funext s
    simp only [Function.apply_update (fun s (M : Matrix (a s) (a s) R) ↦ Mᵀ), Matrix.transpose_one]
  have hmul : (kroneckerPi (Function.update (fun s ↦ (1 : Matrix (a s) (a s) R)) s₀ L) * T) i j =
      (Tᵀ * kroneckerPi (Function.update (fun s ↦ (1 : Matrix (a s) (a s) R)) s₀ Lᵀ)) j i := by
    rw [← hkr, ← Matrix.transpose_mul, Matrix.transpose_apply]
  rw [hmul, h]
  simp [mul_comm]

/-- Right-multiplying `T` by a Kronecker product equal to `1` away from `s₀` agrees at `(i, j)`
with right-multiplying the `s₀`-slice of `T` through `(i, j)` by `M`, evaluated at
`(i s₀, j s₀)`. -/
theorem mul_kroneckerPi_update_one_eq_slice_mul_apply {S R : Type*} [Fintype S] [DecidableEq S]
    [CommSemiring R] {a b : S → Type*} [∀ s, Fintype (b s)] [∀ s, DecidableEq (b s)]
    (T : Matrix (∀ s, a s) (∀ s, b s) R) (s₀ : S) (M : Matrix (b s₀) (b s₀) R)
    (i : ∀ s, a s) (j : ∀ s, b s) :
    (T * kroneckerPi (Function.update (fun s ↦ (1 : Matrix (b s) (b s) R)) s₀ M)) i j =
      ((Matrix.of fun r c ↦ T (Function.update i s₀ r) (Function.update j s₀ c)) * M)
        (i s₀) (j s₀) := by
  rw [mul_kroneckerPi_update_one_apply, Matrix.mul_apply]
  simp

/-- Left-multiplying `T` by a Kronecker product equal to `1` away from `s₀` agrees at `(i, j)`
with left-multiplying the `s₀`-slice of `T` through `(i, j)` by `L`, evaluated at
`(i s₀, j s₀)`. -/
theorem kroneckerPi_update_one_mul_eq_mul_slice_apply {S R : Type*} [Fintype S] [DecidableEq S]
    [CommSemiring R] {a b : S → Type*} [∀ s, Fintype (a s)] [∀ s, DecidableEq (a s)]
    (T : Matrix (∀ s, a s) (∀ s, b s) R) (s₀ : S) (L : Matrix (a s₀) (a s₀) R)
    (i : ∀ s, a s) (j : ∀ s, b s) :
    (kroneckerPi (Function.update (fun s ↦ (1 : Matrix (a s) (a s) R)) s₀ L) * T) i j =
      (L * (Matrix.of fun r c ↦ T (Function.update i s₀ r) (Function.update j s₀ c)))
        (i s₀) (j s₀) := by
  rw [kroneckerPi_update_one_mul_apply, Matrix.mul_apply]
  simp

/-- Intertwining single-factor Kronecker products (equal to `1` away from `s₀`) on the right by `M`
and on the left by `L` is equivalent to every `s₀`-slice of `T` intertwining `M` and `L`. -/
theorem mul_kroneckerPi_update_one_eq_iff_slice {S R : Type*} [Fintype S] [DecidableEq S]
    [CommSemiring R] {a b : S → Type*} [∀ s, Fintype (a s)] [∀ s, DecidableEq (a s)]
    [∀ s, Fintype (b s)] [∀ s, DecidableEq (b s)]
    (T : Matrix (∀ s, a s) (∀ s, b s) R) (s₀ : S)
    (M : Matrix (b s₀) (b s₀) R) (L : Matrix (a s₀) (a s₀) R) :
    T * kroneckerPi (Function.update (fun s ↦ (1 : Matrix (b s) (b s) R)) s₀ M) =
      kroneckerPi (Function.update (fun s ↦ (1 : Matrix (a s) (a s) R)) s₀ L) * T ↔
    ∀ (i : ∀ s, a s) (j : ∀ s, b s),
      (Matrix.of fun r c ↦ T (Function.update i s₀ r) (Function.update j s₀ c)) * M =
        L * Matrix.of fun r c ↦ T (Function.update i s₀ r) (Function.update j s₀ c) := by
  constructor
  · intro h i j
    ext r c
    have hrc := congrFun (congrFun h (Function.update i s₀ r)) (Function.update j s₀ c)
    rw [mul_kroneckerPi_update_one_eq_slice_mul_apply,
      kroneckerPi_update_one_mul_eq_mul_slice_apply] at hrc
    simpa [Function.update_idem, Function.update_self] using hrc
  · intro h
    ext i j
    rw [mul_kroneckerPi_update_one_eq_slice_mul_apply,
      kroneckerPi_update_one_mul_eq_mul_slice_apply]
    exact congrFun (congrFun (h i j) (i s₀)) (j s₀)

/-- If every factor matrix `B s` is nonzero over a nontrivial commutative monoid with zero and no
zero divisors, then `kroneckerPi B` has a nonzero entry. -/
theorem exists_kroneckerPi_ne_zero {S R : Type*} [Fintype S] [CommMonoidWithZero R]
    [NoZeroDivisors R] [Nontrivial R] {a b : S → Type*}
    {B : ∀ s : S, Matrix (a s) (b s) R} (hB : ∀ s, B s ≠ 0) :
    ∃ i j, kroneckerPi B i j ≠ 0 := by
  have hne : ∀ s, ∃ r k, B s r k ≠ 0 := fun s ↦ by
    by_contra h
    push Not at h
    exact hB s (Matrix.ext fun r k ↦ h r k)
  choose r₀ k₀ hBk using hne
  exact ⟨r₀, k₀, by
    rw [kroneckerPi_apply]
    exact Finset.prod_ne_zero_iff.mpr fun s _ ↦ hBk s⟩

/-- **Slice criterion for scalar multiples of a Kronecker product.** Over a commutative group with
zero `[CommGroupWithZero R]`, if every `s₀`-slice of `T : Matrix (∀ s, a s) (∀ s, b s) R` is a
scalar multiple of `B s₀`, then `T = c • kroneckerPi B` for some `c : R`. -/
theorem exists_eq_smul_kroneckerPi_of_slice {S R : Type*} [Fintype S] [DecidableEq S]
    [CommGroupWithZero R] {a b : S → Type*}
    (B : ∀ s : S, Matrix (a s) (b s) R) (T : Matrix (∀ s, a s) (∀ s, b s) R)
    (hslice : ∀ (s₀ : S) (i : ∀ s, a s) (j : ∀ s, b s), ∃ c : R,
      (Matrix.of fun r k ↦ T (Function.update i s₀ r) (Function.update j s₀ k)) = c • B s₀) :
    ∃ c : R, T = c • kroneckerPi B := by
  by_cases hB : ∀ s, B s ≠ 0
  · obtain ⟨r₀, k₀, hprod_ne⟩ := exists_kroneckerPi_ne_zero hB
    rw [kroneckerPi_apply] at hprod_ne
    refine ⟨T r₀ k₀ * (∏ s : S, B s (r₀ s) (k₀ s))⁻¹, Matrix.ext fun i j ↦ ?_⟩
    have huniv := piecewise_mul_prod_eq_of_slice_eq_smul B T Finset.univ
      (fun s _ ↦ hslice s) r₀ k₀ i j
    simp only [Finset.piecewise_univ] at huniv
    simp only [Matrix.smul_apply, kroneckerPi_apply, smul_eq_mul]
    calc
      T i j = (T i j * ∏ s, B s (r₀ s) (k₀ s)) * (∏ s, B s (r₀ s) (k₀ s))⁻¹ :=
        (mul_inv_cancel_right₀ hprod_ne _).symm
      _ = (T r₀ k₀ * ∏ s, B s (i s) (j s)) * (∏ s, B s (r₀ s) (k₀ s))⁻¹ := by rw [huniv]
      _ = T r₀ k₀ * (∏ s, B s (r₀ s) (k₀ s))⁻¹ * ∏ s, B s (i s) (j s) := by ac_rfl
  · push Not at hB
    obtain ⟨s₀, hs₀⟩ := hB
    refine ⟨0, Matrix.ext fun i j ↦ ?_⟩
    obtain ⟨c, hc⟩ := hslice s₀ i j
    have h0 := congrFun (congrFun hc (i s₀)) (j s₀)
    simpa [hs₀] using h0

/-- Reindexing a two-factor `kroneckerPi` (indexed by `Fin 2`) along `piFinTwoEquiv` recovers the
binary Kronecker product `A 0 ⊗ₖ A 1`. -/
theorem reindex_kroneckerPi_finTwo {R : Type*} [CommMonoid R] {a b : Fin 2 → Type*}
    (A : ∀ s : Fin 2, Matrix (a s) (b s) R) :
    Matrix.reindex (piFinTwoEquiv a) (piFinTwoEquiv b) (kroneckerPi A) = A 0 ⊗ₖ A 1 := by
  ext ⟨i₀, i₁⟩ ⟨j₀, j₁⟩
  simp [Fin.prod_univ_two]

/-- Over a `Unique` index type `S`, `kroneckerPi A` acts via `Equiv.funUnique S _` as the single
factor matrix `A default`. -/
theorem kroneckerPi_mulVec_comp_funUnique {R α β : Type*} [CommSemiring R] [Unique S] [Fintype β]
    (A : S → Matrix α β R) (v : β → R) :
    kroneckerPi A *ᵥ (v ∘ Equiv.funUnique S β) = (A default *ᵥ v) ∘ Equiv.funUnique S α := by
  ext x
  exact Fintype.sum_equiv (Equiv.funUnique S β) _ _ fun y ↦ by simp [kroneckerPi_apply]

/-- Over a `Unique` index type `S`, the Hermitian pairing of `kroneckerPi A` on vectors pulled back
along `Equiv.funUnique S _` equals the single-factor pairing of `A default`. -/
theorem star_comp_funUnique_dotProduct_kroneckerPi_mulVec_comp_funUnique {R α β : Type*}
    [CommSemiring R] [Star R] [Unique S] [Fintype α] [Fintype β]
    (A : S → Matrix α β R) (u : α → R) (v : β → R) :
    star (u ∘ Equiv.funUnique S α) ⬝ᵥ (kroneckerPi A *ᵥ (v ∘ Equiv.funUnique S β)) =
      star u ⬝ᵥ (A default *ᵥ v) := by
  rw [kroneckerPi_mulVec_comp_funUnique]
  exact comp_equiv_dotProduct_comp_equiv (star u) (A default *ᵥ v) (Equiv.funUnique S α)

section Intertwining

variable [DecidableEq S] [∀ s, Fintype (b s)] {R : Type*} [CommSemiring R]

/-- **Kronecker products of commuting squares commute.** If `A s * B s = C s * D s` at every `s`,
then `kroneckerPi A * kroneckerPi B = kroneckerPi C * kroneckerPi D`. For `D = A` this says that a
Kronecker product of intertwiners intertwines the Kronecker products. -/
theorem kroneckerPi_mul_kroneckerPi_eq_of_forall {d : S → Type*} [∀ s, Fintype (d s)]
    {A : ∀ s, Matrix (a s) (b s) R} {B : ∀ s, Matrix (b s) (c s) R}
    {C : ∀ s, Matrix (a s) (d s) R} {D : ∀ s, Matrix (d s) (c s) R}
    (h : ∀ s, A s * B s = C s * D s) :
    kroneckerPi A * kroneckerPi B = kroneckerPi C * kroneckerPi D := by
  rw [← kroneckerPi_mul, ← kroneckerPi_mul]
  exact congrArg kroneckerPi (funext h)

/-- **Products of local changes of coordinates.** Let `ρ s` and `σ s` be families of square
matrices indexed by a type `G s`, and suppose that at each `s` a matrix `A s` with inverse `A' s`
intertwines them: `A s * ρ s g = σ s g * A s`. Then right multiplication by `kroneckerPi A` is a
linear isomorphism `L` from vectors indexed by `∀ s, a s` to vectors indexed by `∀ s, b s`, and it
turns right multiplication by the Kronecker product of the `σ s (g s)` into right multiplication by
the Kronecker product of the `ρ s (g s)`. -/
theorem exists_linearEquiv_vecMul_kroneckerPi_eq [∀ s, Fintype (a s)] [∀ s, DecidableEq (a s)]
    [∀ s, DecidableEq (b s)] {G : S → Type*} (ρ : ∀ s, G s → Matrix (b s) (b s) R)
    (σ : ∀ s, G s → Matrix (a s) (a s) R) (A : ∀ s, Matrix (a s) (b s) R)
    (A' : ∀ s, Matrix (b s) (a s) R) (hAA' : ∀ s, A s * A' s = 1) (hA'A : ∀ s, A' s * A s = 1)
    (hA : ∀ s g, A s * ρ s g = σ s g * A s) :
    ∃ L : ((∀ s, a s) → R) ≃ₗ[R] ((∀ s, b s) → R), (∀ x, L x = x ᵥ* kroneckerPi A) ∧
      ∀ (g : ∀ s, G s) (x : (∀ s, a s) → R),
        L x ᵥ* kroneckerPi (fun s ↦ ρ s (g s)) = L (x ᵥ* kroneckerPi fun s ↦ σ s (g s)) := by
  let L := toLinearEquivRight'OfInv (M := kroneckerPi A') (M' := kroneckerPi A)
    (by rw [← kroneckerPi_mul]; simp [hA'A]) (by rw [← kroneckerPi_mul]; simp [hAA'])
  have hL (x) : L x = x ᵥ* kroneckerPi A := by
    ext i
    rw [toLinearEquivRight'OfInv_apply, toLinearMapRight'_apply]
  refine ⟨L, hL, fun g x ↦ ?_⟩
  rw [hL, hL, vecMul_vecMul, vecMul_vecMul,
    kroneckerPi_mul_kroneckerPi_eq_of_forall fun s ↦ hA s (g s)]

end Intertwining

-- Adapted from `New.exists_weylRep_eq_submatrix_kronecker` in `WeightCongruence.lean`
-- of the community Riemann Hypothesis repository at `bc0e48a9c6`
-- (Apache 2.0, Copyright 2026 Anthropic, PBC).
/-- **A Kronecker product splits along a set of indices.** The Kronecker product of a family of
matrices is, after regrouping the indices of `P` and of `¬P`, the Kronecker product of the two
partial products. -/
theorem kroneckerPi_eq_submatrix_kronecker {R : Type*} [CommMonoid R]
    (P : S → Prop) [DecidablePred P] (A : ∀ s, Matrix (a s) (b s) R) :
    kroneckerPi A = (kroneckerPi (fun s : {s // P s} ↦ A s) ⊗ₖ
      kroneckerPi (fun s : {s // ¬P s} ↦ A s)).submatrix
        (Equiv.piEquivPiSubtypeProd P a) (Equiv.piEquivPiSubtypeProd P b) := by
  ext x y
  simp only [kroneckerPi_apply, submatrix_apply, kroneckerMap_apply,
    Equiv.piEquivPiSubtypeProd_apply]
  exact (Fintype.prod_subtype_mul_prod_subtype P fun s ↦ A s (x s) (y s)).symm

/-- **A Kronecker product acting on matrices.** Split the index set `S` into two parts `κ` and `κ'`,
so that a coordinate vector on `∀ s, b s` is a matrix `X`. The Kronecker product of the family `A`
sends `X` to `B * X * Cᵀ`, where `B` and `C` are the Kronecker products of the two parts of `A`. -/
theorem kroneckerPi_mulVec_comp_sum {R κ κ' : Type*} [CommSemiring R] [DecidableEq S] [Fintype κ]
    [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] [∀ s, Fintype (b s)]
    (A : ∀ s, Matrix (a s) (b s) R) (e : κ ⊕ κ' ≃ S)
    (X : Matrix (∀ i, b (e (.inl i))) (∀ j, b (e (.inr j))) R) (v : ∀ s, a s) :
    (kroneckerPi A *ᵥ fun u ↦ X (fun i ↦ u (e (.inl i))) fun j ↦ u (e (.inr j))) v =
      (kroneckerPi (fun i ↦ A (e (.inl i))) * X * (kroneckerPi fun j ↦ A (e (.inr j)))ᵀ)
        (fun i ↦ v (e (.inl i))) fun j ↦ v (e (.inr j)) := by
  let E := (Equiv.sumPiEquivProdPi fun x ↦ b (e x)).symm.trans (Equiv.piCongrLeft b e)
  have hl (x y) (i : κ) : E (x, y) (e (.inl i)) = x i := by
    simpa only [E, Equiv.trans_apply] using Equiv.piCongrLeft_sumInl b e x y i
  have hr (x y) (j : κ') : E (x, y) (e (.inr j)) = y j := by
    simpa only [E, Equiv.trans_apply] using Equiv.piCongrLeft_sumInr b e x y j
  have h := congrFun (kronecker_mulVec_uncurry (kroneckerPi fun i ↦ A (e (.inl i))) X
    (kroneckerPi fun j ↦ A (e (.inr j)))) (fun i ↦ v (e (.inl i)), fun j ↦ v (e (.inr j)))
  refine Eq.trans ?_ (h.trans (Function.uncurry_apply_pair _ _ _))
  rw [mulVec_apply_eq_sum, mulVec_apply_eq_sum, ← E.sum_comp]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
  simp only [hl, hr, Function.uncurry_apply_pair X, kroneckerMap_apply, kroneckerPi_apply]
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp only [hl, hr]

end Matrix

namespace PiTensorProduct

variable {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R] {a b : S → Type*}
  [∀ s, Finite (a s)] [∀ s, Fintype (b s)] [∀ s, DecidableEq (b s)]
  {M N : S → Type*} [∀ s, AddCommMonoid (M s)] [∀ s, Module R (M s)] [∀ s, AddCommMonoid (N s)]
  [∀ s, Module R (N s)]

/-- **The matrix of a tensor product of linear maps is the Kronecker product of their matrices.**
In the product bases `Basis.piTensorProduct`, the matrix of `PiTensorProduct.map f` is
`Matrix.kroneckerPi` of the matrices of the `f s`. This is the family version of
`TensorProduct.toMatrix_map`. -/
theorem toMatrix_map (bM : ∀ s, Module.Basis (b s) R (M s)) (bN : ∀ s, Module.Basis (a s) R (N s))
    (f : ∀ s, M s →ₗ[R] N s) :
    LinearMap.toMatrix (Basis.piTensorProduct bM) (Basis.piTensorProduct bN)
        (map f) =
      Matrix.kroneckerPi fun s ↦ LinearMap.toMatrix (bM s) (bN s) (f s) := by
  ext β α
  simp [LinearMap.toMatrix_apply]

end PiTensorProduct
