/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Dual.Basis

/-!
# Change of basis for matrices of bilinear and sesquilinear maps

Mathlib's `LinearMap.toMatrix₂_mul_basis_toMatrix` records how the matrix of a bilinear map
responds to a change of basis, but it is stated for `B : M₁ →ₗ[R] M₂ →ₗ[R] R`, whose values are
the scalars themselves. A bilinear map valued in an `R`-algebra `S` has no such lemma, because its
matrix has entries in `S` while a change-of-basis matrix has entries in `R`; the two are related
only after pushing the latter along `algebraMap R S`. That is what this file supplies, for
`LinearMap.toMatrix₂Aux`, the combinator whose target is the map's own codomain.

The file also supplies the semilinear analogue of Mathlib's theorem: when the codomain is the
scalar ring, each coordinate matrix is first mapped by the ring homomorphism governing its
argument. This gives the involution-transpose formula for a sesquilinear form.

## Main results

* `LinearMap.toMatrix₂Aux_comp_index`: precomposing the index families takes a submatrix, of
  which reindexing a basis is the special case. Stated at the full sesquilinear generality
  `LinearMap.toMatrix₂Aux` accepts, since the equality is definitional.
* `LinearMap.basis_toMatrix_transpose_mul_toMatrix₂Aux`: the change of basis in the first
  argument alone, for a bilinear map into the scalars. Neither family needs to be a basis, and the
  second module needs no basis at all.
* `LinearMap.toMatrix₂Aux_mul_map_basis_toMatrixₛₗ`: the change-of-basis law for a
  sesquilinear map into a commutative semiring, with each coordinate matrix transformed by the
  ring homomorphism governing the corresponding argument. The new families need not be bases.
* `LinearMap.conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix`: the matrix of a form
  conjugate-linear in its first argument, composed with linear maps on both sides, is
  `[l]ᴴ G [r]`.
* `LinearMap.det_toMatrix₂_basis_change`: under a change of basis, the determinant of the
  matrix of a form semilinear in its first argument for `σ` is multiplied by the norm
  `σ (det P) * det P` of the change-of-basis matrix `P`.
* `LinearMap.toMatrix₂Aux_mul_map_basis_toMatrix`: the change-of-basis law, oriented as Mathlib's
  is, with the change-of-basis matrices pushed into the codomain. The codomain need only be a
  possibly noncommutative semiring, and the new families need not be bases.
* `LinearMap.toMatrix₂Aux_compl₁₂`: the matrix of such a map composed with linear maps on both
  sides, with the matrices of the linear maps pushed into the codomain.
* `LinearMap.det_toMatrix₂Aux_eq_det_toMatrix₂Aux`: for a map on a single `ℤ`-module, the signed
  determinant of the matrix is independent of the basis, and of its index type. An integral
  change-of-basis matrix has determinant `±1`, so the congruence above multiplies the determinant
  by its square, namely `1`. This needs `CommRing S` and **no order**; the absolute-value
  statement is `congrArg abs` away and is left to the caller.

The statements differ in what they ask of the codomain. `toMatrix₂Aux_comp_index` needs only an
additive commutative monoid carrying the required actions. The sesquilinear change-of-basis law
allows distinct source scalar rings and has values in a commutative semiring. The bilinear law
allows values in an `R`-algebra, which may be a **noncommutative** semiring: the proof uses only
that the images of `algebraMap` are central. The determinant results need a commutative ring: the
sesquilinear one takes it as both scalars and values, and the basis-independent one takes `ℤ` as
the scalars.

## Implementation notes

`TauCeti/LinearAlgebra/IntegralLattice/Gram.lean` carries the same mathematics for an *integral*
form — `gramMatrix`, `gramMatrix_reindex`, `gramDet_eq_gramDet`, `determinant`, `discriminant` —
with the same argument about integral change-of-basis matrices having determinant `±1`. That
development is `ℤ`-valued: its Gram matrix has entries in the scalars, so it cannot serve a map
valued in a larger codomain, which is the gap filled here.
-/

public section

open Matrix

namespace LinearMap

section CompIndex

variable {R R₁ S₁ R₂ S₂ M₁ M₂ N₂ n m n' m' : Type*} [CommSemiring R] [Semiring R₁] [Semiring S₁]
  [Semiring R₂] [Semiring S₂] [AddCommMonoid M₁] [Module R₁ M₁] [AddCommMonoid M₂] [Module R₂ M₂]
  [AddCommMonoid N₂] [Module R N₂] [Module S₁ N₂] [Module S₂ N₂] [SMulCommClass S₁ R N₂]
  [SMulCommClass S₂ R N₂] [SMulCommClass S₂ S₁ N₂] {σ₁ : R₁ →+* S₁} {σ₂ : R₂ →+* S₂}

/-- **Precomposing the index families with any maps takes a submatrix.** Reindexing a basis is
the special case where the maps are the inverses of equivalences, since `Module.Basis.coe_reindex`
puts `b.reindex σ` into the form `b ∘ σ.symm`. Stated for the sesquilinear maps
`LinearMap.toMatrix₂Aux` accepts, the equality being definitional. -/
@[simp]
theorem toMatrix₂Aux_comp_index (B : M₁ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] N₂) (v₁ : n → M₁) (v₂ : m → M₂)
    (e₁ : n' → n) (e₂ : m' → m) :
    toMatrix₂Aux R (v₁ ∘ e₁) (v₂ ∘ e₂) B = (toMatrix₂Aux R v₁ v₂ B).submatrix e₁ e₂ :=
  rfl

end CompIndex

section OneSided

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [Fintype ι] (B : M →ₗ[R] N →ₗ[R] R)

/-- **One-sided change of basis for a matrix of pairings.** For a basis `b` of `M` and families
`v` in `M` and `w` in `N`, the matrix of pairings of `v` with `w` is the transpose of the matrix of
`v` in `b` times the matrix of pairings of `b` with `w`. Neither family needs to be a basis and `N`
needs no basis. -/
theorem basis_toMatrix_transpose_mul_toMatrix₂Aux {κ ν : Type*} (b : Module.Basis ι R M)
    (v : κ → M) (w : ν → N) :
    (b.toMatrix v)ᵀ * toMatrix₂Aux R (b : ι → M) w B = toMatrix₂Aux R v w B := by
  ext i j
  simp only [toMatrix₂Aux_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Module.Basis.toMatrix_apply]
  exact b.sum_repr_mul_apply (B.flip (w j)) (v i)

end OneSided

section SesquilinearBasisChange

variable {R₁ R₂ S M₁ M₂ ι₁ ι₂ ι₁' ι₂' : Type*} [CommSemiring R₁] [CommSemiring R₂]
  [CommSemiring S] [AddCommMonoid M₁] [Module R₁ M₁] [AddCommMonoid M₂] [Module R₂ M₂]
  {σ₁ : R₁ →+* S} {σ₂ : R₂ →+* S}

/-- **Change of basis for a sesquilinear map.** If the first and second arguments are
semilinear for `σ₁` and `σ₂`, respectively, then their coordinate matrices enter the
change-of-basis formula after applying those ring homomorphisms entrywise.

For a Laurent-sesquilinear pairing, `σ₁` is the involution `q ↦ q⁻¹` and `σ₂` is the
identity, so the first factor is the involution-transpose of the change-of-basis matrix.
The new families `c₁` and `c₂` need not be bases. -/
@[simp]
theorem toMatrix₂Aux_mul_map_basis_toMatrixₛₗ [Fintype ι₁] [Fintype ι₂]
    (B : M₁ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] S) (b₁ : Module.Basis ι₁ R₁ M₁)
    (b₂ : Module.Basis ι₂ R₂ M₂) (c₁ : ι₁' → M₁) (c₂ : ι₂' → M₂) :
    ((b₁.toMatrix c₁).map σ₁)ᵀ * toMatrix₂Aux S (b₁ : ι₁ → M₁) (b₂ : ι₂ → M₂) B *
        ((b₂.toMatrix c₂).map σ₂) =
      toMatrix₂Aux S c₁ c₂ B := by
  ext i j
  simp only [toMatrix₂Aux_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Module.Basis.toMatrix_apply, Finset.sum_mul]
  rw [← LinearMap.sum_repr_mul_repr_mulₛₗ b₁ b₂ (c₁ i) (c₂ j),
    Finsupp.sum_fintype _ _ fun _ ↦ by simp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ fun _ ↦ by simp]
  exact Finset.sum_congr rfl fun l _ ↦ by
    simp [mul_comm, mul_left_comm]

/-- **The determinant of the matrix of a sesquilinear form changes by a norm.** For a form on a
single module, semilinear in its first argument for `σ`, if `P` is the matrix of the basis `c` in
the basis `b`, then `det G_c = σ (det P) * det P * det G_b`. -/
theorem det_toMatrix₂_basis_change {R M ι : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [Fintype ι] [DecidableEq ι] {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R)
    (b c : Module.Basis ι R M) :
    (toMatrix₂ c c B).det = σ (b.toMatrix c).det * (b.toMatrix c).det * (toMatrix₂ b b B).det := by
  rw [← toMatrix₂Aux_eq, ← toMatrix₂Aux_eq, ← toMatrix₂Aux_mul_map_basis_toMatrixₛₗ B b b c c,
    det_mul, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    RingHom.coe_id, Matrix.map_id]
  ring

/-- **The matrix of a sesquilinear form composed with linear maps on both sides.** For a form
`B` conjugate-linear in its first argument, the matrix of `B (l ·) (r ·)` is `[l]ᴴ G [r]`, where
`G` is the matrix of `B`. Compare `LinearMap.toMatrix₂_compl₁₂`, the bilinear case. -/
theorem conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix {R M₁ M₂ M₁' M₂' ι₁ ι₂ ι₁' ι₂' : Type*}
    [CommSemiring R] [StarRing R] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂]
    [Module R M₂] [AddCommMonoid M₁'] [Module R M₁'] [AddCommMonoid M₂'] [Module R M₂']
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₁'] [DecidableEq ι₁']
    [Fintype ι₂'] [DecidableEq ι₂'] (B : M₁ →ₗ⋆[R] M₂ →ₗ[R] R) (b₁ : Module.Basis ι₁ R M₁)
    (b₂ : Module.Basis ι₂ R M₂) (b₁' : Module.Basis ι₁' R M₁') (b₂' : Module.Basis ι₂' R M₂')
    (l : M₁' →ₗ[R] M₁) (r : M₂' →ₗ[R] M₂) :
    (toMatrix b₁' b₁ l)ᴴ * toMatrix₂ b₁ b₂ B * toMatrix b₂' b₂ r =
      Matrix.of fun i j ↦ B (l (b₁' i)) (r (b₂' j)) := by
  -- `[l]` is the matrix of the family `l ∘ b₁'` in `b₁`, and similarly for `r`, so this is the
  -- change-of-basis law for the families `l ∘ b₁'` and `r ∘ b₂'`
  have := toMatrix₂Aux_mul_map_basis_toMatrixₛₗ B b₁ b₂ (l ∘ b₁') (r ∘ b₂')
  rw [toMatrix₂Aux_eq, RingHom.coe_id, Matrix.map_id, ← transpose_map,
    show (starRingEnd R : R → R) = star from funext starRingEnd_apply] at this
  rw [toMatrix_eq_basisToMatrix, toMatrix_eq_basisToMatrix, conjTranspose, this]
  ext i j
  simp [toMatrix₂Aux_apply]

/-- The conjugate-first Gram equation in bases `b`, `c` tests preservation of the forms
on all vectors, not just basis vectors. -/
theorem conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix_eq_iff {R V W m n : Type*}
    [CommSemiring R] [StarRing R] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq m]
    (G : W →ₗ⋆[R] W →ₗ[R] R) (B : V →ₗ⋆[R] V →ₗ[R] R)
    (b : Module.Basis n R V) (c : Module.Basis m R W) (f : V →ₗ[R] W) :
    (toMatrix b c f)ᴴ * toMatrix₂ c c G * toMatrix b c f = toMatrix₂ b b B ↔
      ∀ x y, G (f x) (f y) = B x y := by
  have h : (toMatrix b c f)ᴴ * toMatrix₂ c c G * toMatrix b c f =
      toMatrix₂ b b ((G.comp f).compl₂ f) := by
    rw [conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix]
    ext i j
    simp
  rw [h, (toMatrix₂ b b).injective.eq_iff, ext_iff₂]
  simp only [compl₂_apply, comp_apply]

end SesquilinearBasisChange

section BasisChange

variable {R S M₁ M₂ ι₁ ι₂ ι₁' ι₂' : Type*} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] [Semiring S] [Algebra R S]

/-- **The change-of-basis law for the matrix of a bilinear map valued outside the scalars.** The
change-of-basis matrices enter through `algebraMap R S`, since the matrix of `B` has entries in
`S`. Compare `LinearMap.toMatrix₂_mul_basis_toMatrix`, which is the case `S = R`. The codomain
need not be commutative: the images of `algebraMap` are central, which is all the proof uses.
The new families `c₁` and `c₂` need not be bases. -/
@[simp]
theorem toMatrix₂Aux_mul_map_basis_toMatrix [Fintype ι₁] [Fintype ι₂] (B : M₁ →ₗ[R] M₂ →ₗ[R] S)
    (b₁ : Module.Basis ι₁ R M₁) (b₂ : Module.Basis ι₂ R M₂) (c₁ : ι₁' → M₁) (c₂ : ι₂' → M₂) :
    ((b₁.toMatrix c₁).map (algebraMap R S))ᵀ * toMatrix₂Aux R (b₁ : ι₁ → M₁) (b₂ : ι₂ → M₂) B *
        ((b₂.toMatrix c₂).map (algebraMap R S)) =
      toMatrix₂Aux R c₁ c₂ B := by
  ext i j
  simp only [toMatrix₂Aux_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Module.Basis.toMatrix_apply, Finset.sum_mul]
  -- Expand `B` over `b₁` and `b₂` with Mathlib's basis expansion, then align the two double
  -- sums: the matrix side sums over the second index outermost, the expansion over the first.
  rw [← LinearMap.sum_repr_mul_repr_mul b₁ b₂ (c₁ i) (c₂ j),
    Finsupp.sum_fintype _ _ fun _ ↦ by simp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ fun _ ↦ by simp]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  -- The second coordinate's scalar has to cross `B (b₁ k) (b₂ l)`, which `Algebra.commutes` does.
  simp only [Algebra.smul_def]
  rw [mul_assoc, ← Algebra.commutes]

variable {M₁' M₂' : Type*} [AddCommMonoid M₁'] [Module R M₁'] [AddCommMonoid M₂'] [Module R M₂']

/-- **The matrix of a bilinear map valued outside the scalars, composed with linear maps on both
sides.** The matrices of the linear maps enter through `algebraMap R S`. Compare
`LinearMap.toMatrix₂_compl₁₂`, which is the case `S = R`. -/
theorem toMatrix₂Aux_compl₁₂ [Fintype ι₁] [Fintype ι₂] [Fintype ι₁'] [DecidableEq ι₁']
    [Fintype ι₂'] [DecidableEq ι₂'] (B : M₁ →ₗ[R] M₂ →ₗ[R] S) (b₁ : Module.Basis ι₁ R M₁)
    (b₂ : Module.Basis ι₂ R M₂) (b₁' : Module.Basis ι₁' R M₁') (b₂' : Module.Basis ι₂' R M₂')
    (l : M₁' →ₗ[R] M₁) (r : M₂' →ₗ[R] M₂) :
    toMatrix₂Aux R (b₁' : ι₁' → M₁') (b₂' : ι₂' → M₂') (B.compl₁₂ l r) =
      ((toMatrix b₁' b₁ l).map (algebraMap R S))ᵀ * toMatrix₂Aux R (b₁ : ι₁ → M₁) (b₂ : ι₂ → M₂) B *
        (toMatrix b₂' b₂ r).map (algebraMap R S) := by
  -- the matrix of `l` in `b₁'`, `b₁` is the matrix of the family `l ∘ b₁'` in `b₁`, and similarly
  -- for `r`, so this is the change-of-basis law for the families `l ∘ b₁'` and `r ∘ b₂'`
  rw [toMatrix_eq_basisToMatrix, toMatrix_eq_basisToMatrix, toMatrix₂Aux_mul_map_basis_toMatrix]
  ext
  simp

end BasisChange

section Determinant

variable {S M ι ι' : Type*} [CommRing S] [AddCommGroup M]

/-- **Over `ℤ`, the determinant of the matrix is basis-independent**, and independent of the index
type too. An integral change-of-basis matrix has determinant `±1`, so the congruence of
`toMatrix₂Aux_mul_map_basis_toMatrix` multiplies the determinant by its square, namely `1`. -/
theorem det_toMatrix₂Aux_eq_det_toMatrix₂Aux [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (B : M →ₗ[ℤ] M →ₗ[ℤ] S) (b : Module.Basis ι ℤ M)
    (b' : Module.Basis ι' ℤ M) :
    (toMatrix₂Aux ℤ (b' : ι' → M) (b' : ι' → M) B).det =
      (toMatrix₂Aux ℤ (b : ι → M) (b : ι → M) B).det := by
  -- Transport `b` along `b.indexEquiv b'` so both bases share one index type; reindexing only
  -- permutes the matrix, which leaves its determinant alone.
  let c := b.reindex (b.indexEquiv b')
  have hcb : (toMatrix₂Aux ℤ (c : ι' → M) (c : ι' → M) B).det =
      (toMatrix₂Aux ℤ (b : ι → M) (b : ι → M) B).det := by
    simp [c, Module.Basis.coe_reindex]
  have hcast : ((c.toMatrix b').map (algebraMap ℤ S)).det = ((c.toMatrix b').det : S) := by
    simp [algebraMap_int_eq, ← Int.cast_det]
  have hu : IsUnit ((c.toMatrix b').det) := by
    simpa [Module.Basis.det_apply] using c.isUnit_det b'
  rw [← hcb, ← toMatrix₂Aux_mul_map_basis_toMatrix B c c b' b', Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, hcast]
  rcases Int.isUnit_eq_one_or hu with h | h <;> rw [h] <;> simp [mul_comm]

end Determinant

end LinearMap
