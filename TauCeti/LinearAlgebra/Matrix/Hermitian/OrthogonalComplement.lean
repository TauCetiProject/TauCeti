/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.LinearAlgebra.Matrix.Hermitian.RepresentationCount
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Determinant.OrthogonalComplement
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Semilocal
import TauCeti.LinearAlgebra.Matrix.OrthogonalComplement
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The orthogonal complement of a nonsingular frame

Let `G` be a nonsingular square matrix over a field `F` with an involution, viewed as the Gram
matrix `(x, y) ↦ star x ⬝ᵥ G *ᵥ y` of a sesquilinear form on `F^m`, and let `P` be an `m × k`
frame whose Gram matrix `Pᴴ * G * P` is invertible. The vectors `x` with `(Pᴴ * G) *ᵥ x = 0`, the
orthogonal complement of the column space of `P`, form a subspace of dimension `m - k` on which
the form is again nonsingular
(`Matrix.exists_injective_mulVec_and_mulVec_eq_zero_iff_and_det_ne_zero`): there is an
injective `m × (m - k)` matrix `K` whose column space is this complement and whose Gram matrix
`Kᴴ * G * K` has nonzero determinant. The frame `P` completes to an invertible matrix `g`
(`TauCeti.orbit_submatrix_one`), and `K` is the basis of the complement built from `g` in
`TauCeti/LinearAlgebra/Matrix/OrthogonalComplement.lean`, whose Gram determinant is given by
Jacobi's identity (`Matrix.det_transpose_map_mul_mul_eq_map_det_mul_det`).

Through `K`, the representations of a Gram matrix `B` whose columns are orthogonal to `P` are
the representations of `B` in the complement: multiplication by `K` is a bijection
(`Matrix.mulLeftHermitianRepresentationEquiv`), so the two counts agree
(`Matrix.natCard_conjTranspose_mul_mul_eq_and_mul_eq_zero`), and so do the counts of embeddings
(`Matrix.natCard_conjTranspose_mul_mul_eq_and_mul_eq_zero_and_injective`). This is how a
nonsingular subspace is split off when counting isometries of hermitian spaces, for instance over
finite fields.

## Main definitions

* `Matrix.mulLeftHermitianRepresentationEquiv`: multiplication by `K`, from the representations of
  `B` in `Kᴴ * G * K` to the representations of `B` in `G` that are orthogonal to `P`.

## References

* Z.-X. Wan, *Geometry of Classical Groups over Finite Fields*, Science Press, 2002,
  the chapter on unitary geometry.
-/

public section

namespace Matrix

section Field

variable {F : Type*} [Field F] [StarRing F] {m k c : Type*} [Fintype m] [Fintype k]
  [DecidableEq k]

/-- **The orthogonal complement of a nonsingular frame.** Let `G` be a square matrix with nonzero
determinant over a field with an involution, and `P` an `m × k` frame whose Gram matrix
`Pᴴ * G * P` is invertible. Then there is an injective matrix `K`, with columns indexed by any
type `c` of cardinality `m - k`, whose column space is the orthogonal complement
`{x | (Pᴴ * G) *ᵥ x = 0}` of `P`, and whose Gram matrix `Kᴴ * G * K` has nonzero determinant. -/
theorem exists_injective_mulVec_and_mulVec_eq_zero_iff_and_det_ne_zero [DecidableEq m]
    [Fintype c] [DecidableEq c] (hc : Fintype.card c = Fintype.card m - Fintype.card k)
    {G : Matrix m m F} (hG : G.det ≠ 0) {P : Matrix m k F} (hP : IsUnit (Pᴴ * G * P)) :
    ∃ K : Matrix m c F,
      Function.Injective K.mulVec ∧ (∀ x, (Pᴴ * G) *ᵥ x = 0 ↔ x ∈ Set.range K.mulVec) ∧
        (Kᴴ * G * K).det ≠ 0 := by
  have hPdet : IsUnit (Pᴴ * G * P).det := (isUnit_iff_isUnit_det _).1 hP
  -- `(Pᴴ * G * P)⁻¹ * (Pᴴ * G)` is a left inverse of `P`, so `#k ≤ #m` and `m ≃ k ⊕ c`
  have hl : (Pᴴ * G * P)⁻¹ * (Pᴴ * G) * P = 1 := by
    rw [Matrix.mul_assoc]
    exact nonsing_inv_mul _ hPdet
  obtain ⟨e⟩ : Nonempty (k ⊕ c ≃ m) := ⟨Fintype.equivOfCardEq <| by
    have := card_le_card_of_mul_eq_one hl
    rw [Fintype.card_sum, hc]
    omega⟩
  -- `P` is the block of columns `e (k)` of an invertible matrix `g`
  obtain ⟨g, hgu, rfl⟩ : ∃ g : Matrix m m F, IsUnit g ∧ g.submatrix id (e ∘ Sum.inl) = P := by
    obtain ⟨g, hg⟩ :
        P ∈ MulAction.orbit (GL m F) ((1 : Matrix m m F).submatrix id (e ∘ Sum.inl)) := by
      rw [TauCeti.orbit_submatrix_one (e.injective.comp Sum.inl_injective)]
      exact ⟨_, hl⟩
    refine ⟨g, g.isUnit, ?_⟩
    rw [← hg]
    dsimp only
    rw [GeneralLinearGroup.smul_def, ← @Equiv.coe_refl m, mul_submatrix_one, Equiv.refl_symm,
      Equiv.coe_refl, Function.id_comp]
  -- `H` is the inverse of the Gram matrix `gᴴ * G * g`
  have hgdet : IsUnit (gᴴ * G * g).det := by
    have hg := ((isUnit_iff_isUnit_det g).1 hgu).ne_zero
    rw [det_mul, det_mul, det_conjTranspose, isUnit_iff_ne_zero]
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.2 hg) hG) hg
  set H := (gᴴ * G * g)⁻¹
  have hH : H * ((g.map (starRingEnd F))ᵀ * G * g) = 1 := by
    rw [transpose_map_starRingEnd]
    exact nonsing_inv_mul _ hgdet
  -- `K = g * H_{·, c}` is the basis of the complement of `P` from `Matrix.OrthogonalComplement`
  refine ⟨g * H.submatrix id (e ∘ Sum.inr),
    mulVec_injective_of_mul_eq_one (submatrix_mul_mul_submatrix_eq_one hH e),
    fun x ↦ ⟨fun hx ↦ ?_, ?_⟩, ?_⟩
  · exact ⟨_, (eq_mulVec_of_mulVec_eq_zero hH e (by rwa [transpose_map_starRingEnd])).symm⟩
  · rintro ⟨z, rfl⟩
    rw [mulVec_mulVec, ← transpose_map_starRingEnd, transpose_map_submatrix_mul_mul_eq_zero hH e,
      zero_mulVec]
  · -- Jacobi: `det (Kᴴ * G * K) = star (det H * det (Pᴴ * G * P))`
    rw [← transpose_map_starRingEnd, det_transpose_map_mul_mul_eq_map_det_mul_det hH e,
      transpose_map_starRingEnd, starRingEnd_apply, star_ne_zero]
    exact mul_ne_zero (isUnit_nonsing_inv_det _ hgdet).ne_zero hPdet.ne_zero

end Field

section CommSemiring

variable {R : Type*} [CommSemiring R] [StarRing R] {m n c l : Type*} [Fintype m] [Fintype c]

variable {G : Matrix m m R} {A : Matrix l m R} {K : Matrix m c R}

/-- **Representations orthogonal to a subspace.** Let `K` be an injective matrix whose column
space is the kernel of a matrix `A`. Multiplication by `K`, `Z ↦ K * Z`, identifies the
representations of `B` in the Gram matrix `Kᴴ * G * K` with the representations `Y` of `B` in `G`
that satisfy `A * Y = 0`. -/
noncomputable def mulLeftHermitianRepresentationEquiv (hK : Function.Injective K.mulVec)
    (hAK : ∀ x, A *ᵥ x = 0 ↔ x ∈ Set.range K.mulVec) (B : Matrix n n R) :
    {Z : Matrix c n R // Zᴴ * (Kᴴ * G * K) * Z = B} ≃
      {Y : Matrix m n R // Yᴴ * G * Y = B ∧ A * Y = 0} :=
  Equiv.ofBijective (fun Z ↦ ⟨K * Z.val,
      by simpa [conjTranspose_mul, Matrix.mul_assoc] using Z.property, by
        -- the columns of `K` lie in the kernel of `A`
        rw [← Matrix.mul_assoc, mul_eq_zero_iff_range_mulVecLin_le_ker (y := K) |>.2 (by
          rintro _ ⟨z, rfl⟩
          exact (hAK _).2 ⟨z, rfl⟩), Matrix.zero_mul]⟩)
    ⟨fun _ _ h ↦ Subtype.ext (mul_left_cancel_of_mulVec_injective hK (congrArg Subtype.val h)),
      fun ⟨Y, hYB, hAY⟩ ↦ by
        -- every column of `Y` lies in the column space of `K`
        obtain ⟨Z, rfl⟩ := exists_mul_eq_of_range_le (L := K) (L' := Y) fun j ↦
          LinearMap.mem_range.2 <| (hAK (Y.col j)).1 <| by
            rw [← col_mul_eq_mulVec_col, hAY, col_zero, Pi.zero_apply]
        exact ⟨⟨Z, by simpa [conjTranspose_mul, Matrix.mul_assoc] using hYB⟩, rfl⟩⟩

/-- The equivalence `Matrix.mulLeftHermitianRepresentationEquiv` is multiplication by `K`. -/
@[simp]
theorem coe_mulLeftHermitianRepresentationEquiv_apply (hK : Function.Injective K.mulVec)
    (hAK : ∀ x, A *ᵥ x = 0 ↔ x ∈ Set.range K.mulVec) {B : Matrix n n R}
    (Z : {Z : Matrix c n R // Zᴴ * (Kᴴ * G * K) * Z = B}) :
    (mulLeftHermitianRepresentationEquiv hK hAK B Z : Matrix m n R) = K * Z.val := by
  rfl

/-- **Representations orthogonal to a subspace.** Let `K` be an injective matrix whose column
space is the kernel of a matrix `A`. Multiplication by `K` identifies the representations of `B`
in the Gram matrix `Kᴴ * G * K` with the representations `Y` of `B` in `G` that satisfy
`A * Y = 0`. -/
theorem natCard_conjTranspose_mul_mul_eq_and_mul_eq_zero (hK : Function.Injective K.mulVec)
    (hAK : ∀ x, A *ᵥ x = 0 ↔ x ∈ Set.range K.mulVec) (B : Matrix n n R) :
    Nat.card {Y : Matrix m n R // Yᴴ * G * Y = B ∧ A * Y = 0} =
      hermitianRepresentationCount (Kᴴ * G * K) B := by
  rw [hermitianRepresentationCount_def]
  exact (Nat.card_congr (mulLeftHermitianRepresentationEquiv hK hAK B)).symm

/-- **Embeddings orthogonal to a subspace.** Let `K` be an injective matrix whose column space is
the kernel of a matrix `A`. Multiplication by `K` identifies the embeddings of `B` into the Gram
matrix `Kᴴ * G * K` with the embeddings `Y` of `B` into `G` that satisfy `A * Y = 0`. -/
theorem natCard_conjTranspose_mul_mul_eq_and_mul_eq_zero_and_injective [Fintype n]
    (hK : Function.Injective K.mulVec) (hAK : ∀ x, A *ᵥ x = 0 ↔ x ∈ Set.range K.mulVec)
    (B : Matrix n n R) :
    Nat.card {Y : Matrix m n R //
        Yᴴ * G * Y = B ∧ A * Y = 0 ∧ Function.Injective Y.mulVecLin} =
      hermitianEmbeddingCount (Kᴴ * G * K) B := by
  rw [hermitianEmbeddingCount_def]
  refine (Nat.card_congr <| (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans <|
    ((mulLeftHermitianRepresentationEquiv hK hAK B).subtypeEquiv fun Z ↦ ?_).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans <|
        Equiv.subtypeEquivRight fun _ ↦ and_assoc).symm
  rw [coe_mulLeftHermitianRepresentationEquiv_apply, mulVecLin_mul, LinearMap.coe_comp]
  exact (hK.of_comp_iff _).symm

end CommSemiring

end Matrix
