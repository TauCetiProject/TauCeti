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
import Mathlib.Algebra.Star.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.KernelExtension

/-!
# The orthogonal complement of a nonsingular frame

Let `G` be a nonsingular square matrix over a field `F` with an involution, viewed as the Gram
matrix `(x, y) ↦ star x ⬝ᵥ G *ᵥ y` of a sesquilinear form on `F^m`, and let `P` be an `m × k`
frame whose Gram matrix `Pᴴ * G * P` is invertible. The vectors `x` with `(Pᴴ * G) *ᵥ x = 0`, the
orthogonal complement of the column space of `P`, form a subspace of dimension `m - k` on which
the form is again nonsingular
(`Matrix.exists_injective_mulVec_and_mulVec_eq_zero_iff_and_det_ne_zero`): there is an
injective `m × (m - k)` matrix `K` whose column space is this complement and whose Gram matrix
`Kᴴ * G * K` has nonzero determinant.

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
  set f := (Pᴴ * G).mulVecLin
  have hPdet : IsUnit (Pᴴ * G * P).det := (isUnit_iff_isUnit_det _).1 hP
  have hu : (Pᴴ * G * P)⁻¹ * (Pᴴ * G * P) = 1 := nonsing_inv_mul _ hPdet
  -- `x ↦ (Pᴴ * G) *ᵥ x` is onto, with the section `y ↦ P *ᵥ (Pᴴ * G * P)⁻¹ *ᵥ y`
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun y ↦
    ⟨P *ᵥ ((Pᴴ * G * P)⁻¹ *ᵥ y), by
      rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hPdet, one_mulVec]⟩
  have hdim : Module.finrank F (LinearMap.ker f) = Fintype.card c := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at h
    omega
  -- a left-invertible matrix `y` whose column space is the kernel of `f`, reindexed along `c`
  obtain ⟨y, l, hl, hy⟩ := (LinearMap.ker f).exists_matrix_mul_eq_one_range_mulVecLin_eq
  let e : c ≃ Fin (Module.finrank F (LinearMap.ker f)) := Fintype.equivFinOfCardEq hdim.symm
  let K : Matrix m c F := y.submatrix id e
  have hK : K.mulVec = y.mulVec ∘ fun z ↦ z ∘ e.symm :=
    funext fun z ↦ submatrix_mulVec_equiv y z id e
  have hinj : Function.Injective K.mulVec := by
    rw [hK]
    exact (mulVec_injective_of_mul_eq_one hl).comp e.symm.surjective.injective_comp_right
  have hsurj : Function.Surjective fun z : c → F ↦ z ∘ e.symm := fun w ↦ ⟨w ∘ e, by ext; simp⟩
  have hmem (x : m → F) : (Pᴴ * G) *ᵥ x = 0 ↔ x ∈ Set.range K.mulVec := by
    rw [hK, hsurj.range_comp]
    exact (SetLike.ext_iff.1 hy x).symm.trans LinearMap.mem_range
  refine ⟨K, hinj, hmem, fun hdet ↦ ?_⟩
  obtain ⟨z, hz0, hz⟩ := exists_mulVec_eq_zero_iff.2 hdet
  -- `K *ᵥ z` is orthogonal to the columns of `P` and of `K`, hence to every vector
  have hPz : (Pᴴ * G) *ᵥ (K *ᵥ z) = 0 := (hmem _).2 ⟨z, rfl⟩
  have hKz : (Kᴴ * G) *ᵥ (K *ᵥ z) = 0 := by rw [mulVec_mulVec, hz]
  have horth (u : m → F) : star u ⬝ᵥ G *ᵥ (K *ᵥ z) = 0 := by
    -- `u` is a combination of the columns of `P` and a vector of the kernel of `f`
    obtain ⟨_, ⟨a, rfl⟩, w, ⟨-, hw⟩, rfl⟩ :=
      Submodule.mem_sup.1 ((sup_inf_ker_eq_of_mul_eq_one hu le_top).ge (Submodule.mem_top (x := u)))
    obtain ⟨z', rfl⟩ := (hmem w).1 hw
    rw [mulVecLin_apply, star_add, add_dotProduct, ← star_dotProduct_conjTranspose_mul_mulVec P,
      ← star_dotProduct_conjTranspose_mul_mulVec K, hPz, hKz, dotProduct_zero, dotProduct_zero,
      add_zero]
  have hGz : G *ᵥ (K *ᵥ z) = 0 := funext fun i ↦ by
    simpa using horth (Pi.single i 1)
  have hKz0 : K *ᵥ z = 0 := by
    by_contra h
    exact hG (exists_mulVec_eq_zero_iff.1 ⟨_, h, hGz⟩)
  exact hz0 (hinj (hKz0.trans (mulVec_zero K).symm))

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
