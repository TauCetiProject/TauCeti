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
the representations of `B` in the complement
(`Matrix.natCard_conjTranspose_mul_mul_eq_and_mul_eq_zero`). This is how a nonsingular subspace
is split off when counting isometries of hermitian spaces, for instance over finite fields.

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
  have hJ : Pᴴ * G * P * (Pᴴ * G * P)⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hP)
  -- `x ↦ (Pᴴ * G) *ᵥ x` is onto, with the section `y ↦ P *ᵥ (Pᴴ * G * P)⁻¹ *ᵥ y`
  have hsect (y : k → F) : (Pᴴ * G) *ᵥ (P *ᵥ ((Pᴴ * G * P)⁻¹ *ᵥ y)) = y := by
    rw [mulVec_mulVec, mulVec_mulVec, hJ, one_mulVec]
  have hrange : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.2 fun y ↦ ⟨_, hsect y⟩
  have hdim : Module.finrank F (LinearMap.ker f) = Fintype.card m - Fintype.card k := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at h
    omega
  -- the columns of `K` are a basis of the kernel of `f`
  let b := (Module.finBasisOfFinrankEq F (LinearMap.ker f) hdim).reindex
    (Fintype.equivFinOfCardEq hc).symm
  let K : Matrix m c F := of fun i j ↦ (b j : m → F) i
  have hK (z : c → F) :
      K *ᵥ z = ((b.equivFun.symm z : LinearMap.ker f) : m → F) := by
    ext i
    simp [K, mulVec, dotProduct, Module.Basis.equivFun_symm_apply, mul_comm]
  have hinj : Function.Injective K.mulVec := fun z z' h ↦ by
    rw [hK, hK] at h
    exact b.equivFun.symm.injective (Subtype.ext h)
  have hmem (x : m → F) : (Pᴴ * G) *ᵥ x = 0 ↔ x ∈ Set.range K.mulVec := by
    refine ⟨fun hx ↦ ⟨b.equivFun ⟨x, hx⟩, by rw [hK, LinearEquiv.symm_apply_apply]⟩, ?_⟩
    rintro ⟨z, rfl⟩
    rw [hK]
    exact (b.equivFun.symm z).property
  refine ⟨K, hinj, hmem, fun hdet ↦ ?_⟩
  obtain ⟨z, hz0, hz⟩ := exists_mulVec_eq_zero_iff.2 hdet
  -- `K *ᵥ z` is orthogonal to the columns of `P` and of `K`, hence to every vector
  have hy : (Pᴴ * G) *ᵥ (K *ᵥ z) = 0 := (hmem _).2 ⟨z, rfl⟩
  have hKy : (Kᴴ * G) *ᵥ (K *ᵥ z) = 0 := by rw [mulVec_mulVec, hz]
  have horth (u : m → F) : star u ⬝ᵥ G *ᵥ (K *ᵥ z) = 0 := by
    set a := (Pᴴ * G * P)⁻¹ *ᵥ ((Pᴴ * G) *ᵥ u)
    obtain ⟨z', hz'⟩ := (hmem (u - P *ᵥ a)).1 (by rw [mulVec_sub, hsect, sub_self])
    have hu : u = P *ᵥ a + K *ᵥ z' := by rw [hz', add_sub_cancel]
    rw [hu, star_add, add_dotProduct, ← star_dotProduct_conjTranspose_mul_mulVec P,
      ← star_dotProduct_conjTranspose_mul_mulVec K, hy, hKy, dotProduct_zero, dotProduct_zero,
      add_zero]
  have hGy : G *ᵥ (K *ᵥ z) = 0 := funext fun i ↦ by
    simpa using horth (Pi.single i 1)
  have hy0 : K *ᵥ z = 0 := by
    by_contra h
    exact hG (exists_mulVec_eq_zero_iff.1 ⟨_, h, hGy⟩)
  exact hz0 (hinj (hy0.trans (mulVec_zero K).symm))

end Field

section CommSemiring

variable {R : Type*} [CommSemiring R] [StarRing R] {m n c l : Type*} [Fintype m] [Fintype c]

/-- **Representations orthogonal to a subspace.** Let `K` be an injective matrix whose column
space is the kernel of a matrix `A`. Multiplication by `K` identifies the representations of `B`
in the Gram matrix `Kᴴ * G * K` with the representations `Y` of `B` in `G` that satisfy
`A * Y = 0`. -/
theorem natCard_conjTranspose_mul_mul_eq_and_mul_eq_zero
    {G : Matrix m m R} {A : Matrix l m R} {K : Matrix m c R} (hK : Function.Injective K.mulVec)
    (hAK : ∀ x, A *ᵥ x = 0 ↔ x ∈ Set.range K.mulVec) (B : Matrix n n R) :
    Nat.card {Y : Matrix m n R // Yᴴ * G * Y = B ∧ A * Y = 0} =
      hermitianRepresentationCount (Kᴴ * G * K) B := by
  classical
  rw [hermitianRepresentationCount_def]
  have hAK0 : A * K = 0 := by
    ext i j
    have h := (hAK (K *ᵥ Pi.single j 1)).2 ⟨_, rfl⟩
    rw [mulVec_mulVec, mulVec_single_one] at h
    exact congrFun h i
  refine (Nat.card_congr (Equiv.ofBijective
    (fun Z : {Z : Matrix c n R // Zᴴ * (Kᴴ * G * K) * Z = B} ↦
      (⟨K * Z.val, by simpa [conjTranspose_mul, Matrix.mul_assoc] using Z.property, by
        rw [← Matrix.mul_assoc, hAK0, Matrix.zero_mul]⟩ :
        {Y : Matrix m n R // Yᴴ * G * Y = B ∧ A * Y = 0})) ⟨?_, ?_⟩)).symm
  · -- `K` is injective on columns
    rintro ⟨Z, hZ⟩ ⟨Z', hZ'⟩ h
    refine Subtype.ext (Matrix.ext_col fun j ↦ hK ?_)
    have h' := congrArg (fun Y : {Y : Matrix m n R // Yᴴ * G * Y = B ∧ A * Y = 0} ↦
      Y.val.col j) h
    simpa only [col_mul_eq_mulVec_col] using h'
  · -- every column of `Y` lies in the column space of `K`
    rintro ⟨Y, hYB, hAY⟩
    have hcol (j : n) : ∃ z, K *ᵥ z = Y.col j := (hAK (Y.col j)).1 (by
      rw [← col_mul_eq_mulVec_col, hAY, col_zero, Pi.zero_apply])
    choose z hz using hcol
    have hKZ : K * (of z)ᵀ = Y := Matrix.ext_col fun j ↦ by
      rw [col_mul_eq_mulVec_col, col_transpose, row_of, hz]
    refine ⟨⟨(of z)ᵀ, ?_⟩, Subtype.ext hKZ⟩
    rw [← hYB, ← hKZ]
    simp [conjTranspose_mul, Matrix.mul_assoc]

end CommSemiring

end Matrix
