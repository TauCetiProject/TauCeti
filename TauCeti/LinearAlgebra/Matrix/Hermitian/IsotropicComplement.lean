/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.Hermitian.RepresentationCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Block.Kernel
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Hermitian.OrthogonalComplement
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# The orthogonal complement of an isotropic frame

Let `G` be a nonsingular hermitian matrix over a field `F` with an involution, viewed as the Gram
matrix of a hermitian form on `F^m`, and let `P` be an injective `m × k` matrix with
`Pᴴ * G * P = 0`: its columns are a basis of a totally isotropic subspace `I`. Then `I` lies in its
orthogonal complement `{x | (Pᴴ * G) *ᵥ x = 0}`, and the form on `I^⊥ / I` is nonsingular of
dimension `m - 2k`. In coordinates
(`Matrix.IsHermitian.exists_injective_fromCols_mulVec_and_mulVec_eq_zero_iff_and_det_ne_zero`):
there is an `m × (m - 2k)` matrix `K` such that the columns of `(P | K)` are a basis of `I^⊥` and
the Gram matrix `Kᴴ * G * K` of `I^⊥ / I` has nonzero determinant.

This counts the isometric embeddings of a degenerate hermitian space. An embedding of an orthogonal
sum `A ⊕ D` is an embedding `P` of `A` together with an embedding `Y` of `D` that is orthogonal to
`P` and independent of it (`Matrix.IsHermitian.hermitianEmbeddingEquivFromBlocks`). If `A = 0`,
then `Y` is an embedding of `D` into `I^⊥ / I` together with an arbitrary lift to `I^⊥`, and there
are `#F ^ (k * n)` lifts for `D` of size `n`
(`Matrix.IsHermitian.natCard_conjTranspose_mul_mul_eq_and_mul_eq_zero_and_injective_fromCols`).
A singular hermitian matrix `B` has such a zero summand: a vector `w` with `B *ᵥ w = 0` and
`w i₀ ≠ 0` spans a line of the radical, and the principal submatrix of `B` that omits `i₀` is the
form on a complement. The matrix identity behind this holds over any star semiring
(`Matrix.IsHermitian.conjTranspose_updateCol_mul_mul_updateCol_submatrix_sumCompl`).

## References

* Z.-X. Wan, *Geometry of Classical Groups over Finite Fields*, Science Press, 2002,
  the chapter on unitary geometry.
* Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of local densities*,
  arXiv:1908.01701v3, proof of Theorem 3.5.1.
-/

public section

namespace Matrix

variable {m k n c : Type*} [Fintype m]

section Complement

variable [Fintype k] [Fintype c]

/-- **The orthogonal complement of an isotropic frame.** Let `G` be a hermitian matrix with nonzero
determinant over a field with an involution, and `P` an injective `m × k` matrix with
`Pᴴ * G * P = 0`. Then there is a matrix `K`, with columns indexed by any type `c` of cardinality
`m - 2k`, such that `(P | K)` is injective with column space the orthogonal complement
`{x | (Pᴴ * G) *ᵥ x = 0}` of `P`, and such that the Gram matrix `Kᴴ * G * K` has nonzero
determinant. -/
theorem IsHermitian.exists_injective_fromCols_mulVec_and_mulVec_eq_zero_iff_and_det_ne_zero
    {F : Type*} [Field F] [StarRing F] [DecidableEq m] [DecidableEq c]
    (hc : Fintype.card c = Fintype.card m - 2 * Fintype.card k) {G : Matrix m m F}
    (hG : G.IsHermitian) (hdet : G.det ≠ 0) {P : Matrix m k F}
    (hP : Function.Injective P.mulVec) (hPG : Pᴴ * G * P = 0) :
    ∃ K : Matrix m c F,
      Function.Injective (fromCols P K).mulVec ∧
        (∀ x, (Pᴴ * G) *ᵥ x = 0 ↔ x ∈ Set.range (fromCols P K).mulVec) ∧
          (Kᴴ * G * K).det ≠ 0 := by
  classical
  -- choose `U` with `Pᴴ * G * U = 1`; the Gram matrix of `(P | U)` is then invertible
  obtain ⟨L, hL⟩ := exists_mul_eq_one_of_linearIndependent_col (mulVec_injective_iff.1 hP)
  obtain ⟨U, hPU⟩ : ∃ U : Matrix m k F, Pᴴ * G * U = 1 :=
    ⟨G⁻¹ * Lᴴ, conjTranspose_mul_mul_mul_conjTranspose_eq_one
      (mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)) hL⟩
  have hUP : Uᴴ * G * P = 1 := hG.conjTranspose_mul_mul_eq_one_of_eq_one hPU
  have hunit : IsUnit ((fromCols P U)ᴴ * G * fromCols P U) := by
    rw [hG.conjTranspose_fromCols_mul_mul_fromCols, hPG, hPU, conjTranspose_one]
    refine IsUnit.of_mul_eq_one (Matrix.fromBlocks (-(Uᴴ * G * U)) 1 1 0) ?_
    simp [fromBlocks_multiply]
  -- `K` is a basis of the orthogonal complement of the nonsingular frame `(P | U)`
  obtain ⟨K, hK, hKker, hKdet⟩ := exists_injective_mulVec_and_mulVec_eq_zero_iff_and_det_ne_zero
    (c := c) (by rw [hc, Fintype.card_sum, two_mul]) hdet hunit
  have hker (x : m → F) :
      ((fromCols P U)ᴴ * G) *ᵥ x = 0 ↔ (Pᴴ * G) *ᵥ x = 0 ∧ (Uᴴ * G) *ᵥ x = 0 := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mulVec,
      ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  have hKz (z : c → F) : (Pᴴ * G) *ᵥ K *ᵥ z = 0 ∧ (Uᴴ * G) *ᵥ K *ᵥ z = 0 :=
    (hker _).1 ((hKker _).2 ⟨z, rfl⟩)
  -- pairing `P *ᵥ a + K *ᵥ z` with `U` recovers `a`
  have hcoord (v : k ⊕ c → F) : (Uᴴ * G) *ᵥ fromCols P K *ᵥ v = v ∘ Sum.inl := by
    rw [fromCols_mulVec, mulVec_add, (hKz _).2, mulVec_mulVec, hUP, one_mulVec, add_zero]
  refine ⟨K, fun v w hvw ↦ ?_, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩, hKdet⟩
  · have hinl : v ∘ Sum.inl = w ∘ Sum.inl := by rw [← hcoord, ← hcoord, hvw]
    have hinr : v ∘ Sum.inr = w ∘ Sum.inr := hK <| by
      simpa [fromCols_mulVec, hinl] using hvw
    rw [← Sum.elim_comp_inl_inr v, ← Sum.elim_comp_inl_inr w, hinl, hinr]
  · -- `x - P *ᵥ a` is orthogonal to `P` and to `U`, where `a` pairs `x` with `U`
    obtain ⟨z, hz⟩ := (hKker (x - P *ᵥ (Uᴴ * G) *ᵥ x)).1 <| (hker _).2 ⟨by
      rw [mulVec_sub, hx, mulVec_mulVec, hPG, zero_mulVec, sub_zero], by
      rw [mulVec_sub, mulVec_mulVec _ _ P, hUP, one_mulVec, sub_self]⟩
    exact ⟨Sum.elim ((Uᴴ * G) *ᵥ x) z, by
      rw [fromCols_mulVec_sumElim, hz, add_sub_cancel]⟩
  · rintro ⟨v, rfl⟩
    rw [fromCols_mulVec, mulVec_add, (hKz _).1, mulVec_mulVec, hPG, zero_mulVec, add_zero]

variable [Fintype n] {R : Type*} [CommRing R] [StarRing R] {G : Matrix m m R} {P : Matrix m k R}
  {K : Matrix m c R}

omit [Fintype n] in
/-- If `(P | K)` maps into the orthogonal complement of an isotropic `P`, then the form on the
coordinates `(W, Z)` with respect to `(P | K)` is that of `Kᴴ * G * K` on `Z`. -/
private theorem conjTranspose_fromRows_mul_gram_fromCols_mul_fromRows
    (hG : G.IsHermitian) (hPG : Pᴴ * G * P = 0) (hPK : Pᴴ * G * K = 0) (W : Matrix k n R)
    (Z : Matrix c n R) :
    (fromRows W Z)ᴴ * ((fromCols P K)ᴴ * G * fromCols P K) * fromRows W Z =
      Zᴴ * (Kᴴ * G * K) * Z := by
  rw [hG.conjTranspose_fromCols_mul_mul_fromCols, hPG, hPK, conjTranspose_zero,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp

/-- **Extensions of an isotropic frame.** Let `G` be hermitian, and let `(P | K)` be injective with
column space the orthogonal complement `{x | (Pᴴ * G) *ᵥ x = 0}` of `P`; in particular `P` is
isotropic. The representations `Y` of `D` in `G` that are orthogonal to `P` and for which
`(P | Y)` is injective are the matrices `P * W + K * Z`, where `Z` is an embedding of `D` in
`Kᴴ * G * K` and `W` is arbitrary. So their number is `#R ^ (k * n)` times the number of embeddings
of `D` in `Kᴴ * G * K`. -/
theorem IsHermitian.natCard_conjTranspose_mul_mul_eq_and_mul_eq_zero_and_injective_fromCols
    (hG : G.IsHermitian) (hK : Function.Injective (fromCols P K).mulVec)
    (hker : ∀ x, (Pᴴ * G) *ᵥ x = 0 ↔ x ∈ Set.range (fromCols P K).mulVec) (D : Matrix n n R) :
    Nat.card {Y : Matrix m n R // Yᴴ * G * Y = D ∧ (Pᴴ * G) * Y = 0 ∧
        Function.Injective (fromCols P Y).mulVecLin} =
      Nat.card R ^ (Fintype.card k * Fintype.card n) *
        hermitianEmbeddingCount (Kᴴ * G * K) D := by
  classical
  -- `Pᴴ * G` vanishes on the column space of `(P | K)`
  have h0 : Pᴴ * G * fromCols P K = 0 := mul_eq_zero_iff_range_mulVecLin_le_ker.2 <| by
    rintro _ ⟨z, rfl⟩
    exact (hker _).2 ⟨z, rfl⟩
  rw [mul_fromCols, ← fromCols_zero, fromCols_ext_iff] at h0
  obtain ⟨hPG, hPK⟩ := h0
  have hcard : Nat.card (Matrix k n R) = Nat.card R ^ (Fintype.card k * Fintype.card n) := by
    rw [card_matrix, Nat.card_eq_fintype_card (α := k), Nat.card_eq_fintype_card (α := n), mul_comm]
  have hgram := conjTranspose_fromRows_mul_gram_fromCols_mul_fromRows (n := n) hG hPG hPK
  -- `Z' ↦ (P | K) * Z'` is onto the representations that are orthogonal to `P`
  let E := mulLeftHermitianRepresentationEquiv (G := G) hK hker D
  have hE Z' : (E Z').val = fromCols P K * Z'.val :=
    coe_mulLeftHermitianRepresentationEquiv_apply hK hker Z'
  -- so `(W, Z) ↦ P * W + K * Z` is a bijection from the pairs with `Z` an embedding of `D`
  rw [hermitianEmbeddingCount_def, ← hcard, ← Nat.card_prod]
  let φ (s : Matrix k n R × {Z : Matrix c n R //
      Zᴴ * (Kᴴ * G * K) * Z = D ∧ Function.Injective Z.mulVecLin}) :
      {Y : Matrix m n R // Yᴴ * G * Y = D ∧ (Pᴴ * G) * Y = 0 ∧
        Function.Injective (fromCols P Y).mulVecLin} :=
    ⟨fromCols P K * fromRows s.1 s.2.val, by
      have h := (E ⟨fromRows s.1 s.2.val, (hgram _ _).trans s.2.property.1⟩).property
      rw [hE] at h
      exact ⟨h.1, h.2, (mulVec_injective_fromCols_fromCols_mul_fromRows_iff hK _).2 s.2.property.2⟩⟩
  refine (Nat.card_congr (Equiv.ofBijective φ
    ⟨fun s t hst ↦ ?_, fun ⟨Y, hY, hPY, hYinj⟩ ↦ ?_⟩)).symm
  · have h := fromRows_inj (mul_left_cancel_of_mulVec_injective hK (congrArg Subtype.val hst))
    exact Prod.ext h.1 (Subtype.ext h.2)
  · obtain ⟨⟨Z', hZ'⟩, hZY⟩ := E.surjective ⟨Y, hY, hPY⟩
    obtain rfl : fromCols P K * Z' = Y := (hE _).symm.trans (congrArg Subtype.val hZY)
    obtain ⟨W, Z, rfl⟩ : ∃ W Z, Z' = fromRows W Z := ⟨_, _, (fromRows_toRows Z').symm⟩
    exact ⟨⟨W, Z, (hgram _ _).symm.trans hZ',
      (mulVec_injective_fromCols_fromCols_mul_fromRows_iff hK _).1 hYinj⟩, rfl⟩

end Complement

section Radical

variable [Fintype n] [DecidableEq n]

/-- **Splitting off a vector of the radical.** Let `B` be a hermitian matrix, `w` a vector with
`B *ᵥ w = 0`, and `Q` the identity matrix with its column `i₀` replaced by `w`. Then `Qᴴ * B * Q` is
the orthogonal sum of the zero form at the index `i₀` and of the principal submatrix of `B` that
omits `i₀`. The determinant of `Q` is `w i₀` (`Matrix.det_one_updateCol`), so if `w i₀` is a unit
this is the form `B` in the basis obtained from the standard one by replacing the vector at `i₀` by
`w`. -/
theorem IsHermitian.conjTranspose_updateCol_mul_mul_updateCol_submatrix_sumCompl
    {R : Type*} [Semiring R] [StarRing R] {B : Matrix n n R} (hB : B.IsHermitian) {w : n → R}
    (hw : B *ᵥ w = 0) (i₀ : n) :
    (((1 : Matrix n n R).updateCol i₀ w)ᴴ * B * (1 : Matrix n n R).updateCol i₀ w).submatrix
        (Equiv.sumCompl (· = i₀)) (Equiv.sumCompl (· = i₀)) =
      Matrix.fromBlocks 0 0 0 (B.submatrix Subtype.val Subtype.val) := by
  set Q := (1 : Matrix n n R).updateCol i₀ w with hQ
  have hBQ : Qᴴ * B * Q = Qᴴ * B.updateCol i₀ 0 := by
    rw [Matrix.mul_assoc, hQ, mul_updateCol, Matrix.mul_one, hw]
  -- the column `i₀` of `Qᴴ * B * Q` vanishes, and so does the row `i₀`
  have hcol (i : n) : (Qᴴ * B * Q) i i₀ = 0 := by
    rw [hBQ, Matrix.mul_apply]
    simp
  have hrow (j : n) : (Qᴴ * B * Q) i₀ j = 0 := by
    rw [← (isHermitian_conjTranspose_mul_mul Q hB).apply, hcol, star_zero]
  ext (⟨i, rfl⟩ | ⟨i, hi⟩) (⟨j, rfl⟩ | ⟨j, hj⟩)
  · simpa using hrow _
  · simpa using hrow _
  · simpa using hcol _
  · rw [submatrix_apply, hBQ, Matrix.mul_apply]
    simp [hQ, hi, hj, Matrix.one_apply, apply_ite star]

end Radical

end Matrix
