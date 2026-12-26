/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.Hermitian.RepresentationCount
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Block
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
form on a complement
(`Matrix.IsHermitian.exists_conjTranspose_mul_mul_submatrix_sumCompl_eq_fromBlocks_zero`).

## Main definitions

* `Matrix.IsHermitian.hermitianEmbeddingEquivFromBlocks`: an embedding of `A ⊕ D` is an embedding
  of `A` and an embedding of `D`, orthogonal to each other and jointly injective.

## References

* Z.-X. Wan, *Geometry of Classical Groups over Finite Fields*, Science Press, 2002,
  the chapter on unitary geometry.
* Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of local densities*,
  arXiv:1908.01701v3, proof of Theorem 3.5.1.
-/

public section

namespace Matrix

variable {m k n c : Type*} [Fintype m]

section Split

/-- Two families of columns `P` and `Y` together have the block diagonal Gram matrix `A ⊕ D` for a
hermitian form `G` exactly when they have the Gram matrices `A` and `D` and are orthogonal. -/
theorem IsHermitian.conjTranspose_fromCols_mul_mul_fromCols_eq_fromBlocks_zero_iff {R : Type*}
    [Semiring R] [StarRing R] {G : Matrix m m R} (hG : G.IsHermitian) {P : Matrix m k R}
    {Y : Matrix m n R} {A : Matrix k k R} {D : Matrix n n R} :
    (fromCols P Y)ᴴ * G * fromCols P Y = Matrix.fromBlocks A 0 0 D ↔
      Pᴴ * G * P = A ∧ Yᴴ * G * Y = D ∧ (Pᴴ * G) * Y = 0 := by
  rw [hG.conjTranspose_fromCols_mul_mul_fromCols, fromBlocks_inj, conjTranspose_eq_zero]
  tauto

variable [Fintype k] [Fintype n] {R : Type*} [CommRing R] [StarRing R] {G : Matrix m m R}

/-- **Embeddings of an orthogonal sum.** For a hermitian form `G`, an injective representation of
the orthogonal sum `A ⊕ D` is an injective representation `P` of `A` together with a representation
`Y` of `D` that is orthogonal to `P` and for which `(P | Y)` is injective. -/
def IsHermitian.hermitianEmbeddingEquivFromBlocks (hG : G.IsHermitian) (A : Matrix k k R)
    (D : Matrix n n R) :
    {X : Matrix m (k ⊕ n) R //
        Xᴴ * G * X = Matrix.fromBlocks A 0 0 D ∧ Function.Injective X.mulVecLin} ≃
      Σ P : {P : Matrix m k R // Pᴴ * G * P = A ∧ Function.Injective P.mulVecLin},
        {Y : Matrix m n R // Yᴴ * G * Y = D ∧ (P.valᴴ * G) * Y = 0 ∧
          Function.Injective (fromCols P.val Y).mulVecLin} where
  toFun X :=
    have h := hG.conjTranspose_fromCols_mul_mul_fromCols_eq_fromBlocks_zero_iff.1
      ((fromCols_toCols X.val).symm ▸ X.property.1)
    have hX : Function.Injective (fromCols X.val.toCols₁ X.val.toCols₂).mulVecLin :=
      (fromCols_toCols X.val).symm ▸ X.property.2
    ⟨⟨X.val.toCols₁, h.1, fun x y hxy ↦ by
        have := @hX (Sum.elim x 0) (Sum.elim y 0) (by
          simp only [mulVecLin_apply] at hxy ⊢
          rw [fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, hxy])
        exact funext fun i ↦ congrFun this (.inl i)⟩,
      ⟨X.val.toCols₂, h.2.1, h.2.2, hX⟩⟩
  invFun s := ⟨fromCols s.fst.val s.snd.val,
    hG.conjTranspose_fromCols_mul_mul_fromCols_eq_fromBlocks_zero_iff.2
      ⟨s.fst.property.1, s.snd.property.1, s.snd.property.2.1⟩, s.snd.property.2.2⟩
  left_inv X := Subtype.ext (fromCols_toCols X.val)
  right_inv _ := Sigma.subtype_ext (Subtype.ext (toCols₁_fromCols _ _)) (toCols₂_fromCols _ _)

/-- The component of an embedding of `A ⊕ D` on `A` consists of its first columns. -/
@[simp]
theorem IsHermitian.hermitianEmbeddingEquivFromBlocks_apply_fst_val (hG : G.IsHermitian)
    (A : Matrix k k R) (D : Matrix n n R)
    (X : {X : Matrix m (k ⊕ n) R //
      Xᴴ * G * X = Matrix.fromBlocks A 0 0 D ∧ Function.Injective X.mulVecLin}) :
    (hG.hermitianEmbeddingEquivFromBlocks A D X).fst.val = X.val.toCols₁ :=
  (rfl)

/-- The component of an embedding of `A ⊕ D` on `D` consists of its last columns. -/
@[simp]
theorem IsHermitian.hermitianEmbeddingEquivFromBlocks_apply_snd_val (hG : G.IsHermitian)
    (A : Matrix k k R) (D : Matrix n n R)
    (X : {X : Matrix m (k ⊕ n) R //
      Xᴴ * G * X = Matrix.fromBlocks A 0 0 D ∧ Function.Injective X.mulVecLin}) :
    (hG.hermitianEmbeddingEquivFromBlocks A D X).snd.val = X.val.toCols₂ :=
  (rfl)

/-- The embedding of `A ⊕ D` with components `P` and `Y` is the matrix `(P | Y)`. -/
@[simp]
theorem IsHermitian.hermitianEmbeddingEquivFromBlocks_symm_apply_val (hG : G.IsHermitian)
    (A : Matrix k k R) (D : Matrix n n R)
    (s : Σ P : {P : Matrix m k R // Pᴴ * G * P = A ∧ Function.Injective P.mulVecLin},
      {Y : Matrix m n R // Yᴴ * G * Y = D ∧ (P.valᴴ * G) * Y = 0 ∧
        Function.Injective (fromCols P.val Y).mulVecLin}) :
    ((hG.hermitianEmbeddingEquivFromBlocks A D).symm s).val = fromCols s.fst.val s.snd.val :=
  (rfl)

end Split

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
  obtain ⟨U, hPU⟩ : ∃ U : Matrix m k F, Pᴴ * G * U = 1 := ⟨G⁻¹ * Lᴴ, by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hdet),
      ← conjTranspose_mul, hL, conjTranspose_one]⟩
  have hUP : Uᴴ * G * P = 1 := by
    rw [← conjTranspose_one, ← hPU]
    simp [hG.eq, Matrix.mul_assoc]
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

omit [StarRing R] [Fintype m] in
/-- If `(P | K)` is injective, then `(P | P * W + K * Z)` is injective exactly when `Z` is. -/
private theorem injective_fromCols_mul_fromRows_iff (hK : Function.Injective (fromCols P K).mulVec)
    (W : Matrix k n R) (Z : Matrix c n R) :
    Function.Injective (fromCols P (fromCols P K * fromRows W Z)).mulVecLin ↔
      Function.Injective Z.mulVecLin := by
  classical
  -- the matrix is `(P | K)` times a block triangular matrix with diagonal blocks `1` and `Z`
  have h : fromCols P (fromCols P K * fromRows W Z) =
      fromCols P K * Matrix.fromBlocks 1 W 0 Z := by
    rw [fromCols_mul_fromRows, fromCols_mul_fromBlocks]
    simp
  rw [h, mulVecLin_mul, LinearMap.coe_comp, coe_mulVecLin, hK.of_comp_iff]
  simp only [injective_iff_map_eq_zero, mulVecLin_apply]
  refine ⟨fun hZ z hz ↦ ?_, fun hZ v hv ↦ ?_⟩
  · have := hZ (Sum.elim (-(W *ᵥ z)) z) (by simp [fromBlocks_mulVec, hz])
    exact funext fun i ↦ congrFun this (.inr i)
  · rw [fromBlocks_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff] at hv
    have hr : v ∘ Sum.inr = 0 := hZ _ (by simpa using hv.2)
    have hl : v ∘ Sum.inl = 0 := by simpa [hr] using hv.1
    rw [← Sum.elim_comp_inl_inr v, hl, hr, Sum.elim_zero_zero]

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
  have hPG : Pᴴ * G * P = 0 := by
    refine ext_of_mulVec_single fun j ↦ ?_
    rw [← mulVec_mulVec, zero_mulVec]
    exact (hker _).2 ⟨Sum.elim (Pi.single j 1) 0, by
      rw [fromCols_mulVec_sumElim, mulVec_zero, add_zero]⟩
  have hPK : Pᴴ * G * K = 0 := by
    refine ext_of_mulVec_single fun j ↦ ?_
    rw [← mulVec_mulVec, zero_mulVec]
    exact (hker _).2 ⟨Sum.elim 0 (Pi.single j 1), by
      rw [fromCols_mulVec_sumElim, mulVec_zero, zero_add]⟩
  have hcard : Nat.card (Matrix k n R) = Nat.card R ^ (Fintype.card k * Fintype.card n) := by
    rw [← Nat.card_congr (of : (k → n → R) ≃ Matrix k n R), Nat.card_fun, Nat.card_fun, ← pow_mul,
      Nat.card_eq_fintype_card (α := k), Nat.card_eq_fintype_card (α := n), mul_comm]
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
      exact ⟨h.1, h.2, (injective_fromCols_mul_fromRows_iff hK _ _).2 s.2.property.2⟩⟩
  refine (Nat.card_congr (Equiv.ofBijective φ
    ⟨fun s t hst ↦ ?_, fun ⟨Y, hY, hPY, hYinj⟩ ↦ ?_⟩)).symm
  · have h := fromRows_inj (mul_left_cancel_of_mulVec_injective hK (congrArg Subtype.val hst))
    exact Prod.ext h.1 (Subtype.ext h.2)
  · obtain ⟨⟨Z', hZ'⟩, hZY⟩ := E.surjective ⟨Y, hY, hPY⟩
    obtain rfl : fromCols P K * Z' = Y := (hE _).symm.trans (congrArg Subtype.val hZY)
    obtain ⟨W, Z, rfl⟩ : ∃ W Z, Z' = fromRows W Z := ⟨_, _, (fromRows_toRows Z').symm⟩
    exact ⟨⟨W, Z, (hgram _ _).symm.trans hZ',
      (injective_fromCols_mul_fromRows_iff hK _ _).1 hYinj⟩, rfl⟩

end Complement

section Radical

variable [Fintype n] [DecidableEq n]

/-- **Splitting off a vector of the radical.** Let `B` be a hermitian matrix over a field, and `w` a
vector with `B *ᵥ w = 0` and `w i₀ ≠ 0`. In the basis obtained from the standard one by replacing
the vector at `i₀` by `w`, the form `B` is the orthogonal sum of the zero form on the line of `w`
and of the principal submatrix of `B` that omits the index `i₀`. -/
theorem IsHermitian.exists_conjTranspose_mul_mul_submatrix_sumCompl_eq_fromBlocks_zero
    {F : Type*} [Field F] [StarRing F] {B : Matrix n n F} (hB : B.IsHermitian) {w : n → F}
    (hw : B *ᵥ w = 0) {i₀ : n} (hi₀ : w i₀ ≠ 0) :
    ∃ Q : Matrix n n F, IsUnit Q ∧
      (Qᴴ * B * Q).submatrix (Equiv.sumCompl (· = i₀)) (Equiv.sumCompl (· = i₀)) =
        Matrix.fromBlocks 0 0 0 (B.submatrix Subtype.val Subtype.val) := by
  refine ⟨(1 : Matrix n n F).updateCol i₀ w, ?_, ?_⟩
  · rw [isUnit_iff_isUnit_det, det_one_updateCol]
    exact isUnit_iff_ne_zero.2 hi₀
  set Q := (1 : Matrix n n F).updateCol i₀ w with hQ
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
