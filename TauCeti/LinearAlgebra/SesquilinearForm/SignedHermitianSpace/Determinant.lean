/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearMap.Gram.Congruence
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Hyperbolic
public import Mathlib.RingTheory.Artinian.Module
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Gram determinants of signed hermitian spaces

For a basis `b` of a signed hermitian space `(V, h)` over a commutative ring with involution `σ`,
the Gram matrix `G_b = (h (bᵢ) (bⱼ))` is Mathlib's `LinearMap.toMatrix₂ b b h`. A change of basis
by the matrix `P` turns it into `σ(P)ᵀ G_b P`, so the Gram determinant changes by the norm
`σ (det P) * det P` of the unit `det P` (`LinearMap.det_toMatrix₂_basis_change`, which holds
for any form semilinear in its first argument). The class of `det G_b` modulo norms
of units is therefore attached to the space: it does not depend on the basis, it is an isometry
invariant (`TauCeti.SignedHermitianSpace.Equivalent.exists_det_eq`), and it is multiplicative
under orthogonal sums (`TauCeti.SignedHermitianSpace.det_toMatrix₂_prod`). For a hermitian space
the Gram determinant is fixed by `σ`, so for a quadratic extension `E/F` this is the determinant
class `det V ∈ F^×/N(E^×)`. The hyperbolic space `H^ι` has Gram determinant `(-ε) ^ |ι|`
(`TauCeti.SignedHermitianSpace.det_toMatrix₂_hyperbolic`); in particular the hyperbolic plane has
Gram determinant `-ε`. The diagonal space `⟨a₁, …, aₙ⟩` has Gram matrix `diag (a₁, …, aₙ)`
in its standard basis (`TauCeti.SignedHermitianSpace.toMatrix₂_diagonal`), hence Gram determinant
`a₁ ⋯ aₙ` (`TauCeti.SignedHermitianSpace.det_toMatrix₂_diagonal`). Nondegeneracy makes the
Gram matrix injective on coordinate vectors
(`TauCeti.SignedHermitianSpace.mulVec_toMatrix₂_injective`), hence invertible over an artinian
ring such as a field or a quadratic étale algebra over a field
(`TauCeti.SignedHermitianSpace.isUnit_toMatrix₂`).

## Main statements

* `TauCeti.SignedHermitianSpace.Equivalent.exists_det_eq`: Gram determinants of isometric spaces
  differ by the norm of a unit.
* `TauCeti.SignedHermitianSpace.det_toMatrix₂_prod`: Gram determinants multiply under orthogonal
  sums.
* `TauCeti.SignedHermitianSpace.apply_det_toMatrix₂`: `σ (det G_b) = ε ^ n • det G_b`.
* `TauCeti.SignedHermitianSpace.det_toMatrix₂_hyperbolic`: `det H^ι = (-ε) ^ |ι|`.
* `TauCeti.SignedHermitianSpace.toMatrix₂_diagonal`,
  `TauCeti.SignedHermitianSpace.det_toMatrix₂_diagonal`: the Gram matrix of `⟨a₁, …, aₙ⟩` is
  `diag (a₁, …, aₙ)`, with determinant `a₁ ⋯ aₙ`.
* `TauCeti.SignedHermitianSpace.isUnit_toMatrix₂`: over an artinian ring the Gram matrix is
  invertible.
* `TauCeti.SignedHermitianSpace.conjTranspose_toMatrix₂`: for a hermitian form, `Gᴴ = ε • G`.
* `TauCeti.SignedHermitianSpace.exists_unit_conjTranspose_smul_toMatrix₂`: given a unit `t` with
  `star t = -t`, a unit multiple of the Gram matrix is hermitian.
-/

public section

open Module Matrix

namespace TauCeti

namespace SignedHermitianSpace

variable {K V V₁ V₂ : Type*} [CommRing K] {σ : K →+* K} {ε : ℤˣ} [AddCommGroup V] [Module K V]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Gram matrix of a transported basis: an isometric equivalence `e` carries the Gram matrix
of `b` to that of `e ∘ b`. -/
theorem IsometryEquiv.toMatrix₂_map {H₁ : SignedHermitianSpace K V₁ σ ε}
    {H₂ : SignedHermitianSpace K V₂ σ ε} (e : IsometryEquiv H₁ H₂) (b : Basis ι K V₁) :
    LinearMap.toMatrix₂ (b.map e.toLinearEquiv) (b.map e.toLinearEquiv) H₂.form =
      LinearMap.toMatrix₂ b b H₁.form := by
  ext i j
  simp [e.map_app]

/-- **The Gram determinant is an isometry invariant up to norms.** For bases `b₁`, `b₂` of
isometric signed hermitian spaces, `det G_{b₂} = σ u * u * det G_{b₁}` for a unit `u`. -/
theorem Equivalent.exists_det_eq {H₁ : SignedHermitianSpace K V₁ σ ε}
    {H₂ : SignedHermitianSpace K V₂ σ ε} (h : Equivalent H₁ H₂) (b₁ : Basis ι K V₁)
    (b₂ : Basis ι K V₂) :
    ∃ u : Kˣ, (LinearMap.toMatrix₂ b₂ b₂ H₂.form).det =
      σ u * u * (LinearMap.toMatrix₂ b₁ b₁ H₁.form).det := by
  obtain ⟨e⟩ := h.nonempty
  let b := b₁.map e.toLinearEquiv
  let _ := b.invertibleToMatrix b₂
  refine ⟨(isUnit_det_of_invertible (b.toMatrix b₂)).unit, ?_⟩
  rw [LinearMap.det_toMatrix₂_basis_change H₂.form b b₂, e.toMatrix₂_map, IsUnit.unit_spec]

/-- **Gram determinants multiply under orthogonal sums.** -/
theorem det_toMatrix₂_prod (H₁ : SignedHermitianSpace K V₁ σ ε)
    (H₂ : SignedHermitianSpace K V₂ σ ε) (b₁ : Basis ι K V₁) (b₂ : Basis κ K V₂) :
    (LinearMap.toMatrix₂ (b₁.prod b₂) (b₁.prod b₂) (H₁.prod H₂).form).det =
      (LinearMap.toMatrix₂ b₁ b₁ H₁.form).det * (LinearMap.toMatrix₂ b₂ b₂ H₂.form).det := by
  have : LinearMap.toMatrix₂ (b₁.prod b₂) (b₁.prod b₂) (H₁.prod H₂).form =
      fromBlocks (LinearMap.toMatrix₂ b₁ b₁ H₁.form) 0 0 (LinearMap.toMatrix₂ b₂ b₂ H₂.form) := by
    ext (i | i) (j | j) <;> simp
  rw [this, det_fromBlocks_zero₂₁]

/-- The Gram determinant of an `ε`-hermitian form satisfies `σ (det G) = ε ^ n • det G`: for a
hermitian form it is fixed by the involution. -/
theorem apply_det_toMatrix₂ (H : SignedHermitianSpace K V σ ε) (b : Basis ι K V) :
    σ (LinearMap.toMatrix₂ b b H.form).det =
      ((ε ^ Fintype.card ι : ℤˣ) : ℤ) • (LinearMap.toMatrix₂ b b H.form).det := by
  have : (LinearMap.toMatrix₂ b b H.form).map σ =
      ((ε : ℤ) : K) • (LinearMap.toMatrix₂ b b H.form)ᵀ := by
    ext i j
    simp [LinearMap.toMatrix₂_apply, H.form_swap (b i) (b j), Int.units_smul_eq_cast_mul,
      ← mul_assoc, Int.cast_units_mul_self]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, this, det_smul, det_transpose, zsmul_eq_mul]
  push_cast
  ring

/-- **The Gram determinant of the hyperbolic space `H^ι` is `(-ε) ^ |ι|`**, in its standard
basis. Grouping the basis vectors `(eᵢ, 0)`, `(0, eᵢ)` by `i` makes the Gram matrix block
diagonal, with `|ι|` blocks `[[0, 1], [ε, 0]]`. -/
theorem det_toMatrix₂_hyperbolic [RingHomInvPair σ σ] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (LinearMap.toMatrix₂ ((Pi.basisFun K ι).prod (Pi.basisFun K ι))
      ((Pi.basisFun K ι).prod (Pi.basisFun K ι)) (hyperbolic K σ ε ι).form).det =
        (-((ε : ℤ) : K)) ^ Fintype.card ι := by
  -- Index the basis by `Fin 2 × ι`: `(0, i)` is `(eᵢ, 0)` and `(1, i)` is `(0, eᵢ)`.
  let e : Fin 2 × ι ≃ ι ⊕ ι := (finTwoEquiv.prodCongr (Equiv.refl ι)).trans
    (Equiv.boolProdEquivSum ι)
  have he₀ (i : ι) : e (0, i) = Sum.inl i := rfl
  have he₁ (i : ι) : e (1, i) = Sum.inr i := rfl
  rw [← det_reindex_self e.symm]
  have : reindex e.symm e.symm
      (LinearMap.toMatrix₂ ((Pi.basisFun K ι).prod (Pi.basisFun K ι))
        ((Pi.basisFun K ι).prod (Pi.basisFun K ι)) (hyperbolic K σ ε ι).form) =
      blockDiagonal fun _ ↦ !![0, 1; ((ε : ℤ) : K), 0] := by
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b <;>
      simp [he₀, he₁, blockDiagonal_apply, Pi.single_apply, eq_comm, Int.units_smul_eq_cast_mul]
  rw [this, det_blockDiagonal, det_fin_two_of, Finset.prod_const, Finset.card_univ]
  ring

/-- The Gram matrix of the diagonal space `⟨a₁, …, aₙ⟩` in its standard basis is
`diag (a₁, …, aₙ)`. -/
@[simp]
theorem toMatrix₂_diagonal [RingHomInvPair σ σ] (a : ι → K) (ha : ∀ i, σ (a i) = ε • a i)
    (ha₀ : ∀ i, a i ∈ nonZeroDivisors K) :
    LinearMap.toMatrix₂ (Pi.basisFun K ι) (Pi.basisFun K ι) (diagonal σ ε a ha ha₀).form =
      Matrix.diagonal a := by
  rw [diagonal_form, LinearMap.toMatrix₂_basisFun_toLinearMapₛₗ₂']

/-- **The Gram determinant of the diagonal space `⟨a₁, …, aₙ⟩` is `a₁ ⋯ aₙ`**, in its standard
basis. -/
theorem det_toMatrix₂_diagonal [RingHomInvPair σ σ] (a : ι → K) (ha : ∀ i, σ (a i) = ε • a i)
    (ha₀ : ∀ i, a i ∈ nonZeroDivisors K) :
    (LinearMap.toMatrix₂ (Pi.basisFun K ι) (Pi.basisFun K ι) (diagonal σ ε a ha ha₀).form).det =
      ∏ i, a i := by
  rw [toMatrix₂_diagonal, det_diagonal]

/-- The Gram matrix of a signed hermitian space is injective on coordinate vectors: `G w = 0`
says that the vector with coordinates `w` is orthogonal to every basis vector. -/
theorem mulVec_toMatrix₂_injective (H : SignedHermitianSpace K V σ ε) (b : Basis ι K V) :
    Function.Injective (LinearMap.toMatrix₂ b b H.form).mulVec := by
  refine (injective_iff_map_eq_zero (LinearMap.toMatrix₂ b b H.form).mulVecLin).2 fun w hw ↦ ?_
  have hb (i : ι) : H.form (b i) (b.equivFun.symm w) = 0 := by
    have := congrFun hw i
    simp only [mulVecLin_apply, mulVec, dotProduct, LinearMap.toMatrix₂_apply, Pi.zero_apply]
      at this
    simpa [Basis.equivFun_symm_apply, mul_comm] using this
  have hflip : H.form.flip (b.equivFun.symm w) = 0 := b.ext fun i ↦ by simpa using hb i
  exact (LinearEquiv.map_eq_zero_iff b.equivFun.symm).1
    (H.separatingRight _ fun x ↦ LinearMap.congr_fun hflip x)

/-- **The Gram matrix of a signed hermitian space over an artinian ring is invertible**, for
instance over a field or a quadratic étale algebra over a field. Over a general ring
nondegeneracy only makes it injective (`mulVec_toMatrix₂_injective`): the form `2 x y` on `ℤ` is
nondegenerate with Gram matrix `(2)`. -/
theorem isUnit_toMatrix₂ [IsArtinianRing K] (H : SignedHermitianSpace K V σ ε)
    (b : Basis ι K V) : IsUnit (LinearMap.toMatrix₂ b b H.form) := by
  rw [← mulVec_surjective_iff_isUnit]
  exact IsArtinian.surjective_of_injective_endomorphism
    (LinearMap.toMatrix₂ b b H.form).mulVecLin (H.mulVec_toMatrix₂_injective b)

section StarRing

variable [StarRing K]

/-- The Gram matrix of an `ε`-hermitian form is `ε`-hermitian: `Gᴴ = ε • G`. -/
theorem conjTranspose_toMatrix₂ (H : SignedHermitianSpace K V (starRingEnd K) ε)
    (b : Basis ι K V) :
    (LinearMap.toMatrix₂ b b H.form)ᴴ = ε • LinearMap.toMatrix₂ b b H.form := by
  ext i j
  simp [LinearMap.toMatrix₂_apply, H.form_swap (b j) (b i)]

/-- **The Gram matrix rescaled to be hermitian.** If there is a unit `t` with `star t = -t`, the
Gram matrix of an `ε`-hermitian form becomes hermitian after rescaling by a unit: by `1` if
`ε = 1`, and by `t` if `ε = -1`. -/
theorem exists_unit_conjTranspose_smul_toMatrix₂ {t : Kˣ} (ht : (t : K) ∈ skewAdjoint K)
    (H : SignedHermitianSpace K V (starRingEnd K) ε) (b : Basis ι K V) :
    ∃ u : Kˣ, ((u : K) • LinearMap.toMatrix₂ b b H.form)ᴴ =
      (u : K) • LinearMap.toMatrix₂ b b H.form := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨1, by simp [H.conjTranspose_toMatrix₂ b]⟩
  · refine ⟨t, ?_⟩
    rw [conjTranspose_smul, H.conjTranspose_toMatrix₂ b, skewAdjoint.mem_iff.1 ht]
    simp

end StarRing

end SignedHermitianSpace

end TauCeti
