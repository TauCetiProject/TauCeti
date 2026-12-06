/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic

/-!
# Hermitian adjointness and unitary invariance of the Weyl Gram matrix

Over any commutative star ring `R`, the Schur matrix of a rectangular matrix `z` has integer
polynomial entries, so its conjugate transpose is the transpose of the Schur matrix of `z.map star`.
Combining this with contravariance (`TauCeti.DualWeylModule.gramMatrix_mul_schurMatrix`) gives the
Hermitian adjoint identity `S_μ(w)ᴴ * G' * S_μ(z) = G * S_μ(wᴴ * z)`, and with `d` full columns
split off by `TauCeti.BoundedSSYT.fullColumnsEquiv` it yields the determinant factor
`det (wᴴ * z) ^ d`. Taking `Matrix.kroneckerPi` extends this to a finite family of places.

Specializing to unitary matrices shows that `schurMatrix μ u` and `schurRep μ e u` (as well as the
conjugated action `u ↦ u.map star`) preserve the Hermitian Gram form `star v ⬝ᵥ (G *ᵥ w)`. Over a
CM field `E` with complex conjugation `IsCMField.complexConj E`, every ring homomorphism `E →+* ℂ`
commutes with complex conjugation (`IsCMField.isConj_complexConj`), so rational unitary matrices
map into `Matrix.unitaryGroup (Fin N) ℂ`, and their actions on `ℂ^{B(κ)}` remain isometric even
after applying an arbitrary ring endomorphism of `ℂ` to the coordinates.

## Main results

* `TauCeti.DualWeylModule.conjTranspose_schurMatrix`:
  `(schurMatrix μ z)ᴴ = (schurMatrix μ (z.map star))ᵀ`.
* `TauCeti.DualWeylModule.schurRep_map`: base change of `schurRep` along any ring homomorphism.
* `TauCeti.DualWeylModule.conjTranspose_schurMatrix_mul_gramMatrix_mul` and
  `TauCeti.DualWeylModule.submatrix_conjTranspose_schurMatrix_mul_gramMatrix_mul`: Hermitian
  adjointness of rectangular Schur matrices for `gramMatrix`, without and with `d` full columns.
* `TauCeti.DualWeylModule.kroneckerPi_conjTranspose_schurMatrix_mul_gramMatrix_mul`: multi-place
  Hermitian adjointness via `Matrix.kroneckerPi`.
* `TauCeti.DualWeylModule.conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup` and
  `TauCeti.DualWeylModule.conjTranspose_schurRep_mul_gramMatrix_mul_of_mem_unitaryGroup`: unitary
  invariance of `gramMatrix` under `schurMatrix` and `schurRep`.
* `TauCeti.DualWeylModule.star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurRep` and
  `TauCeti.DualWeylModule.star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurRep_conj`:
  multi-place invariance of the Hermitian Gram pairing under `schurRep` of unitary matrices and
  their conjugates.
* `TauCeti.DualWeylModule.mem_unitaryGroup_map_of_isCMField`,
  `TauCeti.DualWeylModule.star_dotProduct_kroneckerPi_gramMatrix_mulVec_cmField`, and
  `TauCeti.DualWeylModule.star_dotProduct_kroneckerPi_gramMatrix_mulVec_map_complex`: embeddings of
  unitary matrices over a CM field into `ℂ` and arbitrary ring endomorphisms of `ℂ` preserve the
  Hermitian Gram pairing.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003), II.8.17.
* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5.
* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. **8** (1995), 1–182.

## Provenance

The Hermitian adjoint identity, unitary invariance, and CM-field coordinate-endomorphism invariance
follow `New.GL.schur_conjTranspose_weylGram_schur`, `New.gramForm_conjWeylRep`,
`New.map_weightRep`, and `New.gramForm_map_weightRep` in `src/Lib/GLn/SchurModule/SchurNorm.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic PBC) at
revision `72fead1`, generalized here to arbitrary commutative star rings and formulated in the
semistandard-tableau basis.
-/

public section

open Matrix NumberField

namespace TauCeti.DualWeylModule

section SinglePlace

variable {R : Type*} [CommRing R] {N N' : ℕ} {μ : YoungDiagram}

/-- The conjugate transpose of a Schur matrix is the transpose of the Schur matrix of the
entrywise conjugate matrix, over every commutative star ring `R`. -/
theorem conjTranspose_schurMatrix [StarRing R] (z : Matrix (Fin N') (Fin N) R) :
    (schurMatrix μ z)ᴴ = (schurMatrix μ (z.map star))ᵀ := by
  have h : (schurMatrix μ z).map (starRingEnd R) = schurMatrix μ (z.map (starRingEnd R)) :=
    (schurMatrix_map μ (starRingEnd R) z).symm
  have hstar : (starRingEnd R : R → R) = star := funext starRingEnd_apply
  rw [hstar] at h
  rw [Matrix.conjTranspose, ← h, Matrix.transpose_map]

/-- Base change of `schurRep` along any ring homomorphism `φ : R →+* S`. -/
theorem schurRep_map {S : Type*} [CommRing S] [DecidableEq (BoundedSSYT N μ)]
    (φ : R →+* S) (e : ℤ) (g : GL (Fin N) R) :
    (schurRep μ e g).val.map φ = (schurRep μ e (GeneralLinearGroup.map φ g)).val := by
  rw [coe_schurRep_apply, coe_schurRep_apply, Matrix.map_smul' _ _ _ (map_mul φ),
    ← schurMatrix_map]
  have hdet : φ ((GeneralLinearGroup.det g ^ e : Rˣ) : R) =
      ((GeneralLinearGroup.det (GeneralLinearGroup.map φ g) ^ e : Sˣ) : S) := by
    have h1 : Units.map φ.toMonoidHom (GeneralLinearGroup.det g) =
        GeneralLinearGroup.det (GeneralLinearGroup.map φ g) := by
      ext
      simp [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.map, RingHom.map_det]
    rw [← h1]
    exact congrArg Units.val ((Units.map φ.toMonoidHom).map_zpow (GeneralLinearGroup.det g) e)
  rw [hdet]
  simp [GeneralLinearGroup.map]

/-- **Hermitian adjoint formula for Schur matrices:** for rectangular matrices `w, z` over any
commutative star ring `R`, `S_μ(w)ᴴ * G' * S_μ(z) = G * S_μ(wᴴ * z)`. -/
theorem conjTranspose_schurMatrix_mul_gramMatrix_mul [StarRing R]
    (w z : Matrix (Fin N') (Fin N) R) :
    (schurMatrix μ w)ᴴ * gramMatrix R N' μ * schurMatrix μ z =
      gramMatrix R N μ * schurMatrix μ (wᴴ * z) := by
  have hw : (wᴴ)ᵀ = w.map star := by
    rw [Matrix.conjTranspose, Matrix.transpose_map, Matrix.transpose_transpose]
  rw [conjTranspose_schurMatrix, ← hw, ← gramMatrix_mul_schurMatrix (g := wᴴ), Matrix.mul_assoc,
    ← schurMatrix_mul]

/-- **Hermitian adjoint formula with full columns split off:** if `ν` is `μ` with `d` columns of
full height `N` prepended and `e := BoundedSSYT.fullColumnsEquiv hμ hν h`, then
`S_ν(w)ᴴ * G' * S_ν(z) = det (wᴴ * z) ^ d • (G * S_μ(wᴴ * z))` on the `μ`-indexed columns. -/
theorem submatrix_conjTranspose_schurMatrix_mul_gramMatrix_mul [StarRing R]
    {ν : YoungDiagram} {d : ℕ} (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) (w z : Matrix (Fin N') (Fin N) R) :
    ((schurMatrix ν w).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm)ᴴ *
        gramMatrix R N' ν *
        (schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm =
      (wᴴ * z).det ^ d • (gramMatrix R N μ * schurMatrix μ (wᴴ * z)) := by
  let e := BoundedSSYT.fullColumnsEquiv hμ hν h
  have hsub : ((schurMatrix ν w).submatrix id e.symm)ᴴ * gramMatrix R N' ν *
      (schurMatrix ν z).submatrix id e.symm =
      ((schurMatrix ν w)ᴴ * gramMatrix R N' ν * schurMatrix ν z).submatrix e.symm e.symm := by
    rw [Matrix.conjTranspose_submatrix, Matrix.mul_assoc,
      ← Matrix.submatrix_mul_equiv (e₂ := Equiv.refl _),
      ← Matrix.submatrix_mul_equiv (e₂ := Equiv.refl _)]
    simp [Matrix.mul_assoc]
  have hmul : (gramMatrix R N μ).submatrix e e * (schurMatrix μ (wᴴ * z)).submatrix e e =
      (gramMatrix R N μ * schurMatrix μ (wᴴ * z)).submatrix e e :=
    Matrix.submatrix_mul_equiv (gramMatrix R N μ) (schurMatrix μ (wᴴ * z)) e e e
  rw [hsub, conjTranspose_schurMatrix_mul_gramMatrix_mul, gramMatrix_eq_submatrix hμ hν h,
    schurMatrix_eq_det_pow_smul_submatrix hμ hν h, Matrix.mul_smul, hmul]
  ext i j
  simp [e]

/-- **Unitary invariance of `gramMatrix` under `schurMatrix`:** every unitary matrix `u` over a
commutative star ring `R` satisfies `S_μ(u)ᴴ * G * S_μ(u) = G`. -/
theorem conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup [StarRing R]
    {u : Matrix (Fin N) (Fin N) R} (hu : u ∈ unitaryGroup (Fin N) R) :
    (schurMatrix μ u)ᴴ * gramMatrix R N μ * schurMatrix μ u = gramMatrix R N μ := by
  classical
  rw [conjTranspose_schurMatrix_mul_gramMatrix_mul, ← Matrix.star_eq_conjTranspose,
    (Matrix.mem_unitaryGroup_iff').mp hu, schurMatrix_one, Matrix.mul_one]

/-- **Unitary invariance of `gramMatrix` under `schurRep`:** for every integer twist `e` and every
unitary matrix `u` over a commutative star ring `R`, `ρ_{μ, e}(u)ᴴ * G * ρ_{μ, e}(u) = G`. -/
theorem conjTranspose_schurRep_mul_gramMatrix_mul_of_mem_unitaryGroup [StarRing R]
    [DecidableEq (BoundedSSYT N μ)] (e : ℤ) (u : unitaryGroup (Fin N) R) :
    (schurRep μ e (Unitary.toUnits u) : Matrix _ _ R)ᴴ * gramMatrix R N μ *
        (schurRep μ e (Unitary.toUnits u) : Matrix _ _ R) =
      gramMatrix R N μ := by
  have huval : (Unitary.toUnits u).val = u.val := by simp [Unitary.toUnits]
  rw [coe_schurRep_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, huval,
    conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup u.property]
  have hdet : star ((GeneralLinearGroup.det (Unitary.toUnits u) : Rˣ) : R) *
      ((GeneralLinearGroup.det (Unitary.toUnits u) : Rˣ) : R) = 1 := by
    rw [GeneralLinearGroup.val_det_apply, huval, ← Matrix.det_conjTranspose, ← Matrix.det_mul,
      ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').mp u.property,
      Matrix.det_one]
  have hinv : star (GeneralLinearGroup.det (Unitary.toUnits u)) =
      (GeneralLinearGroup.det (Unitary.toUnits u))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]
    ext
    simpa using hdet
  have hpow : ((GeneralLinearGroup.det (Unitary.toUnits u) ^ e : Rˣ) : R) *
      star ((GeneralLinearGroup.det (Unitary.toUnits u) ^ e : Rˣ) : R) = 1 := by
    have hz : GeneralLinearGroup.det (Unitary.toUnits u) ^ e *
        star (GeneralLinearGroup.det (Unitary.toUnits u) ^ e) = 1 := by
      rw [star_zpow, hinv, _root_.inv_zpow, mul_inv_cancel]
    exact congrArg Units.val hz
  rw [hpow, one_smul]

end SinglePlace

section MultiPlace

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- **Multi-place Hermitian adjoint formula:** for families of rectangular matrices `w τ, z τ` and
diagrams `ν τ` obtained by prepending `d τ` full columns of height `N τ` to `μ τ`,
`S(w)ᴴ * G' * S(z) = (∏ τ, det (w τᴴ * z τ) ^ d τ) • (G * S(wᴴ * z))`. -/
theorem kroneckerPi_conjTranspose_schurMatrix_mul_gramMatrix_mul [StarRing R]
    {N N' : Φ → ℕ} {μ ν : Φ → YoungDiagram} {d : Φ → ℕ}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ)
    (w z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (kroneckerPi fun τ ↦ (schurMatrix (ν τ) (w τ)).submatrix id
          (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm)ᴴ *
        kroneckerPi (fun τ ↦ gramMatrix R (N' τ) (ν τ)) *
        kroneckerPi (fun τ ↦ (schurMatrix (ν τ) (z τ)).submatrix id
          (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm) =
      (∏ τ, ((w τ)ᴴ * z τ).det ^ d τ) •
        (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *
          kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((w τ)ᴴ * z τ))) := by
  rw [conjTranspose_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul, ← kroneckerPi_mul,
    ← kroneckerPi_smul]
  congr 1; funext τ
  exact submatrix_conjTranspose_schurMatrix_mul_gramMatrix_mul (hμ τ) (hν τ) (h τ) (w τ) (z τ)

/-- **Multi-place unitary invariance of the Hermitian Gram pairing:** for every family of unitary
matrices `u τ` over a commutative star ring `R` and twists `e τ : ℤ`, the product action
`kroneckerPi (fun τ ↦ schurRep (μ τ) (e τ) (u τ))` preserves `star v ⬝ᵥ (G *ᵥ w)`. -/
theorem star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurRep [StarRing R]
    {N : Φ → ℕ} {μ : Φ → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (e : Φ → ℤ) (u : ∀ τ, unitaryGroup (Fin (N τ)) R)
    (v w : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    let ρ := kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ R))
    let G := kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ))
    star (ρ *ᵥ v) ⬝ᵥ (G *ᵥ (ρ *ᵥ w)) = star v ⬝ᵥ (G *ᵥ w) := by
  intro ρ G
  have hinv : ρᴴ * G * ρ = G := by
    simp only [ρ, G, conjTranspose_kroneckerPi, ← kroneckerPi_mul]
    congr 1; funext τ
    exact conjTranspose_schurRep_mul_gramMatrix_mul_of_mem_unitaryGroup (e τ) (u τ)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, hinv, ← Matrix.dotProduct_mulVec]

/-- **Multi-place unitary invariance under conjugated matrices:** `u ↦ u.map star` also preserves
the Hermitian Gram pairing `star v ⬝ᵥ (G *ᵥ w)`. -/
theorem star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurRep_conj [StarRing R]
    {N : Φ → ℕ} {μ : Φ → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (e : Φ → ℤ) (u : ∀ τ, unitaryGroup (Fin (N τ)) R)
    (v w : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    let uConj (τ : Φ) : unitaryGroup (Fin (N τ)) R :=
      ⟨(u τ).val.map star, by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
        have h := congrArg (Matrix.map · (starRingEnd R))
          ((Matrix.mem_unitaryGroup_iff').mp (u τ).property)
        rw [Matrix.star_eq_conjTranspose, Matrix.map_mul,
          Matrix.map_one _ (map_zero _) (map_one _)] at h
        have hct : ((u τ).val.map star)ᴴ = (u τ).valᴴ.map (starRingEnd R) := by
          ext i j; simp [Matrix.conjTranspose_apply, starRingEnd_apply]
        have hmap : (u τ).val.map star = (u τ).val.map (starRingEnd R) := by
          ext i j; simp [starRingEnd_apply]
        rwa [hct, hmap]⟩
    let ρ := kroneckerPi (fun τ ↦
      (schurRep (μ τ) (e τ) (Unitary.toUnits (uConj τ)) : Matrix _ _ R))
    let G := kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ))
    star (ρ *ᵥ v) ⬝ᵥ (G *ᵥ (ρ *ᵥ w)) = star v ⬝ᵥ (G *ᵥ w) :=
  star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurRep e _ v w

end MultiPlace

section CMField

variable {E : Type*} [Field E] [CharZero E] [IsCMField E] [Algebra.IsIntegral ℚ E]
variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- Every ring homomorphism `σ : E →+* ℂ` from a CM field sends a matrix `γ` satisfying
`c(γ)ᵀ * γ = 1` into `Matrix.unitaryGroup (Fin N) ℂ`. -/
theorem mem_unitaryGroup_map_of_isCMField {N : ℕ} {γ : Matrix (Fin N) (Fin N) E}
    (hγ : (γ.map (IsCMField.complexConj E))ᵀ * γ = 1) (σ : E →+* ℂ) :
    γ.map σ ∈ unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hconj : (γ.map σ)ᴴ = ((γ.map (IsCMField.complexConj E))ᵀ).map σ := by
    ext i j
    have hc := congrFun (congrArg DFunLike.coe (IsCMField.isConj_complexConj E σ)) (γ j i)
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply]
    simpa only [RingHom.comp_apply, ComplexEmbedding.conjugate_coe_eq, starRingEnd_apply,
      RingHom.coe_coe] using hc
  rw [hconj, ← Matrix.map_mul, hγ, Matrix.map_one σ (map_zero σ) (map_one σ)]

/-- **CM-field unitary invariance:** for `γ : GL (Fin N) E` with `c(γ)ᵀ * γ = 1` over a CM field
`E` and any family of embeddings `σ : Φ → (E →+* ℂ)`, the representation
`kroneckerPi (fun τ ↦ schurRep (μ τ) (e τ) (γ.map (σ τ)))` preserves the Hermitian Gram pairing. -/
theorem star_dotProduct_kroneckerPi_gramMatrix_mulVec_cmField {N : ℕ} {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT N (μ τ))] (e : Φ → ℤ)
    (σ : Φ → (E →+* ℂ)) {γ : GL (Fin N) E}
    (hγ : (γ.val.map (IsCMField.complexConj E))ᵀ * γ.val = 1)
    (u v : (∀ τ, BoundedSSYT N (μ τ)) → ℂ) :
    let ρ := kroneckerPi (fun τ ↦
      (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (σ τ) γ) : Matrix _ _ ℂ))
    let G := kroneckerPi (fun τ ↦ gramMatrix ℂ N (μ τ))
    star (ρ *ᵥ u) ⬝ᵥ (G *ᵥ (ρ *ᵥ v)) = star u ⬝ᵥ (G *ᵥ v) := by
  let uCm (τ : Φ) : unitaryGroup (Fin N) ℂ :=
    ⟨γ.val.map (σ τ), mem_unitaryGroup_map_of_isCMField hγ (σ τ)⟩
  have hunit (τ : Φ) : Unitary.toUnits (uCm τ) = GeneralLinearGroup.map (σ τ) γ := by
    ext i j
    simp [uCm, Unitary.toUnits, GeneralLinearGroup.map]
  simpa only [hunit] using
    star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurRep (R := ℂ) e uCm u v

/-- **Coordinate-endomorphism invariance:** for a CM field `E`, embeddings `ι : Φ → (E →+* ℂ)`,
`γ : GL (Fin N) E` with `c(γ)ᵀ * γ = 1` acting via `ι τ ∘ complexConj E`, and any ring
endomorphism `σ : ℂ →+* ℂ` applied to coordinates,
`⟨σ ∘ (γ · u), σ ∘ (γ · v)⟩_G = ⟨σ ∘ u, σ ∘ v⟩_G`. -/
theorem star_dotProduct_kroneckerPi_gramMatrix_mulVec_map_complex {N : ℕ} {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT N (μ τ))] (e : Φ → ℤ)
    (ι : Φ → (E →+* ℂ)) {γ : GL (Fin N) E}
    (hγ : (γ.val.map (IsCMField.complexConj E))ᵀ * γ.val = 1)
    (σ : ℂ →+* ℂ) (u v : (∀ τ, BoundedSSYT N (μ τ)) → ℂ) :
    let ρ := kroneckerPi (fun τ ↦
      (schurRep (μ τ) (e τ)
        (GeneralLinearGroup.map ((ι τ).comp (IsCMField.complexConj E : E →+* E)) γ) :
        Matrix _ _ ℂ))
    let G := kroneckerPi (fun τ ↦ gramMatrix ℂ N (μ τ))
    star (σ ∘ (ρ *ᵥ u)) ⬝ᵥ (G *ᵥ (σ ∘ (ρ *ᵥ v))) = star (σ ∘ u) ⬝ᵥ (G *ᵥ (σ ∘ v)) := by
  intro ρ G
  have hmap (w : (∀ τ, BoundedSSYT N (μ τ)) → ℂ) :
      σ ∘ (ρ *ᵥ w) = ρ.map σ *ᵥ (σ ∘ w) := by
    funext i
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hρ : ρ.map σ = kroneckerPi (fun τ ↦
      (schurRep (μ τ) (e τ)
        (GeneralLinearGroup.map (σ.comp ((ι τ).comp (IsCMField.complexConj E : E →+* E))) γ) :
        Matrix _ _ ℂ)) := by
    rw [map_kroneckerPi]
    congr 1; funext τ
    rw [schurRep_map]
    have hcomp : GeneralLinearGroup.map σ
        (GeneralLinearGroup.map ((ι τ).comp (IsCMField.complexConj E : E →+* E)) γ) =
        GeneralLinearGroup.map (σ.comp ((ι τ).comp (IsCMField.complexConj E : E →+* E))) γ := by
      ext i j; simp [GeneralLinearGroup.map]
    rw [hcomp]
  rw [hmap u, hmap v, hρ]
  exact star_dotProduct_kroneckerPi_gramMatrix_mulVec_cmField e
    (fun τ ↦ σ.comp ((ι τ).comp (IsCMField.complexConj E : E →+* E))) hγ (σ ∘ u) (σ ∘ v)

end CMField

end TauCeti.DualWeylModule
