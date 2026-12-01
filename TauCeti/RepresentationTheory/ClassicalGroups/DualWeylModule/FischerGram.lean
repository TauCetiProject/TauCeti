/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import Mathlib.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.JetPairing
import TauCeti.RingTheory.MvPolynomial.JetPairing.Polynomial

/-!
# The Fischer Gram matrix of standard bideterminants

In the standard bideterminant basis of the dual Weyl module, the Fischer pairing gives an
integral matrix `F`. If `S(z)` is the Schur matrix of a rectangular row map `z`, then
`S(z) F = F' S(zᵀ)ᵀ`. Thus the Fischer matrix intertwines the transpose action on the
bideterminants with the Schur action on their dual. This is the compatibility used to
compare the Fischer pairing to the integral tensor Gram form.

The comparison is classical contravariance (see Jantzen, *Representations of Algebraic Groups*,
II.8.17). The application to Fischer matrices of products of minors is described in
`New.weylGram_mul_fockPairing` in `Lib/GLn/SchurModule/GramMatrix.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`.
-/

public section

open Matrix MvPolynomial
open scoped Matrix ComplexOrder

namespace TauCeti.DualWeylModule

/-- The bilinear Fischer Gram matrix in the standard bideterminant basis of shape `μ` in
`N` letters. The polynomials use the first `μ.colLen 0` columns. -/
noncomputable def fischerGram (R : Type*) [CommRing R] (N : ℕ) (μ : YoungDiagram) :
    Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R :=
  Matrix.of fun T U ↦ jetPairing (bideterminant R μ le_rfl (ssytFilling T))
    (bideterminant R μ le_rfl (ssytFilling U) : MvPowerSeries (Fin N × Fin (μ.colLen 0)) R)

/-- The entries of the Fischer matrix are the jet pairings of standard bideterminants. -/
theorem fischerGram_apply (R : Type*) [CommRing R] (N : ℕ) (μ : YoungDiagram)
    (T U : BoundedSSYT N μ) :
    fischerGram R N μ T U = jetPairing (bideterminant R μ le_rfl (ssytFilling T))
      (bideterminant R μ le_rfl (ssytFilling U) : MvPowerSeries (Fin N × Fin (μ.colLen 0)) R) :=
  (rfl)

/-- The Fischer matrix commutes with coefficient change. In particular every Fischer Gram
matrix is the image of the one over `ℤ`. -/
@[simp]
theorem fischerGram_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (N : ℕ) (μ : YoungDiagram) : (fischerGram R N μ).map f = fischerGram S N μ := by
  ext T U
  simp only [Matrix.map_apply, fischerGram_apply, map_jetPairing, map_bideterminant]
  congr 1
  ext d
  simp only [MvPowerSeries.coeff_map, MvPolynomial.coeff_coe]
  rw [← map_bideterminant R f, MvPolynomial.coeff_map]

/-- Transpose row substitution is adjoint in the Fischer pairing. In coordinates, for a
rectangular matrix `z`, the Fischer matrix converts the transpose of the Schur matrix of `zᵀ`
into the Schur action of `z`. -/
theorem schurMatrix_mul_fischerGram {R : Type*} [CommRing R] {N N' : ℕ} (μ : YoungDiagram)
    (z : Matrix (Fin N') (Fin N) R) :
    schurMatrix μ z * fischerGram R N μ = fischerGram R N' μ * (schurMatrix μ zᵀ)ᵀ := by
  ext T U
  have h := (jetPairing_mvPolynomialMulLeft zᵀ
    (bideterminant R μ le_rfl (ssytFilling T))
    (bideterminant R μ le_rfl (ssytFilling U))).symm
  simp only [transpose_transpose, mvPolynomialMulLeft_bideterminant μ le_rfl] at h
  simp only [← coeToMvPowerSeries.ringHom_apply, map_sum] at h
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, fischerGram_apply, map_sum,
    LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    coeToMvPowerSeries.ringHom_apply, coe_smul, mul_comm] using h

/-- The bilinear Fischer Gram matrix is symmetric over any coefficient ring. -/
@[simp]
theorem transpose_fischerGram (R : Type*) [CommRing R] (N : ℕ) (μ : YoungDiagram) :
    (fischerGram R N μ)ᵀ = fischerGram R N μ := by
  ext T U
  simp only [Matrix.transpose_apply, fischerGram_apply]
  exact jetPairing_comm _ _

/-- The Fischer Gram matrix of an integral basis is Hermitian over a commutative star ring. -/
@[simp]
theorem conjTranspose_fischerGram (R : Type*) [CommRing R] [StarRing R] (N : ℕ)
    (μ : YoungDiagram) : (fischerGram R N μ)ᴴ = fischerGram R N μ := by
  rw [Matrix.conjTranspose, transpose_fischerGram]
  exact fischerGram_map (starRingEnd R) N μ

/-- The Fischer Gram matrix evaluates the conjugate-linear pairing of the polynomials given by
its two coordinate vectors. -/
theorem star_dotProduct_fischerGram_mulVec {R : Type*} [CommRing R] [StarRing R]
    (N : ℕ) (μ : YoungDiagram) (v w : BoundedSSYT N μ → R) :
    star v ⬝ᵥ (fischerGram R N μ *ᵥ w) =
      jetPairing (map (starRingEnd R) (∑ T, v T • bideterminant R μ le_rfl (ssytFilling T)))
        ((∑ U, w U • bideterminant R μ le_rfl (ssytFilling U) :
          MvPolynomial (Fin N × Fin (μ.colLen 0)) R) : MvPowerSeries _ R) := by
  have hreal (T : BoundedSSYT N μ) :
      map (starRingEnd R) (bideterminant R μ le_rfl (ssytFilling T)) =
        bideterminant R μ le_rfl (ssytFilling T) :=
    map_bideterminant R (starRingEnd R) μ le_rfl _
  have hmap : map (starRingEnd R) (∑ T, v T • bideterminant R μ le_rfl (ssytFilling T)) =
      ∑ T, star (v T) • bideterminant R μ le_rfl (ssytFilling T) := by
    simp [smul_eq_C_mul, hreal, starRingEnd_apply]
  rw [hmap]
  simp only [← coeToMvPowerSeries.ringHom_apply, map_sum]
  simp only [coeToMvPowerSeries.ringHom_apply, coe_smul, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, dotProduct, mulVec,
    Pi.star_apply, fischerGram_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun U _ ↦ by ac_rfl

/-- Linear independence of the standard bideterminants makes their complex Fischer Gram
matrix positive definite. The shape may have no tableaux in the given alphabet. -/
theorem posDef_fischerGram (N : ℕ) (μ : YoungDiagram) : (fischerGram ℂ N μ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨conjTranspose_fischerGram ℂ N μ, ?_⟩
  intro v hv
  let p : MvPolynomial (Fin N × Fin (μ.colLen 0)) ℂ :=
    ∑ T, v T • bideterminant ℂ μ le_rfl (ssytFilling T)
  have hp : p ≠ 0 := by
    intro hp
    exact hv (funext (Fintype.linearIndependent_iff.mp
      (linearIndependent_bideterminant_ssytFilling ℂ N μ le_rfl) _ hp))
  have hreal : (star v ⬝ᵥ (fischerGram ℂ N μ *ᵥ v)).im = 0 := by
    have h : (fischerGram ℂ N μ).IsHermitian := conjTranspose_fischerGram ℂ N μ
    exact Complex.conj_eq_iff_im.mp (h.star_dotProduct_mulVec_comm v v)
  refine Complex.lt_def.mpr ⟨?_, by rw [hreal, Complex.zero_im]⟩
  rw [star_dotProduct_fischerGram_mulVec, Complex.zero_re]
  exact re_jetPairing_map_star_self_pos (p := p) hp

end TauCeti.DualWeylModule
