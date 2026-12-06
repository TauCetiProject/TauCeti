/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Gram polynomial map from the Weyl module to the dual Weyl module

Let `R` be a commutative ring, `μ` a Young diagram, and `n ≥ μ.colLen 0`. The Gram matrix
`G = TauCeti.DualWeylModule.gramMatrix R N μ` defines an `R`-linear map
`TauCeti.DualWeylModule.gramPoly R N μ hμ` sending each vector `ξ` of the Weyl module
`BoundedSSYT N μ → R` to the semi-invariant polynomial
`P(ξ) = ∑ T, (G *ᵥ ξ) T • b_T ∈ dualWeylModule R N μ hμ`.

This map realizes the Weyl lattice inside the dual Weyl lattice:

* `TauCeti.DualWeylModule.gramPoly_mem_dualWeylModule`: `P(ξ)` lies in `dualWeylModule R N μ hμ`.
* `TauCeti.DualWeylModule.map_gramPoly`: `gramPoly` commutes with base change along any ring
  homomorphism.
* `TauCeti.DualWeylModule.eval_gramPoly_evalVector`: `P(ev_y)` evaluates at `x` to the Weyl
  kernel `weylKernel μ hμ x y`.
* `TauCeti.DualWeylModule.weylKernel_eq_det_pow_mul` and
  `TauCeti.DualWeylModule.gramMatrix_eq_submatrix`: full columns of height `N` split off from
  the Weyl kernel as `det (yᵀ * x) ^ d` and reindex the Gram matrix via `fullColumnsEquiv`.
* `TauCeti.DualWeylModule.gramPoly_schurMatrix_mulVec` and
  `TauCeti.DualWeylModule.gramPoly_submatrix_schurMatrix_mulVec`: `P` intertwines the Schur
  action `S(z)` with left multiplication by `zᵀ` on the polynomial variables (including with
  full columns split off).
* `TauCeti.DualWeylModule.det_gramMatrix_ne_zero`, `TauCeti.DualWeylModule.gramPoly_injective`,
  and `TauCeti.DualWeylModule.range_gramPoly`: in characteristic zero, `det G ≠ 0`, so `P` is
  injective over every integral domain of characteristic zero and maps onto
  `dualWeylModule R N μ hμ` over every field of characteristic zero.

## Provenance

Adapted and generalized from `New.toPoly`, `New.toPoly_weylEval`, `New.toPoly_schur`,
`New.toPoly_injective`, and `New.range_toPoly` in `src/Lib/GLn/SchurModule/Basic.lean` and
`src/Lib/GLn/SchurModule/WeylKernel.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where
surjectivity was stated over `ℂ`; here equivariance holds over any commutative ring and
surjectivity over any field of characteristic zero.
-/

public section

open MvPolynomial Matrix Finset

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R] {N N' n : ℕ} {μ : YoungDiagram}

variable (R N μ) in
/-- The `R`-linear map from `BoundedSSYT N μ → R` to `MvPolynomial (Fin N × Fin n) R`
sending `ξ` to `∑ T, (gramMatrix R N μ *ᵥ ξ) T • bideterminant R μ hμ (ssytFilling T)`. -/
noncomputable def gramPoly (hμ : μ.colLen 0 ≤ n) :
    (BoundedSSYT N μ → R) →ₗ[R] MvPolynomial (Fin N × Fin n) R :=
  (Fintype.linearCombination R fun T : BoundedSSYT N μ ↦
    bideterminant R μ hμ (ssytFilling T)).comp (gramMatrix R N μ).mulVecLin

/-- Expansion of `gramPoly` in the standard bideterminant basis. -/
theorem gramPoly_apply (hμ : μ.colLen 0 ≤ n) (ξ : BoundedSSYT N μ → R) :
    gramPoly R N μ hμ ξ =
      ∑ T : BoundedSSYT N μ, (gramMatrix R N μ *ᵥ ξ) T • bideterminant R μ hμ (ssytFilling T) := by
  simp only [gramPoly, LinearMap.comp_apply, mulVecLin_apply, Fintype.linearCombination_apply]

/-- Every polynomial in the image of `gramPoly` belongs to the dual Weyl module. -/
theorem gramPoly_mem_dualWeylModule (hμ : μ.colLen 0 ≤ n) (ξ : BoundedSSYT N μ → R) :
    gramPoly R N μ hμ ξ ∈ dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s) := by
  rw [← span_bideterminant_ssytFilling_eq R N hμ, gramPoly_apply]
  exact Submodule.sum_mem _ fun T _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)

/-- `gramPoly` commutes with base change along any ring homomorphism `φ : R →+* S`. -/
theorem map_gramPoly {S : Type*} [CommRing S] (φ : R →+* S) (hμ : μ.colLen 0 ≤ n)
    (ξ : BoundedSSYT N μ → R) :
    MvPolynomial.map φ (gramPoly R N μ hμ ξ) = gramPoly S N μ hμ (φ ∘ ξ) := by
  simp only [gramPoly_apply, map_sum, smul_eq_C_mul, map_mul, map_C, map_bideterminant]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← gramMatrix_map φ, ← RingHom.map_mulVec]

/-- Evaluating `gramPoly` at an evaluation vector `evalVector μ hμ y` produces the Weyl kernel
`weylKernel μ hμ x y` at every matrix `x`. -/
theorem eval_gramPoly_evalVector (hμ : μ.colLen 0 ≤ n) (x y : Matrix (Fin N) (Fin n) R) :
    eval (fun p ↦ x p.fst p.snd) (gramPoly R N μ hμ (evalVector μ hμ y)) = weylKernel μ hμ x y := by
  simp only [gramPoly_apply, map_sum, smul_eval, ← evalVector_apply μ hμ x]
  rw [weylKernel_eq_dotProduct_gramMatrix_mulVec, dotProduct]
  exact Finset.sum_congr rfl fun T _ ↦ mul_comm _ _

/-- **Equivariance of `gramPoly`.** For every rectangular matrix `z : Matrix (Fin N') (Fin N) R`,
`gramPoly` intertwines the Schur action `schurMatrix μ z` with left multiplication by `zᵀ` on the
polynomial variables. -/
theorem gramPoly_schurMatrix_mulVec (hμ : μ.colLen 0 ≤ n) (z : Matrix (Fin N') (Fin N) R)
    (ξ : BoundedSSYT N μ → R) :
    gramPoly R N' μ hμ (schurMatrix μ z *ᵥ ξ) = mvPolynomialMulLeft zᵀ (gramPoly R N μ hμ ξ) := by
  rw [gramPoly_apply, gramPoly_apply, mulVec_mulVec, gramMatrix_mul_schurMatrix, ← mulVec_mulVec,
    map_sum]
  simp only [map_smul, mvPolynomialMulLeft_bideterminant μ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun U _ ↦ mul_comm _ _

/-- **Full columns of the Weyl kernel.** If `ν` is `μ` with `d` columns of full height `N`
prepended, then `weylKernel ν hν x y = (yᵀ * x).det ^ d * weylKernel μ hμ x y` for square
`N × N` matrices `x` and `y`. -/
theorem weylKernel_eq_det_pow_mul {ν : YoungDiagram} {d : ℕ}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) (x y : Matrix (Fin N) (Fin N) R) :
    weylKernel ν hν x y = (yᵀ * x).det ^ d * weylKernel μ hμ x y := by
  rw [weylKernel_def, weylKernel_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simp [YoungDiagram.rowLen_eq_zero_iff.mpr hν, YoungDiagram.rowLen_eq_zero_iff.mpr hμ]
  · have hrow : ν.rowLen 0 = d + μ.rowLen 0 := by rw [h 0 hN0, add_comm]
    have hprod (τ : YoungDiagram) (hτ : τ.colLen 0 ≤ N) :
        ∏ j : Fin (τ.rowLen 0), ((yᵀ * x).submatrix
          (Fin.castLE ((τ.colLen_anti 0 j (Nat.zero_le _)).trans hτ))
          (Fin.castLE ((τ.colLen_anti 0 j (Nat.zero_le _)).trans hτ))).det =
        ∏ j ∈ range (τ.rowLen 0), ((yᵀ * x).submatrix
          (Fin.castLE ((τ.colLen_anti 0 j (Nat.zero_le _)).trans hτ))
          (Fin.castLE ((τ.colLen_anti 0 j (Nat.zero_le _)).trans hτ))).det :=
      Fin.prod_univ_eq_prod_range (fun j ↦ ((yᵀ * x).submatrix
        (Fin.castLE ((τ.colLen_anti 0 j (Nat.zero_le _)).trans hτ))
        (Fin.castLE ((τ.colLen_anti 0 j (Nat.zero_le _)).trans hτ))).det) (τ.rowLen 0)
    rw [hprod ν hν, hprod μ hμ, hrow, Finset.prod_range_add]
    congr 1
    · calc ∏ j ∈ range d, ((yᵀ * x).submatrix
            (Fin.castLE ((ν.colLen_anti 0 j (Nat.zero_le _)).trans hν))
            (Fin.castLE ((ν.colLen_anti 0 j (Nat.zero_le _)).trans hν))).det
          = ∏ _j ∈ range d, (yᵀ * x).det := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hc : ν.colLen j = N :=
              YoungDiagram.colLen_eq_of_rowLen_eq_add hν h (Finset.mem_range.mp hj)
            rw [← det_reindex_self (finCongr hc)]
            congr 1
        _ = (yᵀ * x).det ^ d := by rw [Finset.prod_const, Finset.card_range]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hc : ν.colLen (d + j) = μ.colLen j := by
        rw [add_comm]
        exact YoungDiagram.colLen_add_of_rowLen_eq_add hμ hν h j
      rw [← det_reindex_self (finCongr hc)]
      congr 1

/-- **Full columns of the Gram matrix.** If `ν` is `μ` with `d` columns of full height `N`
prepended, then `gramMatrix R N ν` is `gramMatrix R N μ` reindexed by deleting the full columns
(`TauCeti.BoundedSSYT.fullColumnsEquiv`). -/
theorem gramMatrix_eq_submatrix {ν : YoungDiagram} {d : ℕ}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) :
    gramMatrix R N ν = (gramMatrix R N μ).submatrix
      (BoundedSSYT.fullColumnsEquiv hμ hν h) (BoundedSSYT.fullColumnsEquiv hμ hν h) := by
  let e := BoundedSSYT.fullColumnsEquiv hμ hν h
  suffices hZ : gramMatrix ℤ N ν = (gramMatrix ℤ N μ).submatrix e e by
    rw [← gramMatrix_map (Int.castRingHom R), hZ, ← submatrix_map, gramMatrix_map]
  refine (gramMatrix_eq_iff (R := ℤ) (N := N) (n := N) hν).mpr fun x y ↦ ?_
  have hev (z : Matrix (Fin N) (Fin N) ℤ) (T : BoundedSSYT N ν) :
      evalVector ν hν z T = z.det ^ d * evalVector μ hμ z (e T) := by
    rw [evalVector_apply, evalVector_apply, bideterminant_ssytFilling_eq_pow_mul hμ hν h le_rfl,
      map_mul, map_pow]
    have hΔ : eval (fun p ↦ z p.fst p.snd)
        (mvPolynomialMinor ℤ id (Fin.castLE le_rfl)) = z.det := by
      rw [← aeval_eq_eval, aeval_mvPolynomialMinor]
      rfl
    rw [hΔ]
  calc weylKernel ν hν x y
      = (yᵀ * x).det ^ d * (evalVector μ hμ x ⬝ᵥ (gramMatrix ℤ N μ *ᵥ evalVector μ hμ y)) := by
        rw [weylKernel_eq_det_pow_mul hμ hν h, weylKernel_eq_dotProduct_gramMatrix_mulVec]
    _ = evalVector ν hν x ⬝ᵥ ((gramMatrix ℤ N μ).submatrix e e *ᵥ evalVector ν hν y) := by
        simp only [dotProduct, mulVec, submatrix_apply, hev, det_mul, det_transpose, mul_pow,
          Finset.mul_sum]
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        ring

/-- **Equivariance of `gramPoly` with full columns split off.** Let `ν` be `μ` with `d` columns of
full height `N` prepended, `N ≤ n`, and `z : Matrix (Fin N') (Fin N) R`. For
`S(z) = (schurMatrix ν z).submatrix id e.symm`, `gramPoly` sends `S(z) *ᵥ ξ` to the substitution
along `zᵀ` of `Δ ^ d * gramPoly μ ξ`, where `Δ` is the leading `N × N` minor. -/
theorem gramPoly_submatrix_schurMatrix_mulVec {ν : YoungDiagram} {d : ℕ}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d)
    (hN : N ≤ n) (z : Matrix (Fin N') (Fin N) R) (ξ : BoundedSSYT N μ → R) :
    gramPoly R N' ν (hν.trans hN)
        ((schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm *ᵥ ξ) =
      mvPolynomialMulLeft zᵀ (mvPolynomialMinor R id (Fin.castLE hN) ^ d *
        gramPoly R N μ (hμ.trans hN) ξ) := by
  let e := BoundedSSYT.fullColumnsEquiv hμ hν h
  have hsub : (schurMatrix ν z).submatrix id e.symm *ᵥ ξ = schurMatrix ν z *ᵥ (ξ ∘ e) := by
    ext T
    simp only [mulVec, dotProduct, submatrix_apply, id]
    exact (e.sum_comp fun U ↦ schurMatrix ν z T (e.symm U) * ξ U).symm.trans
      (Finset.sum_congr rfl fun V _ ↦ by simp only [Function.comp_apply, Equiv.symm_apply_apply])
  have hG : gramMatrix R N ν *ᵥ (ξ ∘ e) = (gramMatrix R N μ *ᵥ ξ) ∘ e := by
    rw [gramMatrix_eq_submatrix hμ hν h]
    ext T
    simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
    exact e.sum_comp fun U ↦ gramMatrix R N μ (e T) U * ξ U
  rw [hsub, gramPoly_schurMatrix_mulVec]
  congr 1
  rw [gramPoly_apply, gramPoly_apply, Finset.mul_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [hG, Function.comp_apply, bideterminant_ssytFilling_eq_pow_mul hμ hν h hN, mul_smul_comm]

/-- In characteristic zero, the Gram matrix has nonzero determinant. -/
theorem det_gramMatrix_ne_zero [CharZero R] (N : ℕ) (μ : YoungDiagram)
    [DecidableEq (BoundedSSYT N μ)] : (gramMatrix R N μ).det ≠ 0 := by
  have hQ : (gramMatrix ℚ N μ).det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv, hmul⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := gramMatrix ℚ N μ)).mpr hdet
    have hpos := (posDef_gramMatrix (R := ℚ) (N := N) (μ := μ) fun x hx ↦
      mul_self_pos.mpr hx).dotProduct_mulVec_pos hv
    rw [hmul, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hZ : (gramMatrix ℤ N μ).det ≠ 0 := by
    intro hdet
    apply hQ
    rw [← gramMatrix_map (Int.castRingHom ℚ), ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet,
      map_zero]
  rw [← gramMatrix_map (Int.castRingHom R), ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    Int.coe_castRingHom]
  exact Int.cast_ne_zero.mpr hZ

/-- Over any integral domain of characteristic zero, `gramPoly` is injective. -/
theorem gramPoly_injective [IsDomain R] [CharZero R] (hμ : μ.colLen 0 ≤ n) :
    Function.Injective (gramPoly R N μ hμ) := by
  classical
  intro ξ η hξ
  have hmul : gramMatrix R N μ *ᵥ ξ = gramMatrix R N μ *ᵥ η := by
    have hsub : ∑ T : BoundedSSYT N μ,
        (gramMatrix R N μ *ᵥ (ξ - η)) T • bideterminant R μ hμ (ssytFilling T) = 0 := by
      rw [← gramPoly_apply, map_sub, hξ, sub_self]
    have hzero := Fintype.linearIndependent_iff.mp
      (linearIndependent_bideterminant_ssytFilling R N μ hμ) _ hsub
    exact sub_eq_zero.mp (by ext T; simpa [mulVec_sub] using hzero T)
  have hmap : gramMatrix (FractionRing R) N μ *ᵥ (algebraMap R (FractionRing R) ∘ ξ) =
      gramMatrix (FractionRing R) N μ *ᵥ (algebraMap R (FractionRing R) ∘ η) := by
    ext T
    rw [← gramMatrix_map (algebraMap R (FractionRing R)),
      ← RingHom.map_mulVec (algebraMap R (FractionRing R)),
      ← RingHom.map_mulVec (algebraMap R (FractionRing R)), hmul]
  have hdet : (gramMatrix (FractionRing R) N μ).det ≠ 0 := by
    rw [← gramMatrix_map (algebraMap R (FractionRing R)), ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact fun h0 ↦ det_gramMatrix_ne_zero (R := R) N μ
      (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))
  have hunit : IsUnit (gramMatrix (FractionRing R) N μ).det := isUnit_iff_ne_zero.mpr hdet
  have heq := (Matrix.mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hunit)) hmap
  exact funext fun T ↦ IsFractionRing.injective R (FractionRing R) (congrFun heq T)

/-- Over any field of characteristic zero, the range of `gramPoly` is the entire dual Weyl
module `dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s)`. -/
theorem range_gramPoly {K : Type*} [Field K] [CharZero K] (hμ : μ.colLen 0 ≤ n) :
    LinearMap.range (gramPoly K N μ hμ) = dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ξ, rfl⟩
    exact gramPoly_mem_dualWeylModule hμ ξ
  · rw [← span_bideterminant_ssytFilling_eq K N hμ, Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    have hsurj : Function.Surjective (gramMatrix K N μ).mulVecLin :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_gramMatrix_ne_zero N μ)))
    obtain ⟨ξ, hξ⟩ := hsurj (Pi.single T 1)
    refine ⟨ξ, ?_⟩
    rw [gramPoly_apply, ← mulVecLin_apply, hξ]
    simp

end DualWeylModule

end TauCeti
