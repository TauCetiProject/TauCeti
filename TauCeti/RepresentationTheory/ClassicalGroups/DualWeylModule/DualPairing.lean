/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram

/-!
# Dual Gram denominators and invariant pairings of dual Weyl modules

Given a unimodular Gram isometry `J` between the Weyl modules of two Young diagrams `μ` and `μ'`
(in particular, the complementary-minor duality of `GL_N`), this file establishes the algebraic
properties of the transported cleared Gram inverse and of the bilinear pairing
`A = gramMatrix R N μ' * J`:

* `TauCeti.DualWeylModule.gramMatrix_mul_dualClearedInv`: transports a cleared Gram inverse
  `gramMatrix R N μ' * F = c • 1` across a right-invertible Gram isometry `J` to
  `gramMatrix R N μ * (J * F * Jᵀ) = c • 1`.
* `TauCeti.DualWeylModule.dualPairing_leftInv_mul`: constructs the cleared left inverse `K * Fᵀ`
  satisfying `(K * Fᵀ) * (gramMatrix R N μ' * J) = c • 1`.
* `TauCeti.DualWeylModule.dotProduct_gramMatrix_mul_mulVec_schurMatrix` and
  `TauCeti.DualWeylModule.dotProduct_gramMatrix_mul_mulVec_detZpow_schurMatrix`: invariance of
  `v' ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v` under determinant-twisted Schur actions.
* `TauCeti.DualWeylModule.dotProduct_gramMatrix_mul_eq_star_dotProduct`,
  `TauCeti.DualWeylModule.star_dotProduct_gramMatrix_mulVec_star_mulVec`, and
  `TauCeti.DualWeylModule.exists_hermitian_eq_dotProduct_gramMatrix_mul`: representation of the
  dual pairing by the Hermitian Gram form of a vector with the same Gram norm.

## Attribution

Adapted and generalized from `New.GL.exists_weylGram_mul_eq_hookNumber_dual_smul`,
`New.IsHCParam.dotProduct_weylGram_mul_mulVec_weylRep`, and
`New.exists_isDualPairing_of_isHCParam` in `src/Lib/GLn/Dual.lean` of `grh-lean` (Apache 2.0).
-/

public section

open Matrix

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {N : ℕ} {μ μ' : YoungDiagram}

/-- Transport of a cleared Gram inverse across a right-invertible Gram isometry: if `J * K = 1`,
`Jᵀ * gramMatrix R N μ * J = gramMatrix R N μ'`, and `gramMatrix R N μ' * F = c • 1`, then
`gramMatrix R N μ * (J * F * Jᵀ) = c • 1`. -/
theorem gramMatrix_mul_dualClearedInv [DecidableEq (BoundedSSYT N μ)]
    [DecidableEq (BoundedSSYT N μ')]
    {J : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ') R}
    {K : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) R}
    {F : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ') R} {c : R}
    (hJK : J * K = 1) (hG : Jᵀ * gramMatrix R N μ * J = gramMatrix R N μ')
    (hF : gramMatrix R N μ' * F = c • 1) :
    gramMatrix R N μ * (J * F * Jᵀ) = c • 1 := by
  have hKJ : Kᵀ * Jᵀ = 1 := by rw [← Matrix.transpose_mul, hJK, Matrix.transpose_one]
  calc gramMatrix R N μ * (J * F * Jᵀ)
    _ = Kᵀ * Jᵀ * gramMatrix R N μ * (J * F * Jᵀ) := by rw [hKJ, Matrix.one_mul]
    _ = Kᵀ * (Jᵀ * gramMatrix R N μ * J * F) * Jᵀ := by simp only [Matrix.mul_assoc]
    _ = c • 1 := by rw [hG, hF, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hKJ]

/-- If `K * J = 1` and `gramMatrix R N μ' * F = c • 1`, then `K * Fᵀ` is a cleared left inverse
of `gramMatrix R N μ' * J`: `K * Fᵀ * (gramMatrix R N μ' * J) = c • 1`. -/
theorem dualPairing_leftInv_mul [DecidableEq (BoundedSSYT N μ)] [DecidableEq (BoundedSSYT N μ')]
    {J : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) R}
    {K : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ') R}
    {F : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ') R} {c : R}
    (hKJ : K * J = 1) (hF : gramMatrix R N μ' * F = c • 1) :
    K * Fᵀ * (gramMatrix R N μ' * J) = c • 1 := by
  have hsymm : (gramMatrix R N μ')ᵀ = gramMatrix R N μ' := by
    rw [gramMatrix_def]; exact Matrix.isSymm_transpose_mul_self _
  have hFt : Fᵀ * gramMatrix R N μ' = c • 1 := by
    rw [← hsymm, ← Matrix.transpose_mul, hF, Matrix.transpose_smul, Matrix.transpose_one]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Fᵀ, hFt, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, hKJ]

/-- Invariance of `v' ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v`: if `g' * g = 1` and
`schurMatrix μ' g'ᵀ * J = J * ((a * b) • schurMatrix μ g)`, then the pairing is invariant under
`(a • schurMatrix μ' g, b • schurMatrix μ g)`. -/
theorem dotProduct_gramMatrix_mul_mulVec_schurMatrix
    {J : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) R}
    {g g' : Matrix (Fin N) (Fin N) R} {a b : R}
    (hgg' : g' * g = 1)
    (hJ : schurMatrix μ' g'ᵀ * J = J * ((a * b) • schurMatrix μ g))
    (v' : BoundedSSYT N μ' → R) (v : BoundedSSYT N μ → R) :
    (a • schurMatrix μ' g *ᵥ v') ⬝ᵥ
        (gramMatrix R N μ' * J) *ᵥ (b • schurMatrix μ g *ᵥ v) =
      v' ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v := by
  classical
  have hG : gramMatrix R N μ' * schurMatrix μ' g'ᵀ =
      (schurMatrix μ' g')ᵀ * gramMatrix R N μ' := by
    simpa [Matrix.transpose_transpose] using gramMatrix_mul_schurMatrix (R := R) (μ := μ') g'ᵀ
  calc (a • schurMatrix μ' g *ᵥ v') ⬝ᵥ
        (gramMatrix R N μ' * J) *ᵥ (b • schurMatrix μ g *ᵥ v)
    _ = (schurMatrix μ' g *ᵥ v') ⬝ᵥ
        (gramMatrix R N μ' * (J * ((a * b) • schurMatrix μ g))) *ᵥ v := by
      simp only [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul,
        smul_smul, Matrix.mul_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, mul_comm b a]
    _ = (schurMatrix μ' g *ᵥ v') ⬝ᵥ
        ((schurMatrix μ' g')ᵀ * (gramMatrix R N μ' * J)) *ᵥ v := by
      rw [← hJ, ← Matrix.mul_assoc, hG, Matrix.mul_assoc]
    _ = (schurMatrix μ' (g' * g) *ᵥ v') ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        Matrix.mulVec_mulVec, ← schurMatrix_mul]
    _ = v' ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v := by
      rw [hgg', schurMatrix_one, Matrix.one_mulVec]

/-- Invariance of the dual pairing under determinant-twisted `GL_N(R)` actions: if
`schurMatrix μ' (g⁻¹ : GL (Fin N) R).valᵀ * J = J * (((g.det ^ (e' + e) : Rˣ) : R) •
schurMatrix μ g.val)`, then `v' ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v` is invariant under
`(g.det ^ e' • schurMatrix μ' g, g.det ^ e • schurMatrix μ g)`. -/
theorem dotProduct_gramMatrix_mul_mulVec_detZpow_schurMatrix
    {J : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) R}
    (g : GL (Fin N) R) (e' e : ℤ)
    (hJ : schurMatrix μ' (g⁻¹ : GL (Fin N) R).valᵀ * J =
      J * ((((g.det ^ (e' + e) : Rˣ) : R)) • schurMatrix μ g.val))
    (v' : BoundedSSYT N μ' → R) (v : BoundedSSYT N μ → R) :
    (((g.det ^ e' : Rˣ) : R) • schurMatrix μ' g.val *ᵥ v') ⬝ᵥ
        (gramMatrix R N μ' * J) *ᵥ (((g.det ^ e : Rˣ) : R) • schurMatrix μ g.val *ᵥ v) =
      v' ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v :=
  dotProduct_gramMatrix_mul_mulVec_schurMatrix
    (Units.inv_mul g) (by simpa [_root_.zpow_add, Units.val_mul] using hJ) v' v

/-- Pairing `u` with `(gramMatrix R N μ' * J) *ᵥ v` equals `star v' ⬝ᵥ gramMatrix R N μ' *ᵥ u`
for `v' = star (J *ᵥ v)`. -/
theorem dotProduct_gramMatrix_mul_eq_star_dotProduct [InvolutiveStar R]
    (J : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) R)
    (v : BoundedSSYT N μ → R) (u : BoundedSSYT N μ' → R) :
    u ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v = star (star (J *ᵥ v)) ⬝ᵥ gramMatrix R N μ' *ᵥ u := by
  have hsymm : (gramMatrix R N μ')ᵀ = gramMatrix R N μ' := by
    rw [gramMatrix_def]; exact Matrix.isSymm_transpose_mul_self _
  rw [star_star, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hsymm,
    Matrix.vecMul_transpose, dotProduct_comm, hsymm]

/-- If `J.map star = J` and `Jᵀ * gramMatrix R N μ' * J = gramMatrix R N μ`, then
`v' = star (J *ᵥ v)` has the same Hermitian Gram norm as `v`. -/
theorem star_dotProduct_gramMatrix_mulVec_star_mulVec [StarRing R]
    {J : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) R} (hJstar : J.map star = J)
    (hG : Jᵀ * gramMatrix R N μ' * J = gramMatrix R N μ) (v : BoundedSSYT N μ → R) :
    star (star (J *ᵥ v)) ⬝ᵥ gramMatrix R N μ' *ᵥ star (J *ᵥ v) =
      star v ⬝ᵥ gramMatrix R N μ *ᵥ v := by
  have hsymm : (gramMatrix R N μ)ᵀ = gramMatrix R N μ := by
    rw [gramMatrix_def]; exact Matrix.isSymm_transpose_mul_self _
  have hstar : star (J *ᵥ v) = J *ᵥ star v := by
    ext i
    simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Matrix.map_apply (f := star), hJstar, mul_comm]
  calc star (star (J *ᵥ v)) ⬝ᵥ gramMatrix R N μ' *ᵥ star (J *ᵥ v)
    _ = (J *ᵥ v) ⬝ᵥ gramMatrix R N μ' *ᵥ (J *ᵥ star v) := by rw [star_star, hstar]
    _ = v ⬝ᵥ (Jᵀ * gramMatrix R N μ' * J) *ᵥ star v := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
        Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
    _ = star v ⬝ᵥ gramMatrix R N μ *ᵥ v := by
      rw [hG, Matrix.dotProduct_mulVec, ← hsymm, Matrix.vecMul_transpose, dotProduct_comm, hsymm]

/-- Base-changed isometric Hermitian representation: for `Jᵀ * gramMatrix R N μ' * J =
gramMatrix R N μ` and `φ : R →+* S` into a commutative star ring with `star (φ x) = φ x`, every
`v` admits `v'` with the same Hermitian Gram norm representing
`u ↦ u ⬝ᵥ (gramMatrix R N μ' * J).map φ *ᵥ v`. -/
theorem exists_hermitian_eq_dotProduct_gramMatrix_mul {S : Type*} [CommRing S] [StarRing S]
    (φ : R →+* S) (hφ : ∀ x, star (φ x) = φ x) {J : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) R}
    (hG : Jᵀ * gramMatrix R N μ' * J = gramMatrix R N μ) (v : BoundedSSYT N μ → S) :
    ∃ v' : BoundedSSYT N μ' → S,
      star v' ⬝ᵥ gramMatrix S N μ' *ᵥ v' = star v ⬝ᵥ gramMatrix S N μ *ᵥ v ∧
      ∀ u : BoundedSSYT N μ' → S,
        u ⬝ᵥ (gramMatrix R N μ' * J).map φ *ᵥ v = star v' ⬝ᵥ gramMatrix S N μ' *ᵥ u := by
  have hJstar : (J.map φ).map star = J.map φ := by ext i j; simp [hφ]
  have hGS : (J.map φ)ᵀ * gramMatrix S N μ' * J.map φ = gramMatrix S N μ := by
    have h := congr_arg (Matrix.map · φ) hG
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, gramMatrix_map, gramMatrix_map] at h
    exact h
  refine ⟨star (J.map φ *ᵥ v),
    star_dotProduct_gramMatrix_mulVec_star_mulVec hJstar hGS v, fun u ↦ ?_⟩
  rw [Matrix.map_mul, gramMatrix_map]
  exact dotProduct_gramMatrix_mul_eq_star_dotProduct (J.map φ) v u

end TauCeti.DualWeylModule
