/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram
import TauCeti.Data.Matrix.Mul

/-!
# Dual Gram denominators and invariant pairings for dual Weyl modules

Supporting single-colour algebraic lemmas for cleared Gram-inverse transport and invariant
bilinear pairings `v' ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v` on Weyl modules, motivated by the
complementary-minor duality of `GL_N`:

* `TauCeti.DualWeylModule.gramMatrix_mul_mul_mul_transpose_eq_smul_one`: for a matrix `J` from
  `μ'` to `μ` (reversed orientation from the rest of the file) with right inverse `K` (`J * K = 1`)
  and `Jᵀ * G_μ * J = G_{μ'}`, transports a cleared inverse `G_{μ'} * F = c • 1` to
  `G_μ * (J * F * Jᵀ) = c • 1`.
* `TauCeti.DualWeylModule.mul_transpose_mul_gramMatrix_mul_eq_smul_one`: for `K * J = 1` and
  `G_{μ'} * F = c • 1`, gives `K * Fᵀ * (G_{μ'} * J) = c • 1`.
* `TauCeti.DualWeylModule.dotProduct_gramMatrix_mul_mulVec_schurMatrix` and
  `TauCeti.DualWeylModule.dotProduct_gramMatrix_mul_mulVec_det_zpow_smul_schurMatrix`: invariance
  of `v' ⬝ᵥ (G_{μ'} * J) *ᵥ v` from the intertwining relation
  `schurMatrix μ' g'ᵀ * J = J * ((a * b) • schurMatrix μ g)` with `g' * g = 1` (without assuming
  invertibility of `J` or Gram isometry).
* `TauCeti.DualWeylModule.dotProduct_gramMatrix_mul_mulVec_eq`,
  `TauCeti.DualWeylModule.dotProduct_gramMatrix_mulVec_star_mulVec`, and
  `TauCeti.DualWeylModule.exists_star_dotProduct_gramMatrix_mulVec_eq_and_dotProduct_map_eq`:
  symmetry of the pairing `u ⬝ᵥ (G_{μ'} * J) *ᵥ v = (J *ᵥ v) ⬝ᵥ G_{μ'} *ᵥ u`, preservation of the
  star-Gram pairing when `J.map star = J` and `Jᵀ * G_{μ'} * J = G_μ`, and the base-changed
  existential form along a star-invariant ring homomorphism `φ : R →+* S`.

## Attribution

Adapted and generalized from `New.GL.exists_weylGram_mul_eq_hookNumber_dual_smul`,
`New.IsHCParam.dotProduct_weylGram_mul_mulVec_weylRep`, and
`New.exists_isDualPairing_of_isHCParam` in `grh/src/Lib/GLn/Dual.lean` of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
revision `72fead1`.
-/

public section

open Matrix

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {N : ℕ} {μ μ' : YoungDiagram}

/-- Transport of a cleared Gram inverse across a right-invertible Gram isometry: if `J * K = 1`,
`Jᵀ * gramMatrix R N μ * J = gramMatrix R N μ'`, and `gramMatrix R N μ' * F = c • 1`, then
`gramMatrix R N μ * (J * F * Jᵀ) = c • 1`. -/
theorem gramMatrix_mul_mul_mul_transpose_eq_smul_one [DecidableEq (BoundedSSYT N μ)]
    [DecidableEq (BoundedSSYT N μ')]
    {J : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ') R}
    {K : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) R}
    {F : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ') R} {c : R}
    (hJK : J * K = 1) (hG : Jᵀ * gramMatrix R N μ * J = gramMatrix R N μ')
    (hF : gramMatrix R N μ' * F = c • 1) :
    gramMatrix R N μ * (J * F * Jᵀ) = c • 1 :=
  Matrix.mul_mul_mul_transpose_eq_smul_one hJK hG hF

/-- If `K * J = 1` and `gramMatrix R N μ' * F = c • 1`, then
`K * Fᵀ * (gramMatrix R N μ' * J) = c • 1`. -/
theorem mul_transpose_mul_gramMatrix_mul_eq_smul_one [DecidableEq (BoundedSSYT N μ)]
    [DecidableEq (BoundedSSYT N μ')]
    {J : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) R}
    {K : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ') R}
    {F : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ') R} {c : R}
    (hKJ : K * J = 1) (hF : gramMatrix R N μ' * F = c • 1) :
    K * Fᵀ * (gramMatrix R N μ' * J) = c • 1 :=
  Matrix.mul_transpose_mul_mul_eq_smul_one (isSymm_gramMatrix (R := R) (N := N) (μ := μ')).eq
    hKJ hF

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
theorem dotProduct_gramMatrix_mul_mulVec_det_zpow_smul_schurMatrix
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

/-- Symmetry of the bilinear pairing `u ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v`: it equals
`(J *ᵥ v) ⬝ᵥ gramMatrix R N μ' *ᵥ u`. -/
theorem dotProduct_gramMatrix_mul_mulVec_eq
    (J : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) R)
    (v : BoundedSSYT N μ → R) (u : BoundedSSYT N μ' → R) :
    u ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v = (J *ᵥ v) ⬝ᵥ gramMatrix R N μ' *ᵥ u := by
  have hsymm := (isSymm_gramMatrix (R := R) (N := N) (μ := μ')).eq
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hsymm,
    Matrix.vecMul_transpose, dotProduct_comm, hsymm]

/-- If `J.map star = J` and `Jᵀ * gramMatrix R N μ' * J = gramMatrix R N μ`, then
`(J *ᵥ v) ⬝ᵥ gramMatrix R N μ' *ᵥ star (J *ᵥ v) = star v ⬝ᵥ gramMatrix R N μ *ᵥ v`. -/
theorem dotProduct_gramMatrix_mulVec_star_mulVec [StarRing R]
    {J : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) R} (hJstar : J.map star = J)
    (hG : Jᵀ * gramMatrix R N μ' * J = gramMatrix R N μ) (v : BoundedSSYT N μ → R) :
    (J *ᵥ v) ⬝ᵥ gramMatrix R N μ' *ᵥ star (J *ᵥ v) = star v ⬝ᵥ gramMatrix R N μ *ᵥ v := by
  have hsymm := (isSymm_gramMatrix (R := R) (N := N) (μ := μ)).eq
  have hstar : star (J *ᵥ v) = J *ᵥ star v := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose, Matrix.transpose_map, hJstar,
      Matrix.vecMul_transpose]
  calc (J *ᵥ v) ⬝ᵥ gramMatrix R N μ' *ᵥ star (J *ᵥ v)
    _ = (J *ᵥ v) ⬝ᵥ gramMatrix R N μ' *ᵥ (J *ᵥ star v) := by rw [hstar]
    _ = v ⬝ᵥ (Jᵀ * gramMatrix R N μ' * J) *ᵥ star v := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
        Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
    _ = star v ⬝ᵥ gramMatrix R N μ *ᵥ v := by
      rw [hG, Matrix.dotProduct_mulVec, ← hsymm, Matrix.vecMul_transpose, dotProduct_comm, hsymm]

/-- For a Gram isometry `Jᵀ * gramMatrix R N μ' * J = gramMatrix R N μ` and a ring homomorphism
`φ : R →+* S` into a commutative star ring with `star (φ x) = φ x`, every `v` admits `v'` with
`star v' ⬝ᵥ gramMatrix S N μ' *ᵥ v' = star v ⬝ᵥ gramMatrix S N μ *ᵥ v` and
`u ⬝ᵥ (gramMatrix R N μ' * J).map φ *ᵥ v = star v' ⬝ᵥ gramMatrix S N μ' *ᵥ u` for all `u`. -/
theorem exists_star_dotProduct_gramMatrix_mulVec_eq_and_dotProduct_map_eq
    {S : Type*} [CommRing S] [StarRing S] (φ : R →+* S) (hφ : ∀ x, star (φ x) = φ x)
    {J : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) R}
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
  refine ⟨star (J.map φ *ᵥ v), ?_, fun u ↦ ?_⟩
  · rw [star_star]
    exact dotProduct_gramMatrix_mulVec_star_mulVec hJstar hGS v
  · rw [star_star, Matrix.map_mul, gramMatrix_map]
    exact dotProduct_gramMatrix_mul_mulVec_eq (J.map φ) v u

end TauCeti.DualWeylModule
