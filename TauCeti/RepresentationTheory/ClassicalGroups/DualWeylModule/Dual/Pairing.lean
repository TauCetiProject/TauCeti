/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Adjoint
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Invariant pairings for dual Weyl modules

Algebraic properties of bilinear pairings `v' ⬝ᵥ (G_{μ'} * J) *ᵥ v` on Weyl modules, at one place
(`gramMatrix R N μ'`) and at finitely many places (`prodGramMatrix R N μ'`), motivated by the
complementary-minor duality of `GL_N`:

* `TauCeti.DualWeylModule.dotProduct_gramMatrix_mul_mulVec_schurMatrix`: invariance of
  `v' ⬝ᵥ (G_{μ'} * J) *ᵥ v` from the intertwining relation
  `schurMatrix μ' g'ᵀ * J = J * ((a * b) • schurMatrix μ g)` with `g' * g = 1` (without assuming
  invertibility of `J` or Gram isometry).
* `TauCeti.DualWeylModule.dotProduct_prodGramMatrix_mul_mulVec_prodSchurRep`: at finitely many
  places, invariance of `v' ⬝ᵥ (prodGramMatrix R N μ' * J) *ᵥ v` under the representations twisted
  by `det ^ e'` and `det ^ e` with `e + e' = -D`, for `J` intertwining `g ↦ S_{μ'}(g⁻¹ᵀ)` with the
  representation of `μ` twisted by `det ^ (-D)`.
* `TauCeti.DualWeylModule.exists_star_dotProduct_map_mulVec_eq_and_dotProduct_map_mul_mulVec_eq`:
  given a congruence `Jᵀ * G' * J = G` with `G'` symmetric and a star-invariant ring homomorphism
  `φ : R →+* S`, represents `u ↦ u ⬝ᵥ (G' * J).map φ *ᵥ v` as `star v' ⬝ᵥ G'.map φ *ᵥ u` for a
  vector `v'` with the same star-norm as `v`. This applies to `gramMatrix` and to
  `prodGramMatrix`.

## Attribution

Adapted and generalized from `New.GL.exists_weylGram_mul_eq_hookNumber_dual_smul`,
`New.IsHCParam.dotProduct_weylGram_mul_mulVec_weylRep`, and
`New.exists_isDualPairing_of_isHCParam` in `grh/src/Lib/GLn/Dual.lean` of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
revision `72fead1`. The multi-place invariance is adapted from
`New.exists_isDualPairing_of_isHCParam` in `src/Lib/GLn/Dual.lean` of https://github.com/leanprover-community/riemann-hypothesis at commit
bc0e48a9c6 (Apache 2.0).
-/

public section

open Matrix

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R]

section SinglePlace

variable {N : ℕ} {μ μ' : YoungDiagram}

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

end SinglePlace

section MultiPlace

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ μ' : Φ → YoungDiagram}
  [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ' τ))]

/-- **Invariance of the dual pairing at several places.** If `J` intertwines
`g ↦ S_{μ'}(g⁻¹ᵀ)` with the representation of highest weights `μ` twisted by `det ^ (-D)`, then
`v' ⬝ᵥ (prodGramMatrix R N μ' * J) *ᵥ v` is invariant under the representations attached to
`(μ', e')` and `(μ, e)` if `e + e' = -D`. -/
theorem dotProduct_prodGramMatrix_mul_mulVec_prodSchurRep {D e e' : Φ → ℤ}
    (he : ∀ τ, e τ + e' τ = -D τ)
    {J : Matrix (∀ τ, BoundedSSYT (N τ) (μ' τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) R}
    (hJ : ∀ g : ∀ τ, GL (Fin (N τ)) R,
      kroneckerPi (fun τ ↦ schurMatrix (μ' τ) (g τ)⁻¹.valᵀ) * J =
        J * (prodSchurRep μ (fun τ ↦ -D τ) g).val)
    (g : ∀ τ, GL (Fin (N τ)) R) (v' : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → R)
    (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    ((prodSchurRep μ' e' g).val *ᵥ v') ⬝ᵥ
        (prodGramMatrix R N μ' * J) *ᵥ (prodSchurRep μ e g).val *ᵥ v =
      v' ⬝ᵥ (prodGramMatrix R N μ' * J) *ᵥ v := by
  let d (k : Φ → ℤ) : R := ∏ τ, ((GeneralLinearGroup.det (g τ) ^ k τ : Rˣ) : R)
  have hd (k l : Φ → ℤ) : d k * d l = d (k + l) := by
    simp only [d, ← Finset.prod_mul_distrib, ← Units.val_mul, ← _root_.zpow_add, Pi.add_apply]
  have hG : (kroneckerPi fun τ ↦ schurMatrix (μ' τ) (g τ).val)ᵀ * prodGramMatrix R N μ' =
      prodGramMatrix R N μ' * kroneckerPi (fun τ ↦ schurMatrix (μ' τ) (g τ).valᵀ) := by
    simpa only [transpose_transpose] using
      (prodGramMatrix_mul_kroneckerPi_schurMatrix μ' fun τ ↦ (g τ).valᵀ).symm
  have hJg : kroneckerPi (fun τ ↦ schurMatrix (μ' τ) (g τ).valᵀ) * J =
      J * (prodSchurRep μ (fun τ ↦ -D τ) g⁻¹).val := by
    simpa only [Pi.inv_apply, inv_inv] using hJ g⁻¹
  have he' : (prodSchurRep μ e g).val =
      d (e + D) • (prodSchurRep μ (fun τ ↦ -D τ) g).val := by
    rw [coe_prodSchurRep_apply, coe_prodSchurRep_apply, smul_smul]
    congr 1
    exact (congrArg d (funext fun τ ↦ by simp)).trans (hd (e + D) fun τ ↦ -D τ).symm
  have h1 : d e' * d (e + D) = 1 := by
    rw [hd]
    have : e' + (e + D) = 0 := funext fun τ ↦ by simp only [Pi.add_apply, Pi.zero_apply]; grind
    simp [this, d]
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  congr 2
  calc (prodSchurRep μ' e' g).valᵀ * (prodGramMatrix R N μ' * J) * (prodSchurRep μ e g).val
      = d e' • (prodGramMatrix R N μ' * (J * (prodSchurRep μ (fun τ ↦ -D τ) g⁻¹).val) *
          (prodSchurRep μ e g).val) := by
        rw [coe_prodSchurRep_apply μ', prodSchurMatrix_def, transpose_smul, Matrix.smul_mul,
          Matrix.smul_mul, ← Matrix.mul_assoc _ _ J, hG, Matrix.mul_assoc _ _ J, hJg]
    _ = (d e' * d (e + D)) • (prodGramMatrix R N μ' * J *
          ((prodSchurRep μ (fun τ ↦ -D τ) g⁻¹).val * (prodSchurRep μ (fun τ ↦ -D τ) g).val)) := by
        rw [he', Matrix.mul_smul, smul_smul]
        simp only [Matrix.mul_assoc]
    _ = prodGramMatrix R N μ' * J := by
        rw [h1, one_smul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
          Matrix.mul_one]

end MultiPlace

/-- For a congruence `Jᵀ * G' * J = G` with `G'` symmetric and a ring homomorphism `φ : R →+* S`
into a commutative star ring with `star (φ x) = φ x`, every `v` admits `v'` with
`star v' ⬝ᵥ G'.map φ *ᵥ v' = star v ⬝ᵥ G.map φ *ᵥ v` and
`u ⬝ᵥ (G' * J).map φ *ᵥ v = star v' ⬝ᵥ G'.map φ *ᵥ u` for all `u`. For the Gram matrices of dual
diagrams, at one place or at several, this writes pairing with `v` as the Hermitian product with a
vector of the same norm. -/
theorem exists_star_dotProduct_map_mulVec_eq_and_dotProduct_map_mul_mulVec_eq
    {ι κ : Type*} [Fintype ι] [Fintype κ] {S : Type*} [CommRing S] [StarRing S] (φ : R →+* S)
    (hφ : ∀ x, star (φ x) = φ x) {G' : Matrix κ κ R} {G : Matrix ι ι R} (hG' : G'.IsSymm)
    {J : Matrix κ ι R} (hG : Jᵀ * G' * J = G) (v : ι → S) :
    ∃ v' : κ → S,
      star v' ⬝ᵥ G'.map φ *ᵥ v' = star v ⬝ᵥ G.map φ *ᵥ v ∧
      ∀ u : κ → S, u ⬝ᵥ (G' * J).map φ *ᵥ v = star v' ⬝ᵥ G'.map φ *ᵥ u := by
  have hJstar : (J.map φ).map star = J.map φ := by ext i j; simp [hφ]
  have hGS : (J.map φ)ᵀ * G'.map φ * J.map φ = G.map φ := by
    rw [← hG, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  have hGsymm : G.IsSymm := by
    rw [← hG, IsSymm, transpose_mul, transpose_mul, transpose_transpose, hG'.eq,
      Matrix.mul_assoc]
  refine ⟨star (J.map φ *ᵥ v), ?_, fun u ↦ ?_⟩
  · rw [star_star]
    exact Matrix.dotProduct_mulVec_star_mulVec hJstar hGS (hGsymm.map φ) v
  · rw [star_star, Matrix.map_mul, ← Matrix.mulVec_mulVec]
    exact (hG'.map φ).dotProduct_mulVec_comm ..

end TauCeti.DualWeylModule
