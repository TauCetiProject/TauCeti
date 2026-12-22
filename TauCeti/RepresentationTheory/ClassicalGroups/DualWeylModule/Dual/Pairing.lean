/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import TauCeti.Data.Matrix.DotProduct

/-!
# Invariant pairings for dual Weyl modules

Invariance of the bilinear pairings `v' ⬝ᵥ (G_{μ'} * J) *ᵥ v` on Weyl modules, at one place
(`gramMatrix R N μ'`) and at finitely many places (`prodGramMatrix R N μ'`), motivated by the
complementary-minor duality of `GL_N`. Both are instances of
`Matrix.dotProduct_mulVec_mul_mulVec_mulVec_eq_of_mul_eq`, with the Gram matrix swapping
`S_{μ'}(g)ᵀ` and `S_{μ'}(gᵀ)`.

* `TauCeti.DualWeylModule.dotProduct_gramMatrix_mul_mulVec_schurMatrix`: invariance of
  `v' ⬝ᵥ (G_{μ'} * J) *ᵥ v` from the intertwining relation
  `schurMatrix μ' g'ᵀ * J = J * ((a * b) • schurMatrix μ g)` with `g' * g = 1` (without assuming
  invertibility of `J` or Gram isometry).
* `TauCeti.DualWeylModule.dotProduct_prodGramMatrix_mul_mulVec_prodSchurRep`: at finitely many
  places, invariance of `v' ⬝ᵥ (prodGramMatrix R N μ' * J) *ᵥ v` under the representations twisted
  by `det ^ e'` and `det ^ e` with `e + e' = -D`, for `J` intertwining `g ↦ S_{μ'}(g⁻¹ᵀ)` with the
  representation of `μ` twisted by `det ^ (-D)`.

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
  have hP : schurMatrix μ' g' * schurMatrix μ' g = 1 := by
    rw [← schurMatrix_mul, hgg', schurMatrix_one]
  rw [← dotProduct_mulVec_mul_mulVec_mulVec_eq_of_mul_eq hJ.symm hG hP v' v]
  simp only [Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul, smul_smul,
    mul_comm b a]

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
    (g : ∀ τ, GL (Fin (N τ)) R)
    (hJ : kroneckerPi (fun τ ↦ schurMatrix (μ' τ) (g τ)⁻¹.valᵀ) * J =
      J * (prodSchurRep μ (fun τ ↦ -D τ) g).val)
    (v' : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → R) (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    ((prodSchurRep μ' e' g).val *ᵥ v') ⬝ᵥ
        (prodGramMatrix R N μ' * J) *ᵥ (prodSchurRep μ e g).val *ᵥ v =
      v' ⬝ᵥ (prodGramMatrix R N μ' * J) *ᵥ v := by
  have hG : prodGramMatrix R N μ' * kroneckerPi (fun τ ↦ schurMatrix (μ' τ) (g τ)⁻¹.valᵀ) =
      (prodSchurMatrix μ' fun τ ↦ (g τ)⁻¹.val)ᵀ * prodGramMatrix R N μ' := by
    rw [prodSchurMatrix_def]
    simpa only [transpose_transpose] using
      prodGramMatrix_mul_kroneckerPi_schurMatrix μ' fun τ ↦ (g τ)⁻¹.valᵀ
  have hP : prodSchurMatrix μ' (fun τ ↦ (g τ)⁻¹.val) * prodSchurMatrix μ' (fun τ ↦ (g τ).val) =
      1 := by
    simp only [← prodSchurMatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      prodSchurMatrix_one]
  -- The determinant twists multiply to that of `-D`.
  have hdet : (∏ τ, ((GeneralLinearGroup.det (g τ) ^ e' τ : Rˣ) : R)) *
      ∏ τ, ((GeneralLinearGroup.det (g τ) ^ e τ : Rˣ) : R) =
        ∏ τ, ((GeneralLinearGroup.det (g τ) ^ (-D τ) : Rˣ) : R) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun τ _ ↦ by
      rw [← Units.val_mul, ← _root_.zpow_add, add_comm, he]
  rw [← dotProduct_mulVec_mul_mulVec_mulVec_eq_of_mul_eq hJ.symm hG hP v' v,
    coe_prodSchurRep_apply, coe_prodSchurRep_apply, coe_prodSchurRep_apply, ← hdet]
  simp only [prodSchurMatrix_def, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul,
    Matrix.mulVec_smul, smul_smul,
    mul_comm (∏ τ, ((GeneralLinearGroup.det (g τ) ^ e τ : Rˣ) : R))]

end MultiPlace

end TauCeti.DualWeylModule
