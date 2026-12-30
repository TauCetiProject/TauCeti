/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Functional calculus and positivity under local-algebra inclusions

The inclusion `TauCeti.QuantumSpin.inclusion` of finite-volume quantum-spin local algebras commutes
with the real continuous functional calculus (`TauCeti.QuantumSpin.cfc_inclusion`) and preserves
positive semidefiniteness (`TauCeti.QuantumSpin.posSemidef_inclusion`), and reflects it when the
local state space is nonempty (`TauCeti.QuantumSpin.posSemidef_inclusion_iff`).
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace TauCeti.QuantumSpin

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {Λ Λ' : Finset L}

private theorem inclusion_eq_submatrix_kronecker {R : Type*} [CommSemiring R] [StarRing R]
    (h : Λ ⊆ Λ') (y : Matrix (Λ → S) (Λ → S) R) :
    inclusion h y =
      (y ⊗ₖ (1 : Matrix ({i : Λ' // (i : L) ∉ Λ} → S) _ R)).submatrix
        (configurationEquiv h) (configurationEquiv h) := by
  ext σ τ
  simpa [submatrix_apply] using
    congrFun (congrFun (submatrix_inclusion h y) (configurationEquiv h σ))
      (configurationEquiv h τ)

/-- The inclusion of local algebras commutes with the real continuous functional calculus. -/
theorem cfc_inclusion {𝕜 : Type*} [RCLike 𝕜] (h : Λ ⊆ Λ') (f : ℝ → ℝ)
    (x : Matrix (Λ → S) (Λ → S) 𝕜) :
    cfc f (inclusion h x) = inclusion h (cfc f x) := by
  have hinc (y : Matrix (Λ → S) (Λ → S) 𝕜) :
      inclusion h y =
        reindex (configurationEquiv h).symm (configurationEquiv h).symm
          (y ⊗ₖ (1 : Matrix ({i : Λ' // (i : L) ∉ Λ} → S) _ 𝕜)) := by
    simpa only [reindex_apply, Equiv.symm_symm] using inclusion_eq_submatrix_kronecker h y
  rw [hinc x, cfc_reindex, cfc_kronecker_one, hinc (cfc f x)]

/-- The inclusion of a positive semidefinite local observable is positive semidefinite. -/
theorem posSemidef_inclusion {R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] (h : Λ ⊆ Λ') {x : Matrix (Λ → S) (Λ → S) R} (hx : x.PosSemidef) :
    (inclusion h x).PosSemidef := by
  have hbd : x ⊗ₖ (1 : Matrix ({i : Λ' // (i : L) ∉ Λ} → S) _ R) =
      (x.submatrix Prod.fst Prod.fst).blockDiagonalPart Prod.snd := by
    ext ⟨σ₀, ζ₁⟩ ⟨τ₀, ζ₂⟩
    by_cases hζ : ζ₁ = ζ₂ <;> simp [hζ]
  rw [inclusion_eq_submatrix_kronecker h x, hbd]
  exact ((hx.submatrix Prod.fst).blockDiagonalPart Prod.snd).submatrix (configurationEquiv h)

/-- When there is at least one basis state, the inclusion reflects positive semidefiniteness. -/
@[simp]
theorem posSemidef_inclusion_iff {R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] [Nonempty S] (h : Λ ⊆ Λ') {x : Matrix (Λ → S) (Λ → S) R} :
    (inclusion h x).PosSemidef ↔ x.PosSemidef := by
  refine ⟨fun hx => ?_, posSemidef_inclusion h⟩
  let ζ : {i : Λ' // (i : L) ∉ Λ} → S := fun _ => Classical.arbitrary S
  have hsub : (inclusion h x).submatrix
      (fun σ => (configurationEquiv h).symm (σ, ζ))
      (fun σ => (configurationEquiv h).symm (σ, ζ)) = x := by
    ext σ τ
    simpa [submatrix_apply] using
      congrFun (congrFun (submatrix_inclusion h x) (σ, ζ)) (τ, ζ)
  exact hsub ▸ hx.submatrix _

end TauCeti.QuantumSpin
