/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
import TauCeti.RepresentationTheory.Continuous.Intertwining

/-!
# Schur orthogonality for multi-place dual Weyl modules

This file establishes the Schur orthogonality relations on `∏_τ U(N_τ)` (equipped with its
normalized Haar probability measure `TauCeti.haarProb`) for the multi-place Schur-matrix
representation `TauCeti.DualWeylModule.kroneckerPiSchurRep` and its entrywise complex conjugate
`TauCeti.DualWeylModule.kroneckerPiConjSchurRep` (`u ↦ ρ_{μ, e}(ū)`).

By `TauCeti.DualWeylModule.isIrreducible_kroneckerPiSchurRep`,
`TauCeti.DualWeylModule.isIrreducible_kroneckerPiConjSchurRep`, and the continuity of
`schurMatrix`, both actions define strongly continuous irreducible representations of the compact
group `∏_τ U(N_τ)` whenever `(μ τ).colLen 0 ≤ N τ` for all `τ`, and the coordinate space is
subsingleton otherwise. Applying dual Schur orthogonality
(`ContRepresentation.integral_mul_eq_finrank_inv_mul`) therefore yields the orthogonality
relations unconditionally for arbitrary linear forms and, in particular, for the invariant
Hermitian Gram pairing `⟨a, v⟩_G = star a ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ v`.

## Main results

* `TauCeti.DualWeylModule.continuous_kroneckerPiSchurRep` and
  `TauCeti.DualWeylModule.continuous_kroneckerPiConjSchurRep`: strong continuity of the
  multi-place unitary actions.
* `TauCeti.DualWeylModule.integral_kroneckerPiSchurRep_mul` and
  `TauCeti.DualWeylModule.integral_kroneckerPiConjSchurRep_mul`: dual Schur orthogonality for
  arbitrary complex linear forms on `(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ`.
* `TauCeti.DualWeylModule.integral_kroneckerPiSchurRep_mul_gram` and
  `TauCeti.DualWeylModule.integral_kroneckerPiConjSchurRep_mul_gram`: Schur orthogonality for
  an arbitrary linear form against the multi-place Gram form `prodGramMatrix ℂ N μ`.

## References

* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5.
* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. **8** (1995), 1–182.

## Provenance

These statements follow `New.schur_orthogonality`
(`src/Lib/GLn/SchurModule/SchurOrthogonality.lean`) of
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic PBC) at
revision `72fead1`, proved here by applying `ContRepresentation.integral_mul_eq_finrank_inv_mul`
to `kroneckerPiSchurRep` and `kroneckerPiConjSchurRep`.
-/

public section

open Matrix MeasureTheory Representation

namespace TauCeti.DualWeylModule

section MultiPlace

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- **Strong continuity of `kroneckerPiSchurRep`.** For any fixed vector `v`, the orbit map
`u ↦ kroneckerPiSchurRep N μ e u v` on `∏_τ U(N_τ)` is continuous. -/
theorem continuous_kroneckerPiSchurRep (N : Φ → ℕ) (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (e : Φ → ℤ)
    (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    Continuous fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      kroneckerPiSchurRep N μ e u v := by
  refine continuous_pi fun p ↦ ?_
  simp only [kroneckerPiSchurRep_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerPi_apply]
  have hentry (q : ∀ τ, BoundedSSYT (N τ) (μ τ)) (τ : Φ) :
      Continuous fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
        (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ ℂ) (p τ) (q τ) := by
    have hval : Continuous fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
        (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ) := by
      fun_prop
    have hdet : Continuous fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
        ((u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ).det) ^ (e τ) :=
      hval.matrix_det.zpow₀ (e τ) fun u ↦ Or.inl (by
        simpa [Unitary.val_toUnits_apply] using
          Matrix.GeneralLinearGroup.det_ne_zero (Unitary.toUnits (u τ)))
    have hmat : Continuous fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
        schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ) (p τ) (q τ) :=
      ((continuous_schurMatrix (R := ℂ) (N := N τ) (N' := N τ) (μ := μ τ)).comp hval).matrix_elem
        (p τ) (q τ)
    simp only [coe_schurRep_apply, Unitary.val_toUnits_apply, Matrix.smul_apply, smul_eq_mul,
      Units.val_zpow_eq_zpow_val, GeneralLinearGroup.val_det_apply]
    exact hdet.mul hmat
  fun_prop

/-- **Strong continuity of `kroneckerPiConjSchurRep`.** For any fixed vector `v`, the orbit map
`u ↦ kroneckerPiConjSchurRep N μ e u v` on `∏_τ U(N_τ)` is continuous. -/
theorem continuous_kroneckerPiConjSchurRep (N : Φ → ℕ) (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (e : Φ → ℤ)
    (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    Continuous fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      kroneckerPiConjSchurRep N μ e u v := by
  have heq : (fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦ kroneckerPiConjSchurRep N μ e u v) =
      (fun u ↦ kroneckerPiSchurRep N μ e u v) ∘
        fun u τ ↦ Matrix.UnitaryGroup.conj (u τ) := by
    funext u
    simp only [Function.comp_apply, kroneckerPiConjSchurRep_apply, kroneckerPiSchurRep_apply,
      Matrix.UnitaryGroup.toUnits_conj]
  rw [heq]
  exact (continuous_kroneckerPiSchurRep N μ e v).comp
    (continuous_pi fun τ ↦
      (Matrix.UnitaryGroup.continuous_conj (n := Fin (N τ)) (𝕜 := ℂ)).comp (continuous_apply τ))

section Orthogonality

variable {N : Φ → ℕ} {μ : Φ → YoungDiagram}
  [MeasurableSpace (∀ τ, unitaryGroup (Fin (N τ)) ℂ)]
  [BorelSpace (∀ τ, unitaryGroup (Fin (N τ)) ℂ)]

private theorem integral_mul_eq_card_inv_mul
    (ρ : Representation ℂ (∀ τ, unitaryGroup (Fin (N τ)) ℂ)
      ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ))
    (hcont : ∀ v, Continuous fun u ↦ ρ u v)
    (hirr : (∀ τ, (μ τ).colLen 0 ≤ N τ) → ρ.IsIrreducible)
    (ℓ φ : ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) →ₗ[ℂ] ℂ)
    (b c : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    ∫ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
        ℓ (ρ u c) * φ (ρ u⁻¹ b)
        ∂haarProb (∀ τ, unitaryGroup (Fin (N τ)) ℂ) =
      (Fintype.card (∀ τ, BoundedSSYT (N τ) (μ τ)) : ℂ)⁻¹ * φ c * ℓ b := by
  by_cases hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ
  · have h := ContRepresentation.integral_mul_eq_finrank_inv_mul ρ.toContRepresentation
      (fun v ↦ by simpa only [Representation.toContRepresentation_apply] using hcont v)
      (by rw [Representation.toContRepresentation_toRepresentation]; exact hirr hμ)
      ℓ φ b c
    simpa only [Representation.toContRepresentation_apply,
      Module.finrank_fintype_fun_eq_card] using h
  · push Not at hμ
    obtain ⟨τ, hτ⟩ := hμ
    have : IsEmpty (∀ τ, BoundedSSYT (N τ) (μ τ)) :=
      ⟨fun p ↦ (BoundedSSYT.isEmpty_of_lt_colLen hτ).elim (p τ)⟩
    have hc : c = 0 := Subsingleton.elim _ _
    subst hc
    simp

variable [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]

private noncomputable def prodGramLinear (a : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) →ₗ[ℂ] ℂ where
  toFun v := star a ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ v
  map_add' x y := by simp [Matrix.mulVec_add, dotProduct_add]
  map_smul' r x := by simp [Matrix.mulVec_smul, dotProduct_smul]

/-- **Dual Schur orthogonality for `kroneckerPiSchurRep`.** For any complex linear forms `ℓ, φ`
and vectors `b, c`, integrating `ℓ (ρ(u) c) * φ (ρ(u⁻¹) b)` against normalized Haar measure on
`∏_τ U(N_τ)` gives `(∏_τ |BoundedSSYT (N τ) (μ τ)|)⁻¹ * φ c * ℓ b`. -/
theorem integral_kroneckerPiSchurRep_mul (e : Φ → ℤ)
    (ℓ φ : ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) →ₗ[ℂ] ℂ)
    (b c : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    ∫ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
        ℓ (kroneckerPiSchurRep N μ e u c) * φ (kroneckerPiSchurRep N μ e u⁻¹ b)
        ∂haarProb (∀ τ, unitaryGroup (Fin (N τ)) ℂ) =
      (Fintype.card (∀ τ, BoundedSSYT (N τ) (μ τ)) : ℂ)⁻¹ * φ c * ℓ b :=
  integral_mul_eq_card_inv_mul (kroneckerPiSchurRep N μ e)
    (continuous_kroneckerPiSchurRep N μ e) (fun hμ ↦ isIrreducible_kroneckerPiSchurRep hμ e)
    ℓ φ b c

/-- **Gram-form Schur orthogonality for `kroneckerPiSchurRep`.** Specializing the second linear
form in `integral_kroneckerPiSchurRep_mul` to the Hermitian Gram pairing
`v ↦ star a ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ v`. -/
theorem integral_kroneckerPiSchurRep_mul_gram (e : Φ → ℤ)
    (ℓ : ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) →ₗ[ℂ] ℂ)
    (a b c : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    ∫ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
        ℓ (kroneckerPiSchurRep N μ e u c) *
          (star a ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ kroneckerPiSchurRep N μ e u⁻¹ b)
        ∂haarProb (∀ τ, unitaryGroup (Fin (N τ)) ℂ) =
      (Fintype.card (∀ τ, BoundedSSYT (N τ) (μ τ)) : ℂ)⁻¹ *
        (star a ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ c) * ℓ b :=
  integral_kroneckerPiSchurRep_mul e ℓ (prodGramLinear a) b c

/-- **Dual Schur orthogonality for `kroneckerPiConjSchurRep`.** For any complex linear forms
`ℓ, φ` and vectors `b, c`, integrating `ℓ (ρ_{μ, e}(ū) c) * φ (ρ_{μ, e}(ū⁻¹) b)` against
normalized Haar measure on `∏_τ U(N_τ)` gives `(∏_τ |BoundedSSYT (N τ) (μ τ)|)⁻¹ * φ c * ℓ b`. -/
theorem integral_kroneckerPiConjSchurRep_mul (e : Φ → ℤ)
    (ℓ φ : ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) →ₗ[ℂ] ℂ)
    (b c : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    ∫ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
        ℓ (kroneckerPiConjSchurRep N μ e u c) * φ (kroneckerPiConjSchurRep N μ e u⁻¹ b)
        ∂haarProb (∀ τ, unitaryGroup (Fin (N τ)) ℂ) =
      (Fintype.card (∀ τ, BoundedSSYT (N τ) (μ τ)) : ℂ)⁻¹ * φ c * ℓ b :=
  integral_mul_eq_card_inv_mul (kroneckerPiConjSchurRep N μ e)
    (continuous_kroneckerPiConjSchurRep N μ e)
    (fun hμ ↦ isIrreducible_kroneckerPiConjSchurRep hμ e) ℓ φ b c

/-- **Gram-form Schur orthogonality for the conjugated action `u ↦ ρ_{μ, e}(ū)`.** For any complex
linear form `ℓ` and vectors `a, b, c`, integrating
`ℓ (ρ_{μ, e}(ū) c) * ⟨a, ρ_{μ, e}(ū⁻¹) b⟩_G` against normalized Haar measure on `∏_τ U(N_τ)`
gives `(∏_τ |BoundedSSYT (N τ) (μ τ)|)⁻¹ * ⟨a, c⟩_G * ℓ b`. -/
theorem integral_kroneckerPiConjSchurRep_mul_gram (e : Φ → ℤ)
    (ℓ : ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) →ₗ[ℂ] ℂ)
    (a b c : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    ∫ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
        ℓ (kroneckerPiConjSchurRep N μ e u c) *
          (star a ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ kroneckerPiConjSchurRep N μ e u⁻¹ b)
        ∂haarProb (∀ τ, unitaryGroup (Fin (N τ)) ℂ) =
      (Fintype.card (∀ τ, BoundedSSYT (N τ) (μ τ)) : ℂ)⁻¹ *
        (star a ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ c) * ℓ b :=
  integral_kroneckerPiConjSchurRep_mul e ℓ (prodGramLinear a) b c

end Orthogonality

end MultiPlace

end TauCeti.DualWeylModule
