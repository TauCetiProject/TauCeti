/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Adjoint
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# CM-field unitary invariance of the Weyl Gram pairing

Over a CM field `E` with complex conjugation `NumberField.IsCMField.complexConj E`, every ring
homomorphism `E →+* ℂ` sends unitary matrices (`γᴴ * γ = 1`) into
`Matrix.unitaryGroup (Fin N) ℂ` (`NumberField.IsCMField.map_mem_unitaryGroup`). Combining this
with multi-place unitary invariance
(`TauCeti.DualWeylModule.star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurRep`) shows that
rational unitary matrices over `E` preserve the Hermitian Weyl Gram pairing at any family of
complex embeddings, and remain isometric even after applying an arbitrary ring endomorphism of `ℂ`
to the coordinates.

## Main results

* `TauCeti.DualWeylModule.star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurRep_of_isCMField`:
  embeddings of rational unitary matrices over a CM field into `ℂ` preserve the Hermitian Gram
  pairing.
* `TauCeti.DualWeylModule.star_dotProduct_kroneckerPi_gramMatrix_mulVec_comp_schurRep_of_isCMField`:
  applying an arbitrary ring endomorphism `σ : ℂ →+* ℂ` to coordinates after a CM-field unitary
  action preserves the Hermitian Gram pairing.

## Provenance

These statements follow `New.map_weightRep` and `New.gramForm_map_weightRep` in
`src/Lib/GLn/SchurModule/SchurNorm.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(Apache 2.0, Copyright 2026 Anthropic PBC) at revision `72fead1`, formulated here in the
semistandard-tableau basis.
-/

public section

open Matrix NumberField

namespace TauCeti.DualWeylModule

variable {E : Type*} [Field E] [CharZero E] [IsCMField E] [Algebra.IsIntegral ℚ E]
variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- **CM-field unitary invariance:** for `γ : GL (Fin N) E` with `γᴴ * γ = 1` over a CM field
`E` and any family of embeddings `σ : Φ → (E →+* ℂ)`, the representation
`kroneckerPi (fun τ ↦ schurRep (μ τ) (e τ) (γ.map (σ τ)))` preserves the Hermitian Gram
pairing. -/
theorem star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurRep_of_isCMField {N : ℕ}
    {μ : Φ → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT N (μ τ))] (e : Φ → ℤ)
    (σ : Φ → (E →+* ℂ)) {γ : GL (Fin N) E} (hγ : γ.valᴴ * γ.val = 1)
    (u v : (∀ τ, BoundedSSYT N (μ τ)) → ℂ) :
    star (kroneckerPi (fun τ ↦
          (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (σ τ) γ) : Matrix _ _ ℂ)) *ᵥ u) ⬝ᵥ
        (kroneckerPi (fun τ ↦ gramMatrix ℂ N (μ τ)) *ᵥ
          (kroneckerPi (fun τ ↦
            (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (σ τ) γ) : Matrix _ _ ℂ)) *ᵥ v)) =
      star u ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ N (μ τ)) *ᵥ v) := by
  let uCm (τ : Φ) : unitaryGroup (Fin N) ℂ :=
    ⟨γ.val.map (σ τ), IsCMField.map_mem_unitaryGroup hγ (σ τ)⟩
  have hunit (τ : Φ) : Unitary.toUnits (uCm τ) = GeneralLinearGroup.map (σ τ) γ := by
    ext i j
    simp only [uCm, Unitary.val_toUnits_apply, GeneralLinearGroup.map_apply, Matrix.map_apply]
  simpa only [hunit] using
    star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurRep (R := ℂ) e uCm u v

/-- **Coordinate-endomorphism invariance:** for a CM field `E`, embeddings `ι : Φ → (E →+* ℂ)`,
`γ : GL (Fin N) E` with `γᴴ * γ = 1`, and any ring endomorphism `σ : ℂ →+* ℂ` applied to
coordinates, `⟨σ ∘ (γ · u), σ ∘ (γ · v)⟩_G = ⟨σ ∘ u, σ ∘ v⟩_G`. -/
theorem star_dotProduct_kroneckerPi_gramMatrix_mulVec_comp_schurRep_of_isCMField {N : ℕ}
    {μ : Φ → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT N (μ τ))] (e : Φ → ℤ)
    (ι : Φ → (E →+* ℂ)) {γ : GL (Fin N) E} (hγ : γ.valᴴ * γ.val = 1)
    (σ : ℂ →+* ℂ) (u v : (∀ τ, BoundedSSYT N (μ τ)) → ℂ) :
    star (σ ∘ (kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ)
          (GeneralLinearGroup.map (ι τ) γ) : Matrix _ _ ℂ)) *ᵥ u)) ⬝ᵥ
        (kroneckerPi (fun τ ↦ gramMatrix ℂ N (μ τ)) *ᵥ
          (σ ∘ (kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ)
            (GeneralLinearGroup.map (ι τ) γ) : Matrix _ _ ℂ)) *ᵥ v))) =
      star (σ ∘ u) ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ N (μ τ)) *ᵥ (σ ∘ v)) := by
  let ρ := kroneckerPi fun τ ↦
    (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (ι τ) γ) :
      Matrix (BoundedSSYT N (μ τ)) (BoundedSSYT N (μ τ)) ℂ)
  have hmap (w : (∀ τ, BoundedSSYT N (μ τ)) → ℂ) :
      σ ∘ (ρ *ᵥ w) = ρ.map σ *ᵥ (σ ∘ w) :=
    funext (RingHom.map_mulVec σ ρ w)
  have hρ : ρ.map σ = kroneckerPi (fun τ ↦
      (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (σ.comp (ι τ)) γ) : Matrix _ _ ℂ)) := by
    rw [map_kroneckerPi]
    congr 1; funext τ
    ext i j
    simp only [Matrix.map_apply, ← GeneralLinearGroup.map_apply, ← schurRep_map,
      GeneralLinearGroup.map_comp, MonoidHom.comp_apply]
  dsimp only [ρ] at hmap hρ
  rw [hmap u, hmap v, hρ]
  exact star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurRep_of_isCMField e
    (fun τ ↦ σ.comp (ι τ)) hγ (σ ∘ u) (σ ∘ v)

end TauCeti.DualWeylModule
