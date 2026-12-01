/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Hermitian
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# The Weyl Gram pairing under conjugation of coefficients

The rational unitary action on the standard definite Hermitian space of a CM field acts
isometrically on Weyl coefficients, even after applying a complex field endomorphism to
all coordinates. The endomorphism itself need not commute with complex conjugation: its
restriction along the CM embedding does. This invariance allows conjugate sizes of
algebraic modular forms to be tested at class representatives.

This is the single-factor form of `New.gramForm_map_weightRep` in
`Lib/GLn/SchurModule/SchurNorm.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
-/

public section

open Matrix NumberField NumberField.IsCMField

namespace TauCeti.DualWeylModule

/-- After applying a complex endomorphism `σ` to the coefficients of two vectors acted on by
    a CM-field unitary matrix, their Hermitian Gram pairing is the pairing of the vectors with
    just `σ` applied. This holds for every complex embedding `f` and integer determinant twist. -/
theorem star_dotProduct_gramMatrix_mulVec_map_schurRep_of_isCMField
    {E : Type*} [Field E] [CharZero E] [IsCMField E] [Algebra.IsIntegral ℚ E]
    {N : ℕ} (μ : YoungDiagram) [DecidableEq (BoundedSSYT N μ)] (e : ℤ)
    (f : E →+* ℂ) (σ : ℂ →+* ℂ) {u : GL (Fin N) E}
    (hu : (u : Matrix _ _ E) ∈ unitaryGroup (Fin N) E) (v w : BoundedSSYT N μ → ℂ) :
    let A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℂ :=
      ↑(schurRep μ e (GeneralLinearGroup.map f u))
    star (σ ∘ (A *ᵥ v)) ⬝ᵥ (gramMatrix ℂ N μ *ᵥ (σ ∘ (A *ᵥ w))) =
      star (σ ∘ v) ⬝ᵥ (gramMatrix ℂ N μ *ᵥ (σ ∘ w)) := by
  have hstar (x : E) : (σ.comp f) (star x) = star ((σ.comp f) x) := by
    rw [star_eq_complexConj, complexEmbedding_complexConj, starRingEnd_apply]
  have hunit : ((GeneralLinearGroup.map (σ.comp f) u : GL (Fin N) ℂ) : Matrix _ _ ℂ) ∈
      unitaryGroup (Fin N) ℂ := by
    rw [GeneralLinearGroup.val_map_apply]
    exact Matrix.map_mem_unitary (σ.comp f) hstar hu
  have hmap : ((schurRep μ e (GeneralLinearGroup.map f u)).val.map σ) =
      (schurRep μ e (GeneralLinearGroup.map (σ.comp f) u)).val := by
    simp only [schurRep_map, GeneralLinearGroup.val_map_apply, Matrix.map_map, RingHom.coe_comp]
  have hvec (x : BoundedSSYT N μ → ℂ) :
      σ ∘ ((schurRep μ e (GeneralLinearGroup.map f u)).val *ᵥ x) =
        (schurRep μ e (GeneralLinearGroup.map (σ.comp f) u)).val *ᵥ (σ ∘ x) := by
    funext j
    rw [Function.comp_apply, RingHom.map_mulVec, hmap]
  dsimp only
  rw [hvec, hvec]
  exact star_dotProduct_gramMatrix_mulVec_schurRep_of_mem_unitaryGroup μ e hunit _ _

end TauCeti.DualWeylModule
