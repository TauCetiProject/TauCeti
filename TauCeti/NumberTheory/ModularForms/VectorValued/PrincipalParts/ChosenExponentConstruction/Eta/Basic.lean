/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Multiplier.Inputs
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Power
public import TauCeti.NumberTheory.ModularForms.DedekindEta.QExpansion

/-!
# Actual eta-character weak forms

The honest character of the even eta powers is the native character `ε²` raised to a natural
power, embedded using the native scalar general-linear-group homomorphism. Its exponent is
`k / 12`, and the actual weak form is `η ^ (2 k)`. Diamond–Shurman (2005), Proposition 1.2.5,
printed p. 20, records the eta transformation law and `Δ = (2π)^12 η^24`; the native discriminant
has leading coefficient one. Gannon (arXiv:1310.4458v1), Lemma 3.1, describes the corresponding
weight shifts; here weights are honest integers and only even eta powers are used.
-/

noncomputable section
public section

open Function Matrix UpperHalfPlane
open TauCeti.PrincipalPartsOfVectorValuedModularForms
open scoped MatrixGroups Manifold ModularForm Real Topology

namespace TauCeti.ModularForm.VectorValued

/-- The actual honest one-dimensional character of the even eta power of weight `k`. -/
@[expose] def etaRepresentation (k : ℕ) : Representation 1 :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp (TauCeti.ModularForm.etaMultiplierSqHom ^ k)

/-- The native eta character has its scalar matrix in the fixed one-dimensional coordinates. -/
theorem etaRepresentation_matrix (k : ℕ) (γ : SL(2, ℤ)) :
    (etaRepresentation k γ : Matrix (Fin 1) (Fin 1) ℂ) =
      Matrix.diagonal (fun _ ↦ (TauCeti.ModularForm.etaMultiplier γ ^ 2) ^ k) := by
  simp [etaRepresentation, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_pow]

/-- A compatible exponent for the actual eta-character representation. -/
@[expose] def etaExponent (k : ℕ) : Exponent (etaRepresentation k) where
  value := fun _ ↦ (k : ℂ) / 12
  translation_eq := by
    rw [isExponent_iff, etaRepresentation_matrix, TauCeti.ModularForm.etaMultiplier_T_sq]
    congr 1
    funext j
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring

/-- The actual even eta power is a native weak form for its honest character. -/
theorem isVectorWeakForm_eta (k : ℕ) :
    IsVectorWeakForm (k : ℤ) (etaRepresentation k)
      (fun τ _ ↦ η τ ^ (2 * (k : ℤ))) where
  mdifferentiable _ := TauCeti.ModularForm.mdifferentiable_eta_zpow _
  slash_eq γ j := by
    have h := TauCeti.ModularForm.eta_zpow_two_mul_slash (k : ℤ) γ
    rw [etaRepresentation_matrix]
    funext τ
    simpa [Matrix.mulVec_diagonal, _root_.zpow_mul] using congrFun h τ
  exists_bound _ a b C hC :=
    exists_strip_exp_bound_of_continuous_isBigO
      (TauCeti.ModularForm.mdifferentiable_eta_zpow _).continuous
      ⟨_, TauCeti.ModularForm.isBigO_eta_zpow_atImInfty _⟩ a b C hC

/-- The actual even eta power in the same native principal-family carrier. -/
@[expose] def etaWeak (k : ℕ) : (actualPrincipalFamily (k : ℤ) (etaRepresentation k)).weakSpace :=
  ⟨fun τ _ ↦ η τ ^ (2 * (k : ℤ)),
    ((actualPrincipalFamily (k : ℤ) (etaRepresentation k)).exact_weakSpace _).mpr
      (isVectorWeakForm_eta k)⟩

end TauCeti.ModularForm.VectorValued
