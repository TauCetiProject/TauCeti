/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.TypeProjection
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Duality
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FiniteDimensional
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.EigenformSpanning
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Spanning

/-!
# Hecke-stable spaces of forms of a descent pair

For a descent pair `O` and a positive definite form `B` on the coefficients, the Hecke polynomials
`H_w(X)` at the places `w` off the level act on the forms `F(O)` of the pair, which carry the
pairing `formsPairing`. This file shows that `H_w(X)` and `H_{conj w}(conj X)` are adjoint, so the
orthogonal complement of a Hecke-stable space of forms is Hecke stable, and that a Hecke-stable
space of forms lies in any space containing its forms spherical off the level places.

## Main results

* `TauCeti.ThetaLift.DescentPair.formsPairing_formsHeckePolynomialOperator_left`:
  `⟨H_w(X) y, z⟩ = ⟨y, H_{conj w}(conj X) z⟩`.
* `TauCeti.ThetaLift.DescentPair.orthogonalBilin_mem_invtSubmodule_formsHeckePolynomialOperator`:
  the orthogonal complement of a space stable under every `H_w(X)` is stable under every `H_w(X)`.
* `TauCeti.ThetaLift.DescentPair.finiteDimensional_formsV`: `F(O)` is finite-dimensional.
* `TauCeti.ThetaLift.DescentPair.le_of_forall_isSphericalOff_mem_of_formsHeckePolynomialOperator`:
  a space `Z` of forms stable under every `H_w(X)` lies in any space `N` that contains the forms
  of `Z` spherical off the level places.

## Attribution

Adapted from `New.Selmer.orthogonal_mem_invtSubmodule_heckePolyOnForms` and
`New.Selmer.le_of_isotypic_mem` in `src/New/Congruences/FirstOrder/HeckeStrings.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
eigenforms of `Z` are those in an isotypic space, and `Z` need only be stable under `H_w(j)` for
`j ≤ n`.
-/

public noncomputable section

open IsDedekindDomain NumberField Representation
open TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.ThetaLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

namespace DescentPair

variable {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-- The conjugate of a place off the level is off the level. -/
theorem conjPlace_mem_liftPlaces (w : O.liftPlaces) : w.val.conjPlace ∈ O.liftPlaces := by
  obtain ⟨hw, hwL, hwL'⟩ := O.mem_liftPlaces.1 w.property
  exact O.mem_liftPlaces.2 ⟨HeightOneSpectrum.conjPlace_conjPlace_ne hw, hwL', by simpa using hwL⟩

/-- A form of the pair, as an algebraic modular form, is spherical at every place off the level. -/
theorem inclusion_mem_splitSphericalVectors (w : O.liftPlaces) (y : O.formsV) :
    Submodule.inclusion O.formsV_le_algebraicModularForms y ∈
      ((FramedHermitianSpace.standard E (Fin n)).algebraicModularForms
        O.weightRep).toRepresentation.splitSphericalVectors w.val
        (O.conjPlace_ne_of_mem_liftPlaces w.property) := by
  have h := weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le_of_apply_eq_one
    (ρ := coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep))
    (O.conjPlace_ne_of_mem_liftPlaces w.property) (O.sphericalSubgroup_le_levelGroup w.property)
    (O.levelChar_eq_one_of_mem_sphericalSubgroup w.property)
    ((FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel_le_weightSpace
      O.weightRep O.levelChar y.property)
  refine (mem_splitSphericalVectors_iff _).2 fun g hg ↦ Subtype.ext ?_
  rw [Subrepresentation.coe_toRepresentation_apply, Submodule.coe_inclusion]
  exact (mem_splitSphericalVectors_iff _).1 h g hg

/-- The Hecke polynomial `H_w(X)` on the forms of the pair is that of the algebraic modular
forms. -/
theorem inclusion_formsHeckePolynomialOperator_apply (w : O.liftPlaces) (X : ℂ) (y : O.formsV) :
    Submodule.inclusion O.formsV_le_algebraicModularForms (O.formsHeckePolynomialOperator w X y) =
      glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.val.asIdeal) : ℂ) (fun i : Fin (n + 1) ↦
        ((FramedHermitianSpace.standard E (Fin n)).algebraicModularForms
          O.weightRep).toRepresentation.splitHeckeOperator w.val
          (O.conjPlace_ne_of_mem_liftPlaces w.property) i) X
        (Submodule.inclusion O.formsV_le_algebraicModularForms y) := by
  refine Subtype.ext ?_
  have h := map_glnHeckePolynomialOperator_apply_semilinear (σ := RingHom.id ℂ)
    (ρ := ((FramedHermitianSpace.standard E (Fin n)).algebraicModularForms
      O.weightRep).toRepresentation)
    (ρ' := coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep))
    (O.conjPlace_ne_of_mem_liftPlaces w.property)
    ((FramedHermitianSpace.standard E (Fin n)).algebraicModularForms
      O.weightRep).toSubmodule.subtype
    (fun g v ↦ by
      rw [Submodule.subtype_apply, Submodule.subtype_apply]
      exact Subrepresentation.coe_toRepresentation_apply _ _ _) X
    (Submodule.inclusion O.formsV_le_algebraicModularForms y)
  rw [Submodule.coe_inclusion, coe_formsHeckePolynomialOperator_apply]
  simpa using h.symm

variable {B : (columnEmbeddingWeight n O.columnWeight O.detWeight).CoefficientSpace →ₗ⋆[ℂ]
  (columnEmbeddingWeight n O.columnWeight O.detWeight).CoefficientSpace →ₗ[ℂ] ℂ}
  (hB : IsInvariantSesqForm ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)
    B)

/-- **Adjointness of the Hecke polynomials on the forms of the pair**: for a place `w` off the
level, `⟨H_w(X) y, z⟩ = ⟨y, H_{conj w}(conj X) z⟩`. -/
theorem formsPairing_formsHeckePolynomialOperator_left (w : O.liftPlaces) (X : ℂ)
    (y z : O.formsV) :
    O.formsPairing hB (O.formsHeckePolynomialOperator w X y) z =
      O.formsPairing hB y
        (O.formsHeckePolynomialOperator ⟨_, O.conjPlace_mem_liftPlaces w⟩ (starRingEnd ℂ X) z) := by
  rw [formsPairing_apply, formsPairing_apply, inclusion_formsHeckePolynomialOperator_apply,
    inclusion_formsHeckePolynomialOperator_apply]
  -- the carriers are given so that their `AddCommGroup` instances are found before unification
  exact glnHeckePolynomialOperator_splitHeckeOperator_adjoint
    (W := ((FramedHermitianSpace.standard E (Fin n)).algebraicModularForms
      O.weightRep).toSubmodule)
    (W' := ((FramedHermitianSpace.standard E (Fin n)).algebraicModularForms
      O.weightRep).toSubmodule) (σ := starRingEnd ℂ)
    (O.conjPlace_ne_of_mem_liftPlaces w.property)
    ((FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsPairing O.weightRep B hB)
    (fun g ↦ (FramedHermitianSpace.isInvariantSesqForm_algebraicModularFormsPairing hB).apply _)
    (hw' := O.conjPlace_ne_of_mem_liftPlaces (O.conjPlace_mem_liftPlaces w))
    (O.inclusion_mem_splitSphericalVectors w y) (O.inclusion_mem_splitSphericalVectors w z) X

/-- **The orthogonal complement of a Hecke-stable space of forms is Hecke stable**: if `Z` is
stable under every `H_w(X)`, `w` off the level, so is its orthogonal complement for the pairing. -/
theorem orthogonalBilin_mem_invtSubmodule_formsHeckePolynomialOperator
    {Z : Submodule ℂ O.formsV} (hZ : ∀ w X, Z ∈ (O.formsHeckePolynomialOperator w X).invtSubmodule)
    (w : O.liftPlaces) (X : ℂ) :
    Z.orthogonalBilin (O.formsPairing hB).flip ∈
      (O.formsHeckePolynomialOperator w X).invtSubmodule := by
  refine (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2 fun y hy z hz ↦ ?_
  rw [LinearMap.flip_apply, formsPairing_formsHeckePolynomialOperator_left]
  exact hy _ ((Module.End.mem_invtSubmodule _).1 (hZ _ _) hz)

/-- The forms of the pair make up a finite-dimensional space. -/
instance finiteDimensional_formsV : FiniteDimensional ℂ O.formsV := by
  have hK : IsUnitaryLevel O.levelGroup := isUnitaryLevel_columnFixingLevel _ _ _ _
  have := (hK.hasFiniteType_finiteRationalPoints
    (FramedHermitianSpace.standard E (Fin n))).finite_doubleCoset
  infer_instance

include hB in
/-- **A Hecke-stable space of forms lies in any space containing its eigenforms.** Let `B` be
positive definite. If a space `Z` of forms of the pair is stable under every `H_w(X)`, `w` off the
level, and every form of `Z` that is spherical off the level places, for some system of Hecke
polynomials, lies in `N`, then `Z ≤ N`. -/
theorem le_of_forall_isSphericalOff_mem_of_formsHeckePolynomialOperator
    (hBpos : ∀ v, v ≠ 0 → 0 < (B v v).re) {Z : Submodule ℂ O.formsV} (N : Submodule ℂ O.formsV)
    (hZ : ∀ w X, Z ∈ (O.formsHeckePolynomialOperator w X).invtSubmodule)
    (hN : ∀ z ∈ Z, ∀ P, (coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)).IsSphericalOff
        (↑O.levelPlaces) z P → z ∈ N) :
    Z ≤ N := by
  have : FiniteDimensional ℂ (Z.map O.formsV.subtype) :=
    Submodule.finiteDimensional_of_le (Submodule.map_subtype_le _ _)
  have h_span :=
    (FramedHermitianSpace.standard E (Fin n)).span_isSphericalOff_eq_of_le_algebraicModularForms
    hB hBpos (M := Z.map O.formsV.subtype) (S := ↑O.levelPlaces)
    (by rintro _ ⟨y, -, rfl⟩; exact O.formsV_le_algebraicModularForms y.property)
    (by rintro g hg _ ⟨y, -, rfl⟩; exact O.coind_apply_eq_of_mem_supportedOn hg y)
    (by
      rintro w hw hwS hwcS j _ ⟨y, hy, rfl⟩
      refine splitHeckeOperator_apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem
        (fun X ↦ ?_) j
      exact ⟨_, (Module.End.mem_invtSubmodule _).1
        (hZ ⟨w, O.mem_liftPlaces.2 ⟨hw, hwS, hwcS⟩⟩ X) hy,
        coe_formsHeckePolynomialOperator_apply _ _ _ _⟩)
  intro z hz
  have hle : Submodule.span ℂ {φ | φ ∈ Z.map O.formsV.subtype ∧ ∃ P, (coind
      (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)).IsSphericalOff
        (↑O.levelPlaces) φ P} ≤ N.map O.formsV.subtype := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨y, hy, rfl⟩, P, hP⟩
    exact ⟨y, hN y hy P hP, rfl⟩
  obtain ⟨y, hyN, hyz⟩ := hle (h_span.ge ⟨z, hz, rfl⟩)
  rwa [Subtype.ext hyz] at hyN

end DescentPair

end TauCeti.ThetaLift
