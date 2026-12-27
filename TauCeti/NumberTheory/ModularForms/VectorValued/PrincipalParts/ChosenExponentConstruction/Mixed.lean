/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Eisenstein
public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Eta.Inputs

/-!
# A mixed Eisenstein and eta-character example

The actual two-dimensional weight-four representation is diagonal with the trivial character and
`ε^8`. Its compatible exponent has entries zero and one third. Its native weak-form carrier
contains the concrete pair `E₄, η^8`; componentwise initial surjectivity and independent
high-decay injectivity give concrete terminating chosen-exponent inputs for the whole carrier.
-/

noncomputable section
public section

open Function Matrix UpperHalfPlane
open TauCeti.PrincipalPartsOfVectorValuedModularForms
open scoped MatrixGroups ModularForm Topology

namespace TauCeti.ModularForm.VectorValued

/-- The actual diagonal representation mixing the trivial and weight-four eta characters. -/
@[expose] def mixedRepresentation : Representation 2 :=
  Matrix.GeneralLinearGroup.diagonal.comp (MonoidHom.pi fun j : Fin 2 ↦
    ![(1 : SL(2, ℤ) →* ℂˣ), TauCeti.ModularForm.etaMultiplierSqHom ^ 4] j)

/-- The mixed representation acts by the two actual scalar characters. -/
theorem mixedRepresentation_matrix (γ : SL(2, ℤ)) :
    (mixedRepresentation γ : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal ![1, (TauCeti.ModularForm.etaMultiplier γ ^ 2) ^ 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixedRepresentation]

/-- A compatible exponent for the actual mixed representation. -/
@[expose] def mixedExponent : Exponent mixedRepresentation where
  value := ![0, (etaExponent 4).value 0]
  translation_eq := by
    rw [isExponent_iff, mixedRepresentation_matrix]
    have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0)
      (isExponent_iff.mp (etaExponent 4).translation_eq)
    rw [etaRepresentation_matrix] at h
    simp only [diagonal_apply_eq] at h
    congr 1
    funext j
    fin_cases j
    · simp
    · simpa using h

/-- The first component in the actual scalar weight-four carrier. -/
def mixedFirst (F : (actualPrincipalFamily 4 mixedRepresentation).weakSpace) :
    (actualPrincipalFamily 4 (1 : Representation 1)).weakSpace := by
  have hw := ((actualPrincipalFamily 4 mixedRepresentation).exact_weakSpace _).mp F.property
  refine ⟨fun τ _ ↦ F.val τ 0, ((actualPrincipalFamily 4 (1 : Representation 1)).exact_weakSpace _).mpr
    { mdifferentiable := fun _ ↦ hw.mdifferentiable 0
      slash_eq := ?_
      exists_bound := fun _ ↦ hw.exists_bound 0 }⟩
  intro γ j
  simpa [mixedRepresentation_matrix, Matrix.mulVec_diagonal] using hw.slash_eq γ 0

/-- The second component in the actual eta-character weight-four carrier. -/
def mixedSecond (F : (actualPrincipalFamily 4 mixedRepresentation).weakSpace) :
    (actualPrincipalFamily 4 (etaRepresentation 4)).weakSpace := by
  have hw := ((actualPrincipalFamily 4 mixedRepresentation).exact_weakSpace _).mp F.property
  refine ⟨fun τ _ ↦ F.val τ 1, ((actualPrincipalFamily 4 (etaRepresentation 4)).exact_weakSpace _).mpr
    { mdifferentiable := fun _ ↦ hw.mdifferentiable 1
      slash_eq := ?_
      exists_bound := fun _ ↦ hw.exists_bound 1 }⟩
  intro γ j
  simpa [mixedRepresentation_matrix, etaRepresentation_matrix, Matrix.mulVec_diagonal]
    using hw.slash_eq γ 1

/-- A pair of actual scalar weak forms satisfies the actual mixed covariance and bounds. -/
theorem isVectorWeakForm_mixedPair
    (F : (actualPrincipalFamily 4 (1 : Representation 1)).weakSpace)
    (G : (actualPrincipalFamily 4 (etaRepresentation 4)).weakSpace) :
    IsVectorWeakForm 4 mixedRepresentation (fun τ ↦ ![F.val τ 0, G.val τ 0]) := by
  have hF := ((actualPrincipalFamily 4 (1 : Representation 1)).exact_weakSpace _).mp F.property
  have hG := ((actualPrincipalFamily 4 (etaRepresentation 4)).exact_weakSpace _).mp G.property
  refine { mdifferentiable := ?_, slash_eq := ?_, exists_bound := ?_ }
  · intro j
    fin_cases j
    · exact hF.mdifferentiable 0
    · exact hG.mdifferentiable 0
  · intro γ j
    fin_cases j
    · simpa [mixedRepresentation_matrix, Matrix.mulVec_diagonal] using hF.slash_eq γ 0
    · simpa [mixedRepresentation_matrix, etaRepresentation_matrix, Matrix.mulVec_diagonal]
        using hG.slash_eq γ 0
  · intro j
    fin_cases j
    · exact hF.exists_bound 0
    · exact hG.exists_bound 0

/-- The actual mixed weak form assembled from its two actual scalar components. -/
def mixedPair (F : (actualPrincipalFamily 4 (1 : Representation 1)).weakSpace)
    (G : (actualPrincipalFamily 4 (etaRepresentation 4)).weakSpace) :
    (actualPrincipalFamily 4 mixedRepresentation).weakSpace :=
  ⟨fun τ ↦ ![F.val τ 0, G.val τ 0],
    ((actualPrincipalFamily 4 mixedRepresentation).exact_weakSpace _).mpr
      (isVectorWeakForm_mixedPair F G)⟩

private theorem mixedFirst_coeff (F : (actualPrincipalFamily 4 mixedRepresentation).weakSpace)
    (n : ℤ) :
    (actualPrincipalFamily 4 (1 : Representation 1)).coeff (scalarExponent 0) (mixedFirst F) 0 n =
      (actualPrincipalFamily 4 mixedRepresentation).coeff mixedExponent F 0 n := by
  have hg : gaugeComponent (scalarExponent 0).value (mixedFirst F).val 0 =
      gaugeComponent mixedExponent.value F.val 0 := by
    funext τ
    simp [mixedFirst, mixedExponent, scalarExponent]
  rw [ActualPrincipalFamily.coeff_eq_native, ActualPrincipalFamily.coeff_eq_native,
    gaugeCoeff_def, gaugeCoeff_def, hg]

private theorem mixedSecond_coeff (F : (actualPrincipalFamily 4 mixedRepresentation).weakSpace)
    (n : ℤ) :
    (actualPrincipalFamily 4 (etaRepresentation 4)).coeff (etaExponent 4) (mixedSecond F) 0 n =
      (actualPrincipalFamily 4 mixedRepresentation).coeff mixedExponent F 1 n := by
  have hg : gaugeComponent (etaExponent 4).value (mixedSecond F).val 0 =
      gaugeComponent mixedExponent.value F.val 1 := by
    funext τ
    simp [mixedSecond, mixedExponent]
  rw [ActualPrincipalFamily.coeff_eq_native, ActualPrincipalFamily.coeff_eq_native,
    gaugeCoeff_def, gaugeCoeff_def, hg]

private theorem mixedPair_coeff_zero
    (F : (actualPrincipalFamily 4 (1 : Representation 1)).weakSpace)
    (G : (actualPrincipalFamily 4 (etaRepresentation 4)).weakSpace) (n : ℤ) :
    (actualPrincipalFamily 4 mixedRepresentation).coeff mixedExponent (mixedPair F G) 0 n =
      (actualPrincipalFamily 4 (1 : Representation 1)).coeff (scalarExponent 0) F 0 n := by
  have hg : gaugeComponent mixedExponent.value (mixedPair F G).val 0 =
      gaugeComponent (scalarExponent 0).value F.val 0 := by
    funext τ
    simp [mixedPair, mixedExponent, scalarExponent]
  rw [ActualPrincipalFamily.coeff_eq_native, ActualPrincipalFamily.coeff_eq_native,
    gaugeCoeff_def, gaugeCoeff_def, hg]

private theorem mixedPair_coeff_one
    (F : (actualPrincipalFamily 4 (1 : Representation 1)).weakSpace)
    (G : (actualPrincipalFamily 4 (etaRepresentation 4)).weakSpace) (n : ℤ) :
    (actualPrincipalFamily 4 mixedRepresentation).coeff mixedExponent (mixedPair F G) 1 n =
      (actualPrincipalFamily 4 (etaRepresentation 4)).coeff (etaExponent 4) G 0 n := by
  have hg : gaugeComponent mixedExponent.value (mixedPair F G).val 1 =
      gaugeComponent (etaExponent 4).value G.val 0 := by
    funext τ
    simp [mixedPair, mixedExponent]
  rw [ActualPrincipalFamily.coeff_eq_native, ActualPrincipalFamily.coeff_eq_native,
    gaugeCoeff_def, gaugeCoeff_def, hg]

/-- Every actual mixed principal part is realized by its two actual scalar witnesses. -/
theorem mixed_principalMap_surjective :
    Surjective ((actualPrincipalFamily 4 mixedRepresentation).principalMap mixedExponent) := by
  intro p
  obtain ⟨F, hF⟩ := scalar_principalMap_zero_surjective_of_even_weight (n := 4)
    (by omega) (by decide) (fun _ ↦ p 0)
  obtain ⟨G, hG⟩ := eta_principalMap_surjective 4 (fun _ ↦ p 1)
  refine ⟨mixedPair F G, ?_⟩
  funext j
  have hj : j = (0 : Fin 2) ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · apply Finsupp.ext
    intro m
    rw [ActualPrincipalFamily.principalMap_apply, mixedPair_coeff_zero]
    have h := DFunLike.congr_fun (congrFun hF 0) m
    rw [ActualPrincipalFamily.principalMap_apply] at h
    exact h
  · apply Finsupp.ext
    intro m
    rw [ActualPrincipalFamily.principalMap_apply, mixedPair_coeff_one]
    have h := DFunLike.congr_fun (congrFun hG 0) m
    rw [ActualPrincipalFamily.principalMap_apply] at h
    exact h

/-- The mixed compatible high-decay principal maps are independently injective. -/
theorem mixed_principalMap_high_injective (μ : Exponent mixedRepresentation)
    (hμ : ∀ j, (4 : ℝ) / 12 ≤ (μ.value j).re) :
    Injective ((actualPrincipalFamily 4 mixedRepresentation).principalMap μ) := by
  let S := actualPrincipalFamily 4 mixedRepresentation
  intro F G hFG
  change S.principalMap μ F = S.principalMap μ G at hFG
  let K : S.Kernel μ := ⟨F - G, by
    change S.principalMap μ (F - G) = 0
    rw [map_sub, hFG, sub_self]⟩
  have he : ∀ j, (mixedExponent.value j).re ≤ (μ.value j).re := by
    intro j
    fin_cases j
    · have h := hμ 0
      simp [mixedExponent]
      linarith
    · simpa [mixedExponent, etaExponent] using hμ 1
  have hc := kernel_nonpositive_coeff_of_re_le mixedExponent μ he K
  have h0 : (actualPrincipalFamily 4 (1 : Representation 1)).principalMap
      (scalarExponent 0) (mixedFirst K.val) = 0 := by
    funext j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    apply Finsupp.ext
    intro m
    rw [ActualPrincipalFamily.principalMap_apply, mixedFirst_coeff]
    rw [ActualPrincipalFamily.coeff_eq_native]
    exact hc 0 (-(m : ℤ)) (by omega)
  have h1 : (actualPrincipalFamily 4 (etaRepresentation 4)).principalMap
      (etaExponent 4) (mixedSecond K.val) = 0 := by
    funext j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    apply Finsupp.ext
    intro m
    rw [ActualPrincipalFamily.principalMap_apply, mixedSecond_coeff]
    rw [ActualPrincipalFamily.coeff_eq_native]
    exact hc 1 (-(m : ℤ)) (by omega)
  have hz0 : mixedFirst K.val = 0 := (scalar_principalMap_zero_injective_of_weight_lt_twelve (k := 4) (by omega))
    (by simpa only [map_zero] using h0)
  have hi : Injective ((actualPrincipalFamily 4 (etaRepresentation 4)).principalMap
      (etaExponent 4)) := by
    simpa only [Nat.cast_ofNat] using eta_principalMap_initial_injective 4
  have hz1 : mixedSecond K.val = 0 := hi (by simpa only [map_zero] using h1)
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext τ j
  fin_cases j
  · simpa [mixedFirst, K] using congrArg (fun H : (actualPrincipalFamily 4
      (1 : Representation 1)).weakSpace ↦ H.val τ 0) hz0
  · simpa [mixedSecond, K] using congrArg (fun H : (actualPrincipalFamily 4
      (etaRepresentation 4)).weakSpace ↦ H.val τ 0) hz1

/-- Concrete independent termination inputs for the whole actual mixed carrier. -/
def mixedConditionalInputs :
    (actualPrincipalFamily 4 mixedRepresentation).ConditionalInputs mixedExponent where
  initial_surjective := mixed_principalMap_surjective
  highDecayBound := 4 / 12
  high_decay_injective := mixed_principalMap_high_injective

/-- The concrete native `E₄, η^8` pair in the actual mixed carrier. -/
def mixedEisensteinEtaWeak : (actualPrincipalFamily 4 mixedRepresentation).weakSpace :=
  mixedPair ⟨fun τ _ ↦ _root_.ModularForm.E₄ τ,
    ((actualPrincipalFamily 4 (1 : Representation 1)).exact_weakSpace _).mpr
      (isVectorWeakForm_of_scalar_weak _root_.ModularForm.E₄.isWeakForm_top)⟩ (etaWeak 4)

/-- The actual mixed witness has a nonzero eta component at every point of the upper half-plane. -/
theorem mixedEisensteinEtaWeak_second_ne_zero (τ : ℍ) :
    mixedEisensteinEtaWeak.val τ 1 ≠ 0 := by
  simpa [mixedEisensteinEtaWeak, mixedPair, etaWeak] using
    zpow_ne_zero (8 : ℤ) (_root_.ModularForm.eta_ne_zero τ.im_pos)

/-- The actual mixed carrier has the nonzero Eisenstein and eta witness. -/
theorem mixedEisensteinEtaWeak_ne_zero : mixedEisensteinEtaWeak ≠ 0 := by
  intro h
  let τ : ℍ := ⟨Complex.I, by simp⟩
  apply mixedEisensteinEtaWeak_second_ne_zero τ
  simpa using congrArg (fun F : (actualPrincipalFamily 4 mixedRepresentation).weakSpace ↦
    F.val τ 1) h

end TauCeti.ModularForm.VectorValued
