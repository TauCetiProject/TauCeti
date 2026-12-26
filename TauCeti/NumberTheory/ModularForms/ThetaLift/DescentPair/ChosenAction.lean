/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.ResidueLevel.Lift
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# The action of the residue groups at the chosen places on the forms of a descent pair

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) with chosen places `C`, twist places
`Q`, an embedding `r ↪ Fin n` and level `K_O`, the residue level at the places `C ⊕ Q` of the
subgroup `O.residueLevelGroup` of the residue groups, with the character
`O.residueLevelGroupChar` of the reductions
(`TauCeti.ThetaLift.DescentPair.levelGroup_eq_residueLevel`,
`TauCeti.ThetaLift.DescentPair.levelChar_eq_residueLevelGroupChar`).

The finite group `G_O = ∏_{w ∈ C} GL_r(k_w)` maps to the residue groups by
`g ↦ (diag(g_w, 1) at w ∈ C, 1 at Q)` (`chosenResidueHom`, with `Function.Embedding.extendGL`),
with `g_w` on the basis vectors indexed by the image of `r`. Conjugation by `diag(g_w, 1)`
preserves the matrices fixing those basis vectors, and the character only reads the twist places,
so `G_O` acts on the forms of the pair by right translation by integral lifts (`chosenAction`).
The action of `G_O` on the forms used for the exchange identities is this action multiplied by
the character `g ↦ ∏_{w ∈ C} ψ_w(det g_w)`
(`TauCeti.ThetaLift.DescentPair.formsAction`, in `DescentPair/TypeProjection.lean`).

## Main definitions

* `TauCeti.ThetaLift.DescentPair.chosenResidueHom`: `G_O` to the residue groups.
* `TauCeti.ThetaLift.DescentPair.chosenAction`: the representation of `G_O` on `O.formsV`.

## Main results

* `TauCeti.ThetaLift.DescentPair.exists_conj_chosenResidueHom`: conjugation by the image of `G_O`
  preserves `residueLevelGroup` and its character.
* `TauCeti.ThetaLift.DescentPair.chosenAction_apply`,
  `TauCeti.ThetaLift.DescentPair.coe_chosenAction_apply`: `g` acts by right translation by any
  integral lift of `chosenResidueHom g`.
* `TauCeti.ThetaLift.DescentPair.exists_lift_chosenResidueHom`: such a lift can be taken supported
  on the level places and their conjugates.

## Attribution

Adapted from `New.levelRep` and `New.apply_liftResidue_eq`
(`src/Lib/Adelic/Unitary/CongruenceLevels.lean`), and `New.DescentPair.chosenGLRep`,
`New.DescentPair.formAction`, `New.firstBlockHom` and
`New.DescentPair.residueLevelChar_firstBlockHom_conj`
(`src/New/UpperBound/Objects/AuxiliaryPair.lean`), of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField Representation
open TauCeti.integralAdelicUnitaryGroup TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.ThetaLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- The residue field of `E` at a finite place `w`. -/
local notation "𝔽" w => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E w)

namespace DescentPair

variable {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-- The homomorphism from `G_O = ∏_{w ∈ C} GL_r(k_w)` to the residue groups at the level places:
`diag(g_w, 1)` at a chosen place `w` and `1` at a twist place. -/
noncomputable def chosenResidueHom :
    ((w : O.chosen) → GL r (𝔽 w.val)) →* ∀ i, O.residueGL i :=
  MonoidHom.pi fun
    | .inl w => (O.embedding.extendGL _).comp
        (Pi.evalMonoidHom (fun w : O.chosen ↦ GL r (𝔽 w.val)) w)
    | .inr _ => 1

/-- At a chosen place `w`, `chosenResidueHom g` is `diag(g_w, 1)`. -/
@[simp]
theorem chosenResidueHom_apply_inl (g : (w : O.chosen) → GL r (𝔽 w.val)) (w : O.chosen) :
    O.chosenResidueHom g (.inl w) = O.embedding.extendGL _ (g w) :=
  (rfl)

/-- At a twist place, `chosenResidueHom g` is `1`. -/
@[simp]
theorem chosenResidueHom_apply_inr (g : (w : O.chosen) → GL r (𝔽 w.val)) (w : O.twist) :
    O.chosenResidueHom g (.inr w) = 1 :=
  (rfl)

/-- Conjugation by the image of `G_O` preserves `residueLevelGroup` and its character. -/
theorem exists_conj_chosenResidueHom (g : (w : O.chosen) → GL r (𝔽 w.val))
    (h : O.residueLevelGroup) :
    ∃ h' : O.residueLevelGroup, (O.chosenResidueHom g)⁻¹ * h * O.chosenResidueHom g = h' ∧
      O.residueLevelGroupChar h' = O.residueLevelGroupChar h := by
  have hmem : (O.chosenResidueHom g)⁻¹ * h * O.chosenResidueHom g ∈ O.residueLevelGroup := by
    have hh := mem_columnFixingResidueSubgroup_iff.mp h.property
    refine mem_columnFixingResidueSubgroup_iff.mpr ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · exact inv_mul_mul_mem_columnRowFixingSubgroup
        (fun i hi j hj ↦ (Function.Embedding.coe_extendGL_apply_of_notMem_left _ hi j).trans
          (Matrix.one_apply_ne (ne_of_mem_of_not_mem hj hi).symm)) (hh.1 w)
    · simpa using hh.2 w
  refine ⟨⟨_, hmem⟩, rfl, ?_⟩
  rw [residueLevelGroupChar_apply, residueLevelGroupChar_apply]
  refine Finset.prod_congr rfl fun w _ ↦ congrArg (O.residueLevelChar w) (Subtype.ext ?_)
  rw [coe_residueLevelGroupProj_apply, coe_residueLevelGroupProj_apply]
  simp only [Pi.mul_apply, Pi.inv_apply, chosenResidueHom_apply_inr, inv_one, one_mul, mul_one]
  -- The two sides differ only in the type of the component: `GL_n` of the residue field at
  -- `columnFixingPlaces O.chosen O.twist (.inr w)`, which is `w.val` (`columnFixingPlaces_inr`).
  rfl

/-- The action of `G_O = ∏_{w ∈ C} GL_r(k_w)` on the forms of the pair: `g` acts by right
translation by any integral point whose reduction is `diag(g_w, 1)` at each chosen place `w` and
`1` at each twist place. -/
noncomputable def chosenAction : Representation ℂ ((w : O.chosen) → GL r (𝔽 w.val)) O.formsV :=
  (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevelResidueLift O.weightRep
    O.residueLevelGroupChar O.levelChar O.levelGroup_eq_residueLevel
    O.levelChar_eq_residueLevelGroupChar O.chosenResidueHom
    (fun _ ↦ O.residuePi_columnFixingPlaces_surjective _) O.exists_conj_chosenResidueHom

/-- `chosenAction g` is right translation by any integral point that reduces to
`chosenResidueHom g`. -/
theorem chosenAction_apply (g : (w : O.chosen) → GL r (𝔽 w.val)) (f : O.formsV)
    {k : integralAdelicUnitaryGroup E (Fin n)}
    (hk : residuePi E (Fin n) (columnFixingPlaces O.chosen O.twist) k = O.chosenResidueHom g)
    (x : finiteAdelicUnitaryGroup E (Fin n)) :
    (O.chosenAction g f).val.val x = f.val.val (x * k) :=
  FramedHermitianSpace.algebraicModularFormsOfLevelResidueLift_apply _ _ _ _ _ _ _ _ _ g f hk x

/-- `chosenResidueHom g`, which is `diag(g_w, 1)` at each chosen place `w` and `1` at each twist
place, is the reduction of an integral point supported on the level places and their
conjugates. -/
theorem exists_lift_chosenResidueHom (g : (w : O.chosen) → GL r (𝔽 w.val)) :
    ∃ k : integralAdelicUnitaryGroup E (Fin n),
      (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ supportedOn E (Fin n)
          (⋃ i, {columnFixingPlaces O.chosen O.twist i,
            (columnFixingPlaces O.chosen O.twist i).conjPlace}) ∧
        residuePi E (Fin n) (columnFixingPlaces O.chosen O.twist) k = O.chosenResidueHom g :=
  exists_mem_supportedOn_residuePi_eq (columnFixingPlaces_injective O.disjoint)
    (fun i j h ↦ O.conjPlace_notMem_levelPlaces (O.columnFixingPlaces_mem_levelPlaces i)
      (h ▸ O.columnFixingPlaces_mem_levelPlaces j)) _

/-- `chosenAction g` is right translation by any integral point whose reduction is `diag(g_w, 1)`
at each chosen place `w` and `1` at each twist place, as an element of the space of all forms. -/
theorem coe_chosenAction_apply {g : (w : O.chosen) → GL r (𝔽 w.val)}
    {k : integralAdelicUnitaryGroup E (Fin n)}
    (hk : residuePi E (Fin n) (columnFixingPlaces O.chosen O.twist) k = O.chosenResidueHom g)
    (f : O.formsV) :
    (O.chosenAction g f : coindV (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)) =
      coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
        ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep) k f :=
  Subtype.ext <| funext fun x ↦ by rw [coe_coind_apply]; exact O.chosenAction_apply g f hk x

end DescentPair

end TauCeti.ThetaLift
