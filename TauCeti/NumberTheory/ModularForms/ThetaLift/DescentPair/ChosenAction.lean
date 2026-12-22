/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.ResidueLift
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

/-!
# The action of the residue groups at the chosen places on the forms of a descent pair

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) with chosen places `C`, twist places
`Q`, an embedding `r ↪ Fin n` and level `K_O`. The level is cut out by its reductions at the level
places `C ∪ Q`: at a chosen place they fix the standard basis vectors indexed by the image of `r`,
and at a twist place they are block upper triangular (`residueLevelGroup`); its character is the
character `residueLevelGroupChar` of the reductions.

The finite group `G_O = ∏_{w ∈ C} GL_r(k_w)` maps to the residue groups by
`g ↦ (diag(g_w, 1) at w ∈ C, 1 at Q)` (`chosenResidueHom`), with `g_w` on the basis vectors
indexed by the image of `r`. Conjugation by `diag(g_w, 1)` preserves the matrices fixing those
basis vectors, and the character only reads the twist places, so `G_O` acts on the forms of the
pair by right translation by integral lifts (`chosenAction`). The form action of the community
proof multiplies this action by the root of unity `∏_{w ∈ C} ψ_w(det g_w)`.

## Main definitions

* `TauCeti.ThetaLift.DescentPair.levelPlaceFamily`: the level places, indexed by `C ⊕ Q`.
* `TauCeti.ThetaLift.DescentPair.residueLevelGroup`, `residueLevelGroupChar`: the reductions of
  the level and the character of which the level character is the pullback.
* `TauCeti.ThetaLift.DescentPair.extendGL`: `g ↦ diag(g, 1)` from `GL_r` to `GL_n`.
* `TauCeti.ThetaLift.DescentPair.chosenResidueHom`: `G_O` to the residue groups.
* `TauCeti.ThetaLift.DescentPair.chosenAction`: the representation of `G_O` on `O.formsV`.

## Main results

* `TauCeti.ThetaLift.DescentPair.coe_mem_levelGroup_iff`,
  `TauCeti.ThetaLift.DescentPair.levelChar_eq_residueLevelGroupChar`: the level and its character
  in terms of reductions.
* `TauCeti.ThetaLift.DescentPair.residuePi_levelPlaceFamily_surjective`: reduction at the level
  places is surjective.
* `TauCeti.ThetaLift.DescentPair.exists_conj_chosenResidueHom`: conjugation by the image of `G_O`
  preserves `residueLevelGroup` and its character.
* `TauCeti.ThetaLift.DescentPair.chosenAction_apply`: `g` acts by right translation by any
  integral lift of `chosenResidueHom g`.

## Attribution

Adapted from `New.levelRep` and `New.apply_liftResidue_eq`
(`src/Lib/Adelic/Unitary/CongruenceLevels.lean`), and `New.DescentPair.chosenGLRep`,
`New.DescentPair.formAction`, `New.firstBlockHom` and
`New.DescentPair.residueLevelChar_firstBlockHom_conj`
(`src/New/UpperBound/Objects/AuxiliaryPair.lean`), of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

@[expose] public section

open IsDedekindDomain Matrix NumberField Representation
open TauCeti.integralAdelicUnitaryGroup

namespace TauCeti.ThetaLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- The residue field of `E` at a finite place `w`. -/
local notation "𝔽" w => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E w)

namespace DescentPair

variable {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-- The level places of `O` as a family indexed by the chosen and the twist places. -/
def levelPlaceFamily : O.chosen ⊕ O.twist → HeightOneSpectrum (𝓞 E) :=
  Sum.elim (fun w ↦ w.val) (fun w ↦ w.val)

/-- The general linear group `GL_n(k_w)` of the residue field at the level place `i`. -/
abbrev residueGL (i : O.chosen ⊕ O.twist) : Type :=
  GL (Fin n) (IsLocalRing.ResidueField ((O.levelPlaceFamily i).adicCompletionIntegers E))

open Classical in
/-- The group of the reductions of the level `K_O` at the level places: at a chosen place the
matrices fixing the standard basis vectors indexed by the image of `r`, and at a twist place
the matrices preserving the span of the other basis vectors. -/
noncomputable def residueLevelGroup : Subgroup (∀ i, O.residueGL i) :=
  Subgroup.pi Set.univ fun
    | .inl _ => columnRowFixingSubgroup _ (Set.range O.embedding) ∅
    | .inr _ => blockTriangularGroup _ (descentLabel (Set.range O.embedding))

open Classical in
/-- Membership in `residueLevelGroup`, place by place. -/
theorem mem_residueLevelGroup_iff {h : ∀ i, O.residueGL i} :
    h ∈ O.residueLevelGroup ↔
      (∀ w : O.chosen, h (.inl w) ∈ columnRowFixingSubgroup _ (Set.range O.embedding) ∅) ∧
      ∀ w : O.twist,
        h (.inr w) ∈ blockTriangularGroup _ (descentLabel (Set.range O.embedding)) := by
  rw [residueLevelGroup, Subgroup.mem_pi]
  simp only [Set.mem_univ, true_implies, Sum.forall]

open Classical in
/-- An integral point lies in the level `K_O` exactly when its reductions at the level places lie
in `residueLevelGroup`. -/
theorem coe_mem_levelGroup_iff (g : integralAdelicUnitaryGroup E (Fin n)) :
    (g : finiteAdelicUnitaryGroup E (Fin n)) ∈ O.levelGroup ↔
      residuePi E (Fin n) O.levelPlaceFamily g ∈ O.residueLevelGroup := by
  rw [levelGroup, descentLevel, coe_mem_columnFixingLevel_iff, residueLevelGroup, Subgroup.mem_pi]
  simp only [Set.mem_univ, true_implies, Sum.forall, residuePi_apply]
  -- The places `levelPlaceFamily (.inl w)` and `w.val` agree by definition.
  change _ ↔ (∀ w : O.chosen, residueProj E (Fin n) w.val g ∈ columnRowFixingSubgroup _ _ ∅) ∧
    ∀ w : O.twist, residueProj E (Fin n) w.val g ∈
      blockTriangularGroup _ (descentLabel (Set.range O.embedding))
  simp only [Subtype.forall, mem_blockTriangularGroup_iff]

open Classical in
/-- The component at a twist place `w` of an element of `residueLevelGroup`, a block upper
triangular matrix. -/
noncomputable def residueLevelGroupProj (w : O.twist) : O.residueLevelGroup →*
    blockTriangularGroup (𝔽 w.val) (descentLabel (Set.range O.embedding)) :=
  ((Pi.evalMonoidHom O.residueGL (.inr w)).comp
    O.residueLevelGroup.subtype).codRestrict _ fun h ↦
      (O.mem_residueLevelGroup_iff.mp h.property).2 w

open Classical in
/-- The component at a twist place `w` is the value of the family at `.inr w`. -/
@[simp]
theorem coe_residueLevelGroupProj_apply (w : O.twist) (h : O.residueLevelGroup) :
    (O.residueLevelGroupProj w h : GL (Fin n) (𝔽 w.val)) =
      (h : ∀ i, O.residueGL i) (Sum.inr w) :=
  (rfl)

/-- The character `h ↦ ∏_{w ∈ Q} ψ_w⁻¹(det h_{w,00})` of `residueLevelGroup`, of which the
level character `levelChar` is the pullback by reduction. -/
noncomputable def residueLevelGroupChar : O.residueLevelGroup →* ℂ :=
  ∏ w : O.twist, (O.residueLevelChar w).comp (O.residueLevelGroupProj w)

/-- The level character of an integral point is the character `residueLevelGroupChar` of its
reductions. -/
theorem levelChar_eq_residueLevelGroupChar (g : integralAdelicUnitaryGroup E (Fin n))
    (hg : (g : finiteAdelicUnitaryGroup E (Fin n)) ∈ O.levelGroup) :
    O.levelChar ⟨g, hg⟩ =
      O.residueLevelGroupChar ⟨residuePi E (Fin n) O.levelPlaceFamily g,
        (O.coe_mem_levelGroup_iff g).mp hg⟩ := by
  rw [levelChar_eq_prod_residueLevelChar, residueLevelGroupChar, _root_.prod_apply]
  refine Finset.prod_congr rfl fun w _ ↦ congrArg (O.residueLevelChar w) (Subtype.ext ?_)
  rw [coe_columnFixingLevelResidue_apply, coe_residueLevelGroupProj_apply]
  -- The right side is the component at `.inr w` of the reduction of `g`, which is the reduction
  -- at `w` of `g`; `Subgroup.inclusion` does not change the point.
  change _ = residuePi E (Fin n) O.levelPlaceFamily g (Sum.inr w)
  rw [residuePi_apply]
  rfl

/-- The level places are pairwise distinct. -/
theorem levelPlaceFamily_injective : Function.Injective O.levelPlaceFamily :=
  Subtype.val_injective.sumElim Subtype.val_injective fun a b h ↦
    Finset.disjoint_left.mp O.disjoint a.property (h ▸ b.property)

/-- A level place is a chosen or a twist place. -/
theorem levelPlaceFamily_mem_levelPlaces (i : O.chosen ⊕ O.twist) :
    O.levelPlaceFamily i ∈ O.levelPlaces := by
  rcases i with w | w
  · exact O.mem_levelPlaces.mpr (.inl w.property)
  · exact O.mem_levelPlaces.mpr (.inr w.property)

/-- Reduction at the level places is surjective on the integral points. -/
theorem residuePi_levelPlaceFamily_surjective :
    Function.Surjective (residuePi E (Fin n) O.levelPlaceFamily) :=
  residuePi_surjective O.levelPlaceFamily_injective fun i j h ↦
    O.conjPlace_notMem_levelPlaces (O.levelPlaceFamily_mem_levelPlaces i)
      (h ▸ O.levelPlaceFamily_mem_levelPlaces j)

open Classical in
/-- The embedding `g ↦ diag(g, 1)` of `GL_r(k)` into `GL_n(k)`, with `g` on the basis vectors
indexed by the image of `r`. -/
noncomputable def extendGL (k : Type*) [CommRing k] : GL r k →* GL (Fin n) k :=
  (blockComplGL k (Set.range O.embedding)ᶜ).comp
    (((_root_.Equiv.ofInjective _ O.embedding.injective).trans
      (_root_.Equiv.subtypeEquivRight fun _ ↦ by rw [compl_compl])).reindexGL k).toMonoidHom

open Classical in
/-- The rows of `diag(g, 1)` outside the image of `r` are standard rows. -/
theorem extendGL_apply_of_notMem {k : Type*} [CommRing k] (g : GL r k) {i : Fin n}
    (hi : i ∉ Set.range O.embedding) (j : Fin n) :
    (O.extendGL k g : Matrix (Fin n) (Fin n) k) i j = (1 : Matrix (Fin n) (Fin n) k) i j := by
  rw [extendGL, MonoidHom.comp_apply, coe_blockComplGL_apply, dite_eq_right]
  exact fun h ↦ h.1 hi

/-- The homomorphism from `G_O = ∏_{w ∈ C} GL_r(k_w)` to the residue groups at the level places:
`diag(g_w, 1)` at a chosen place `w` and `1` at a twist place. -/
noncomputable def chosenResidueHom :
    ((w : O.chosen) → GL r (𝔽 w.val)) →* ∀ i, O.residueGL i :=
  MonoidHom.pi fun
    | .inl w => (O.extendGL _).comp (Pi.evalMonoidHom (fun w : O.chosen ↦ GL r (𝔽 w.val)) w)
    | .inr _ => 1

/-- At a chosen place `w`, `chosenResidueHom g` is `diag(g_w, 1)`. -/
theorem chosenResidueHom_apply_inl (g : (w : O.chosen) → GL r (𝔽 w.val)) (w : O.chosen) :
    O.chosenResidueHom g (.inl w) = O.extendGL _ (g w) :=
  (rfl)

/-- At a twist place, `chosenResidueHom g` is `1`. -/
theorem chosenResidueHom_apply_inr (g : (w : O.chosen) → GL r (𝔽 w.val)) (w : O.twist) :
    O.chosenResidueHom g (.inr w) = 1 :=
  (rfl)

/-- Conjugation by the image of `G_O` preserves `residueLevelGroup` and its character. -/
theorem exists_conj_chosenResidueHom (g : (w : O.chosen) → GL r (𝔽 w.val))
    (h : O.residueLevelGroup) :
    ∃ h' : O.residueLevelGroup, (O.chosenResidueHom g)⁻¹ * h * O.chosenResidueHom g = h' ∧
      O.residueLevelGroupChar h' = O.residueLevelGroupChar h := by
  have hmem : (O.chosenResidueHom g)⁻¹ * h * O.chosenResidueHom g ∈ O.residueLevelGroup := by
    have hh := O.mem_residueLevelGroup_iff.mp h.property
    refine O.mem_residueLevelGroup_iff.mpr ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · exact inv_mul_mul_mem_columnRowFixingSubgroup
        (fun i hi j ↦ O.extendGL_apply_of_notMem _ hi j) (hh.1 w)
    · simpa [chosenResidueHom_apply_inr] using hh.2 w
  refine ⟨⟨_, hmem⟩, rfl, ?_⟩
  rw [residueLevelGroupChar, _root_.prod_apply, _root_.prod_apply]
  refine Finset.prod_congr rfl fun w _ ↦ congrArg (O.residueLevelChar w) (Subtype.ext ?_)
  -- The components at `.inr w` of the conjugate, by `Pi.mul_apply` and `Pi.inv_apply`.
  change (O.chosenResidueHom g (Sum.inr w))⁻¹ * (h : ∀ i, _) (Sum.inr w) *
    O.chosenResidueHom g (Sum.inr w) = (h : ∀ i, _) (Sum.inr w)
  rw [chosenResidueHom_apply_inr, inv_one, one_mul, mul_one]

/-- The action of `G_O = ∏_{w ∈ C} GL_r(k_w)` on the forms of the pair: `g` acts by right
translation by any integral point whose reduction is `diag(g_w, 1)` at each chosen place `w` and
`1` at each twist place. -/
noncomputable def chosenAction : Representation ℂ ((w : O.chosen) → GL r (𝔽 w.val)) O.formsV :=
  (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevelResidueLift O.weightRep
    O.residueLevelGroupChar O.levelChar
    (isUnitaryLevel_columnFixingLevel _ _ _ _).le_integralAdelicUnitaryGroup
    O.coe_mem_levelGroup_iff O.levelChar_eq_residueLevelGroupChar O.chosenResidueHom
    (fun _ ↦ O.residuePi_levelPlaceFamily_surjective _) O.exists_conj_chosenResidueHom

/-- `chosenAction g` is right translation by any integral point that reduces to
`chosenResidueHom g`. -/
theorem chosenAction_apply (g : (w : O.chosen) → GL r (𝔽 w.val)) (f : O.formsV)
    {k : integralAdelicUnitaryGroup E (Fin n)}
    (hk : residuePi E (Fin n) O.levelPlaceFamily k = O.chosenResidueHom g)
    (x : finiteAdelicUnitaryGroup E (Fin n)) :
    (O.chosenAction g f).val.val x = f.val.val (x * k) :=
  FramedHermitianSpace.algebraicModularFormsOfLevelResidueLift_apply _ _ _ _ _ _ _ _ _ _ g f hk x
end DescentPair

end TauCeti.ThetaLift
