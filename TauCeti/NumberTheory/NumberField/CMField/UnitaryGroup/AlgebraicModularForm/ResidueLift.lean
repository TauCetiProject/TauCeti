/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.WeightSpaceLift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
import TauCeti.RepresentationTheory.Intertwining.Transport

/-!
# Right translation of the algebraic modular forms of a residue level by integral lifts

Let `K` be a level of integral points of `G_f` cut out by a subgroup `H` of the reductions at a
family of places, with a character `χK` that is a character `χ` of `H` applied to the reduction.
A monoid `S` with a homomorphism `φ` to the residue groups, such that every `φ s` lifts to an
integral point and conjugation by `φ s` preserves `H` and `χ`, acts on the algebraic modular forms
of level `(K, χK)`: `s` acts by right translation by any integral lift of `φ s`
(`TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevelResidueLift_apply`).

## Main results

* `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevel_le_weightSpace`: the forms of a level
  are vectors of the weight space of its character.
* `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevelResidueLift`: the action of `S`.

## Attribution

Adapted from `New.levelRep` and `New.apply_liftResidue_eq`
(`src/Lib/Adelic/Unitary/CongruenceLevels.lean`), and `New.DescentPair.chosenGLRep`,
`New.DescentPair.formAction`, `New.firstBlockHom` and
`New.DescentPair.residueLevelChar_firstBlockHom_conj`
(`src/New/UpperBound/Objects/AuxiliaryPair.lean`), of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain NumberField IsLocalRing Representation
open TauCeti.integralAdelicUnitaryGroup

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι σ : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {A W S : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] [Monoid S]
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)
  {w : σ → HeightOneSpectrum (𝓞 E)}
  {H : Subgroup (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))} (χ : H →* A)
  {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (χK : K →* A)
  (hKle : K ≤ integralAdelicUnitaryGroup E ι)
  (hK : ∀ g : integralAdelicUnitaryGroup E ι, (g : finiteAdelicUnitaryGroup E ι) ∈ K ↔
    residuePi E ι w g ∈ H)
  (hχK : ∀ (g : integralAdelicUnitaryGroup E ι) (hg : (g : finiteAdelicUnitaryGroup E ι) ∈ K),
    χK ⟨g, hg⟩ = χ ⟨residuePi E ι w g, (hK g).mp hg⟩)
  (φ : S →* ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
  (hlift : ∀ s, ∃ g, residuePi E ι w g = φ s)
  (hχ : ∀ (s : S) (h : H), ∃ h' : H, (φ s)⁻¹ * h * φ s = h' ∧ χ h' = χ h)

/-- The forms of a residue level lie in the weight space of its character. -/
theorem algebraicModularFormsOfLevel_le_weightSpace :
    V.algebraicModularFormsOfLevel ρ K χK ≤
      weightSpace ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).comp K.subtype) χK := by
  rw [algebraicModularFormsOfLevel_def]
  exact inf_le_right

/-- A monoid `S` mapping to the residue groups by `φ`, such that every `φ s` lifts to an integral
point and conjugation by `φ s` preserves `H` and `χ`, acts on the algebraic modular forms of the
residue level `K_H` with the character `χ ∘ red` by right translation by the integral lifts. -/
noncomputable def algebraicModularFormsOfLevelResidueLift :
    Representation A S (V.algebraicModularFormsOfLevel ρ K χK) :=
  ((((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).weightSpaceResidueLift χ χK hKle hK
    hχK φ hlift hχ).subrepresentation _ fun t f hf ↦ by
      rw [Submodule.mem_comap, algebraicModularFormsOfLevel_def] at hf ⊢
      obtain ⟨g, hg⟩ := hlift t
      refine Submodule.mem_inf.mpr ⟨?_, SetLike.coe_mem _⟩
      rw [Submodule.subtype_apply,
        weightSpaceResidueLift_apply _ χ χK hKle hK hχK φ hlift hχ t f hg]
      exact (V.algebraicModularForms ρ).apply_mem_toSubmodule _
        (Submodule.mem_inf.mp hf).1)).transport
    (Submodule.comapSubtypeEquivOfLe (V.algebraicModularFormsOfLevel_le_weightSpace ρ χK))

/-- `algebraicModularFormsOfLevelResidueLift` is right translation by any integral lift. -/
theorem algebraicModularFormsOfLevelResidueLift_apply (t : S)
    (f : V.algebraicModularFormsOfLevel ρ K χK)
    {k : integralAdelicUnitaryGroup E ι} (hk : residuePi E ι w k = φ t)
    (x : finiteAdelicUnitaryGroup E ι) :
    (V.algebraicModularFormsOfLevelResidueLift ρ χ χK hKle hK hχK φ hlift hχ t f).val.val x =
      f.val.val (x * k) := by
  have := (coind V.finiteRationalEmbedding
    (V.coefficientRep ρ)).weightSpaceResidueLift_apply χ χK hKle hK hχK φ hlift hχ t
      ⟨f.val, V.algebraicModularFormsOfLevel_le_weightSpace ρ χK f.property⟩ hk
  rw [algebraicModularFormsOfLevelResidueLift, transport_apply]
  exact congrFun (congrArg Subtype.val this) x

end TauCeti.FramedHermitianSpace
