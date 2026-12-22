/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.RepresentationTheory.WeightSpace
import TauCeti.RepresentationTheory.Intertwining.Transport

/-!
# Actions through reduction on the vectors of a residue level with a character

Let `G_f` be the finite adelic unitary group, `K₀` its integral points and
`red : K₀ → ∏ᵢ GL_n(k_{wᵢ})` the reduction at a family of places. Let `K ≤ K₀` be the inverse
image of a subgroup `H` of the residue groups, with a character `χK` that is a character `χ` of
`H` applied to the reduction. A monoid `S` with a homomorphism `φ : S → ∏ᵢ GL_n(k_{wᵢ})` such that
every `φ s` lifts to `K₀` and conjugation by `φ s` preserves `H` and `χ` then acts on the
`χK`-vectors of `K` in any representation of `G_f`: `s` acts by any integral lift of `φ s`.

This specializes `Representation.weightSpaceLift` to a subgroup `K` of `G_f` given by its
reductions, such as the levels of descent pairs, without asking `K` to be defined as an inverse
image.

## Main results

* `Representation.weightSpace_eq_weightSpace_comap_residuePi`: the `χK`-vectors of `K` are the
  `χ ∘ red`-vectors of the inverse image of `H` in `K₀`.
* `Representation.weightSpaceResidueLift`, `Representation.weightSpaceResidueLift_apply`: the
  action of `S`, by any integral lift.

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

open IsDedekindDomain Matrix NumberField IsLocalRing
open TauCeti TauCeti.integralAdelicUnitaryGroup

namespace Representation

variable {E ι σ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {R V S : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [Monoid S]
  (ρ : Representation R (finiteAdelicUnitaryGroup E ι) V)
  {w : σ → HeightOneSpectrum (𝓞 E)}
  {H : Subgroup (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))} (χ : H →* R)
  {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (χK : K →* R)
  (hKle : K ≤ integralAdelicUnitaryGroup E ι)
  (hK : ∀ g : integralAdelicUnitaryGroup E ι, (g : finiteAdelicUnitaryGroup E ι) ∈ K ↔
    residuePi E ι w g ∈ H)
  (hχK : ∀ (g : integralAdelicUnitaryGroup E ι) (hg : (g : finiteAdelicUnitaryGroup E ι) ∈ K),
    χK ⟨g, hg⟩ = χ ⟨residuePi E ι w g, (hK g).mp hg⟩)

include hKle hχK in
/-- Let `K` be the subgroup of the integral points whose reductions at the places `w` lie in `H`,
with a character `χK` that is `χ` of the reduction. Then the `χK`-vectors of `K` are the
`χ ∘ red`-vectors of the inverse image of `H` in the integral points. -/
theorem weightSpace_eq_weightSpace_comap_residuePi :
    weightSpace (ρ.comp K.subtype) χK =
      weightSpace ((ρ.comp (integralAdelicUnitaryGroup E ι).subtype).comp
        (H.comap (residuePi E ι w)).subtype) (χ.comp ((residuePi E ι w).subgroupComap H)) := by
  ext v
  simp only [mem_weightSpace, MonoidHom.comp_apply, Subgroup.coe_subtype]
  constructor
  · intro hv k
    have e : (residuePi E ι w).subgroupComap H k =
        ⟨residuePi E ι w k, (hK k).mp ((hK k).mpr k.prop)⟩ :=
      Subtype.ext (MonoidHom.subgroupComap_apply_coe _ _ _)
    rw [e, ← hχK]
    exact hv ⟨_, (hK k).mpr k.prop⟩
  · intro hv g
    have e : (residuePi E ι w).subgroupComap H ⟨⟨g, hKle g.prop⟩, (hK _).mp g.prop⟩ =
        ⟨residuePi E ι w ⟨g, hKle g.prop⟩, (hK _).mp g.prop⟩ :=
      Subtype.ext (MonoidHom.subgroupComap_apply_coe _ _ _)
    have := hv ⟨⟨g, hKle g.prop⟩, (hK _).mp g.prop⟩
    rw [e, ← hχK] at this
    exact this

variable (φ : S →* ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
  (hlift : ∀ s, ∃ g, residuePi E ι w g = φ s)
  (hχ : ∀ (s : S) (h : H), ∃ h' : H, (φ s)⁻¹ * h * φ s = h' ∧ χ h' = χ h)

/-- Let `K` be the subgroup of the integral points whose reductions at the places `w` lie in `H`,
with the character `χK` that is `χ` of the reduction. A monoid `S` mapping to the residue groups by
`φ`, such that every `φ s` lifts to an integral point and conjugation by `φ s` preserves `H` and
`χ`, acts on the `χK`-vectors of `K` by the integral lifts. -/
noncomputable def weightSpaceResidueLift :
    Representation R S (weightSpace (ρ.comp K.subtype) χK) :=
  (Representation.weightSpaceLift (ρ.comp (integralAdelicUnitaryGroup E ι).subtype)
    (residuePi E ι w) χ φ hlift hχ).transport
      (LinearEquiv.ofEq _ _ (ρ.weightSpace_eq_weightSpace_comap_residuePi χ χK hKle hK hχK).symm)

/-- `weightSpaceResidueLift` acts by any integral lift. -/
theorem weightSpaceResidueLift_apply (s : S) (v : weightSpace (ρ.comp K.subtype) χK)
    {g : integralAdelicUnitaryGroup E ι} (hg : residuePi E ι w g = φ s) :
    (ρ.weightSpaceResidueLift χ χK hKle hK hχK φ hlift hχ s v : V) = ρ g v := by
  simp only [weightSpaceResidueLift, transport_apply, LinearEquiv.coe_ofEq_apply]
  rw [weightSpaceLift_apply _ _ _ _ _ _ _ _ hg]
  simp

end Representation
