/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Quotient

/-!
# The residue group action at principal level

At a family of distinct split places, with at most one place from each conjugate pair,
right translation on forms fixed by the principal residue level factors through the full
product of the residue general linear groups. We construct this action for any representation
of the finite adelic unitary group so that it applies also to subrepresentations of a prescribed
archimedean type. Invariants under a subgroup of the residue group are exactly the vectors fixed
by the corresponding larger level.

The action by integral lifts is the one used in `New.Data.principalRep` in
`grh/src/New/UpperBound/Objects/Rows.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField IsLocalRing
open TauCeti TauCeti.integralAdelicUnitaryGroup

namespace Representation

variable {E ι σ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (ρ : Representation R (finiteAdelicUnitaryGroup E ι) V)
  {w : σ → HeightOneSpectrum (𝓞 E)}

/-- Invariants under an inverse-image level can be taken inside the integral subgroup, before
regarding the level as a subgroup of the finite adelic group. -/
theorem invariants_comp_residueLevel
    (H : Subgroup (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))) :
    invariants ((ρ.comp (integralAdelicUnitaryGroup E ι).subtype).comp
      (H.comap (residuePi E ι w)).subtype) =
        invariants (ρ.comp (residueLevel E ι w H).subtype) := by
  have h : (residueLevel E ι w H).subgroupOf (integralAdelicUnitaryGroup E ι) =
      H.comap (residuePi E ι w) :=
    Subgroup.ext fun _ ↦ coe_mem_residueLevel_iff
  rw [← h, invariants_comp_subtype_subgroupOf ρ
    (residueLevel_le_integralAdelicUnitaryGroup E ι w H)]

/-- The product of residue general linear groups acts on principal residue level invariants.
The action of a residue tuple is that of any of its integral lifts. -/
noncomputable def residueLevelRepresentation (hw : Function.Injective w)
    (hconj : ∀ i j, (w i).conjPlace ≠ w j) :
    Representation R (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
      (invariants (ρ.comp (residueLevel E ι w ⊥).subtype)) :=
  let φ := residuePi E ι w
  let π : Representation R (integralAdelicUnitaryGroup E ι) V :=
    ρ.comp (integralAdelicUnitaryGroup E ι).subtype
  let e := LinearEquiv.ofEq (invariants (π.comp φ.ker.subtype))
    (invariants (ρ.comp (residueLevel E ι w ⊥).subtype))
    (by
      dsimp only [π, φ]
      rw [← MonoidHom.comap_bot, ρ.invariants_comp_residueLevel])
  e.conjRingEquiv.toMonoidHom.comp
    (ofSurjective (π.toInvariants φ.ker) φ (residuePi_surjective hw hconj))

variable (hw : Function.Injective w) (hconj : ∀ i j, (w i).conjPlace ≠ w j)

/-- Acting by the reduction of `g` is the same as acting by `g` on the underlying vector. -/
@[simp]
theorem coe_residueLevelRepresentation_apply_residuePi (g : integralAdelicUnitaryGroup E ι)
    (v : invariants (ρ.comp (residueLevel E ι w ⊥).subtype)) :
    (ρ.residueLevelRepresentation hw hconj (residuePi E ι w g) v : V) = ρ g v := by
  simp [residueLevelRepresentation, LinearEquiv.conjRingEquiv,
    Representation.subrepresentation]

/-- A vector at principal residue level is fixed by a residue subgroup exactly when its
underlying vector is fixed by the inverse-image level. -/
theorem mem_invariants_residueLevelRepresentation_iff
    (H : Subgroup (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))))
    {v : invariants (ρ.comp (residueLevel E ι w ⊥).subtype)} :
    v ∈ invariants ((ρ.residueLevelRepresentation hw hconj).comp H.subtype) ↔
      (v : V) ∈ invariants (ρ.comp (residueLevel E ι w H).subtype) := by
  rw [← ρ.invariants_comp_residueLevel H]
  simp only [Representation.mem_invariants, MonoidHom.comp_apply, Subgroup.coe_subtype]
  constructor
  · intro hv g
    simpa using congrArg Subtype.val (hv ⟨residuePi E ι w g, g.property⟩)
  · intro hv s
    obtain ⟨g, hg⟩ := residuePi_surjective hw hconj (s : ∀ i, GL ι
      (ResidueField ((w i).adicCompletionIntegers E)))
    apply Subtype.ext
    rw [← hg, coe_residueLevelRepresentation_apply_residuePi]
    exact hv ⟨g, Subgroup.mem_comap.mpr (hg.symm ▸ s.property)⟩

end Representation
