/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.WeightSpace

/-!
# The residue group action at principal level

When simultaneous reduction is surjective, right translation by the integral adelic subgroup
on forms fixed by the principal residue level factors through the product of residue general
linear groups. In particular this applies at distinct split places with at most one place from
each conjugate pair. We construct this action for any representation of the finite adelic unitary
group, including those on forms of prescribed archimedean type. Invariants under a subgroup of
the residue group are exactly the vectors fixed by the corresponding inverse-image level.

## Attribution

For the action by integral lifts and its independence of the lift, see `New.levelRep` and
`New.apply_liftResidue_eq` in `grh/src/Lib/Adelic/Unitary/CongruenceLevels.lean` and their
application `New.Data.principalRep` in `grh/src/New/UpperBound/Objects/Rows.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead102f663d5c7a407964a13dc0cf9d977207`.
We specialize Tau Ceti's `Representation.quotientToKerInvariants` and transport the action
from the trivial-character weight space to Mathlib's `Representation.invariants`.
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField IsLocalRing
open TauCeti TauCeti.integralAdelicUnitaryGroup

namespace Representation

variable {E ι σ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (ρ : Representation R (finiteAdelicUnitaryGroup E ι) V)
  {w : σ → HeightOneSpectrum (𝓞 E)}

/-- The product of residue general linear groups acts on principal residue level invariants.
The action of a residue tuple is that of any of its integral lifts. -/
noncomputable def residueLevelRepresentation (hsurj : Function.Surjective (residuePi E ι w)) :
    Representation R (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
      (invariants (ρ.comp (residueLevel E ι w ⊥).subtype)) :=
  (ρ.quotientToKerInvariants (residuePi E ι w) hsurj).transport (LinearEquiv.ofEq _ _ (by
    rw [weightSpace_one, residueLevel_def (H := ⊥), MonoidHom.comap_bot]))

variable (hsurj : Function.Surjective (residuePi E ι w))

/-- Acting by the reduction of `g` is the same as acting by `g` on the underlying vector. -/
@[simp]
theorem coe_residueLevelRepresentation_apply_residuePi (g : integralAdelicUnitaryGroup E ι)
    (v : invariants (ρ.comp (residueLevel E ι w ⊥).subtype)) :
    (ρ.residueLevelRepresentation hsurj (residuePi E ι w g) v : V) = ρ g v := by
  simp only [residueLevelRepresentation, transport_apply, LinearEquiv.coe_ofEq_apply,
    quotientToKerInvariants_apply_red, LinearEquiv.ofEq_symm]

/-- A residue representation on principal-level invariants is determined by the action of
all integral lifts on the underlying vectors. -/
theorem eq_residueLevelRepresentation_of_apply_residuePi
    (τ : Representation R (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
      (invariants (ρ.comp (residueLevel E ι w ⊥).subtype)))
    (hτ : ∀ (g : integralAdelicUnitaryGroup E ι) (v : invariants
      (ρ.comp (residueLevel E ι w ⊥).subtype)), (τ (residuePi E ι w g) v : V) = ρ g v) :
    τ = ρ.residueLevelRepresentation hsurj := by
  apply (MonoidHom.cancel_right hsurj).mp
  exact MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ Subtype.ext
    ((hτ g v).trans (ρ.coe_residueLevelRepresentation_apply_residuePi hsurj g v).symm)

/-- A vector at principal residue level is fixed by a residue subgroup exactly when its
underlying vector is fixed by the inverse-image level. -/
theorem mem_invariants_residueLevelRepresentation_comp_subtype_iff
    (H : Subgroup (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))))
    {v : invariants (ρ.comp (residueLevel E ι w ⊥).subtype)} :
    v ∈ invariants ((ρ.residueLevelRepresentation hsurj).comp H.subtype) ↔
      (v : V) ∈ invariants (ρ.comp (residueLevel E ι w H).subtype) := by
  have h := (ρ.residueLevelRepresentation hsurj).invariants_comp_comp_subtype (residuePi E ι w)
    (H.comap (residuePi E ι w))
  rw [Subgroup.map_comap_eq_self_of_surjective hsurj] at h
  rw [← h, residueLevel_def (H := H), ← invariants_comp_comp_subtype]
  simp only [mem_invariants, MonoidHom.comp_apply, Subgroup.coe_subtype, Subtype.ext_iff,
    coe_residueLevelRepresentation_apply_residuePi]

end Representation
