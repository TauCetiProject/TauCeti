/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.CompleteInvariant
public import TauCeti.NumberTheory.QuadraticForm.Global.WittLocalization

/-!
# The image of the global-to-local map of Witt rings

A family of Witt classes at the finite and real places of a number field comes from one global
Witt class exactly when it matches an admissible system of invariants
(`TauCeti.WittRing.mem_range_globalToLocal_iff`). The test uses only the invariants of the given
local classes and the entries of the system. It requires no choice of local representatives.

At finite places the rank and plain discriminant give the rank parity and signed discriminant.
The inverse of `BrauerGroup.quaternionSubgroupSignEquiv` recovers the Brauer-valued Hasse
invariant from the Hasse sign by
`RegularFormClass.quaternionSubgroupSignEquiv_apply_hasseInvariant`. Lam's comparison
`RegularFormClass.cliffordInvariant_eq_hasseInvariant_mul` then gives the Clifford invariant.
At real places we take the difference of the two inertia indices.

An admissible system comes from a regular form by
`GlobalFormInvariants.isAdmissible_iff_exists_regularFormClass`. Local Witt classification
identifies the family with the image of its Witt class. Conversely, adding a hyperbolic plane
gives even the zero Witt class a representative of positive rank, hence an admissible system.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, V.3.20 and VI, §2.
* O. T. O'Meara, *Introduction to Quadratic Forms*, 72:1.
-/

public section

open IsDedekindDomain NumberField
open TauCeti.NumberField.QuadraticForm (GlobalFormInvariants)

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

namespace NumberField.QuadraticForm.GlobalFormInvariants

open BrauerGroup

/-- The Clifford invariant prescribed at a finite place by the rank, plain discriminant and
Hasse sign of a system, using Lam's comparison formula. -/
noncomputable def cliffordInvariantAtFinitePlace (I : GlobalFormInvariants K)
    (v : HeightOneSpectrum (𝓞 K)) : BrauerGroup (v.adicCompletion K) :=
  (quaternionSubgroupSignEquiv.symm (I.finiteHasse v)).val *
    quaternionClassOnSquareClasses (squareClass (-1)) (I.discrAtFinitePlace v) ^
      (I.rank - 1).choose 2 *
    quaternionClass (-1) (-1) ^ (I.rank + 1).choose 4

/-- The two quaternion factors converting the Hasse invariant to the Clifford invariant. -/
theorem cliffordInvariantAtFinitePlace_def (I : GlobalFormInvariants K)
    (v : HeightOneSpectrum (𝓞 K)) :
    I.cliffordInvariantAtFinitePlace v =
      (quaternionSubgroupSignEquiv.symm (I.finiteHasse v)).val *
        quaternionClassOnSquareClasses (squareClass (-1)) (I.discrAtFinitePlace v) ^
          (I.rank - 1).choose 2 *
        quaternionClass (-1) (-1) ^ (I.rank + 1).choose 4 :=
  (rfl)

/-- A system matches a family of local Witt classes if it gives their three Witt invariants at
every finite place and their signatures at every real place. -/
@[mk_iff]
structure MatchesWittClasses (I : GlobalFormInvariants K)
    (x : (∀ v : HeightOneSpectrum (𝓞 K), WittRing (v.adicCompletion K)) ×
      ({w : InfinitePlace K // w.IsReal} → WittRing ℝ)) : Prop where
  /-- The local dimensions have the parity of the rank. -/
  dimMod2_eq (v : HeightOneSpectrum (𝓞 K)) : WittRing.dimMod2 (x.1 v) = I.rank
  /-- The local signed discriminants come from the signed global discriminant. -/
  signedDiscr_eq (v : HeightOneSpectrum (𝓞 K)) :
    WittRing.signedDiscr (x.1 v) = (algebraMap K (v.adicCompletion K)).squareClassMap
      (I.rank.choose 2 • squareClass (-1) + I.discr)
  /-- The local Clifford invariants agree with those prescribed by the system. -/
  cliffordInvariant_eq (v : HeightOneSpectrum (𝓞 K)) :
    WittRing.cliffordInvariant (x.1 v) = I.cliffordInvariantAtFinitePlace v
  /-- The signatures are the differences of the two inertia indices. -/
  signature_eq (w : {w : InfinitePlace K // w.IsReal}) :
    WittRing.signature (x.2 w) = (I.realPositiveIndex w : ℤ) - I.realNegativeIndex w

end NumberField.QuadraticForm.GlobalFormInvariants

variable {x : (∀ v : HeightOneSpectrum (𝓞 K), WittRing (v.adicCompletion K)) ×
  ({w : InfinitePlace K // w.IsReal} → WittRing ℝ)}

namespace RegularFormClass

/-- The Clifford invariant read from the system of a regular form class is the Clifford
invariant of its scalar extension to the completion. -/
@[simp]
theorem cliffordInvariantAtFinitePlace_globalInvariants (c : RegularFormClass K)
    (v : HeightOneSpectrum (𝓞 K)) :
    c.globalInvariants.cliffordInvariantAtFinitePlace v =
      cliffordInvariant (baseChange (v.adicCompletion K) c) := by
  have hs : c.globalInvariants.finiteHasse v = localHasse (baseChange (v.adicCompletion K) c) := by
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective c
    rw [← formClass_presentedForm, QuadraticForm.globalInvariants_formClass,
      QuadraticForm.globalInvariants_finiteHasse,
      QuadraticForm.finiteHasse_eq_localHasse_baseChange]
  rw [GlobalFormInvariants.cliffordInvariantAtFinitePlace_def,
    hs, ← quaternionSubgroupSignEquiv_apply_hasseInvariant, MulEquiv.symm_apply_apply]
  simp only [cliffordInvariant_eq_hasseInvariant_mul, rank_baseChange, rank_globalInvariants,
    GlobalFormInvariants.discrAtFinitePlace_def, discr_globalInvariants, discr_baseChange]

open WittRing

/-- The system of a regular form class matches exactly the family of localizations of its
Witt class, including when the rank is zero. -/
@[simp]
theorem matchesWittClasses_globalInvariants_iff (c : RegularFormClass K) :
    c.globalInvariants.MatchesWittClasses x ↔ globalToLocal K (wittClass c) = x := by
  have hreal (w : {w : InfinitePlace K // w.IsReal}) :
      x.2 w = (globalToLocal K (wittClass c)).2 w ↔
        WittRing.signature (x.2 w) = (c.globalInvariants.realPositiveIndex w : ℤ) -
          c.globalInvariants.realNegativeIndex w := by
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective c
    rw [← equivInt.injective.eq_iff, globalToLocal_apply_snd, ← formClass_presentedForm]
    simp only [equivInt_apply, signature_atRealPlace_wittClass_formClass,
      QuadraticForm.globalInvariants_formClass, QuadraticForm.globalInvariants_realPositiveIndex,
      QuadraticForm.globalInvariants_realNegativeIndex]
  rw [GlobalFormInvariants.matchesWittClasses_iff, eq_comm, Prod.ext_iff, funext_iff, funext_iff]
  simp only [hreal, eq_iff_dimMod2_eq_and_signedDiscr_eq_and_cliffordInvariant_eq,
    forall_and, and_assoc]
  simp [← signedDiscr_eq_sign_add_discr]

end RegularFormClass

namespace WittRing

/-- **Image of the global-to-local map of Witt rings.** A family of local Witt classes is
global exactly when its finite Witt invariants and real signatures match an admissible system
of invariants of a quadratic form. -/
theorem mem_range_globalToLocal_iff :
    x ∈ Set.range (globalToLocal K) ↔
      ∃ I : GlobalFormInvariants K, I.IsAdmissible ∧ I.MatchesWittClasses x := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨c, rfl⟩ := wittClass_surjective y
    -- Stabilize so that the system is admissible even when the representative has rank zero.
    refine ⟨(hyperbolicClass K + c).globalInvariants, ?_, ?_⟩
    · simp [RegularFormClass.rank_add, rank_hyperbolicClass]
      omega
    · simp
  · rintro ⟨I, hI, hx⟩
    obtain ⟨c, _, rfl⟩ := I.isAdmissible_iff_exists_regularFormClass.mp hI
    exact ⟨wittClass c, c.matchesWittClasses_globalInvariants_iff.mp hx⟩

end WittRing

end TauCeti
