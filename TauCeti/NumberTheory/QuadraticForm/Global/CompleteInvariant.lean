/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.FormInvariants
import TauCeti.NumberTheory.QuadraticForm.Global.Isometry
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
import TauCeti.NumberTheory.QuadraticForm.Global.Realization.Basic

/-!
# The system of local invariants is a complete invariant

Let `K` be a number field. A regular quadratic form `Q` over `K` on a finite-dimensional space
has a system of local invariants `Q.globalInvariants hQ`: its rank, its plain discriminant, its
Hasse sign at every finite place and its positive index at every real place. This file proves
that two regular forms are isometric exactly when their systems are equal. The statement holds
in rank zero too.

Equal systems give isometry at every finite and every real place
(`QuadraticForm.LocallyEquivalent.of_globalInvariants_eq`), and the Hasse–Minkowski theorem for
isometry (`QuadraticForm.LocallyEquivalent.equivalent`) then gives an isometry over `K`.

The system of a form depends only on its isometry class, so it descends to the classes
`TauCeti.RegularFormClass K`. With the realization of admissible systems
(`GlobalFormInvariants.IsAdmissible.exists_globalForm`) and the product formula, this gives a
bijection from the classes of rank at least `1` onto the admissible systems. In rank zero the
zero class is the only class (`TauCeti.RegularFormClass.rank_eq_zero_iff`), and its system is
not admissible.

## Main definitions

* `TauCeti.RegularFormClass.globalInvariants`: the system of local invariants of a class of
  regular forms.
* `TauCeti.RegularFormClass.globalInvariantsEquiv`: the bijection from the classes of rank at
  least `1` onto the admissible systems.

## Main statements

* `QuadraticForm.equivalent_of_globalInvariants_eq`: regular forms with the same system are
  isometric.
* `QuadraticForm.equivalent_iff_globalInvariants_eq`: two regular forms are isometric exactly
  when their systems are equal.
* `TauCeti.RegularFormClass.globalInvariants_injective`,
  `TauCeti.RegularFormClass.globalInvariants_inj`: a class is determined by its system.
* `TauCeti.RegularFormClass.isAdmissible_globalInvariants_iff`: the system of a class is
  admissible exactly when the rank is at least `1`.
* `GlobalFormInvariants.isAdmissible_iff_exists_regularFormClass`: a system is admissible exactly
  when it is the system of a class of rank at least `1`.
* `QuadraticForm.globalInvariants_formClass`, `TauCeti.RegularFormClass.rank_globalInvariants`,
  `TauCeti.RegularFormClass.discr_globalInvariants`: the system of the class of a form is the
  system of the form, and it has the rank and the discriminant of the class.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer (1963), 66:5 for the
  classification and 72:1 for the realization.
* J. S. Milne, *Class Field Theory*, course notes, version 4.03 (2020), Chapter VIII,
  Theorem 6.3, p. 252, for the passage from local to global isometry.
-/

public section

open TauCeti
open TauCeti.NumberField.QuadraticForm (GlobalFormInvariants)

universe u v w

namespace QuadraticForm

variable {K : Type u} [Field K] [NumberField K]
variable {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {W : Type w} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- **Uniqueness.** Two regular quadratic forms over a number field with the same system of local
invariants are isometric. -/
theorem equivalent_of_globalInvariants_eq {Q : _root_.QuadraticForm K V}
    {R : _root_.QuadraticForm K W} {hQ : Q.Nondegenerate} {hR : R.Nondegenerate}
    (h : Q.globalInvariants hQ = R.globalInvariants hR) : Q.Equivalent R :=
  (LocallyEquivalent.of_globalInvariants_eq h).equivalent hQ

/-- **The complete invariant theorem** (O'Meara 66:5). Two regular quadratic forms over a number
field are isometric exactly when they have the same rank, global discriminant, finite Hasse signs
and real positive indices. -/
theorem equivalent_iff_globalInvariants_eq {Q : _root_.QuadraticForm K V}
    {R : _root_.QuadraticForm K W} (hQ : Q.Nondegenerate) (hR : R.Nondegenerate) :
    Q.Equivalent R ↔ Q.globalInvariants hQ = R.globalInvariants hR :=
  ⟨fun h => h.globalInvariants_eq hQ hR, equivalent_of_globalInvariants_eq⟩

end QuadraticForm

namespace TauCeti.RegularFormClass

variable {K : Type u} [Field K] [NumberField K]

/-- The system of local invariants of a class of regular forms over a number field: the system
`QuadraticForm.globalInvariants` of any form in the class. -/
noncomputable def globalInvariants (x : RegularFormClass K) : GlobalFormInvariants K :=
  letI : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  Quotient.lift (fun p => (presentedForm p).globalInvariants (nondegenerate_presentedForm p))
    (fun _ _ h => (regularFormSetoid_iff.mp h).globalInvariants_eq _ _) x

/-- The system of the class of a presentation is the system of the presented form. -/
@[simp]
theorem globalInvariants_mk (p : RegularFormPresentation K) :
    letI : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    globalInvariants (Quotient.mk (regularFormSetoid K) p) =
      (presentedForm p).globalInvariants (nondegenerate_presentedForm p) :=
  (rfl)

/-- The system of the class of a regular form is the system of the form. -/
@[simp]
theorem _root_.QuadraticForm.globalInvariants_formClass [Invertible (2 : K)] {V : Type v}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (Q : _root_.QuadraticForm K V)
    (hQ : Q.Nondegenerate) : (formClass Q hQ).globalInvariants = Q.globalInvariants hQ := by
  obtain ⟨p, hp⟩ := exists_presentedForm_equivalent Q hQ
  rw [formClass_mk Q hQ p hp, globalInvariants_mk]
  exact (hp.globalInvariants_eq hQ _).symm

/-- The rank of the system of a class is the rank of the class. -/
@[simp]
theorem rank_globalInvariants (x : RegularFormClass K) : x.globalInvariants.rank = x.rank := by
  induction x using Quotient.ind with
  | _ p =>
    rw [globalInvariants_mk, _root_.QuadraticForm.globalInvariants_rank, rank_mk,
      Module.finrank_fin_fun]

/-- The discriminant of the system of a class is the discriminant of the class. -/
@[simp]
theorem discr_globalInvariants [Invertible (2 : K)] (x : RegularFormClass K) :
    x.globalInvariants.discr = x.discr := by
  obtain rfl : ‹Invertible (2 : K)› = invertibleOfNonzero two_ne_zero := Subsingleton.elim _ _
  induction x using Quotient.ind with
  | _ p =>
    rw [globalInvariants_mk, _root_.QuadraticForm.globalInvariants_discr, formClass_presentedForm]

/-- **Classification of classes.** A class of regular forms over a number field is determined by
its system of local invariants. -/
theorem globalInvariants_injective : Function.Injective (globalInvariants (K := K)) := by
  refine fun x y => Quotient.inductionOn₂ x y fun p q h => ?_
  rw [globalInvariants_mk, globalInvariants_mk] at h
  exact mk_eq_mk_iff.mpr (_root_.QuadraticForm.equivalent_of_globalInvariants_eq h)

/-- Two classes of regular forms over a number field are equal exactly when their systems of
local invariants are. -/
@[simp]
theorem globalInvariants_inj {x y : RegularFormClass K} :
    x.globalInvariants = y.globalInvariants ↔ x = y :=
  globalInvariants_injective.eq_iff

/-- The system of a class is admissible exactly when the rank of the class is at least `1`. -/
@[simp]
theorem isAdmissible_globalInvariants_iff (x : RegularFormClass K) :
    x.globalInvariants.IsAdmissible ↔ 1 ≤ x.rank := by
  refine ⟨fun h => by simpa using h.one_le_rank, fun h => ?_⟩
  induction x using Quotient.ind with
  | _ p =>
    rw [globalInvariants_mk]
    exact (presentedForm p).isAdmissible_globalInvariants _ (by simpa using h)

end TauCeti.RegularFormClass

namespace TauCeti.NumberField.QuadraticForm.GlobalFormInvariants

variable {K : Type u} [Field K] [NumberField K]

/-- **Realization by classes.** A system of local invariants over a number field is admissible
exactly when it is the system of a class of regular forms of rank at least `1`. -/
theorem isAdmissible_iff_exists_regularFormClass (I : GlobalFormInvariants K) :
    I.IsAdmissible ↔ ∃ x : RegularFormClass K, 1 ≤ x.rank ∧ x.globalInvariants = I := by
  refine ⟨fun hI => ?_, fun ⟨x, hx, hxI⟩ => ?_⟩
  · let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    obtain ⟨Q, hQ, hQI⟩ := hI.exists_globalForm
    refine ⟨formClass Q hQ, by simpa using hI.one_le_rank, ?_⟩
    rw [_root_.QuadraticForm.globalInvariants_formClass, hQI]
  · rw [← hxI]
    exact (RegularFormClass.isAdmissible_globalInvariants_iff x).mpr hx

end TauCeti.NumberField.QuadraticForm.GlobalFormInvariants

namespace TauCeti.RegularFormClass

variable {K : Type u} [Field K] [NumberField K]

/-- **The classification of regular forms over a number field, as an equivalence.** Taking the
system of local invariants is a bijection from the classes of regular forms of rank at least `1`
onto the admissible systems. -/
noncomputable def globalInvariantsEquiv :
    {x : RegularFormClass K // 1 ≤ x.rank} ≃ {I : GlobalFormInvariants K // I.IsAdmissible} :=
  Equiv.ofBijective
    (fun x => ⟨x.val.globalInvariants, (isAdmissible_globalInvariants_iff x.val).mpr x.property⟩)
    ⟨fun _ _ h => Subtype.ext (globalInvariants_injective (Subtype.mk.inj h)), fun I => by
      obtain ⟨x, hx, hxI⟩ :=
        (GlobalFormInvariants.isAdmissible_iff_exists_regularFormClass I.val).mp I.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxI⟩⟩

/-- `globalInvariantsEquiv` sends a class to its system of local invariants. -/
@[simp]
theorem coe_globalInvariantsEquiv_apply (x : {x : RegularFormClass K // 1 ≤ x.rank}) :
    (globalInvariantsEquiv x : GlobalFormInvariants K) = x.val.globalInvariants :=
  (rfl)

/-- The realization map: the class `globalInvariantsEquiv.symm I` has the system `I`. -/
@[simp]
theorem globalInvariants_globalInvariantsEquiv_symm_apply
    (I : {I : GlobalFormInvariants K // I.IsAdmissible}) :
    (globalInvariantsEquiv.symm I : RegularFormClass K).globalInvariants = I := by
  rw [← coe_globalInvariantsEquiv_apply, Equiv.apply_symm_apply]

end TauCeti.RegularFormClass
