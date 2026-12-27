/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.Padics.TensorPrimaryComponent
import TauCeti.Algebra.Group.Primary.Card

/-!
# The p-primary class module of a number field

The p-primary subgroup of the ideal class group, written additively, carries its canonical
p-adic scalar action. Its cardinality is the p-part of the class number. In particular one
can test divisibility of the class number in either this group or its tensor model.

The linear identification from the tensor model to `primaryClassModule p K` is
`TauCeti.AddCommGroup.padicIntTensorEquivPrimaryComponent p (Additive (ClassGroup (𝓞 K)))`.
Its naturality applies to both extension and norm, which are homomorphisms of class groups.

See R. Sharifi, *Iwasawa Theory*, §§1.3 and 2.8.
-/

public section

open NumberField
open scoped TensorProduct

namespace TauCeti

/-- The p-primary class module of `K`, as a subgroup of the additive ideal class group. -/
noncomputable abbrev primaryClassModule (p : ℕ) (K : Type*) [Field K] :=
  AddCommGroup.primaryComponent (Additive (ClassGroup (𝓞 K))) p

variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]

/-- The cardinality of the primary class module is the p-part of the class number. -/
theorem natCard_primaryClassModule :
    Nat.card (primaryClassModule p K) = p ^ (classNumber K).factorization p := by
  rw [primaryClassModule, AddCommGroup.natCard_primaryComponent _ hp.out,
    Nat.card_eq_fintype_card, Fintype.card_additive, classNumber]

/-- The primary class module vanishes precisely when the class number is prime to p. -/
theorem subsingleton_primaryClassModule_iff :
    Subsingleton (primaryClassModule p K) ↔ ¬p ∣ classNumber K := by
  have h := Nat.card_eq_one_iff_unique (α := primaryClassModule p K)
  rw [and_iff_left (inferInstance : Nonempty (primaryClassModule p K)),
    natCard_primaryClassModule, pow_eq_one_iff_right hp.out.ne_one,
    Nat.factorization_eq_zero_iff] at h
  simpa only [hp.out, not_true, false_or, classNumber_ne_zero, or_false] using h.symm

/-- The p-adic class tensor vanishes precisely when the class number is prime to p. -/
theorem subsingleton_classTensor_iff :
    Subsingleton (ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))) ↔ ¬p ∣ classNumber K :=
  (AddCommGroup.padicIntTensorEquivPrimaryComponent p _).toEquiv.subsingleton_congr.trans
    (subsingleton_primaryClassModule_iff p K)

end TauCeti
