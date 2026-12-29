/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Norm.Cyclic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Real

/-!
# Odd cohomology of the real norm-one torus

In the first split coordinate of the norm-one torus of ℂ/ℝ, complex conjugation acts
by conjugate inversion. Thus its first Galois cohomology is the degree-one case of
the odd cohomology of `Complex.conjAe.unitsInvRep`.

The norm quotient identifies this cohomology with the cohomological Brauer group `Br ℝ`.
The class of each real unit maps to the cyclic class of the same unit under `realClass`.
Thus sign distinguishes the two cohomology classes in every odd degree.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

variable (i : ℕ) (hi : Odd i)

/-- Odd cohomology of the real norm-one torus, identified with the real Brauer group
through the common quotient of real units by complex norms. -/
def realNormOneBrauerEquiv :
    groupCohomology Complex.conjAe.unitsInvRep i ≃+ Br ℝ :=
  (Complex.conjAe.unitsInvH2Equiv conjAe_ne_one i hi).trans realBrEquivRelative.symm

/-- The comparison preserves the real unit representing a class. -/
@[simp]
theorem realNormOneBrauerEquiv_unitsInvClass (a : ℝˣ) :
    realNormOneBrauerEquiv i hi (Complex.conjAe.unitsInvClass i hi (Additive.ofMul a)) =
      realClass (Additive.ofMul a) := by
  apply realBrEquivRelative.injective
  rw [realBrEquivRelative_realClass, realNormOneBrauerEquiv,
    AddEquiv.trans_apply, AddEquiv.apply_symm_apply, AlgEquiv.unitsInvH2Equiv_unitsInvClass]

/-- The sign classification of odd cohomology, in particular of H¹(ℝ, U(1)). -/
def realNormOneSignEquiv :
    groupCohomology Complex.conjAe.unitsInvRep i ≃+ ZMod 2 :=
  (realNormOneBrauerEquiv i hi).trans realInvEquiv

/-- Positive units give the trivial class and negative units give the other class. -/
@[simp]
theorem realNormOneSignEquiv_unitsInvClass (a : ℝˣ) :
    realNormOneSignEquiv i hi (Complex.conjAe.unitsInvClass i hi (Additive.ofMul a)) =
      if 0 < (a : ℝ) then 0 else 1 := by
  rw [realNormOneSignEquiv, AddEquiv.trans_apply, realNormOneBrauerEquiv_unitsInvClass,
    realInvEquiv_realClass]

end TauCeti.ClassFieldTheory
