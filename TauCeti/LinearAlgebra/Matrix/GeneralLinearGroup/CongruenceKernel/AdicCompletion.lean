/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CongruenceKernel
import Mathlib.RingTheory.Ideal.Int
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension

/-!
# Congruence kernels over completed rings of integers

Serre's congruence-kernel lemma gives torsion-freeness of the kernel of reduction on `GL`
at an odd unramified place of a number field: the rational prime generates the maximal ideal
of the completed ring of integers.
-/

public section

open IsLocalRing Matrix NumberField

namespace IsDedekindDomain.HeightOneSpectrum

/-- At a place `w` above an odd rational prime `p` with ramification index one, the kernel of
reduction from the general linear group over the completed ring of integers to the general
linear group over its residue field is torsion-free. -/
theorem isMulTorsionFree_ker_map_residue {E : Type*} [Field E] [NumberField E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (w : HeightOneSpectrum (𝓞 E)) {p : ℕ}
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hp : Odd p)
    (hw : w.asIdeal.ramificationIdx ℤ = 1) :
    IsMulTorsionFree
      (GeneralLinearGroup.map (n := ι) (residue (w.adicCompletionIntegers E))).ker := by
  let R := w.adicCompletionIntegers E
  have : NeZero w.asIdeal := ⟨w.ne_bot⟩
  have hprime : p.Prime := by
    simpa [← w.asIdeal.over_def (Ideal.span {(p : ℤ)})] using Nat.absNorm_under_prime w.asIdeal
  have hval : Valued.v (algebraMap R (w.adicCompletion E) (p : R)) =
      WithZero.exp (-(1 : ℤ)) := calc
    _ = w.valuation E (p : 𝓞 E) := by
      simpa only [map_natCast] using w.valuedAdicCompletion_eq_valuation (K := E) (p : 𝓞 E)
    _ = w.intValuation (p : 𝓞 E) := w.valuation_of_algebraMap (K := E) _
    _ = _ := by
      simpa only [hw, Nat.cast_one] using w.intValuation_natCast_eq_exp_neg_ramificationIdx (p := p)
  have hr : maximalIdeal R = Ideal.span {(p : R)} :=
    ((w.span_singleton_eq_maximalIdeal_pow (e := 1) hval).trans (pow_one _)).symm
  let : IsHausdorff (Ideal.span {(p : R)}) R :=
    hr ▸ inferInstanceAs (IsHausdorff (maximalIdeal R) R)
  exact GeneralLinearGroup.isMulTorsionFree_ker_map (k := 1) hprime
    (by simpa only [pow_one] using hprime.odd_iff.mp hp)
    (.of_ne_zero (Nat.cast_ne_zero.mpr hprime.ne_zero)) inferInstance (residue R)
    (by rw [pow_one, ker_residue, hr])

end IsDedekindDomain.HeightOneSpectrum
