/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Kernel
import Mathlib.RingTheory.Ideal.Int
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Completion
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension

/-!
# Congruence kernels over completed rings of integers

Let `R` be a Dedekind domain with fraction field `K` and `w` a height one prime of `R`. The
principal congruence subgroup `1 + ϖ M_n(𝒪_w)` of `GL_n(𝒪_w)`, for the completed ring of integers
`𝒪_w`, is the kernel of reduction to the residue field.

Serre's congruence-kernel lemma gives torsion-freeness of the kernel of reduction on `GL`
at an odd unramified place of a number field: the rational prime generates the maximal ideal
of the completed ring of integers.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.localCongruenceSubgroup K w ι`: the principal congruence
  subgroup of `GL ι 𝒪_w`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.isMulTorsionFree_ker_map_residue`: the principal congruence
  subgroup is torsion-free at an odd unramified place.
-/

public section

open IsLocalRing Matrix NumberField

namespace IsDedekindDomain.HeightOneSpectrum

/-- The principal congruence subgroup `1 + ϖ M_n(𝒪_w)` of `GL ι 𝒪_w` at a height one prime `w` of a
Dedekind domain with fraction field `K`, for an index type `ι` with `n` elements. -/
noncomputable abbrev localCongruenceSubgroup {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (w : HeightOneSpectrum R)
    (ι : Type*) [Fintype ι] [DecidableEq ι] : Subgroup (GL ι (w.adicCompletionIntegers K)) :=
  (GeneralLinearGroup.map (n := ι) (residue (w.adicCompletionIntegers K))).ker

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
      WithZero.exp (-(1 : ℤ)) := by
    simpa only [map_natCast, hw, Nat.cast_one] using
      w.valued_natCast_eq_exp_neg_ramificationIdx (K := E) (Nat.cast_ne_zero.mpr hprime.ne_zero)
  have hr : maximalIdeal R = Ideal.span {(p : R)} :=
    ((w.span_singleton_eq_maximalIdeal_pow (e := 1) hval).trans (pow_one _)).symm
  let : IsHausdorff (Ideal.span {(p : R)}) R :=
    hr ▸ inferInstanceAs (IsHausdorff (maximalIdeal R) R)
  exact GeneralLinearGroup.isMulTorsionFree_ker_map (k := 1) hprime
    (by simpa only [pow_one] using hprime.odd_iff.mp hp)
    (.of_ne_zero (Nat.cast_ne_zero.mpr hprime.ne_zero)) inferInstance (residue R)
    (by rw [pow_one, ker_residue, hr])

end IsDedekindDomain.HeightOneSpectrum
