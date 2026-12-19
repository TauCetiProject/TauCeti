/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula

/-!
# Splitting Brauer classes over number fields

A Brauer class splits over an extension of number fields precisely when its finite invariants
are killed by the local degrees and its invariants below real places of the extension vanish.

## Main results

* `TauCeti.ClassFieldTheory.brBaseChange_eq_zero_iff_local`: the global splitting criterion.

## References

* J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  Chapter VIII, Theorem 4.2, and Chapter VII, Theorem 7.1.
-/

public section

open IsDedekindDomain NumberField
open scoped AdicCompletionExtension

namespace TauCeti.ClassFieldTheory

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver in
/-- For an extension `L/K` of number fields, a Brauer class splits over `L` if and only if
its finite invariants are killed by the local degrees and its invariants below real places of
`L` vanish. -/
theorem brBaseChange_eq_zero_iff_local (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (b : Br K) :
    brBaseChange K L b = 0 ↔
      (∀ U : HeightOneSpectrum (𝓞 L),
        Module.finrank ((U.under (𝓞 K)).adicCompletion K) (U.adicCompletion L) •
          finiteInvAt K (U.under (𝓞 K)) b = 0) ∧
      (∀ U : InfinitePlace L, U.IsReal → infiniteInvAt K (U.comap (algebraMap K L)) b = 0) := by
  have hscal : ∀ U : InfinitePlace L, IsScalarTower K L U.Completion := fun U =>
    IsScalarTower.of_algebraMap_eq fun c => by
      simp [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply]
  constructor
  · intro hb
    constructor
    · intro U
      have h0 : brBaseChange ((U.under (𝓞 K)).adicCompletion K) (U.adicCompletion L)
          (brBaseChange K ((U.under (𝓞 K)).adicCompletion K) b) = 0 := by
        rw [brBaseChange_brBaseChange K ((U.under (𝓞 K)).adicCompletion K) (U.adicCompletion L),
          ← brBaseChange_brBaseChange K L (U.adicCompletion L), hb, map_zero]
      rw [finiteInvAt_apply, ← invMap_brRes _ (U.adicCompletion L) IsSepClosed.lift,
        ← brBaseChange_eq_brRes, h0, map_zero]
    · intro U hU
      have : U.LiesOver (U.comap (algebraMap K L)) := ⟨AbsoluteValue.ext fun _ => rfl⟩
      have hsc := hscal U
      have h0 : brBaseChange K U.Completion b = 0 := by
        rw [← brBaseChange_brBaseChange K L U.Completion, hb, map_zero]
      have hun : U.IsUnramified K := by
        by_contra h
        exact (InfinitePlace.not_isComplex_iff_isReal.2 hU)
          (InfinitePlace.not_isUnramified_iff.1 h).1
      have h1 := NumberField.InfinitePlace.IsUnramified.finrank_eq_one
        (U.comap (algebraMap K L)) hun
      let e : (U.comap (algebraMap K L)).Completion ≃ₐ[(U.comap (algebraMap K L)).Completion]
          U.Completion :=
        AlgEquiv.ofBijective (Algebra.ofId _ _)
          (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h1)
      rw [infiniteInvAt_eq_zero_iff]
      exact brBaseChange_eq_zero_of_algHom ((e.symm.restrictScalars K).toAlgHom) h0
  · rintro ⟨hfin, hinf⟩
    apply brLocalization_injective L
    rw [map_zero]
    refine Prod.ext (DFinsupp.ext fun U => ?_) (funext fun U => ?_)
    · simp only [brLocalization_fst_apply, Prod.fst_zero, DFinsupp.zero_apply]
      rw [brBaseChange_brBaseChange K L (U.adicCompletion L),
        ← brBaseChange_brBaseChange K ((U.under (𝓞 K)).adicCompletion K) (U.adicCompletion L)]
      refine brBaseChange_eq_zero_of_dvd_finrank _ _ dvd_rfl _ ?_
      apply (invMap ((U.under (𝓞 K)).adicCompletion K)).injective
      rw [map_nsmul, ← finiteInvAt_apply, hfin U, map_zero]
    · simp only [brLocalization_snd_apply, Prod.snd_zero, Pi.zero_apply]
      rcases U.isReal_or_isComplex with hU | hU
      · have : U.LiesOver (U.comap (algebraMap K L)) := ⟨AbsoluteValue.ext fun _ => rfl⟩
        have hsc := hscal U
        rw [brBaseChange_brBaseChange K L U.Completion,
          ← brBaseChange_brBaseChange K (U.comap (algebraMap K L)).Completion U.Completion,
          (infiniteInvAt_eq_zero_iff K _ b).1 (hinf U hU), map_zero]
      · exact brCompletion_eq_zero_of_isComplex U hU _

end TauCeti.ClassFieldTheory
