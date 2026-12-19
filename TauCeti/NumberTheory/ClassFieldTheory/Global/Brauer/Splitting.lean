/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalInvariant
import Mathlib.NumberTheory.NumberField.Completion.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Period
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Splitting Brauer classes over number fields

Let `L/K` be an extension of number fields. By the Hasse principle, a Brauer class of `K` splits
over `L` exactly when all local invariants of its image over `L` vanish. The invariant at a finite
place of `L` is the local degree times the invariant at the place of `K` below it. At a real place
of `L`, the invariant is zero exactly when the invariant at the place of `K` below it is zero. This
gives a criterion in terms of the local invariants over `K`.

In particular let `n • b = 0`. If the local degrees of `L/K` above the finite support of `b` are
divisible by `n`, and the places of `L` above its infinite support are complex, then `L` splits `b`.
For the class `b` of a central division algebra of degree `n` and a cyclic `L/K` of degree `n` with
these local degrees, this is the step which makes `L` a maximal subfield.

## Main results

* `TauCeti.ClassFieldTheory.infiniteInvAt_brBaseChange_eq_zero_iff`: the comparison of the
  invariants at a real place of `L` and at the place of `K` below it.
* `TauCeti.ClassFieldTheory.brBaseChange_eq_zero_iff_local`: the global splitting criterion.
* `TauCeti.ClassFieldTheory.brBaseChange_eq_zero_of_forall_dvd_finrank`: an extension with large
  local degrees above the support of a torsion class splits it.

## References

* J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  Chapter VIII, Theorem 4.2, and Chapter VII, Theorem 7.1.
-/

public section

open IsDedekindDomain NumberField
open scoped AdicCompletionExtension

namespace TauCeti.ClassFieldTheory

section Infinite

variable (K L : Type) [Field K] [Field L] [Algebra K L]

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

/-- If the invariant of a Brauer class at the place of `K` below `w` is zero, then the invariant of
its image over `L` at `w` is zero. -/
theorem infiniteInvAt_brBaseChange_eq_zero (w : InfinitePlace L) {b : Br K}
    (hb : infiniteInvAt K (w.comap (algebraMap K L)) b = 0) :
    infiniteInvAt L w (brBaseChange K L b) = 0 := by
  rw [infiniteInvAt_eq_zero_iff, brBaseChange_brBaseChange,
    ← brBaseChange_brBaseChange K (w.comap (algebraMap K L)).Completion,
    (infiniteInvAt_eq_zero_iff K _ b).1 hb, map_zero]

/-- At a real place `w` of `L`, the invariant of the image over `L` of a Brauer class of `K` is zero
exactly when its invariant at the place of `K` below `w` is zero. -/
theorem infiniteInvAt_brBaseChange_eq_zero_iff {w : InfinitePlace L} (hw : w.IsReal) (b : Br K) :
    infiniteInvAt L w (brBaseChange K L b) = 0 ↔
      infiniteInvAt K (w.comap (algebraMap K L)) b = 0 := by
  refine ⟨fun h ↦ ?_, infiniteInvAt_brBaseChange_eq_zero K L w⟩
  rw [infiniteInvAt_eq_zero_iff, brBaseChange_brBaseChange] at h
  -- A real place is unramified, so the two completions are isomorphic over `K`.
  have hun : w.IsUnramified K := by
    by_contra hr
    exact InfinitePlace.not_isComplex_iff_isReal.2 hw (InfinitePlace.not_isUnramified_iff.1 hr).1
  let e : (w.comap (algebraMap K L)).Completion ≃ₐ[(w.comap (algebraMap K L)).Completion]
      w.Completion :=
    .ofBijective (Algebra.ofId _ _) <| Algebra.finrank_eq_one_iff_bijective_algebraMap.1 <|
      InfinitePlace.IsUnramified.finrank_eq_one (w.comap (algebraMap K L)) hun
  rw [infiniteInvAt_eq_zero_iff]
  exact brBaseChange_eq_zero_of_algHom (e.symm.restrictScalars K).toAlgHom h

end Infinite

/-- For an extension `L/K` of number fields, a Brauer class splits over `L` if and only if
its finite invariants are killed by the local degrees and its invariants below real places of
`L` vanish. -/
theorem brBaseChange_eq_zero_iff_local (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (b : Br K) :
    brBaseChange K L b = 0 ↔
      (∀ w : HeightOneSpectrum (𝓞 L),
        Module.finrank ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion L) •
          finiteInvAt K (w.under (𝓞 K)) b = 0) ∧
      (∀ w : InfinitePlace L, w.IsReal → infiniteInvAt K (w.comap (algebraMap K L)) b = 0) := by
  rw [← one_nsmul (brBaseChange K L b), nsmul_eq_zero_iff_forall_finiteInvAt_infiniteInvAt]
  simp only [one_nsmul]
  refine and_congr (forall_congr' fun w ↦ ?_) (forall_congr' fun w ↦ ?_)
  · rw [finiteInvAt_brBaseChange K L (w.under (𝓞 K)) w]
  · rcases w.isReal_or_isComplex with hw | hw
    · simp only [infiniteInvAt_brBaseChange_eq_zero_iff K L hw, hw, true_imp_iff]
    · simp only [infiniteInvAt_eq_zero_of_isComplex L w hw, true_iff]
      exact fun h ↦ absurd h (InfinitePlace.not_isReal_iff_isComplex.2 hw)

/-- Let `b` be a Brauer class of a number field `K` with `n • b = 0`. An extension `L/K` splits `b`
if `n` divides its local degree at each finite place above the support of `b`, and each infinite
place of `L` above the support of `b` is complex. -/
theorem brBaseChange_eq_zero_of_forall_dvd_finrank {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {b : Br K} {n : ℕ} (hn : n • b = 0)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 L), finiteInvAt K (w.under (𝓞 K)) b ≠ 0 →
      n ∣ Module.finrank ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion L))
    (hinf : ∀ w : InfinitePlace L, infiniteInvAt K (w.comap (algebraMap K L)) b ≠ 0 →
      w.IsComplex) :
    brBaseChange K L b = 0 := by
  refine (brBaseChange_eq_zero_iff_local K L b).2 ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
  · by_cases hb : finiteInvAt K (w.under (𝓞 K)) b = 0
    · rw [hb, smul_zero]
    · obtain ⟨k, hk⟩ := hfin w hb
      rw [hk, mul_comm, mul_smul, ← map_nsmul, hn, map_zero, smul_zero]
  · by_contra hb
    exact InfinitePlace.not_isReal_iff_isComplex.2 (hinf w hb) hw

end TauCeti.ClassFieldTheory
