/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalInvariant
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Period

/-!
# Splitting Brauer classes over number fields

Let `L/K` be an extension of number fields. By the Hasse principle, a Brauer class of `K` splits
over `L` exactly when all local invariants of its image over `L` vanish. The invariant at a finite
place of `L` is the local degree times the invariant at the place of `K` below it. At a real place
of `L`, the invariant is zero exactly when the invariant at the place of `K` below it is zero. This
gives a criterion in terms of the local invariants over `K`.

## Main results

* `TauCeti.ClassFieldTheory.brBaseChange_eq_zero_iff_local`: the splitting criterion for a Brauer
  class.
* `TauCeti.ClassFieldTheory.isSplittingField_iff_local`: the splitting criterion for a central
  simple algebra.
* `TauCeti.ClassFieldTheory.brBaseChange_eq_zero_of_dvd_finrank_adicCompletion`: an extension splits
  a Brauer class killed by `n` if its local degrees above the support of the class are multiples
  of `n` and the archimedean invariants over the extension vanish.
* `brBaseChange_eq_zero_of_dvd_finrank_adicCompletion_of_even_imp_isTotallyComplex`:
  an extension splits a Brauer class killed by `n` if its local degrees above the support are
  multiples of `n` and it is totally complex when `n` is even.

## References

* M. Kneser, *Lectures on Galois Cohomology of Classical Groups*, §5.4.
* J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  Chapter VIII, Theorem 4.2, and Chapter VII, Theorem 7.1.
-/

public section

open IsDedekindDomain NumberField
open scoped AdicCompletionExtension

namespace TauCeti.ClassFieldTheory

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

/-- **The local splitting criterion for a central simple algebra.** An extension `L/K` of number
fields splits a central simple algebra `C` over `K` if and only if its local degrees kill the finite
invariants of `C`, and the invariants of `C` below the real places of `L` vanish. -/
theorem isSplittingField_iff_local (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (C : CSA.{0, 0} K) :
    Algebra.IsSplittingField K C L ↔
      (∀ w : HeightOneSpectrum (𝓞 L),
        Module.finrank ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion L) •
          finiteInvAt K (w.under (𝓞 K)) (brauerGroupEquivBr K (.ofMul (BrauerGroup.mk C))) = 0) ∧
      (∀ w : InfinitePlace L, w.IsReal → infiniteInvAt K (w.comap (algebraMap K L))
        (brauerGroupEquivBr K (.ofMul (BrauerGroup.mk C))) = 0) := by
  rw [← brBaseChange_brauerGroupEquivBr_mk_eq_zero_iff, brBaseChange_eq_zero_iff_local]

/-- An extension splits a class killed by `n` if its local degrees above the finite support
are multiples of `n` and the extended class has trivial archimedean invariants. -/
theorem brBaseChange_eq_zero_of_dvd_finrank_adicCompletion (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    {n : ℕ} {x : Br K} (hx : n • x = 0)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) ∈ brauerSupport K x →
      n ∣ Module.finrank ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion L))
    (hinf : ∀ w, infiniteInvAt L w (brBaseChange K L x) = 0) : brBaseChange K L x = 0 := by
  refine (brBaseChange_eq_zero_iff_local K L x).2 ⟨fun w ↦ ?_, fun w hw ↦
    (infiniteInvAt_brBaseChange_eq_zero_iff K L hw x).1 (hinf w)⟩
  by_cases hv : w.under (𝓞 K) ∈ brauerSupport K x
  · obtain ⟨k, hk⟩ := hloc w hv
    rw [hk, mul_comm, mul_smul, ← map_nsmul, hx, map_zero, smul_zero]
  · rw [finiteInvAt_eq_zero_of_notMem_brauerSupport K hv, smul_zero]

/-- An extension splits a class killed by `n` if its local degrees above the finite support
are multiples of `n` and it is totally complex in the case that `n` is even. For odd `n` the
archimedean invariants vanish, because they are killed by `2`. -/
theorem brBaseChange_eq_zero_of_dvd_finrank_adicCompletion_of_even_imp_isTotallyComplex
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {n : ℕ} {x : Br K} (hx : n • x = 0)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) ∈ brauerSupport K x →
      n ∣ Module.finrank ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion L))
    (hcomplex : Even n → IsTotallyComplex L) : brBaseChange K L x = 0 := by
  refine brBaseChange_eq_zero_of_dvd_finrank_adicCompletion K L hx hloc fun w ↦ ?_
  rcases Nat.even_or_odd n with heven | hodd
  · have := hcomplex heven
    exact infiniteInvAt_eq_zero_of_isComplex L w (IsTotallyComplex.isComplex w) _
  · -- The invariant at `w` is killed by the coprime integers `n` and `2`.
    have h2 := AddSubgroup.torsionBy.nsmul_iff.1
      (infiniteInvAt_mem_torsionBy_two L w (brBaseChange K L x))
    have hn : n • infiniteInvAt L w (brBaseChange K L x) = 0 := by
      rw [← map_nsmul, ← map_nsmul, hx, map_zero, map_zero]
    exact (nsmul_eq_zero_iff_of_coprime hodd.coprime_two_right).mp ⟨hn, h2⟩

end TauCeti.ClassFieldTheory
