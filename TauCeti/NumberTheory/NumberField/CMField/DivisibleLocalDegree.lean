/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree
import TauCeti.NumberTheory.NumberField.CMField.Extension
import TauCeti.NumberTheory.NumberField.Cyclotomic.LocalDegree

/-!
# CM extensions with divisible local degrees

Let `K` be a totally real or CM number field, `n` a positive integer and `S` a finite set of
finite places of `K`. There is a CM number field `L` over `K` whose local degrees at all places
above `S` are divisible by `n`. The construction takes a cyclotomic extension of `K`; the
statement does not record this, and
`IsCyclotomicExtension.exists_forall_dvd_finrank_adicCompletion` is the version for cyclotomic
extensions. This clears the denominators of prescribed slopes: since
`[L_w : ℚ_p] = e(w ∣ p) f(w ∣ p)`, if `n * λ` is an integer, then so is `[L_w : ℚ_p] * λ`.

## Main results

* `TauCeti.NumberField.exists_isCMField_forall_dvd_finrank_adicCompletion`: the extension `L / K`.

## References

* J. S. Milne, *Class Field Theory*, Chapter VII, Lemma 7.3.
-/

public section

universe u

open IsDedekindDomain NumberField
open scoped AdicCompletionExtension

namespace TauCeti.NumberField

/-- Let `K` be a totally real or CM number field, `n ≠ 0` and `S` a finite set of finite places
of `K`. There is a CM number field `L` over `K` such that, for every place `w` of `L` above a place
`v` in `S`, the integer `n` divides both the local degree `[L_w : K_v]` and the product
`e(w ∣ p) f(w ∣ p)` of the absolute ramification index and residue degree. -/
theorem exists_isCMField_forall_dvd_finrank_adicCompletion (K : Type u) [Field K]
    [NumberField K] (hK : IsTotallyReal K ∨ IsCMField K) {n : ℕ} (hn : n ≠ 0)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L), IsCMField L ∧
      ∀ v ∈ S, ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal],
        n ∣ Module.finrank (v.adicCompletion K) (w.adicCompletion L) ∧
          n ∣ w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ := by
  obtain ⟨m, hm, h⟩ :=
    IsCyclotomicExtension.exists_forall_dvd_finrank_adicCompletion.{u} hn S
  -- The factor `3` makes the level larger than `2`, so that `L` has no real place.
  have : NeZero (3 * m) := ⟨by omega⟩
  let L := CyclotomicField (3 * m) K
  have hL : NumberField L := IsCyclotomicExtension.numberField {3 * m} K L
  have : IsTotallyComplex L :=
    nrRealPlaces_eq_zero_iff.mp <| InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
      (by omega : 2 < 3 * m) (IsCyclotomicExtension.zeta_spec (3 * m) K L)
  refine ⟨L, inferInstance, hL, inferInstance,
    (isTotallyReal_or_isCMField_of_isCyclotomicExtension {3 * m} K L
      hK).resolve_left IsTotallyComplex.not_isTotallyReal, fun v hv w _ ↦ ?_⟩
  have hdvd := h (3 * m) (NeZero.ne _) (dvd_mul_left _ _) L v hv w
  refine ⟨hdvd, ?_⟩
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  rw [HeightOneSpectrum.finrank_adicCompletion] at hdvd
  rw [Ideal.ramificationIdx_tower v.asIdeal w.asIdeal, Ideal.inertiaDeg_tower v.asIdeal w.asIdeal,
    mul_mul_mul_comm]
  exact hdvd.mul_left _

end TauCeti.NumberField
