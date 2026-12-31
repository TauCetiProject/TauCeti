/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Over
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic
public import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.NumberField.CMField.Inertia
import TauCeti.NumberTheory.NumberField.ComplexConjugation.CMField
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The conjugate of a finite place of a CM field

Complex conjugation `x ↦ conj x` of a CM field `E` permutes its finite places: the conjugate
`conj w` of a finite place `w` (`IsDedekindDomain.HeightOneSpectrum.conjPlace`) is its image under
the isomorphism of rings of integers induced by `complexConj E`, and is the unique finite place
with `|conj x|_{conj w} = |x|_w` for `x ∈ E`. Conjugation of finite places is an involution. The
places `w` with `conj w ≠ w` lie above the places of the maximal real subfield `E⁺` that split in
`E`; at them, conjugation of the adeles of `E` exchanges the completions at `w` and at `conj w`.

## Main declarations

* `IsDedekindDomain.HeightOneSpectrum.conjPlace`: the conjugate of a finite place.
* `IsDedekindDomain.HeightOneSpectrum.valuation_conjPlace`: `|conj x|_{conj w} = |x|_w`.
* `IsDedekindDomain.HeightOneSpectrum.valuation_conjPlace_eq_of_isOfFinOrder`: if `conj γ / γ` is
  a root of unity, `γ` has the same valuation at `w` and at `conj w`.
* `IsDedekindDomain.HeightOneSpectrum.conjPlace_eq_smul`: `conj w` is `complexConj E • w`; so a
  set of places disjoint from its conjugate set contains no conjugate of its places
  (`IsDedekindDomain.HeightOneSpectrum.conjPlace_notMem_of_disjoint`);
  `IsDedekindDomain.HeightOneSpectrum.conjPlace_eq_restrictScalars_smul` is the same with the
  scalars of `complexConj E` restricted to `ℚ`, and
  `IsDedekindDomain.HeightOneSpectrum.conjPlace_eq_complexConjugationAt_smul` is the same, for `E`
  Galois over `ℚ`, with the conjugation `complexConjugationAt ℚ v hv` at any infinite place `v`.
* `IsDedekindDomain.HeightOneSpectrum.valuation_complexConj`: `|conj x|_w = |x|_{conj w}`, and
  `IsDedekindDomain.HeightOneSpectrum.valuation_complexConj_of_conjPlace_eq`: conjugation preserves
  the valuation of a place fixed by conjugation.
* `IsDedekindDomain.HeightOneSpectrum.map_asIdeal_of_conjPlace_eq`: the ideal of a place fixed by
  conjugation is stable under conjugation of the integers.
* `IsDedekindDomain.HeightOneSpectrum.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq`:
  membership in the ideal of a self-conjugate finite place is preserved by complex conjugation.
* `IsDedekindDomain.HeightOneSpectrum.sub_ringOfIntegersComplexConj_mem_of_prime_absNorm`: at a
  self-conjugate place of prime norm, conjugation acts trivially modulo the place.
* `IsDedekindDomain.HeightOneSpectrum.conjPlace_ne_of_prime_absNorm`: if `𝓞 E` contains `i` with
  `i ^ 2 = -1` and `β` with `β + conj β = 1`, every finite place of prime norm is split.
* `TauCeti.NumberField.IsCMField.finite_setOf_sub_ringOfIntegersComplexConj_mem`: for
  `conj y ≠ y`, only finitely many finite places contain `y - conj y`.
* `TauCeti.NumberField.IsCMField.finite_prime_absNorm_and_conjPlace_eq`: only finitely many finite
  places of prime norm are fixed by conjugation.
* `IsDedekindDomain.HeightOneSpectrum.eq_conjPlace_iff`: the conjugate place is the only finite
  place with this property.
* `IsDedekindDomain.HeightOneSpectrum.multiplicity_complexConj_smul` and
  `IsDedekindDomain.HeightOneSpectrum.multiplicity_mul_complexConj_smul`: the multiplicities of a
  finite place in the conjugate `conj I` of an ideal `I` and in `I * conj I`.
* `IsDedekindDomain.HeightOneSpectrum.conjPlace_conjPlace`: conjugation of finite places is an
  involution.
* `IsDedekindDomain.HeightOneSpectrum.preimage_conjPlace_pair`,
  `IsDedekindDomain.HeightOneSpectrum.preimage_conjPlace_compl_pair`: `{w, w.conjPlace}` and its
  complement are stable under `conjPlace`.
* `IsDedekindDomain.HeightOneSpectrum.natCast_mem_asIdeal_conjPlace_iff`: a place and its
  conjugate lie over the same rational prime; so the places containing a natural number
  (`IsDedekindDomain.HeightOneSpectrum.preimage_conjPlace_setOf_natCast_mem`) and the union
  `S ∪ conj S` of a set of places with its conjugates
  (`IsDedekindDomain.HeightOneSpectrum.preimage_conjPlace_union_image`) are stable under
  `conjPlace`.
* `IsDedekindDomain.HeightOneSpectrum.iUnion_pair_conjPlace`: `S ∪ conjPlace ⁻¹' S` is the union
  of the pairs `{v, conj v}` for `v ∈ S`.
* `Set.Finite.union_preimage_conjPlace`: if `S` is finite, then `S ∪ conjPlace ⁻¹' S` is finite.
* `IsDedekindDomain.HeightOneSpectrum.asIdeal_conjPlace`: the prime ideal of `conj w` is
  `complexConj E • w.asIdeal`.
* `IsDedekindDomain.HeightOneSpectrum.mem_asIdeal_conjPlace_iff`,
  `IsDedekindDomain.HeightOneSpectrum.mem_asIdeal_conjPlace_pow_iff`: an integer lies in the ideal
  of `conj w`, or in a power of it, exactly when its conjugate lies in that of `w`.
* `IsDedekindDomain.HeightOneSpectrum.absNorm_asIdeal_conjPlace`: a finite place and its conjugate
  have the same absolute norm.
* `IsDedekindDomain.HeightOneSpectrum.natCard_quotient_asIdeal_conjPlace`: a finite place and its
  conjugate have residue fields of the same cardinality.
* `IsDedekindDomain.HeightOneSpectrum.eq_or_eq_conjPlace_of_liesOver_under_maximalRealSubfield`:
  for any CM field `K`, every prime of `𝓞 K` above `u ∩ 𝓞 K⁺` is `u` or `conj u`.
* `IsDedekindDomain.HeightOneSpectrum.under_conjPlace`,
  `IsDedekindDomain.HeightOneSpectrum.under_eq_under_iff_eq_or_eq_conjPlace`: the finite places
  of `E` above the place of `E⁺` below `w` are `w` and `conj w`.
* `IsDedekindDomain.HeightOneSpectrum.eq_or_eq_conjPlace_of_finrank_eq_two`: when `[K : ℚ] = 2`,
  every prime of `𝓞 K` above `u ∩ ℤ` is `u` or `conj u`.
* `IsDedekindDomain.HeightOneSpectrum.conjPlace_eq_iff_ne_of_finrank_eq_two`: when `[K : ℚ] = 2`
  and `conj u ≠ u`, a finite place `v` above `u ∩ ℤ` has `conj v = u` exactly when `v ≠ u`.
* `IsDedekindDomain.HeightOneSpectrum.liesOver_conjPlace_of_liesOver`: complex conjugation of
  finite places commutes with `LiesOver` in extensions `K ⊆ E` of CM fields, with `under`
  (`IsDedekindDomain.HeightOneSpectrum.under_conjPlace_eq_conjPlace_under`) and with `primesAbove`
  (`IsDedekindDomain.HeightOneSpectrum.preimage_conjPlace_primesAbove`).
* `IsDedekindDomain.HeightOneSpectrum.conjPlace_ne_of_liesOver`: a finite place of `E` lying over
  a split finite place of a CM subfield `K` is split.
* `IsDedekindDomain.HeightOneSpectrum.setOf_liesOver_pair_eq_pair`: when `u` is the unique finite
  place of `E` lying over `w`, the places lying over `w` or `w.conjPlace` are `{u, u.conjPlace}`.

## Provenance

`IsDedekindDomain.HeightOneSpectrum.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq`,
`IsDedekindDomain.HeightOneSpectrum.conjPlace_ne_of_prime_absNorm` (from `New.isSplit_of_q_prime`)
and `TauCeti.NumberField.IsCMField.finite_prime_absNorm_and_conjPlace_eq` (from
`New.finite_prime_q_star_eq`) are adapted from
`grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

`IsDedekindDomain.HeightOneSpectrum.liesOver_conjPlace_of_liesOver` and
`IsDedekindDomain.HeightOneSpectrum.conjPlace_ne_of_liesOver` are adapted and generalized from
`New.GaloisRep.IsSplitPrimeToDisc.isSplit_of_below` in `src/Lib/GaloisRep/Main/QuadraticStep.lean`
of `lsernau/grh-lean` (https://github.com/lsernau/grh-lean, commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).

`IsDedekindDomain.HeightOneSpectrum.mem_asIdeal_conjPlace_pow_iff` is adapted from a step of
`New.GaloisRep.exists_real_twist` in `src/Lib/GaloisRep/Main/QuadraticStep.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).

`IsDedekindDomain.HeightOneSpectrum.under_conjPlace_eq_conjPlace_under` (from `New.below_star` in
`grh/src/Lib/Adelic/Adeles/Basic.lean`) and, from
`src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean`,
`IsDedekindDomain.HeightOneSpectrum.preimage_conjPlace_primesAbove` (`New.star_mem_placesAbove`) and
`IsDedekindDomain.HeightOneSpectrum.setOf_liesOver_pair_eq_pair`
(`New.isLocalRetraction_ofSplitPlace`) are adapted from `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField NumberField.IsCMField
open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The **conjugate** `conj w` of a finite place `w` of a CM field: its image under complex
conjugation, the unique finite place with `|conj x|_{conj w} = |x|_w` for `x ∈ E`
(`valuation_conjPlace`, `eq_conjPlace_iff`). -/
noncomputable def conjPlace (w : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 E) :=
  equivOfRingEquiv (RingOfIntegers.mapRingEquiv (complexConj E).toRingEquiv) w

/-- Transporting finite places along complex conjugation is `conjPlace`. -/
theorem coe_equivOfRingEquiv_complexConj :
    ⇑(equivOfRingEquiv (RingOfIntegers.mapRingEquiv (complexConj E).toRingEquiv)) =
      (conjPlace : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 E)) :=
  (rfl)

/-- A place and its conjugate lie over the same rational prime: a natural number lies in the ideal
of `conj w` exactly when it lies in that of `w`. -/
theorem natCast_mem_asIdeal_conjPlace_iff (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) :
    (n : 𝓞 E) ∈ w.conjPlace.asIdeal ↔ (n : 𝓞 E) ∈ w.asIdeal :=
  natCast_mem_asIdeal_equivOfRingEquiv_iff _ w n

/-- The conjugate place carries the valuation of `w` along conjugation:
`|conj x|_{conj w} = |x|_w`. -/
@[simp]
theorem valuation_conjPlace (w : HeightOneSpectrum (𝓞 E)) (x : E) :
    w.conjPlace.valuation E (complexConj E x) = w.valuation E x :=
  RingEquiv.valuation_equivOfRingEquiv _ w x

/-- Conjugation carries integer valuations to the conjugate place: `v_{conj w}(conj x) = v_w(x)`. -/
@[simp]
theorem intValuation_conjPlace (w : HeightOneSpectrum (𝓞 E)) (x : 𝓞 E) :
    w.conjPlace.intValuation (ringOfIntegersComplexConj E x) = w.intValuation x := by
  simpa only [← coe_ringOfIntegersComplexConj, valuation_of_algebraMap] using
    valuation_conjPlace w (x : E)

/-- Conjugation preserves integer valuations of natural numbers: `v_{conj w}(M) = v_w(M)`. -/
@[simp]
theorem intValuation_conjPlace_natCast (w : HeightOneSpectrum (𝓞 E)) (M : ℕ) :
    w.conjPlace.intValuation (M : 𝓞 E) = w.intValuation (M : 𝓞 E) := by
  simpa using intValuation_conjPlace w (M : 𝓞 E)

/-- **The conjugate place is characterised by its valuation**: `w'` is the conjugate of `w`
exactly when `|conj x|_{w'} = |x|_w` for all `x ∈ E`. -/
theorem eq_conjPlace_iff {w w' : HeightOneSpectrum (𝓞 E)} :
    w' = w.conjPlace ↔ ∀ x : E, w'.valuation E (complexConj E x) = w.valuation E x :=
  RingEquiv.eq_equivOfRingEquiv_iff _

/-- Conjugation of finite places is an involution. -/
@[simp]
theorem conjPlace_conjPlace (w : HeightOneSpectrum (𝓞 E)) : w.conjPlace.conjPlace = w :=
  (eq_conjPlace_iff.2 fun x ↦ by
    rw [← valuation_conjPlace w (complexConj E x), complexConj_apply_apply]).symm

/-- The conjugate of a split finite place is also split. -/
theorem conjPlace_conjPlace_ne {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) :
    w.conjPlace.conjPlace ≠ w.conjPlace := by
  rw [conjPlace_conjPlace]
  exact hw.symm

/-- The pair `{w, w.conjPlace}` is stable under `conjPlace`. -/
@[simp]
theorem preimage_conjPlace_pair (w : HeightOneSpectrum (𝓞 E)) :
    conjPlace ⁻¹' ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) = {w, w.conjPlace} := by
  ext u
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [Function.Involutive.eq_iff conjPlace_conjPlace,
    (Function.Involutive.injective conjPlace_conjPlace).eq_iff, or_comm]

/-- The complement of `{w, w.conjPlace}` is stable under `conjPlace`. -/
theorem preimage_conjPlace_compl_pair (w : HeightOneSpectrum (𝓞 E)) :
    conjPlace ⁻¹' ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ =
      ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ := by
  rw [Set.preimage_compl, preimage_conjPlace_pair]

/-- The union `S ∪ conj S` of a set of finite places with its conjugates is stable under
`conjPlace`. -/
theorem preimage_conjPlace_union_image (S : Set (HeightOneSpectrum (𝓞 E))) :
    conjPlace ⁻¹' (S ∪ conjPlace '' S) = S ∪ conjPlace '' S := by
  have hinv : Function.Involutive (conjPlace : HeightOneSpectrum (𝓞 E) → _) := conjPlace_conjPlace
  rw [Set.preimage_union, hinv.injective.preimage_image, hinv.image_eq_preimage_symm,
    Set.union_comm]

/-- The places of `S` together with their conjugates, as a union of pairs `{v, conj v}`. -/
theorem iUnion_pair_conjPlace (S : Set (HeightOneSpectrum (𝓞 E))) :
    (⋃ v : S, ({v.val, v.val.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))) =
      S ∪ conjPlace ⁻¹' S := by
  rw [Set.iUnion_insert_eq_range_union_iUnion, Set.iUnion_singleton_eq_range, Subtype.range_val,
    ← Set.image_eq_range, (Function.Involutive.image_eq_preimage_symm conjPlace_conjPlace)]

/-- The finite places containing a natural number `n`, such as the places above a rational prime,
are stable under `conjPlace`. -/
theorem preimage_conjPlace_setOf_natCast_mem (n : ℕ) :
    conjPlace ⁻¹' {w : HeightOneSpectrum (𝓞 E) | (n : 𝓞 E) ∈ w.asIdeal} =
      {w | (n : 𝓞 E) ∈ w.asIdeal} :=
  Set.ext fun w ↦ natCast_mem_asIdeal_conjPlace_iff w n

/-- If `S` is a finite set of finite places of a CM field, then `S ∪ conjPlace ⁻¹' S` is finite. -/
theorem _root_.Set.Finite.union_preimage_conjPlace {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : S.Finite) : (S ∪ conjPlace ⁻¹' S).Finite :=
  hS.union (hS.preimage (Function.Involutive.injective conjPlace_conjPlace).injOn)

/-- The prime ideal of `conj w` is `complexConj E • w.asIdeal`. -/
@[simp]
theorem asIdeal_conjPlace (w : HeightOneSpectrum (𝓞 E)) :
    w.conjPlace.asIdeal = complexConj E • w.asIdeal := by
  rw [conjPlace, asIdeal_equivOfRingEquiv, ← map_ringOfIntegersComplexConj_eq_smul]
  refine congrArg (fun f : 𝓞 E →+* 𝓞 E ↦ w.asIdeal.map f)
    (RingHom.ext fun x ↦ RingOfIntegers.ext ?_)
  simp

/-- The conjugate of a finite place is its image under the action of `complexConj E`. -/
theorem conjPlace_eq_smul (w : HeightOneSpectrum (𝓞 E)) : w.conjPlace = complexConj E • w :=
  HeightOneSpectrum.ext (by rw [asIdeal_conjPlace, asIdeal_smul])

/-- `conj w` is `complexConj E`, with its scalars restricted to `ℚ`, acting on `w`. -/
theorem conjPlace_eq_restrictScalars_smul (w : HeightOneSpectrum (𝓞 E)) :
    w.conjPlace = (complexConj E).restrictScalars ℚ • w :=
  HeightOneSpectrum.ext (by
    rw [asIdeal_conjPlace, asIdeal_smul, AlgEquiv.restrictScalars_smul_ideal])

/-- If `E` is Galois over `ℚ`, then `conj w` is the image of `w` under the complex conjugation
attached to any infinite place `v` of `E`. -/
theorem conjPlace_eq_complexConjugationAt_smul [IsGalois ℚ E] (w : HeightOneSpectrum (𝓞 E))
    (v : InfinitePlace E) (hv : v.IsRamified ℚ) :
    w.conjPlace = TauCeti.NumberField.complexConjugationAt ℚ v hv • w := by
  rw [TauCeti.NumberField.complexConjugationAt_eq_restrictScalars_complexConj,
    conjPlace_eq_restrictScalars_smul]

/-- If a set `Q` of finite places is disjoint from its image under `complexConj E`, the conjugate
of a place of `Q` is not in `Q`. -/
theorem conjPlace_notMem_of_disjoint {Q : Set (HeightOneSpectrum (𝓞 E))}
    (hQ : Disjoint Q (complexConj E • Q)) {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ Q) :
    w.conjPlace ∉ Q := fun h ↦
  Set.disjoint_left.mp hQ h (by rw [conjPlace_eq_smul]; exact Set.smul_mem_smul_set hw)

/-- The conjugate of a finite place has the same absolute norm as the place itself. -/
theorem absNorm_asIdeal_conjPlace (w : HeightOneSpectrum (𝓞 E)) :
    Ideal.absNorm w.conjPlace.asIdeal = Ideal.absNorm w.asIdeal := by
  rw [asIdeal_conjPlace, Ideal.absNorm_smul]

/-- The residue fields at a finite place and at its conjugate have the same cardinality. -/
theorem natCard_quotient_asIdeal_conjPlace (w : HeightOneSpectrum (𝓞 E)) :
    Nat.card (𝓞 E ⧸ w.conjPlace.asIdeal) = Nat.card (𝓞 E ⧸ w.asIdeal) := by
  rw [← Ideal.absNorm_eq_natCard, ← Ideal.absNorm_eq_natCard, absNorm_asIdeal_conjPlace]

/-- `|conj x|_w = |x|_{conj w}`: the valuation at `w` of a conjugate is the valuation at the
conjugate place. -/
theorem valuation_complexConj (w : HeightOneSpectrum (𝓞 E)) (x : E) :
    w.valuation E ((complexConj E).toRingEquiv x) = w.conjPlace.valuation E x := by
  rw [AlgEquiv.coe_toRingEquiv, ← valuation_conjPlace w (complexConj E x),
    complexConj_apply_apply]

/-- An integer lies in a power of the ideal of the conjugate place exactly when its conjugate lies
in that power of the ideal of the place. -/
theorem mem_asIdeal_conjPlace_pow_iff (w : HeightOneSpectrum (𝓞 E)) (k : ℕ) (z : 𝓞 E) :
    z ∈ w.conjPlace.asIdeal ^ k ↔ ringOfIntegersComplexConj E z ∈ w.asIdeal ^ k := by
  rw [← intValuation_le_pow_iff_mem, ← intValuation_le_pow_iff_mem,
    ← intValuation_conjPlace w.conjPlace z, conjPlace_conjPlace]

/-- An integer belongs to the conjugate prime ideal exactly when its conjugate belongs to
the original prime ideal. -/
theorem mem_asIdeal_conjPlace_iff (w : HeightOneSpectrum (𝓞 E)) (z : 𝓞 E) :
    z ∈ w.conjPlace.asIdeal ↔ ringOfIntegersComplexConj E z ∈ w.asIdeal := by
  simpa only [pow_one] using mem_asIdeal_conjPlace_pow_iff w 1 z

/-- At a place with `conj w = w`, complex conjugation preserves the `w`-adic valuation. -/
theorem valuation_complexConj_of_conjPlace_eq {w : HeightOneSpectrum (𝓞 E)}
    (h : w.conjPlace = w) (x : E) :
    w.valuation E ((complexConj E).toRingEquiv x) = w.valuation E x := by
  rw [valuation_complexConj, h]

/-- The ideal of a finite place fixed by conjugation is stable under conjugation of the
integers. -/
theorem map_asIdeal_of_conjPlace_eq {w : HeightOneSpectrum (𝓞 E)} (h : w.conjPlace = w) :
    w.asIdeal.map (ringOfIntegersComplexConj E) = w.asIdeal := by
  rw [map_ringOfIntegersComplexConj_eq_smul, ← asIdeal_conjPlace, h]

/-- At a finite place fixed by conjugation, an integer lies in `w.asIdeal` if and only if its
complex conjugate does. -/
@[simp]
theorem ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq (w : HeightOneSpectrum (𝓞 E))
    (hw : w.conjPlace = w) (x : 𝓞 E) :
    ringOfIntegersComplexConj E x ∈ w.asIdeal ↔ x ∈ w.asIdeal := by
  simpa only [hw] using (w.mem_asIdeal_conjPlace_iff x).symm

/-- At a self-conjugate finite place of prime norm, complex conjugation acts trivially modulo the
place: every residue class is the class of an integer, which conjugation fixes. -/
theorem sub_ringOfIntegersComplexConj_mem_of_prime_absNorm (w : HeightOneSpectrum (𝓞 E))
    (hprime : (Ideal.absNorm w.asIdeal).Prime) (hw : w.conjPlace = w) (y : 𝓞 E) :
    y - ringOfIntegersComplexConj E y ∈ w.asIdeal := by
  obtain ⟨n, hn⟩ :=
    Ideal.exists_sub_intCast_mul_mem_of_prime_absNorm hprime w.isPrime.one_notMem y
  have hmem : y - (n : 𝓞 E) ∈ w.asIdeal := by simpa using hn
  have hconj_mem : ringOfIntegersComplexConj E (y - (n : 𝓞 E)) ∈ w.asIdeal :=
    (w.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq hw _).mpr hmem
  have hdiff : y - ringOfIntegersComplexConj E y =
      (y - (n : 𝓞 E)) - ringOfIntegersComplexConj E (y - (n : 𝓞 E)) := by
    rw [map_sub, map_intCast]
    ring
  rw [hdiff]
  exact w.asIdeal.sub_mem hmem hconj_mem

/-- If `𝓞 E` contains a square root `i` of `-1` and an integer `β` with `β + conj β = 1`, then
every finite place of prime norm is split (`w.conjPlace ≠ w`): otherwise conjugation acts
trivially modulo `w`, so `w` contains `-i (i - conj i) = 2` and then
`2 β - (β - conj β) = 1`. -/
theorem conjPlace_ne_of_prime_absNorm (w : HeightOneSpectrum (𝓞 E)) {i β : 𝓞 E}
    (hi_sq : i ^ 2 = -1) (hβ : β + ringOfIntegersComplexConj E β = 1)
    (hprime : (Ideal.absNorm w.asIdeal).Prime) : w.conjPlace ≠ w := by
  intro hw
  have hsub := w.sub_ringOfIntegersComplexConj_mem_of_prime_absNorm hprime hw
  have h2 : (2 : 𝓞 E) ∈ w.asIdeal := by
    convert w.asIdeal.mul_mem_left (-i) (hsub i) using 1
    rw [ringOfIntegersComplexConj_eq_neg_of_sq_eq_neg_one hi_sq]
    linear_combination 2 * hi_sq
  have hone : (1 : 𝓞 E) = 2 * β - (β - ringOfIntegersComplexConj E β) := by
    linear_combination -hβ
  exact w.isPrime.one_notMem (hone ▸ w.asIdeal.sub_mem (w.asIdeal.mul_mem_right β h2) (hsub β))

/-- **Primes above `u ∩ 𝓞 K⁺` in a CM field.** For any CM field `K` and finite place `u` of `K`,
every prime ideal `Q` of `𝓞 K` lying over `u.asIdeal.under (𝓞 (maximalRealSubfield K))` is
`u.asIdeal` or `u.conjPlace.asIdeal`. -/
theorem eq_or_eq_conjPlace_of_liesOver_under_maximalRealSubfield
    {K : Type*} [Field K] [NumberField K] [IsCMField K]
    (u : HeightOneSpectrum (𝓞 K)) {Q : Ideal (𝓞 K)} [Q.IsPrime]
    [Q.LiesOver (u.asIdeal.under (𝓞 (maximalRealSubfield K)))] :
    Q = u.asIdeal ∨ Q = u.conjPlace.asIdeal := by
  have : u.asIdeal.LiesOver (u.asIdeal.under (𝓞 (maximalRealSubfield K))) := ⟨rfl⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (u.asIdeal.under (𝓞 (maximalRealSubfield K))) u.asIdeal Q (K ≃ₐ[maximalRealSubfield K] K)
  rcases eq_one_or_eq_complexConj σ with rfl | rfl
  · exact Or.inl (by simpa using hσ.symm)
  · exact Or.inr (by rw [asIdeal_conjPlace, hσ])

/-- A finite place of a CM field and its conjugate lie over the same place of the maximal real
subfield. -/
@[simp]
theorem under_conjPlace (w : HeightOneSpectrum (𝓞 E)) :
    (conjPlace w).under (𝓞 (maximalRealSubfield E)) = w.under (𝓞 (maximalRealSubfield E)) :=
  HeightOneSpectrum.ext (by simp [asIdeal_conjPlace])

/-- **The places above a place of `E⁺`.** Two finite places `u`, `w` of a CM field `E` lie over
the same place of the maximal real subfield `E⁺` exactly when `u = w` or `u = conj w`. -/
theorem under_eq_under_iff_eq_or_eq_conjPlace {u w : HeightOneSpectrum (𝓞 E)} :
    u.under (𝓞 (maximalRealSubfield E)) = w.under (𝓞 (maximalRealSubfield E)) ↔
      u = w ∨ u = conjPlace w := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have : u.asIdeal.LiesOver (w.asIdeal.under (𝓞 (maximalRealSubfield E))) :=
      ⟨by simpa using (congrArg asIdeal h).symm⟩
    exact (eq_or_eq_conjPlace_of_liesOver_under_maximalRealSubfield w).imp
      HeightOneSpectrum.ext HeightOneSpectrum.ext
  · rintro (rfl | rfl)
    exacts [rfl, under_conjPlace w]

/-- **Primes above `u ∩ ℤ` in an imaginary quadratic field.** If `K` is a CM field with
`[K : ℚ] = 2`, every prime ideal `Q` of `𝓞 K` lying over `u ∩ ℤ` is `u.asIdeal` or
`u.conjPlace.asIdeal`. -/
theorem eq_or_eq_conjPlace_of_finrank_eq_two
    {K : Type*} [Field K] [NumberField K] [IsCMField K] (hK : Module.finrank ℚ K = 2)
    (u : HeightOneSpectrum (𝓞 K)) {Q : Ideal (𝓞 K)} [Q.IsPrime]
    [Q.LiesOver (u.asIdeal.under ℤ)] :
    Q = u.asIdeal ∨ Q = u.conjPlace.asIdeal := by
  have hsurj : Function.Surjective (algebraMap ℤ (𝓞 (maximalRealSubfield K))) :=
    (RingOfIntegers.bijective_algebraMap_int_of_finrank_eq_one
      (finrank_maximalRealSubfield_eq_one_of_finrank_eq_two hK)).surjective
  have : Q.LiesOver (u.asIdeal.under (𝓞 (maximalRealSubfield K))) := by
    rw [Ideal.liesOver_iff]
    have hunder : (u.asIdeal.under (𝓞 (maximalRealSubfield K))).under ℤ =
        (Q.under (𝓞 (maximalRealSubfield K))).under ℤ := by
      rw [Ideal.under_under, Ideal.under_under, ← Ideal.over_def Q (u.asIdeal.under ℤ)]
    exact Ideal.comap_injective_of_surjective _ hsurj hunder
  exact eq_or_eq_conjPlace_of_liesOver_under_maximalRealSubfield u

/-- **Conjugate places in an imaginary quadratic field.** If `K` is a CM field with
`[K : ℚ] = 2` and `u` is a finite place of `K` with `conj u ≠ u`, a finite place `v` of `K` over
`u ∩ ℤ` has `conj v = u` exactly when `v ≠ u`. -/
theorem conjPlace_eq_iff_ne_of_finrank_eq_two
    {K : Type*} [Field K] [NumberField K] [IsCMField K] (hK : Module.finrank ℚ K = 2)
    {u : HeightOneSpectrum (𝓞 K)} (hu : u.conjPlace ≠ u) {v : HeightOneSpectrum (𝓞 K)}
    [v.asIdeal.LiesOver (u.asIdeal.under ℤ)] :
    v.conjPlace = u ↔ v ≠ u := by
  rcases (eq_or_eq_conjPlace_of_finrank_eq_two hK u (Q := v.asIdeal)).imp
    HeightOneSpectrum.ext HeightOneSpectrum.ext with rfl | rfl
  · exact iff_of_false hu (not_not.mpr rfl)
  · exact iff_of_true (conjPlace_conjPlace u) hu

/-- If `conj γ / γ` is a root of unity, then `γ` has the same valuation at a finite place `w` and
at its conjugate. -/
theorem valuation_conjPlace_eq_of_isOfFinOrder {γ : E}
    (h : IsOfFinOrder (complexConj E γ / γ)) (w : HeightOneSpectrum (𝓞 E)) :
    w.conjPlace.valuation E γ = w.valuation E γ := by
  obtain ⟨n, hn, hδn⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hγ : γ ≠ 0 := by
    rintro rfl
    simp [zero_pow hn.ne'] at hδn
  have h' := congrArg (w.valuation E) hδn
  rw [map_pow, map_one, pow_eq_one_iff_left hn.ne', map_div₀,
    div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr hγ)] at h'
  rw [← h']
  simpa [w.conjPlace_conjPlace] using (w.conjPlace.valuation_conjPlace γ).symm

/-- Complex conjugation of finite places commutes with every automorphism `σ` of `E`:
`conj (σ • w) = σ • conj w`, since `σ` commutes with complex conjugation. -/
@[simp]
theorem conjPlace_smul {R : Type*} [CommSemiring R] [Algebra R E] (σ : E ≃ₐ[R] E)
    (w : HeightOneSpectrum (𝓞 E)) : (σ • w).conjPlace = σ • w.conjPlace := by
  refine HeightOneSpectrum.ext ?_
  rw [asIdeal_conjPlace, asIdeal_smul, asIdeal_smul, asIdeal_conjPlace, Ideal.pointwise_smul_def,
    Ideal.pointwise_smul_def, Ideal.pointwise_smul_def, Ideal.pointwise_smul_def, Ideal.map_map,
    Ideal.map_map]
  congr 1
  refine RingHom.ext fun y ↦ RingOfIntegers.ext ?_
  simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
    RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_smul_eq_apply]
  exact (map_complexConj (σ : E →+* E) _).symm

/-- If `w` is split, so is `σ • w`, for every automorphism `σ` of `E`. -/
theorem conjPlace_smul_ne {R : Type*} [CommSemiring R] [Algebra R E] (σ : E ≃ₐ[R] E)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) : (σ • w).conjPlace ≠ σ • w := by
  rw [conjPlace_smul]
  exact fun h ↦ hw (smul_left_cancel σ h)

section Extension

variable {K : Type*} [Field K] [NumberField K] [IsCMField K] [Algebra K E]

/-- **Complex conjugation of finite places respects `LiesOver`.** For CM fields `K ⊆ E`, if `v`
lies over `u`, then `conj v` lies over `conj u`. -/
instance liesOver_conjPlace_of_liesOver {v : HeightOneSpectrum (𝓞 E)}
    {u : HeightOneSpectrum (𝓞 K)} [v.asIdeal.LiesOver u.asIdeal] :
    v.conjPlace.asIdeal.LiesOver u.conjPlace.asIdeal := by
  rw [Ideal.liesOver_iff, asIdeal_conjPlace v, asIdeal_conjPlace u, under_complexConj_smul,
    ← Ideal.over_def v.asIdeal u.asIdeal]

/-- For CM fields `K ⊆ E`, the place of `K` below the conjugate of a finite place `v` of `E` is the
conjugate of the place below `v`. -/
theorem under_conjPlace_eq_conjPlace_under (v : HeightOneSpectrum (𝓞 E)) :
    v.conjPlace.under (𝓞 K) = (v.under (𝓞 K)).conjPlace :=
  HeightOneSpectrum.ext
    (Ideal.over_def v.conjPlace.asIdeal (v.under (𝓞 K)).conjPlace.asIdeal).symm

/-- The conjugates of the places above `S` are the places above the conjugates of `S`. -/
@[simp]
theorem preimage_conjPlace_primesAbove (S : Set (HeightOneSpectrum (𝓞 K))) :
    conjPlace ⁻¹' primesAbove (𝓞 K) (𝓞 E) S = primesAbove (𝓞 K) (𝓞 E) (conjPlace ⁻¹' S) :=
  Set.ext fun _ ↦ by simp [under_conjPlace_eq_conjPlace_under]

/-- **Splitting lifts from a CM subfield.** For CM fields `K ⊆ E`, any finite place `v` of `E`
lying over a split finite place `u` of `K` (`conj u ≠ u`) is itself split (`conj v ≠ v`). -/
theorem conjPlace_ne_of_liesOver {v : HeightOneSpectrum (𝓞 E)}
    {u : HeightOneSpectrum (𝓞 K)} [v.asIdeal.LiesOver u.asIdeal]
    (hu : u.conjPlace ≠ u) : v.conjPlace ≠ v := by
  intro h
  exact hu (HeightOneSpectrum.ext <| by
    rw [Ideal.over_def v.conjPlace.asIdeal u.conjPlace.asIdeal, h,
      ← Ideal.over_def v.asIdeal u.asIdeal])

/-- If `u` is the unique finite place of `E` lying over `w`, then the finite places of `E` lying
over `w` or `w.conjPlace` are precisely `{u, u.conjPlace}`. -/
theorem setOf_liesOver_pair_eq_pair {w : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 E)}
    (h_unique : ∀ v : HeightOneSpectrum (𝓞 E), v.asIdeal.LiesOver w.asIdeal ↔ v = u) :
    {v : HeightOneSpectrum (𝓞 E) |
      v.asIdeal.LiesOver w.asIdeal ∨ v.asIdeal.LiesOver w.conjPlace.asIdeal} =
      {u, u.conjPlace} := by
  have hu_over : u.asIdeal.LiesOver w.asIdeal := (h_unique u).mpr rfl
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hv | hv)
    · exact Or.inl ((h_unique v).mp hv)
    · have hvc : v.conjPlace.asIdeal.LiesOver w.asIdeal := by
        simpa only [conjPlace_conjPlace] using
          (liesOver_conjPlace_of_liesOver (K := K) (E := E) (v := v) (u := w.conjPlace))
      have heq : v.conjPlace = u := (h_unique v.conjPlace).mp hvc
      exact Or.inr (by rw [← heq, conjPlace_conjPlace])
  · rintro (rfl | rfl)
    · exact Or.inl hu_over
    · exact Or.inr (liesOver_conjPlace_of_liesOver (K := K) (E := E) (v := u) (u := w))

end Extension

/-- The multiplicity of `w` in the complex conjugate of an ideal `I` is the multiplicity of the
conjugate place of `w` in `I`. -/
theorem multiplicity_complexConj_smul (w : HeightOneSpectrum (𝓞 E)) (I : Ideal (𝓞 E)) :
    multiplicity w.asIdeal (complexConj E • I) = multiplicity w.conjPlace.asIdeal I := by
  have h : (complexConj E)⁻¹ = complexConj E := inv_eq_of_mul_eq_one_right
    (Algebra.IsQuadraticExtension.algEquiv_mul_self (maximalRealSubfield E) E (complexConj E))
  rw [multiplicity_smul, h, ← conjPlace_eq_smul]

/-- For an ideal `I`, the multiplicity of `w` in the product of `I` and its complex conjugate
is the sum of the multiplicities in `I` of `w` and of its conjugate place. -/
theorem multiplicity_mul_complexConj_smul (w : HeightOneSpectrum (𝓞 E)) (I : Ideal (𝓞 E)) :
    multiplicity w.asIdeal (I * complexConj E • I) =
      multiplicity w.asIdeal I + multiplicity w.conjPlace.asIdeal I := by
  rcases eq_or_ne I 0 with rfl | hI
  · simp
  rw [multiplicity_mul w.prime (.of_prime_left w.prime
    (mul_ne_zero hI ((smul_ne_zero_iff_ne _).2 hI))), multiplicity_complexConj_smul]

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.NumberField.IsCMField

open IsDedekindDomain

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- For an integer `y` of a CM field with `conj y ≠ y`, only finitely many finite places contain
`y - conj y`. -/
theorem finite_setOf_sub_ringOfIntegersComplexConj_mem {y : 𝓞 E}
    (hy : ringOfIntegersComplexConj E y ≠ y) :
    {w : HeightOneSpectrum (𝓞 E) | y - ringOfIntegersComplexConj E y ∈ w.asIdeal}.Finite :=
  finite_setOf_mem_asIdeal (sub_ne_zero.2 hy.symm)

variable (E) in
/-- In any CM number field `E`, only finitely many finite places of prime norm are fixed by
complex conjugation. -/
theorem finite_prime_absNorm_and_conjPlace_eq :
    {w : HeightOneSpectrum (𝓞 E) | (Ideal.absNorm w.asIdeal).Prime ∧ w.conjPlace = w}.Finite := by
  obtain ⟨y, hy⟩ := exists_ringOfIntegersComplexConj_ne (K := E)
  exact (finite_setOf_sub_ringOfIntegersComplexConj_mem hy).subset fun w ⟨hprime, hw⟩ ↦
    w.sub_ringOfIntegersComplexConj_mem_of_prime_absNorm hprime hw y

end TauCeti.NumberField.IsCMField
