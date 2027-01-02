/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.Algebra.CharP.Frobenius.Fixed
public import TauCeti.FieldTheory.Finite.Frobenius
public import TauCeti.FieldTheory.Finite.FrobeniusFixed
public import TauCeti.FieldTheory.Galois.FixedField

/-!
# The finite subfields of a separably closed field of positive characteristic

`TauCeti.frobeniusFixedSubfield K p n` is the subfield of solutions of `a ^ p ^ n = a`, defined for
an arbitrary field of exponential characteristic `p`. When the field is separably closed and
`n ≠ 0` it is the field of `q = p ^ n` elements sitting inside it.

The counting is the standard one: `a ^ q = a` says exactly that `a` is a root of `X ^ q - X`, a
polynomial whose derivative is `-1` and which therefore has no repeated roots, so over a separably
closed field it splits and has as many roots as its degree. In any field of characteristic `p` a
subfield with `q` elements is *the* Frobenius-fixed one, since being fixed by the `q`-power map
characterises the elements of a finite subfield of order `q`. In the other direction every element
of an algebraic closure of `ZMod p` lies in one of these subfields, since it generates a finite
extension of the prime field.

## Main results

* `TauCeti.finite_frobeniusFixedSubfield`: over any field of characteristic `p` and for `n ≠ 0` it
  is finite, being a set of roots of `X ^ p ^ n - X`; `TauCeti.finite_frobeniusFixedSubring` is the
  same statement for the subring of any domain.
* `TauCeti.card_frobeniusFixedSubfield`: over a separably closed field and for `n ≠ 0` it has
  exactly `p ^ n` elements.
* `TauCeti.natCast_pow_le_enatCard_frobeniusFixedSubfield`: over a separably closed field of
  exponential characteristic `p` it has at least `p ^ n` elements, with no condition on `p` or `n`.
* `TauCeti.eq_frobeniusFixedSubfield_of_natCard`: it is the unique subfield with that many elements.
* `TauCeti.nonempty_frobeniusFixedSubfield_ringEquiv_galoisField`: it is therefore a copy of
  `GaloisField p n`.
* `TauCeti.exists_mem_frobeniusFixedSubfield`: an algebraic closure of the prime field is the union
  of these subfields.
* `TauCeti.fixedField_zpowers_frobeniusAlgEquivOfAlgebraic`: over a finite field `k`,
  the fixed field in an algebraic extension of the arithmetic Frobenius is `k`.
* `TauCeti.restrictNormalHom_frobeniusAlgEquivOfAlgebraic`: the arithmetic Frobenius
  restricts to the arithmetic Frobenius of any normal subextension.
* `TauCeti.natCard_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow` and
  `TauCeti.finrank_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow`: over a finite field `k`
  with `q` elements, the fixed field in a separable closure of the `r`-th power of the arithmetic
  Frobenius `FiniteField.frobeniusAlgEquivOfAlgebraic` has `q ^ r` elements and degree `r` over
  `k`, for `r ≠ 0`.
* `TauCeti.exists_finite_forall_frobeniusAlgEquivOfAlgebraic_zpow_dvd`: a power of the arithmetic
  Frobenius that fixes a suitable finite set has an exponent divisible by a given `n ≠ 0`.

## References

This is the field-theoretic half of "the fixed points of the `q`-power Frobenius are the
`𝔽_q`-points", the ring-theoretic half being `TauCeti.frobeniusFixedSubring` itself. It supplies
the finite-field input for studying points over an algebraically closed field and for ordinary and
graph-twisted Steinberg maps, which start from the `q`-power Frobenius of an algebraic closure of
`ZMod p`.

* S. Lang, *Algebra*, 3rd ed., V.5.
* R. Lidl and H. Niederreiter, *Finite Fields*, §2.1.
-/

public section

open Polynomial

namespace TauCeti

/-! ## The root set of `X ^ q - X` -/

section RootSet

variable (K : Type*) [Field K] (p n : ℕ) [Fact p.Prime] [CharP K p]

/-- Over any field of characteristic `p` and for `n ≠ 0`, being fixed by the `p ^ n`-power
Frobenius is being a root of `X ^ p ^ n - X`. That polynomial is then separable of degree `p ^ n`,
which is where the count below comes from. At `n = 0` the two sides differ: the subfield is the
whole of `K` while `X ^ 1 - X = 0` has empty root set. -/
theorem coe_frobeniusFixedSubfield_eq_rootSet (hn : n ≠ 0) :
    (frobeniusFixedSubfield K p n : Set K) = (X ^ p ^ n - X : K[X]).rootSet K := by
  have hne : (X ^ p ^ n - X : K[X]) ≠ 0 :=
    X_pow_sub_X_ne_zero (Nat.one_lt_pow hn (Fact.out (p := p.Prime)).one_lt)
  ext a
  simp [Polynomial.mem_rootSet, hne, sub_eq_zero]

/-- The Frobenius-fixed subfield of a field of characteristic `p` is finite once `n ≠ 0`, being a
set of roots of a nonzero polynomial. This is not an instance: at `n = 0` the subfield is the whole
of `K`, which need not be finite. -/
theorem finite_frobeniusFixedSubfield (hn : n ≠ 0) : Finite (frobeniusFixedSubfield K p n) := by
  have := finite_frobeniusFixedSubring K p n hn
  exact .of_equiv _ (Equiv.subtypeEquivRight fun a ↦ by
    rw [← Subfield.mem_toSubring, toSubring_frobeniusFixedSubfield]).symm

/-- **Uniqueness of the subfield of `q` elements.** A subfield with `p ^ n` elements of a field of
characteristic `p` is the subfield fixed by the `p ^ n`-power Frobenius.

An element of the ambient field satisfies `a ^ q = a` exactly when it lies in a subfield with `q`
elements, by `TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap`; no counting, and no
algebraic closedness, is involved. -/
theorem eq_frobeniusFixedSubfield_of_natCard {F : Subfield K} (hF : Nat.card F = p ^ n) :
    F = frobeniusFixedSubfield K p n := by
  have hne : Nat.card F ≠ 0 := by
    rw [hF]
    exact pow_ne_zero n (Fact.out (p := p.Prime)).ne_zero
  have _ : Finite F := Nat.finite_of_card_ne_zero hne
  have _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ n := by rw [← Nat.card_eq_fintype_card, hF]
  refine SetLike.coe_injective (Set.ext fun a => ?_)
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_frobeniusFixedSubfield, ← hcard,
    FiniteField.pow_card_eq_self_iff_mem_range_algebraMap, Subfield.algebraMap_ofSubfield,
    Subfield.coe_subtype, Subtype.range_coe_subtype, Set.mem_ofPred_eq]

end RootSet

section IsSepClosed

variable (K : Type*) [Field K] [IsSepClosed K] (p n : ℕ) [Fact p.Prime] [CharP K p]

/-- **The field of `q` elements inside a separably closed field.** For `q = p ^ n` with
`n ≠ 0`, the elements of a separably closed field of characteristic `p` fixed by the
`q`-power Frobenius form a subfield with exactly `q` elements.

The count is the number of roots of the separable polynomial `X ^ q - X`, which is its degree. -/
theorem card_frobeniusFixedSubfield (hn : n ≠ 0) :
    Nat.card (frobeniusFixedSubfield K p n) = p ^ n := by
  have hsep : Separable (X ^ p ^ n - X : K[X]) :=
    galois_poly_separable p (p ^ n) (dvd_pow_self p hn)
  have hsplit : (X ^ p ^ n - X : K[X]).Splits :=
    IsSepClosed.splits_of_separable _ hsep
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ by
    rw [← Subfield.mem_toSubring, toSubring_frobeniusFixedSubfield])]
  exact natCard_frobeniusFixedSubring_of_splits K p hn hsplit

/-- The Frobenius-fixed subfield of a separably closed field is a copy of Mathlib's
`GaloisField p n`, the two being finite fields of the same cardinality. The isomorphism is not
canonical, which is why only its existence is recorded. -/
theorem nonempty_frobeniusFixedSubfield_ringEquiv_galoisField (hn : n ≠ 0) :
    Nonempty (frobeniusFixedSubfield K p n ≃+* GaloisField p n) := by
  have _ : Finite (frobeniusFixedSubfield K p n) := finite_frobeniusFixedSubfield K p n hn
  have _ : Fintype (frobeniusFixedSubfield K p n) := Fintype.ofFinite _
  have _ : Fintype (GaloisField p n) := Fintype.ofFinite _
  refine ⟨FiniteField.ringEquivOfCardEq ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    card_frobeniusFixedSubfield K p n hn, GaloisField.card p n hn]

end IsSepClosed

/-- **A separably closed field of exponential characteristic `p` has at least `p ^ n` elements
fixed by the `p ^ n`-power Frobenius**, finitely or infinitely many. For `p ≠ 1` and `n ≠ 0` there
are exactly `p ^ n` of them (`card_frobeniusFixedSubfield`). In characteristic zero, that is for
`p = 1`, and for `n = 0` the bound is `1`, while every element is fixed. This form needs no case
distinction at a use site that only has a lower bound on `p ^ n`. -/
theorem natCast_pow_le_enatCard_frobeniusFixedSubfield (K : Type*) [Field K] [IsSepClosed K]
    (p n : ℕ) [ExpChar K p] :
    ((p ^ n : ℕ) : ℕ∞) ≤ ENat.card (frobeniusFixedSubfield K p n) := by
  rcases eq_or_ne (p ^ n) 1 with h | h
  · rw [h, Nat.cast_one, ENat.one_le_card_iff_nonempty]
    infer_instance
  · have hn : n ≠ 0 := by
      rintro rfl
      exact h (pow_zero p)
    have hp : p.Prime := (expChar_is_prime_or_one K p).resolve_right <| by
      rintro rfl
      exact h (one_pow n)
    have : Fact p.Prime := ⟨hp⟩
    have : CharP K p := (expChar_prime_iff K hp).mp inferInstance
    have : Finite (frobeniusFixedSubfield K p n) := finite_frobeniusFixedSubfield K p n hn
    rw [ENat.card_eq_coe_natCard, card_frobeniusFixedSubfield K p n hn]

/-! ## The fixed field of a power of the arithmetic Frobenius -/

section FrobeniusPow

open IntermediateField

variable (k L : Type*) [Field k] [Fintype k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]

/-- The fixed field of the arithmetic Frobenius of `L` is `k`. -/
theorem fixedField_zpowers_frobeniusAlgEquivOfAlgebraic :
    fixedField (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic k L)) = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  rw [mem_fixedField_zpowers_iff, FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at hx
  rw [IntermediateField.mem_bot]
  exact (FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap x).1
    (by rwa [Nat.card_eq_fintype_card])

/-- **Restricting Frobenius to a normal subextension gives its Frobenius.** For a tower
`L / E / k` with `E / k` normal, the restriction to `E` of the arithmetic Frobenius `x ↦ x ^ q` of
`L` is the arithmetic Frobenius of `E`. -/
@[simp]
theorem restrictNormalHom_frobeniusAlgEquivOfAlgebraic (E : Type*) [Field E]
    [Algebra k E] [Algebra E L] [IsScalarTower k E L] [Normal k E] :
    AlgEquiv.restrictNormalHom E (FiniteField.frobeniusAlgEquivOfAlgebraic k L) =
      FiniteField.frobeniusAlgEquivOfAlgebraic k E := by
  ext x
  apply (algebraMap E L).injective
  simp [AlgEquiv.restrictNormalHom]

variable [IsSepClosed L]

/-- **The extension of degree `r` inside a separable closure has `q ^ r` elements.** Let `k` be a
finite field with `q` elements and `L` an algebraic extension of `k` that is separably closed, for
instance an algebraic closure. For `r ≠ 0`, the fixed field of the `r`-th power of the arithmetic
Frobenius `x ↦ x ^ q` of `L` has `q ^ r` elements: it is the Frobenius-fixed subfield
`TauCeti.frobeniusFixedSubfield` for the exponent `q ^ r`. -/
theorem natCard_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow {r : ℕ} (hr : r ≠ 0) :
    Nat.card (fixedField (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ r))) =
      Fintype.card k ^ r := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card k (ringChar k)
  have : Fact (ringChar k).Prime := ⟨hp⟩
  have : CharP L (ringChar k) := charP_of_injective_algebraMap (algebraMap k L).injective _
  have h (x : L) :
      x ∈ fixedField (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ r)) ↔
        x ∈ frobeniusFixedSubfield L (ringChar k) (n * r) := by
    rw [mem_fixedField_zpowers_iff, AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, mem_frobeniusFixedSubfield, hn,
      ← pow_mul]
  rw [Nat.card_congr (Equiv.subtypeEquivRight h),
    card_frobeniusFixedSubfield L _ _ (mul_ne_zero n.ne_zero hr), hn, pow_mul]

/-- The fixed field of the `r`-th power of the arithmetic Frobenius of a separably closed algebraic
extension of a finite field `k` has degree `r` over `k`, for `r ≠ 0`. -/
theorem finrank_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow {r : ℕ} (hr : r ≠ 0) :
    Module.finrank k
      (fixedField (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ r))) = r := by
  have hcard := natCard_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow k L hr
  have : Finite
      (fixedField (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ r))) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have := Fintype.ofFinite
    (fixedField (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ r)))
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k)] at hcard
  exact Nat.pow_right_injective Fintype.one_lt_card hcard

/-- **Powers of the Frobenius near the identity.** Let `L` be a separably closed algebraic extension
of a finite field `k`. For every `n ≠ 0` there is a finite subset of `L` such that only powers
`φ ^ m` of the arithmetic Frobenius `φ` with `n ∣ m` fix all its elements. -/
theorem exists_finite_forall_frobeniusAlgEquivOfAlgebraic_zpow_dvd {n : ℕ} (hn : n ≠ 0) :
    ∃ S : Set L, S.Finite ∧ ∀ m : ℤ,
      (∀ c ∈ S, (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ m) c = c) → (n : ℤ) ∣ m := by
  -- The subfield of degree `n` over `k` has this property.
  let M := fixedField (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n))
  have hM : Module.finrank k M = n :=
    finrank_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow k L hn
  have : FiniteDimensional k M := .of_finrank_pos (hM ▸ Nat.pos_of_ne_zero hn)
  have : Finite M := Module.finite_of_finite k
  refine ⟨M, Set.toFinite _, fun m hm ↦ ?_⟩
  rw [← hM, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k M, orderOf_dvd_iff_zpow_eq_one,
    ← restrictNormalHom_frobeniusAlgEquivOfAlgebraic k L M, ← map_zpow]
  ext x
  rw [AlgEquiv.restrictNormalHom_apply]
  exact hm x x.property

end FrobeniusPow

/-! ## Exhaustion over an algebraic prime field -/

section Algebraic

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [Algebra.IsAlgebraic (ZMod p) K]

/-- **An algebraic extension of `ZMod p` is the union of its Frobenius-fixed subfields.** Every
element generates a finite extension of the prime field, and so is fixed by the `p ^ n`-power
Frobenius for the degree `n` of that extension.

Only algebraicity over the prime field is used, so the statement covers an algebraic closure of
`ZMod p` without assuming algebraic closedness. -/
theorem exists_mem_frobeniusFixedSubfield (x : K) :
    ∃ n ≠ 0, x ∈ frobeniusFixedSubfield K p n := by
  set E := IntermediateField.adjoin (ZMod p) ({x} : Set K)
  have hx : x ∈ E := IntermediateField.mem_adjoin_simple_self (ZMod p) x
  have _ : FiniteDimensional (ZMod p) E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have _ : Finite E := Module.finite_of_finite (ZMod p)
  refine ⟨Module.finrank (ZMod p) E, (Module.finrank_pos (R := ZMod p) (M := E)).ne', ?_⟩
  have hcard : Nat.card E.toSubfield = p ^ Module.finrank (ZMod p) E := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (E.mem_toSubfield ·))]
    exact (FiniteField.pow_finrank_eq_natCard p E).symm
  rw [← eq_frobeniusFixedSubfield_of_natCard K p _ hcard]
  exact (E.mem_toSubfield x).mpr hx

end Algebraic

end TauCeti

section

open IntermediateField FiniteField

variable {k L M : Type*} [Field k] [_root_.Finite k] [Field L] [Field M]
  [Algebra k L] [Algebra k M] [Algebra.IsAlgebraic k L] [Algebra.IsAlgebraic k M]

attribute [local instance low] Fintype.ofFinite

namespace AlgEquiv

variable (e : L ≃ₐ[k] M) (r : ℕ)

/-- An isomorphism of algebraic extensions of a finite field restricts to an isomorphism
of the fixed fields of the `r`-th powers of arithmetic Frobenius. For two algebraic closures
and positive `r`, this identifies their degree-`r` subextensions. -/
noncomputable def frobeniusFixedFieldCongr :
    fixedField (Subgroup.zpowers (frobeniusAlgEquivOfAlgebraic k L ^ r)) ≃ₐ[k]
      fixedField (Subgroup.zpowers (frobeniusAlgEquivOfAlgebraic k M ^ r)) :=
  e.fixedFieldZpowersCongr (e.toAlgHom.semiconj_frobeniusAlgEquivOfAlgebraic_pow r)

/-- Frobenius transport is the restriction along the intertwining of Frobenius powers. -/
theorem frobeniusFixedFieldCongr_def :
    e.frobeniusFixedFieldCongr r =
      e.fixedFieldZpowersCongr (e.toAlgHom.semiconj_frobeniusAlgEquivOfAlgebraic_pow r) :=
  (rfl)

@[simp]
theorem coe_frobeniusFixedFieldCongr_apply
    (x : fixedField (Subgroup.zpowers (frobeniusAlgEquivOfAlgebraic k L ^ r))) :
    (e.frobeniusFixedFieldCongr r x : M) = e x := by
  rw [frobeniusFixedFieldCongr_def]
  exact e.coe_fixedFieldZpowersCongr_apply
    (e.toAlgHom.semiconj_frobeniusAlgEquivOfAlgebraic_pow r) x

@[simp]
theorem frobeniusFixedFieldCongr_symm :
    (e.frobeniusFixedFieldCongr r).symm = e.symm.frobeniusFixedFieldCongr r := by
  ext x
  rw [coe_frobeniusFixedFieldCongr_apply, frobeniusFixedFieldCongr_def]
  exact e.coe_fixedFieldZpowersCongr_symm_apply
    (e.toAlgHom.semiconj_frobeniusAlgEquivOfAlgebraic_pow r) x

end AlgEquiv

end
