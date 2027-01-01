/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.TranscendentalSeparable
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import TauCeti.FieldTheory.IntermediateField.Adjoin.AlgebraicIndependent

/-!
# Separability of extensions with a perfect top field

A finite extension `L / K` whose top field `L` is perfect is separable. Over the separable closure
`S` of `K` in `L`, the field `L` is finite and purely inseparable, so it has an exponent `e`: every
`q ^ e`-th power of `L` lies in `S`, where `q` is the exponential characteristic. When `L` is
perfect every element of `L` is such a power, so `S = L`.

Finiteness cannot be dropped: the perfect closure of `𝔽_p(t)` is perfect but purely inseparable
over `𝔽_p(t)`. Mathlib's `Algebra.IsAlgebraic.isSeparable_of_perfectField` is the statement for a
perfect base field; here only the top field is perfect.

In particular a finite extension whose top field is algebraically closed is Galois
(`IsGalois.of_isAlgClosed_top`): it is separable, and normal because every polynomial splits in an
algebraically closed field.

A field extension `E / k` is separably generated (Mathlib's `Algebra.IsSeparablyGenerated`) if it
has a transcendence basis `s` with `E` separable algebraic over `k(s)`. In positive
characteristic a perfect field is separably generated only in the trivial way: a perfect field
`E` of characteristic `p > 0` is separably generated over `k` exactly when it is separable
algebraic over `k`. If `E` were separable over `k(s)`, then `k(s)` would be perfect, but a member
of an algebraically independent family is never a `p`-th power in the field the family generates
(`AlgebraicIndependent.pow_ne_of_mem_adjoin`). In characteristic zero every transcendence basis is
separating (`IsTranscendenceBasis.isSeparable_adjoin`), since every field is perfect, so every
extension is separably generated; the characteristic hypothesis cannot be dropped.

Consequently, in characteristic `p > 0` a finitely generated perfect extension `E / k` is
separable algebraic. Over the relative perfect closure `k'` of `k` in `E`, which is perfect,
Mathlib's instance makes `E` separably generated, hence separable over `k'`. So `E` is algebraic,
hence finite, over `k`, and finite extensions with a perfect top field are separable.

This shows that finite generation cannot be dropped from Rosenlicht's criterion
`TauCeti.exists_isTranscendenceBasis_and_isSeparable_of_fixedField_eq_bot`: for a perfect field
`K` of positive characteristic, the `K`-automorphisms of the perfect closure of `K(t)` fix only
`K` (`TauCeti.RatFunc.fixedField_top_eq_bot_of_isPurelyInseparable`), but it is not separably
generated over `K` (`TauCeti.RatFunc.not_isSeparablyGenerated_of_perfectField_top`), and so it is
not finitely generated over `K` (`TauCeti.RatFunc.not_essFiniteType_of_perfectField_top`).

## Main results

* `Algebra.IsSeparable.of_perfectField_top`: a finite extension with perfect top field is
  separable.
* `IsGalois.of_isAlgClosed_top`: a finite extension with algebraically closed top field is Galois.
* `IsTranscendenceBasis.isSeparable_adjoin`, `Algebra.IsSeparablyGenerated.of_charZero`: in
  characteristic zero every transcendence basis is separating, so every extension is separably
  generated.
* `Algebra.isSeparablyGenerated_iff_isSeparable_of_perfectField_top`: a perfect field of positive
  characteristic is separably generated over `k` if and only if it is separable over `k`.
* `Algebra.isSeparable_of_essFiniteType_of_perfectField_top`: in positive characteristic, a finitely
  generated extension with perfect top field is separable.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §3, Lemma and Corollary, pp. 4–5.
* S. MacLane, *Modular fields. I. Separating transcendence bases*, Duke Math. J. 5 (1939),
  372–393.
-/

public section

namespace Algebra.IsSeparable

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- A finite field extension whose top field is perfect is separable. -/
theorem of_perfectField_top [PerfectField L] [FiniteDimensional K L] : Algebra.IsSeparable K L := by
  obtain ⟨q, _⟩ := ExpChar.exists K
  have : ExpChar L q := expChar_of_injective_algebraMap (algebraMap K L).injective q
  -- `L` is finite purely inseparable over the separable closure, so it has an exponent `e`.
  obtain ⟨e, he⟩ := (IsPurelyInseparable.hasExponent_iff' (separableClosure K L) L q).1
    inferInstance
  rw [← separableClosure.eq_top_iff]
  refine _root_.eq_top_iff.2 fun x _ ↦ ?_
  -- As `L` is perfect, `x` is a `q ^ e`-th power, hence lies in the separable closure.
  obtain ⟨y, rfl⟩ := (iterateFrobeniusEquiv L q e).surjective x
  obtain ⟨s, hs⟩ := he y
  rw [iterateFrobeniusEquiv_def, ← hs]
  exact s.property

end Algebra.IsSeparable

/-- A finite field extension whose top field is algebraically closed is Galois. -/
theorem IsGalois.of_isAlgClosed_top (K L : Type*) [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    [FiniteDimensional K L] : IsGalois K L :=
  have : Algebra.IsSeparable K L := .of_perfectField_top K L
  have : IsAlgClosure K L := ⟨inferInstance, Algebra.IsAlgebraic.of_finite K L⟩
  isGalois_iff.2 ⟨inferInstance, IsAlgClosure.normal K L⟩

/-- In characteristic zero every transcendence basis is separating: the extension is separable
over the subfield generated by the basis. -/
theorem IsTranscendenceBasis.isSeparable_adjoin {k E ι : Type*} [Field k] [Field E] [Algebra k E]
    [CharZero k] {x : ι → E} (hx : IsTranscendenceBasis k x) :
    Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) E :=
  have := hx.isAlgebraic_field
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- In characteristic zero every field extension is separably generated. -/
instance Algebra.IsSeparablyGenerated.of_charZero (k E : Type*) [Field k] [Field E] [Algebra k E]
    [CharZero k] : Algebra.IsSeparablyGenerated k E := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k E
  have := hs.isSeparable_adjoin
  exact ⟨s, hs, by rwa [Subtype.range_coe] at this⟩

namespace Algebra

/-- **A perfect field of positive characteristic is separably generated only when separable**:
if `E` is perfect and `k` has prime characteristic `p`, then `E / k` has a separating
transcendence basis if and only if `E` is separable algebraic over `k`.

The characteristic hypothesis cannot be dropped: in characteristic zero every field is perfect and
every transcendence basis is separating, while `ℚ(t)` is not algebraic over `ℚ`. -/
theorem isSeparablyGenerated_iff_isSeparable_of_perfectField_top (k E : Type*) [Field k] [Field E]
    [Algebra k E] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField E] :
    IsSeparablyGenerated k E ↔ Algebra.IsSeparable k E := by
  refine ⟨fun ⟨s, hs, hsep⟩ ↦ ?_, fun _ ↦ inferInstance⟩
  -- A separating transcendence basis is empty: `k(s)` is perfect, so its members are `p`-th powers.
  have : IsEmpty s := by
    refine ⟨fun y ↦ ?_⟩
    let L := IntermediateField.adjoin k (s : Set E)
    have := perfectField_of_isSeparable_of_perfectField_top L E
    have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
    have : ExpChar L p := .prime Fact.out
    obtain ⟨r, hr⟩ := surjective_frobenius L p ⟨y, IntermediateField.subset_adjoin k _ y.property⟩
    refine hs.1.pow_ne_of_mem_adjoin (Fact.out : p.Prime).one_lt y (r := r) ?_ ?_
    · simp
    · simpa [frobenius_def] using congrArg Subtype.val hr
  rw [isSeparable_iff_isSeparablyGenerated_and_isAlgebraic]
  exact ⟨⟨s, hs, hsep⟩, hs.isEmpty_iff_isAlgebraic.1 this⟩

/-- **A finitely generated perfect extension in positive characteristic is separable**: if `k`
has prime characteristic `p` and `E` is a perfect field essentially of finite type over `k`, then
`E` is separable algebraic over `k`.

The characteristic hypothesis cannot be dropped: in characteristic zero `ℚ(t)` is perfect and
finitely generated over `ℚ`, but not algebraic. -/
theorem isSeparable_of_essFiniteType_of_perfectField_top (k E : Type*) [Field k] [Field E]
    [Algebra k E] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField E] [EssFiniteType k E] :
    Algebra.IsSeparable k E := by
  -- Over the relative perfect closure `k'` of `k` in `E`, a perfect field, `E` is separable.
  let k' := perfectClosure k E
  have : CharP k' p := charP_of_injective_algebraMap (algebraMap k k').injective p
  have : EssFiniteType k' E := .of_comp k k' E
  have : Algebra.IsSeparable k' E :=
    (isSeparablyGenerated_iff_isSeparable_of_perfectField_top k' E p).1 inferInstance
  -- So `E` is algebraic, hence finite, over `k`.
  have : Algebra.IsAlgebraic k E := .trans k k' E
  have := finite_of_essFiniteType_of_isAlgebraic (F := k) (E := E)
  exact .of_perfectField_top k E

end Algebra
