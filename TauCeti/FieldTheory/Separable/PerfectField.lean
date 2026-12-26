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
import TauCeti.FieldTheory.PurelyInseparable.PerfectClosure
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Extensions with a perfect top field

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

Without finiteness, a perfect top field `L` of characteristic `p > 0` is separably generated over
`K` only when `L / K` is algebraic (`Algebra.IsSeparablyGenerated.isAlgebraic_of_perfectRing`),
hence separable (`Algebra.isSeparablyGenerated_iff_isSeparable_of_perfectRing`). For a member `x`
of a transcendence basis `s`, the `p`-th root of `x` in `L` would be separable and purely
inseparable over `K(s)`, so it would lie in `K(s)`, where `x` is not a `p`-th power
(`AlgebraicIndependent.pow_ne_of_mem_adjoin`). The perfect closure of `𝔽_p(t)` is transcendental
over `𝔽_p`, so it is not separably generated.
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

namespace Algebra.IsSeparablyGenerated

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **A perfect field of positive characteristic is separably generated only when it is
algebraic.** If `L` is perfect of characteristic `p > 0` and `L / K` has a separating transcendence
basis, then `L` is algebraic over `K`, so the basis is empty. -/
theorem isAlgebraic_of_perfectRing (p : ℕ) [CharP L p] [PerfectRing L p]
    [Algebra.IsSeparablyGenerated K L] : Algebra.IsAlgebraic K L := by
  -- `p` is prime: in characteristic zero, `x ↦ x ^ 0` is constant, so `L` is not perfect for `0`.
  have hp : p.Prime := (CharP.char_is_prime_or_zero L p).resolve_right fun h ↦ by
    subst h
    exact zero_ne_one ((PerfectRing.bijective_frobenius (R := L) (p := 0)).1
      (by simp only [pow_zero]))
  have : ExpChar L p := .prime hp
  obtain ⟨s, hs, hsep⟩ := Algebra.IsSeparablyGenerated.isSeparable (k := K) (K := L)
  refine hs.isEmpty_iff_isAlgebraic.1 ⟨fun ⟨x, hx⟩ ↦ ?_⟩
  -- The `p`-th root `y` of `x` is separable over `K(s)` and has `p`-th power in `K(s)`, so it lies
  -- in `K(s)`; but `x` is not a `p`-th power there.
  have : ExpChar (IntermediateField.adjoin K s) p :=
    (algebraMap (IntermediateField.adjoin K s) L).expChar (FaithfulSMul.algebraMap_injective _ L) p
  obtain ⟨y, hy⟩ := surjective_frobenius L p x
  refine TauCeti.pow_ne_algebraMap_of_isSeparable (F := IntermediateField.adjoin K s) p
    (a := ⟨x, IntermediateField.subset_adjoin K s hx⟩) (fun c hc ↦ ?_) y hy
  refine hs.1.pow_ne_of_mem_adjoin ⟨x, hx⟩ hp.one_lt ?_ congr(($hc : L))
  rw [Subtype.range_coe]
  exact c.property

end Algebra.IsSeparablyGenerated

/-- **A perfect field of positive characteristic is separably generated exactly when it is
separable algebraic.** For `L` perfect of characteristic `p > 0`, a separating transcendence basis
of `L / K` exists only when `L / K` is separable algebraic. -/
theorem Algebra.isSeparablyGenerated_iff_isSeparable_of_perfectRing (K L : Type*) [Field K]
    [Field L] [Algebra K L] (p : ℕ) [CharP L p] [PerfectRing L p] :
    Algebra.IsSeparablyGenerated K L ↔ Algebra.IsSeparable K L :=
  ⟨fun _ ↦ (Algebra.isSeparable_iff_isSeparablyGenerated_and_isAlgebraic K L).2
    ⟨‹_›, Algebra.IsSeparablyGenerated.isAlgebraic_of_perfectRing p⟩, fun _ ↦ inferInstance⟩

/-- A finite field extension whose top field is algebraically closed is Galois. -/
theorem IsGalois.of_isAlgClosed_top (K L : Type*) [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    [FiniteDimensional K L] : IsGalois K L :=
  have : Algebra.IsSeparable K L := .of_perfectField_top K L
  have : IsAlgClosure K L := ⟨inferInstance, Algebra.IsAlgebraic.of_finite K L⟩
  isGalois_iff.2 ⟨inferInstance, IsAlgClosure.normal K L⟩
