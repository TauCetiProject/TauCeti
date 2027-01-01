/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.DeltaRing.Distinguished
public import TauCeti.RingTheory.DeltaRing.Distinguished.LocalGenerator
public import TauCeti.RingTheory.DeltaRing.Localization

/-!
# Checks for distinguished elements

In `ℤ` with its unique `δ`-structure, `2` is distinguished for `p = 2` (`δ 2 = -1`), while `3` is
not distinguished for `p = 3` (`δ 3 = -8`), although `3 ∈ (3, φ 3) = (3)`: the criterion
`p ∈ (d, φ d)` needs `d` and `p` in the Jacobson radical, which is `0` in `ℤ`. The element `0` is
never distinguished in a nonzero `δ`-ring, while in the zero ring every element is distinguished.

In the localization `ℤ_(p)` of `ℤ` at `(p)`, with the `δ`-structure extending that of `ℤ`:
`δ p = 1 - p ^ (p - 1)`, `p` and its unit multiples `u * p` are distinguished, and `p ^ 2` is not.
Consistently, `p ∉ I + φ(I)` for `I = (p ^ 2)`, and `I` has no distinguished generator over any
faithfully flat `δ`-algebra.
-/

public section

namespace TauCeti.Examples

open DeltaRing

-- `2` is distinguished in `ℤ` for `p = 2`.
example : IsDistinguished 2 (2 : ℤ) := by
  rw [isDistinguished_iff, delta_int]
  norm_num

-- `3` is not distinguished in `ℤ` for `p = 3`, as `δ 3 = -8`.
example : ¬ IsDistinguished 3 (3 : ℤ) := by
  rw [isDistinguished_iff, delta_int, Int.isUnit_iff]
  norm_num

-- Yet `3 ∈ (3, φ 3)` in `ℤ`: the converse criterion needs the Jacobson radical hypotheses.
example : ((3 : ℕ) : ℤ) ∈ Ideal.span {(3 : ℤ), frobenius 3 ℤ 3} :=
  Ideal.subset_span (by simp)

-- `0` is not distinguished in a nonzero `δ`-ring.
example {A : Type*} [CommRing A] [Nontrivial A] (p : ℕ) [DeltaRing p A] :
    ¬ IsDistinguished p (0 : A) := by
  rw [isDistinguished_iff, delta_zero]
  exact not_isUnit_zero

-- In the zero ring every element is distinguished.
example (p : ℕ) [DeltaRing p PUnit] (d : PUnit) : IsDistinguished p d :=
  isDistinguished_iff.2 (isUnit_of_subsingleton _)

section Localization

variable (p : ℕ) [hp : Fact p.Prime]

/-- `(p)` is a prime ideal of `ℤ`. -/
local instance instIsPrimeSpanNatCast : (Ideal.span {(p : ℤ)}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.1 hp.out)

/-- The `δ`-structure on `ℤ_(p)` extending that of `ℤ`. -/
noncomputable local instance instDeltaRingLocalizationAtPrime :
    DeltaRing p (Localization.AtPrime (Ideal.span {(p : ℤ)})) :=
  localization (isUnit_algebraMap_frobenius_int (S := (Ideal.span {(p : ℤ)}).primeCompl))

/-- `p` lies in the Jacobson radical of `ℤ_(p)`, its maximal ideal. -/
private theorem natCast_mem_jacobson_localization :
    (p : Localization.AtPrime (Ideal.span {(p : ℤ)})) ∈
      Ring.jacobson (Localization.AtPrime (Ideal.span {(p : ℤ)})) := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal,
    show (p : Localization.AtPrime (Ideal.span {(p : ℤ)})) = algebraMap ℤ _ (p : ℤ) from
      (map_natCast _ _).symm,
    IsLocalization.AtPrime.to_map_mem_maximal_iff _ (Ideal.span {(p : ℤ)})]
  exact Ideal.subset_span (by simp)

-- In `ℤ_(p)`, `δ p = 1 - p ^ (p - 1)`.
example : delta p (p : Localization.AtPrime (Ideal.span {(p : ℤ)})) = 1 - (p : _) ^ (p - 1) :=
  delta_natCast_self

-- `p` is distinguished in `ℤ_(p)`.
example : IsDistinguished p (p : Localization.AtPrime (Ideal.span {(p : ℤ)})) :=
  isDistinguished_natCast_self (natCast_mem_jacobson_localization p)

-- `p ^ 2` is not distinguished in `ℤ_(p)`.
example : ¬ IsDistinguished p ((p : Localization.AtPrime (Ideal.span {(p : ℤ)})) ^ 2) :=
  not_isDistinguished_natCast_sq (natCast_mem_jacobson_localization p)

/-- `p ∉ I + φ(I)` for the ideal `I = (p ^ 2)` of `ℤ_(p)`. -/
private theorem natCast_notMem_sup_map_frobenius_span_sq :
    (p : Localization.AtPrime (Ideal.span {(p : ℤ)})) ∉
      Ideal.span {(p : Localization.AtPrime (Ideal.span {(p : ℤ)})) ^ 2} ⊔
        (Ideal.span {(p : Localization.AtPrime (Ideal.span {(p : ℤ)})) ^ 2}).map
          (frobenius p _) := by
  have hpJ := natCast_mem_jacobson_localization p
  rw [Ideal.map_span, Set.image_singleton, ← Ideal.span_insert,
    ← isDistinguished_iff_natCast_mem_span_frobenius (Ideal.pow_mem_of_mem _ hpJ 2 two_pos) hpJ]
  exact not_isDistinguished_natCast_sq hpJ

-- The ideal `(p ^ 2)` of `ℤ_(p)` has no distinguished generator over a faithfully flat `δ`-algebra.
example {B : Type*} [CommRing B] [DeltaRing p B]
    [Algebra (Localization.AtPrime (Ideal.span {(p : ℤ)})) B]
    [Module.FaithfullyFlat (Localization.AtPrime (Ideal.span {(p : ℤ)})) B]
    (hf : IsDeltaMap p (algebraMap (Localization.AtPrime (Ideal.span {(p : ℤ)})) B)) {d : B}
    (hd : (Ideal.span {(p : Localization.AtPrime (Ideal.span {(p : ℤ)})) ^ 2}).map
      (algebraMap _ B) = Ideal.span {d}) : ¬ IsDistinguished p d := fun h ↦
  natCast_notMem_sup_map_frobenius_span_sq p <|
    natCast_mem_sup_map_frobenius_of_faithfullyFlat hf <|
      h.natCast_mem_sup_map_frobenius (hd ▸ Ideal.mem_span_singleton_self d)

-- For a unit `u` of `ℤ_(p)`, `u * p` is distinguished.
example (u : (Localization.AtPrime (Ideal.span {(p : ℤ)}))ˣ) :
    IsDistinguished p ((u : Localization.AtPrime (Ideal.span {(p : ℤ)})) * p) :=
  (isDistinguished_natCast_self (natCast_mem_jacobson_localization p)).unit_mul u.isUnit
    (natCast_mem_jacobson_localization p)

end Localization

end TauCeti.Examples
