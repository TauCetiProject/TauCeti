/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Perfect.Basic

/-!
# Perfect fraction fields and residue fields, simple roots and imperfect fields

The fraction field of a perfect ring is perfect: `a / b = (a ^ (1 / p) / b ^ (1 / p)) ^ p`.
The same holds for its residue fields at prime ideals.

Over a perfect field irreducible polynomials are separable, so their roots in any domain over the
field are simple.

A field `k` of exponential characteristic `p` that is not perfect has prime characteristic `p`
and an element `t` that is not a `p`-th power. Such a witness supplies irreducible, purely
inseparable polynomials over imperfect fields: `T ^ p - t` is irreducible over `k`
(Mathlib's `irreducible_X_pow_sub_C_of_prime`), but it is the `p`-th power `(T - θ) ^ p` over a
field containing a `p`-th root `θ` of `t`. This is how counterexamples that need imperfectness are
built.

* `IsFractionRing.perfectRing`: the fraction field of a perfect ring is perfect.
* `Ideal.perfectRing_residueField`: the residue field of a perfect ring at a prime ideal is perfect.
* `Irreducible.nodup_aroots`: an irreducible polynomial over a perfect field has no repeated roots.
* `TauCeti.prime_and_exists_forall_pow_ne_of_not_perfectField`: `p` is prime and some `t : k` is
  not a `p`-th power.
-/

public section

open Polynomial

/-- **The fraction field of a perfect ring is perfect**: every `a / b` is the `p`-th power of
`a ^ (1 / p) / b ^ (1 / p)`. -/
theorem IsFractionRing.perfectRing (R : Type*) {K : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (p : ℕ) [ExpChar R p] [PerfectRing R p] : PerfectRing K p :=
  have := expChar_of_injective_algebraMap (IsFractionRing.injective R K) p
  PerfectRing.ofSurjective _ p fun z ↦ by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    refine ⟨algebraMap R K ((frobeniusEquiv R p).symm a) /
      algebraMap R K ((frobeniusEquiv R p).symm b), ?_⟩
    simp only [frobenius_def, div_pow, ← map_pow (algebraMap R K), frobeniusEquiv_symm_pow_p]

/-- The residue field of a perfect ring of exponential characteristic `p` at a prime ideal is
perfect. -/
instance Ideal.perfectRing_residueField {R : Type*} [CommRing R] (𝔭 : Ideal R) [𝔭.IsPrime] (p : ℕ)
    [hp : ExpChar R p] [PerfectRing R p] : PerfectRing 𝔭.ResidueField p := by
  cases hp with
  | zero => exact ⟨by simpa only [pow_one, Function.id_def] using Function.bijective_id⟩
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (R ⧸ 𝔭) p := TauCeti.charP_of_ringHom_of_prime (Ideal.Quotient.mk 𝔭) p
    have : PerfectRing (R ⧸ 𝔭) p := (inferInstance : 𝔭.IsPrime).isRadical.perfectRing_quotient p
    exact IsFractionRing.perfectRing (R ⧸ 𝔭) p

/-- An irreducible polynomial over a perfect field has no repeated roots in any domain over that
field. -/
theorem Irreducible.nodup_aroots {F : Type*} [Field F] [PerfectField F] {P : F[X]}
    (hP : Irreducible P) (L : Type*) [CommRing L] [IsDomain L] [Algebra F L] :
    (P.aroots L).Nodup :=
  nodup_roots (PerfectField.separable_of_irreducible hP).map

namespace TauCeti

/-- An imperfect field `k` of exponential characteristic `p` has prime characteristic `p` and an
element `t` that is not a `p`-th power. -/
theorem prime_and_exists_forall_pow_ne_of_not_perfectField {k : Type*} [Field k] (p : ℕ)
    [ExpChar k p] (hk : ¬PerfectField k) : p.Prime ∧ ∃ t : k, ∀ b : k, b ^ p ≠ t := by
  -- Since `k` is not perfect, its Frobenius map is not surjective.
  obtain ⟨t, ht⟩ : ∃ t : k, ∀ b : k, b ^ p ≠ t := by
    by_contra! h
    have : PerfectRing k p := .ofSurjective k p fun t ↦ by simpa [frobenius_def] using h t
    exact hk (PerfectRing.toPerfectField k p)
  -- The exponential characteristic is then not `1`, so it is prime.
  exact ⟨(expChar_is_prime_or_one k p).resolve_right fun h ↦ ht t (by simp [h]), t, ht⟩

end TauCeti
