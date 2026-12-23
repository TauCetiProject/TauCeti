/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.RingTheory.MilnorK.DifferentialSymbol
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.FunctionField.Frobenius
import TauCeti.FieldTheory.MilnorK.PDivisible
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.Kaehler.DeRham.LogarithmicForms
import TauCeti.RingTheory.Kaehler.PBasis

/-!
# The differential symbol modulo `p` of a field

Let `k` be a field of characteristic `p` over a base ring `A` whose image lies in `k ^ p`, for
instance `A = ℤ`. The theorem of Bloch, Kato and Gabber says that the differential symbol

`dlog : K_nᴹ(k)/p → ν(n)`, `{u₁, …, uₙ} ↦ u₁⁻¹ du₁ ∧ ⋯ ∧ uₙ⁻¹ duₙ`

(`TauCeti.MilnorK.dlogModP`) is an isomorphism onto the logarithmic `n`-forms for every `n`. This
file proves it in two cases:

* in degrees `n ≤ 1`, for every field `k`. In degree zero both sides are the prime field, and `k`
  may be replaced by a domain. In degree one this says that `kˣ/kˣᵖ` is the group of logarithmic
  `1`-forms: injectivity holds since `du = 0` only for `p`-th powers `u`, and surjectivity is
  Cartier's theorem (`TauCeti.KaehlerDeRham.mem_logarithmicForms_one_iff`);
* in every degree `n`, for fields `k` with `[k : k ^ p] ≤ p`, such as one-variable function fields
  over a perfect field. Here both sides vanish for `n ≥ 2`: the space `Ω[k⁄A]` has dimension at most
  one, and `K_nᴹ(k)` is `p`-divisible by the norm argument of Bass and Tate
  (`TauCeti.MilnorK.surjective_nsmul_degree_of_rank_le`).

## Main results

* `TauCeti.MilnorK.bijective_dlogModP_zero`: `K_0ᴹ(R)/p = ℤ/p → ν(0)` is an isomorphism for a
  domain `R`.
* `TauCeti.MilnorK.bijective_dlogModP_one`: `K_1ᴹ(k)/p = kˣ/kˣᵖ → ν(1)` is an isomorphism.
* `TauCeti.MilnorK.bijective_dlogModP_of_rank_le`: `K_nᴹ(k)/p → ν(n)` is an isomorphism for every
  `n` when `[k : k ^ p] ≤ p`.
* `TauCeti.IsFunctionField.bijective_dlogModP`: the same for every one-variable function field over
  a perfect field.

## References

* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §2.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Section III.7, Theorem 7.7.2.
-/

public section

open KaehlerDifferential

namespace TauCeti

namespace MilnorK

variable (p : ℕ) [Fact p.Prime] {A k : Type*} [CommRing A] [Field k] [CharP k p] [Algebra A k]

/-- **The differential symbol modulo `p` in degree zero**: for a domain `R` of characteristic `p`,
`K_0ᴹ(R)/p = ℤ/p` maps isomorphically onto the logarithmic `0`-forms of `R`, the elements of its
prime field. -/
theorem bijective_dlogModP_zero {R : Type*} [CommRing R] [IsDomain R] [CharP R p] [Algebra A R] :
    Function.Bijective (dlogModP p A (R := R) 0) := by
  constructor
  · rw [injective_dlogModP_iff]
    intro x hx h
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, (m : MilnorK R) = x :=
      ⟨degreeZeroEquiv.symm ⟨x, hx⟩, by
        rw [← coe_degreeZeroEquiv, LinearEquiv.apply_symm_apply]⟩
    rw [map_intCast, ← map_intCast (algebraMap R (ExteriorAlgebra R Ω[R⁄A])),
      ExteriorAlgebra.algebraMap_eq_zero_iff, CharP.intCast_eq_zero_iff R p] at h
    obtain ⟨c, rfl⟩ := h
    exact ⟨c, SetLike.intCast_mem_graded _ c, by simp⟩
  · rw [surjective_dlogModP_iff]
    intro ω hω
    obtain ⟨a, ha, rfl⟩ := (KaehlerDeRham.mem_logarithmicForms_zero_iff p).mp hω
    -- In the fraction field, the solutions of `a ^ p = a` are the elements of the prime field.
    obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p (FractionRing R)).mp
      ((Subfield.mem_bot_iff_pow_eq_self (FractionRing R) p).mpr
        (by rw [← map_pow, ha] : algebraMap R (FractionRing R) a ^ p = _))
    obtain rfl : (m : R) = a :=
      IsFractionRing.injective R (FractionRing R) (by rw [map_intCast, hm])
    exact ⟨m, SetLike.intCast_mem_graded _ m, by simp⟩

variable (hA : ∀ r : A, algebraMap A k r ∈ (frobenius k p).fieldRange)
include hA

/-- **The differential symbol modulo `p` in degree one**: for a field `k` of characteristic `p`,
`u ↦ u⁻¹ du` identifies `K_1ᴹ(k)/p = kˣ/kˣᵖ` with the logarithmic `1`-forms of `k`, over any base
ring `A` whose image lies in `k ^ p`. -/
theorem bijective_dlogModP_one : Function.Bijective (dlogModP p A (R := k) 1) := by
  refine ⟨(injective_dlogModP_iff p A).mpr fun x hx ↦ (dlog_eq_zero_iff_exists_nsmul_eq hA hx).mp,
    (surjective_dlogModP_iff p A).mpr fun ω hω ↦ ?_⟩
  obtain ⟨u, rfl⟩ := (KaehlerDeRham.mem_logarithmicForms_one_iff p).mp hω
  exact ⟨ofUnit u, ofUnit_mem_degree_one u, dlog_ofUnit u⟩

/-- **The Bloch–Kato–Gabber theorem for fields of imperfection degree at most one**: if `k` has
characteristic `p` and `[k : k ^ p] ≤ p`, the differential symbol `K_nᴹ(k)/p → ν(n)` is an
isomorphism onto the logarithmic `n`-forms for every `n`, over any base ring `A` whose image lies in
`k ^ p`. For `n ≥ 2` both sides are zero. -/
theorem bijective_dlogModP_of_rank_le (hrank : Module.rank (frobenius k p).fieldRange k ≤ p)
    (n : ℕ) : Function.Bijective (dlogModP p A (R := k) n) := by
  match n with
  | 0 => exact bijective_dlogModP_zero p
  | 1 => exact bijective_dlogModP_one p hA
  | n + 2 =>
    have hdim : Module.finrank k Ω[k⁄A] ≤ 1 :=
      finrank_kaehlerDifferential_le_of_rank_le_pow p A (by simpa using hrank)
    have : FiniteDimensional k Ω[k⁄A] := (finiteDimensional_kaehlerDifferential_iff p A k hA).mpr
      (Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0))
    refine ⟨(injective_dlogModP_iff p A).mpr fun x hx _ ↦ ?_,
      (surjective_dlogModP_iff p A).mpr fun ω hω ↦ ⟨0, zero_mem _, ?_⟩⟩
    · obtain ⟨y, hy⟩ := surjective_nsmul_degree_of_rank_le p hrank (Nat.le_add_left 2 n) ⟨x, hx⟩
      exact ⟨y, y.property, congr(Subtype.val $hy)⟩
    · rw [map_zero]
      exact congr(Subtype.val $(exteriorPower.eq_zero_of_finrank_lt (n + 2) (by omega)
        ⟨ω, ((KaehlerDeRham.mem_logarithmicForms_iff p A k).mp hω).1⟩)).symm

end MilnorK

namespace IsFunctionField

variable {F K A : Type*} [Field F] [Field K] [Algebra F K] [CommRing A] [Algebra A K]

/-- **The Bloch–Kato–Gabber theorem for function fields of curves**: for a one-variable function
field `K` over a perfect field, of characteristic `p`, the differential symbol `K_nᴹ(K)/p → ν(n)` is
an isomorphism for every `n`, over any base ring `A` whose image lies in `K ^ p`. -/
theorem bijective_dlogModP [PerfectField F] (hK : TauCeti.IsFunctionField F K) (p : ℕ)
    [Fact p.Prime] [CharP K p] (hA : ∀ r : A, algebraMap A K r ∈ (frobenius K p).fieldRange)
    (n : ℕ) : Function.Bijective (MilnorK.dlogModP p A (R := K) n) := by
  have hfin := hK.finrank_fieldRange_frobenius p
  have : FiniteDimensional (frobenius K p).fieldRange K :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact (Fact.out : p.Prime).pos)
  exact MilnorK.bijective_dlogModP_of_rank_le p hA
    (by rw [← Module.finrank_eq_rank, hfin]) n

end IsFunctionField

end TauCeti
