/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Ramification
import TauCeti.NumberTheory.RamificationInertia.Galois

/-!
# Conjugation and the finite places of a quadratic field

Let `L / K` be a quadratic extension of number fields and `τ` its nontrivial automorphism. The
places of `L` with the same contraction as `v` are `v` and `τ • v`. They are different exactly when
the place below splits, that is, when `v` has ramification index and residue degree one over `K`.
For `K = ℚ`, if a rational number of odd `p`-adic valuation is a norm `x · τ x` from `L`, then `p`
is not inert.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.ramificationIdx_mul_inertiaDeg_eq_ite`: `e(v) f(v)` is `2` if
  `τ • v = v`, and `1` otherwise.
* `IsDedekindDomain.HeightOneSpectrum.under_asIdeal_eq_iff_eq_or_eq_smul`: the places with the same
  contraction as `v` are `v` and `τ • v`.
* `IsDedekindDomain.HeightOneSpectrum.natCast_mem_asIdeal_iff_eq_or_eq_smul`: the places above `p`
  are `v` and `τ • v`, for any one place `v` above `p`.
* `IsDedekindDomain.HeightOneSpectrum.inertiaDeg_eq_one_of_odd_padicValRat`: if `x · τ x = q` is
  rational of odd `p`-adic valuation, the places above `p` have residue degree one.
* `IsDedekindDomain.HeightOneSpectrum.odd_log_valuation_of_smul_eq`: if moreover `τ • v = v`, then
  `x` has odd valuation at `v`.
-/

public section

open NumberField WithZero
open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

section Relative

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  {τ : L ≃ₐ[K] L} (R : Type*) [CommRing R] [Algebra R (𝓞 L)] [IsGaloisGroup (L ≃ₐ[K] L) R (𝓞 L)]
  (v : HeightOneSpectrum (𝓞 L))

open Classical in
/-- **Decomposition of a place in a quadratic extension.** Let `L / K` be a quadratic extension with
conjugation `τ`, and `R` the ring of invariants of `𝓞 L`, for instance `ℤ` for `K = ℚ`. The product
of the ramification index and the residue degree of a finite place `v` of `L` over `R` is `2` if
`τ • v = v`, and `1` otherwise. -/
theorem ramificationIdx_mul_inertiaDeg_eq_ite [NumberField L] [IsDomain R]
    [Module.Flat R (𝓞 L)] (hτ : τ ≠ 1) :
    v.asIdeal.ramificationIdx R * v.asIdeal.inertiaDeg R = if τ • v = v then 2 else 1 := by
  have : Module.Finite R (𝓞 L) := .of_restrictScalars_finite ℤ R (𝓞 L)
  have : CharZero K := ((algebraMap K L).charZero_iff (algebraMap K L).injective).mpr inferInstance
  rw [← Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := R) (G := L ≃ₐ[K] L),
    ← HeightOneSpectrum.stabilizer_eq_stabilizer_asIdeal]
  split_ifs with h
  · rw [show MulAction.stabilizer (L ≃ₐ[K] L) v = ⊤ from ?_, Subgroup.card_top,
      Algebra.IsQuadraticExtension.card_algEquiv_eq_two]
    refine eq_top_iff.mpr fun σ _ ↦ ?_
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq K L hτ σ with rfl | rfl
    · exact one_mem _
    · exact h
  · refine Subgroup.card_eq_one.mpr (eq_bot_iff.mpr fun σ hσ ↦ ?_)
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq K L hτ σ with rfl | rfl
    · exact one_mem _
    · exact absurd hσ h

/-- **The places above a place in a quadratic extension.** Let `L / K` be a quadratic extension with
conjugation `τ`, and `R` the ring of invariants of `𝓞 L`. The finite places of `L` with the same
contraction to `R` as `v` are `v` and `τ • v`. -/
theorem under_asIdeal_eq_iff_eq_or_eq_smul (hτ : τ ≠ 1) {v' : HeightOneSpectrum (𝓞 L)} :
    v'.asIdeal.under R = v.asIdeal.under R ↔ v' = v ∨ v' = τ • v := by
  rw [← HeightOneSpectrum.mem_orbit_iff_under_asIdeal_eq (G := L ≃ₐ[K] L)]
  constructor
  · rintro ⟨σ, rfl⟩
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq K L hτ σ with rfl | rfl
    · exact .inl (one_smul _ _)
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact MulAction.mem_orbit_self _
    · exact MulAction.mem_orbit _ _

end Relative

variable {L : Type*} [Field L] [NumberField L] {τ : L ≃ₐ[ℚ] L} (v : HeightOneSpectrum (𝓞 L))

/-- **The places above a prime in a quadratic field.** In a quadratic field with conjugation `τ`,
the places above `p` are `v` and `τ • v`, for any one place `v` above `p`. -/
theorem natCast_mem_asIdeal_iff_eq_or_eq_smul {p : ℕ} [Fact p.Prime]
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hL : Module.finrank ℚ L = 2) (hτ : τ ≠ 1)
    {v' : HeightOneSpectrum (𝓞 L)} : (p : 𝓞 L) ∈ v'.asIdeal ↔ v' = v ∨ v' = τ • v := by
  have : Algebra.IsQuadraticExtension ℚ L := ⟨hL⟩
  rw [← TauCeti.NumberField.liesOver_span_natCast_iff v'.isPrime.ne_top, Ideal.liesOver_iff,
    Ideal.over_def v.asIdeal (Ideal.span {(p : ℤ)}), eq_comm,
    under_asIdeal_eq_iff_eq_or_eq_smul ℤ v hτ]

section Norm

variable {p : ℕ} [Fact p.Prime] [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] {q : ℚ} {x : L}

/-- If `x · τ x = q` has odd valuation at `p` and the place `v` above `p` is stable under
conjugation, then `v` is ramified, and twice the valuation of `x` at `v` is that of `q`. -/
private theorem ramificationIdx_eq_two_and_two_mul_log (hL : Module.finrank ℚ L = 2) (hτ : τ ≠ 1)
    (hq : Odd (padicValRat p q)) (hx : x * τ x = algebraMap ℚ L q) (hv : τ • v = v) :
    v.asIdeal.ramificationIdx ℤ = 2 ∧
      2 * log (v.valuation L x) = -(v.asIdeal.ramificationIdx ℤ * padicValRat p q) := by
  classical
  have : Algebra.IsQuadraticExtension ℚ L := ⟨hL⟩
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hτx : v.valuation L (τ x) = v.valuation L x :=
    (eq_smul_iff_forall_valuation_eq τ).mp hv.symm x
  have hlog : 2 * log (v.valuation L x) = -(v.asIdeal.ramificationIdx ℤ * padicValRat p q) := by
    rw [← log_exp (-(_ * padicValRat p q)), ← v.valuation_algebraMap_rat (L := L) hq0, ← hx,
      map_mul, hτx, ← sq, log_pow, nsmul_eq_mul, Nat.cast_ofNat]
  refine ⟨?_, hlog⟩
  have hef := ramificationIdx_mul_inertiaDeg_eq_ite ℤ v hτ
  rw [ite_eq_left hv] at hef
  refine ((Nat.dvd_prime Nat.prime_two).mp (Dvd.intro _ hef)).resolve_left fun h1 ↦ ?_
  rw [h1] at hlog
  grind

/-- **Odd norms and residue degrees.** In a quadratic field with conjugation `τ`, if the rational
number `x · τ x` has odd valuation at `p`, then the places above `p` have residue degree one. -/
theorem inertiaDeg_eq_one_of_odd_padicValRat (hL : Module.finrank ℚ L = 2) (hτ : τ ≠ 1)
    (hq : Odd (padicValRat p q)) (hx : x * τ x = algebraMap ℚ L q) :
    v.asIdeal.inertiaDeg ℤ = 1 := by
  classical
  have : Algebra.IsQuadraticExtension ℚ L := ⟨hL⟩
  have hef := ramificationIdx_mul_inertiaDeg_eq_ite ℤ v hτ
  split_ifs at hef with hv
  · rw [(ramificationIdx_eq_two_and_two_mul_log v hL hτ hq hx hv).1] at hef
    omega
  · exact Nat.eq_one_of_mul_eq_one_left hef

/-- **Odd norms at a nonsplit place.** In a quadratic field with conjugation `τ`, if the rational
number `x · τ x` has odd valuation at `p`, then `x` has odd valuation at a place above `p` that is
stable under conjugation. -/
theorem odd_log_valuation_of_smul_eq (hL : Module.finrank ℚ L = 2) (hτ : τ ≠ 1)
    (hq : Odd (padicValRat p q)) (hx : x * τ x = algebraMap ℚ L q) (hv : τ • v = v) :
    Odd (log (v.valuation L x)) := by
  obtain ⟨he, hlog⟩ := ramificationIdx_eq_two_and_two_mul_log v hL hτ hq hx hv
  rw [he] at hlog
  grind

end Norm

end IsDedekindDomain.HeightOneSpectrum
