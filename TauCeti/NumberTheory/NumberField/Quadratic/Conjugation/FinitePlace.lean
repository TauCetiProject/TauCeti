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
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Galois
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Ramification
import TauCeti.NumberTheory.RamificationInertia.Galois

/-!
# Conjugation and the finite places of a quadratic field

Let `L / K` be a quadratic extension of number fields and `τ` its nontrivial automorphism. The
places of `L` with the same contraction as `v` are `v` and `τ • v`. They are different exactly when
the place below splits, that is, when `v` has ramification index and residue degree one over `K`.
If an element of `K` of odd valuation at a place `u` is a norm `x · τ x` from `L`, then `u` is not
inert.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.ramificationIdx_mul_inertiaDeg_eq_ite`: `e(v) f(v)` is `2` if
  `τ • v = v`, and `1` otherwise.
* `IsDedekindDomain.HeightOneSpectrum.under_asIdeal_eq_iff_eq_or_eq_smul`: the places with the same
  contraction as `v` are `v` and `τ • v`.
* `IsDedekindDomain.HeightOneSpectrum.finprod_under_asIdeal_eq_ite`,
  `IsDedekindDomain.HeightOneSpectrum.finprod_liesOver_eq_ite`: a product over these places, in
  terms of `v` and `τ • v`.
* `IsDedekindDomain.HeightOneSpectrum.natCast_mem_asIdeal_iff_eq_or_eq_smul`: for `K = ℚ`, the
  places above a prime number `p` are `v` and `τ • v`, for any one place `v` above `p`.
* `IsDedekindDomain.HeightOneSpectrum.two_mul_log_valuation_of_smul_eq`: if `v` lies above `u` and
  `τ • v = v`, then twice the valuation of `x` at `v` is `e(v)` times that of `x · τ x ∈ K` at `u`.
* `IsDedekindDomain.HeightOneSpectrum.inertiaDeg_eq_one_of_odd_log_valuation`: if `x · τ x ∈ K` has
  odd valuation at `u`, the places above `u` have residue degree one.
* `IsDedekindDomain.HeightOneSpectrum.valuation_eq_of_smul_eq`: if moreover `v` lies above `u` and
  `τ • v = v`, then `x` has the valuation at `v` that `x · τ x` has at `u`. In particular this
  valuation is odd (`IsDedekindDomain.HeightOneSpectrum.odd_log_valuation_of_smul_eq`).
* `IsDedekindDomain.HeightOneSpectrum.inertiaDeg_eq_one_of_odd_padicValRat`,
  `IsDedekindDomain.HeightOneSpectrum.odd_log_valuation_of_odd_padicValRat`: the same for `K = ℚ`,
  in terms of the `p`-adic valuation.
* `IsDedekindDomain.HeightOneSpectrum.two_mul_log_valuation_rat_of_smul_eq`,
  `IsDedekindDomain.HeightOneSpectrum.even_log_valuation_iff_of_ramificationIdx_eq_two`: for
  `K = ℚ` and `τ • v = v`, the valuation of `x` in terms of the `p`-adic valuation of `x · τ x`, and
  its parity if `v` is ramified.
-/

public section

open NumberField WithZero
open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

section Relative

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  {τ : L ≃ₐ[K] L} (R : Type*) [CommRing R] [Algebra R (𝓞 L)] (v : HeightOneSpectrum (𝓞 L))

open Classical in
/-- **Decomposition of a place in a quadratic extension.** Let `L / K` be a quadratic extension with
conjugation `τ`, and `R` the ring of invariants of `𝓞 L`, for instance `ℤ` for `K = ℚ`. The product
of the ramification index and the residue degree of a finite place `v` of `L` over `R` is `2` if
`τ • v = v`, and `1` otherwise. -/
theorem ramificationIdx_mul_inertiaDeg_eq_ite [IsGaloisGroup (L ≃ₐ[K] L) R (𝓞 L)] [NumberField L]
    [IsDomain R] [Module.Flat R (𝓞 L)] (hτ : τ ≠ 1) :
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
    · exact MulAction.mem_stabilizer_iff.mpr h
  · refine Subgroup.card_eq_one.mpr (eq_bot_iff.mpr fun σ hσ ↦ ?_)
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq K L hτ σ with rfl | rfl
    · exact one_mem _
    · exact absurd (MulAction.mem_stabilizer_iff.mp hσ) h

/-- **The places above a place in a quadratic extension.** Let `L / K` be a quadratic extension with
conjugation `τ`, and `R` the ring of invariants of `𝓞 L`. The finite places of `L` with the same
contraction to `R` as `v` are `v` and `τ • v`. -/
theorem under_asIdeal_eq_iff_eq_or_eq_smul [IsGaloisGroup (L ≃ₐ[K] L) R (𝓞 L)] (hτ : τ ≠ 1)
    {v' : HeightOneSpectrum (𝓞 L)} :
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

/-- **Products over the places above a place in a quadratic extension.** Let `L / K` be a quadratic
extension with conjugation `τ`, and `R` the ring of invariants of `𝓞 L`. A product over the finite
places of `L` with the same contraction to `R` as `v` is its factor at `v` if `τ • v = v`, and the
product of its factors at `v` and `τ • v` otherwise. -/
theorem finprod_under_asIdeal_eq_ite [IsGaloisGroup (L ≃ₐ[K] L) R (𝓞 L)] (hτ : τ ≠ 1) {M : Type*}
    [CommMonoid M] (g : HeightOneSpectrum (𝓞 L) → M) [Decidable (τ • v = v)] :
    ∏ᶠ (v' : HeightOneSpectrum (𝓞 L)) (_ : v'.asIdeal.under R = v.asIdeal.under R), g v' =
      if τ • v = v then g v else g v * g (τ • v) := by
  simp only [under_asIdeal_eq_iff_eq_or_eq_smul R v hτ]
  split_ifs with h
  · simp only [h, or_self, finprod_cond_eq_left]
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using finprod_mem_pair (Ne.symm h)

variable {R} in
/-- `IsDedekindDomain.HeightOneSpectrum.finprod_under_asIdeal_eq_ite` for the product over the
places of `L` above the prime `p` of `R`, in terms of one of them. -/
theorem finprod_liesOver_eq_ite [IsGaloisGroup (L ≃ₐ[K] L) R (𝓞 L)] (hτ : τ ≠ 1) (p : Ideal R)
    [v.asIdeal.LiesOver p] {M : Type*} [CommMonoid M] (g : HeightOneSpectrum (𝓞 L) → M)
    [Decidable (τ • v = v)] :
    ∏ᶠ v' : {v' : HeightOneSpectrum (𝓞 L) // v'.asIdeal.LiesOver p}, g v'.val =
      if τ • v = v then g v else g v * g (τ • v) := by
  rw [finprod_subtype_eq_finprod_cond fun v' : HeightOneSpectrum (𝓞 L) ↦ v'.asIdeal.LiesOver p,
    ← finprod_under_asIdeal_eq_ite R v hτ g]
  simp only [Ideal.liesOver_iff, Ideal.over_def v.asIdeal p, eq_comm]

section Norm

variable {R} [NumberField L] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R (𝓞 L) L] (u : HeightOneSpectrum R)
  [v.asIdeal.LiesOver u.asIdeal] {q : K} {x : L}

omit [Algebra.IsQuadraticExtension K L] in
/-- **Valuations and norms at a stable place.** Let `v` be a place of `L` above the place `u` of `K`
that is stable under the automorphism `τ`. If `x · τ x = q ∈ K`, then twice the valuation of `x` at
`v` is the ramification index of `v` times the valuation of `q` at `u`. -/
theorem two_mul_log_valuation_of_smul_eq (hx : x * τ x = algebraMap K L q) (hv : τ • v = v) :
    2 * log (v.valuation L x) = v.asIdeal.ramificationIdx R * log (u.valuation K q) := by
  have : FaithfulSMul R (𝓞 L) := .of_field_isFractionRing R (𝓞 L) K L
  have h := congrArg log (congrArg (v.valuation L) hx)
  rw [map_mul, (eq_smul_iff_forall_valuation_eq τ).mp hv.symm x, ← sq, ← valuation_liesOver L u v,
    log_pow, log_pow] at h
  simpa using h

/-- If `x · τ x = q` has odd valuation at the place `u` below `v` and `v` is stable under `τ`, then
`v` has residue degree one, and `x` has the valuation at `v` that `q` has at `u`. -/
private theorem inertiaDeg_eq_one_and_valuation_eq (hq : Odd (log (u.valuation K q)))
    (hx : x * τ x = algebraMap K L q) (hv : τ • v = v) :
    v.asIdeal.inertiaDeg R = 1 ∧ v.valuation L x = u.valuation K q := by
  classical
  have : FaithfulSMul R (𝓞 L) := .of_field_isFractionRing R (𝓞 L) K L
  have : CharZero K := ((algebraMap K L).charZero_iff (algebraMap K L).injective).mpr inferInstance
  have : IsGaloisGroup (L ≃ₐ[K] L) R (𝓞 L) :=
    TauCeti.NumberField.RingOfIntegers.isGaloisGroup _ R K L
  have hlog := two_mul_log_valuation_of_smul_eq v u hx hv
  -- So `e` is even, and `e f` divides `2`; hence `e = 2` and `f = 1`.
  obtain ⟨k, hk⟩ : Even (v.asIdeal.ramificationIdx R) := by
    rw [← Int.even_natCast]
    exact (Int.even_mul.mp (hlog ▸ even_two_mul _)).resolve_right (Int.not_even_iff_odd.mpr hq)
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L
  have hef := ramificationIdx_mul_inertiaDeg_eq_ite R v hσ
  rw [hk, ← two_mul, mul_assoc] at hef
  have hkf : k * v.asIdeal.inertiaDeg R = 1 := by split_ifs at hef <;> omega
  obtain rfl := Nat.eq_one_of_mul_eq_one_right hkf
  refine ⟨Nat.eq_one_of_mul_eq_one_left hkf, ?_⟩
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hx0 : x ≠ 0 :=
    left_ne_zero_of_mul (hx.trans_ne ((map_ne_zero (algebraMap K L)).mpr hq0))
  rw [hk] at hlog
  push_cast at hlog
  rw [← exp_log (x := v.valuation L x) (by simpa using hx0),
    ← exp_log (x := u.valuation K q) (by simpa using hq0)]
  exact congrArg exp (by linarith)

/-- **Odd norms and residue degrees.** Let `τ` be an automorphism of the quadratic extension
`L / K`. If `x · τ x ∈ K` has odd valuation at a place `u` of `K`, then the places of `L` above `u`
have residue degree one. -/
theorem inertiaDeg_eq_one_of_odd_log_valuation (hq : Odd (log (u.valuation K q)))
    (hx : x * τ x = algebraMap K L q) : v.asIdeal.inertiaDeg R = 1 := by
  classical
  by_cases hv : τ • v = v
  · exact (inertiaDeg_eq_one_and_valuation_eq v u hq hx hv).1
  · have : FaithfulSMul R (𝓞 L) := .of_field_isFractionRing R (𝓞 L) K L
    have : CharZero K :=
      ((algebraMap K L).charZero_iff (algebraMap K L).injective).mpr inferInstance
    have : IsGaloisGroup (L ≃ₐ[K] L) R (𝓞 L) :=
      TauCeti.NumberField.RingOfIntegers.isGaloisGroup _ R K L
    have hef := ramificationIdx_mul_inertiaDeg_eq_ite R v (τ := τ)
      (by rintro rfl; exact hv (one_smul _ v))
    rw [ite_eq_right hv] at hef
    exact Nat.eq_one_of_mul_eq_one_left hef

/-- **Valuations at a nonsplit place.** Let `τ` be an automorphism of the quadratic extension
`L / K`. If `x · τ x = q ∈ K` has odd valuation at a place `u` of `K`, then `x` has the same
valuation as `q` at every place of `L` above `u` that is stable under `τ`. For instance, `x` is a
uniformizer there if `q` is one at `u`. -/
theorem valuation_eq_of_smul_eq (hq : Odd (log (u.valuation K q)))
    (hx : x * τ x = algebraMap K L q) (hv : τ • v = v) : v.valuation L x = u.valuation K q :=
  (inertiaDeg_eq_one_and_valuation_eq v u hq hx hv).2

/-- **Odd norms at a nonsplit place.** Let `τ` be an automorphism of the quadratic extension
`L / K`. If `x · τ x ∈ K` has odd valuation at a place `u` of `K`, then `x` has odd valuation at
every place of `L` above `u` that is stable under `τ`. -/
theorem odd_log_valuation_of_smul_eq (hq : Odd (log (u.valuation K q)))
    (hx : x * τ x = algebraMap K L q) (hv : τ • v = v) : Odd (log (v.valuation L x)) :=
  valuation_eq_of_smul_eq v u hq hx hv ▸ hq

end Norm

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

/-- **Odd norms and residue degrees over `ℚ`.** Let `τ` be an automorphism of a quadratic field.
If the rational number `x · τ x` has odd valuation at `p`, then the places above `p` have residue
degree one. -/
theorem inertiaDeg_eq_one_of_odd_padicValRat (hL : Module.finrank ℚ L = 2)
    (hq : Odd (padicValRat p q)) (hx : x * τ x = algebraMap ℚ L q) :
    v.asIdeal.inertiaDeg ℤ = 1 := by
  have : Algebra.IsQuadraticExtension ℚ L := ⟨hL⟩
  obtain ⟨u, _, hu⟩ :=
    Rat.HeightOneSpectrum.exists_liesOver_and_valuation_eq_exp_neg_padicValRat (p := p) v.asIdeal
  refine v.inertiaDeg_eq_one_of_odd_log_valuation u (q := q) ?_ hx
  rwa [hu q (by rintro rfl; simp at hq), log_exp, odd_neg]

/-- **Odd norms at a nonsplit place over `ℚ`.** Let `τ` be an automorphism of a quadratic
field. If the rational number `x · τ x` has odd valuation at `p`, then `x` has odd valuation at
every place above `p` that is stable under `τ`. -/
theorem odd_log_valuation_of_odd_padicValRat (hL : Module.finrank ℚ L = 2)
    (hq : Odd (padicValRat p q)) (hx : x * τ x = algebraMap ℚ L q) (hv : τ • v = v) :
    Odd (log (v.valuation L x)) := by
  have : Algebra.IsQuadraticExtension ℚ L := ⟨hL⟩
  obtain ⟨u, _, hu⟩ :=
    Rat.HeightOneSpectrum.exists_liesOver_and_valuation_eq_exp_neg_padicValRat (p := p) v.asIdeal
  refine v.odd_log_valuation_of_smul_eq u (q := q) ?_ hx hv
  rwa [hu q (by rintro rfl; simp at hq), log_exp, odd_neg]

/-- **Valuations and norms at a stable place over `ℚ`.** Let `v` be a place above `p` that is stable
under the automorphism `τ` of `L`. If `x · τ x` is the rational number `q`, then twice the valuation
of `x` at `v` is `-e v_p(q)`, where `e` is the ramification index of `v`. -/
theorem two_mul_log_valuation_rat_of_smul_eq (hx : x * τ x = algebraMap ℚ L q) (hv : τ • v = v) :
    2 * log (v.valuation L x) = -(v.asIdeal.ramificationIdx ℤ * padicValRat p q) := by
  obtain ⟨u, _, hu⟩ :=
    Rat.HeightOneSpectrum.exists_liesOver_and_valuation_eq_exp_neg_padicValRat (p := p) v.asIdeal
  rcases eq_or_ne q 0 with rfl | hq
  · obtain rfl : x = 0 := by simpa using hx
    simp
  · rw [v.two_mul_log_valuation_of_smul_eq u hx hv, hu q hq, log_exp, mul_neg]

/-- **Parity of valuations at a ramified place.** Let `v` be a place above `p` of ramification index
two that is stable under the automorphism `τ` of `L`. If `x · τ x` is the rational number `q`, then
`x` has even valuation at `v` exactly when `q` has even valuation at `p`. -/
theorem even_log_valuation_iff_of_ramificationIdx_eq_two (hx : x * τ x = algebraMap ℚ L q)
    (hv : τ • v = v) (he : v.asIdeal.ramificationIdx ℤ = 2) :
    Even (log (v.valuation L x)) ↔ Even (padicValRat p q) := by
  have h := v.two_mul_log_valuation_rat_of_smul_eq (p := p) hx hv
  rw [he, Nat.cast_ofNat, ← mul_neg] at h
  rw [mul_left_cancel₀ two_ne_zero h, even_neg]

end Norm

end IsDedekindDomain.HeightOneSpectrum
