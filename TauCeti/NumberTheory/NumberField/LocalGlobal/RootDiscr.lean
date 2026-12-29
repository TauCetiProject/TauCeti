/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Discriminant
import TauCeti.NumberTheory.NumberField.Discriminant.Relative
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Index

/-!
# The root discriminant of a Galois number field from its completions

Let `L` be a Galois number field of degree `n`, `p` a rational prime and `𝔭` a prime of `L` above
`p`. The `p`-adic valuation of the discriminant of `L` is

`v_p(|d_L|) = n · δ(L_𝔭/ℚ_p)`,

where `δ(L_𝔭/ℚ_p) = d(L_𝔭/ℚ_p) / e(L_𝔭/ℚ_p)` is the normalized different of the completion
(`TauCeti.localRootDiscrExp`), taken over the completion of `ℚ` at `p`. Indeed the `g` primes above
`p` are conjugate, with the same residue degree `f` and different exponent `d`, so
`v_p(|d_L|) = g f d`, and `g e f = n`. Hence `p` contributes the factor `p ^ δ(L_𝔭/ℚ_p)` to the
root discriminant `rd(L) = |d_L| ^ (1/n)`, whichever prime `𝔭` above `p` is chosen.

For a Galois field ramified at the single prime `p` this gives `rd(L) = p ^ δ(L_𝔭/ℚ_p)`, and, when
`p` is moreover tamely ramified with ramification index `e`, `rd(L) = p ^ (1 - 1/e)`. These are the
values that, compared with lower bounds for root discriminants, bound the degree of such fields.

## Main results

* `TauCeti.NumberField.padicValNat_natAbs_discr_eq_finrank_mul_localRootDiscrExp`: for `L/ℚ`
  Galois, `v_p(|d_L|) = [L : ℚ] · δ(L_𝔭/ℚ_p)`.
* `TauCeti.NumberField.rootDiscr_eq_rpow_localRootDiscrExp`: if `L/ℚ` is Galois and `p` is the only
  prime dividing its discriminant, then `rd(L) = p ^ δ(L_𝔭/ℚ_p)`.
* `TauCeti.NumberField.rootDiscr_eq_rpow_one_sub_inv_ramificationIdx`: if moreover `p` does not
  divide the ramification index `e` of `𝔭`, then `rd(L) = p ^ (1 - 1/e)`.

## References

* J. W. Jones, *Wild ramification bounds and simple group Galois extensions ramified only at 2*,
  §1.1 and §3.1.
* J.-M. Fontaine, *Il n'y a pas de variété abélienne sur Z*, Invent. Math. 81 (1985), §3.
* J. Neukirch, *Algebraic Number Theory*, Chapter III, §2.
-/

public section

open IsDedekindDomain Module _root_.NumberField
open scoped AdicCompletionExtension

namespace TauCeti.NumberField

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
  (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

/-- **The local-to-global formula for the discriminant of a Galois number field.** For `L/ℚ`
Galois, a prime `v` of `ℚ` with rational prime `p` and a prime `w` of `L` above it, the `p`-adic
valuation of the discriminant of `L` is `[L : ℚ]` times the normalized different of `L_w/ℚ_v`. -/
theorem padicValNat_natAbs_discr_eq_finrank_mul_localRootDiscrExp :
    (padicValNat (Ideal.absNorm v.asIdeal) (discr L).natAbs : ℚ) =
      finrank ℚ L * localRootDiscrExp (v.adicCompletion ℚ) (w.adicCompletion L) := by
  rw [← absNorm_relDiscr_ringOfIntegers_rat,
    ← Rat.HeightOneSpectrum.multiplicity_asIdeal_eq_padicValNat_absNorm,
    HeightOneSpectrum.multiplicity_relDiscr_eq_finrank_mul_localRootDiscrExp v w]

/-- **The root discriminant of a Galois number field ramified at one prime.** If `L/ℚ` is Galois
and the rational prime `p` of `v` is the only prime dividing the discriminant of `L`, then the
root discriminant of `L` is `p` raised to the normalized different of `L_w/ℚ_v`, for any prime `w`
of `L` above `v`. -/
theorem rootDiscr_eq_rpow_localRootDiscrExp
    (h : ∀ q : ℕ, q.Prime → q ∣ (discr L).natAbs → q = Ideal.absNorm v.asIdeal) :
    rootDiscr L = (Ideal.absNorm v.asIdeal : ℝ) ^
      (localRootDiscrExp (v.adicCompletion ℚ) (w.adicCompletion L) : ℝ) := by
  have : Fact (Ideal.absNorm v.asIdeal).Prime := ⟨Rat.HeightOneSpectrum.prime_absNorm_asIdeal v⟩
  have hn : (finrank ℚ L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  -- The discriminant is a power of `p`, with exponent `n · δ`.
  have hpow : (discr L).natAbs =
      Ideal.absNorm v.asIdeal ^ padicValNat (Ideal.absNorm v.asIdeal) (discr L).natAbs := by
    have h' := Nat.eq_prime_pow_of_unique_prime_dvd (Int.natAbs_ne_zero.mpr (discr_ne_zero L))
      fun hq hdvd ↦ h _ hq hdvd
    conv_rhs => rw [h', Nat.padicValNat_def, Nat.multiplicity_prime_pow]
    exact h'
  have hexp : localRootDiscrExp (v.adicCompletion ℚ) (w.adicCompletion L) =
      (padicValNat (Ideal.absNorm v.asIdeal) (discr L).natAbs : ℚ) * (finrank ℚ L : ℚ)⁻¹ := by
    rw [padicValNat_natAbs_discr_eq_finrank_mul_localRootDiscrExp v w, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  rw [rootDiscr_def, Int.abs_eq_natAbs, Int.cast_natCast, hexp]
  conv_lhs => rw [hpow]
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]

/-- **The root discriminant of a Galois number field tamely ramified at one prime.** If `L/ℚ` is
Galois, the rational prime `p` of `v` is the only prime dividing the discriminant of `L`, and `p`
does not divide the ramification index `e` of a prime `w` of `L` above `v`, then the root
discriminant of `L` is `p ^ (1 - 1/e)`. -/
theorem rootDiscr_eq_rpow_one_sub_inv_ramificationIdx
    (h : ∀ q : ℕ, q.Prime → q ∣ (discr L).natAbs → q = Ideal.absNorm v.asIdeal)
    (htame : ¬ Ideal.absNorm v.asIdeal ∣ w.asIdeal.ramificationIdx ℤ) :
    rootDiscr L =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (1 - (w.asIdeal.ramificationIdx ℤ : ℝ)⁻¹) := by
  have htame' : IsTamelyRamified (v.adicCompletion ℚ) (w.adicCompletion L) := by
    rw [HeightOneSpectrum.isTamelyRamified_adicCompletion_iff, Ne,
      ← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem,
      Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd,
      Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
    exact htame
  rw [rootDiscr_eq_rpow_localRootDiscrExp v w h,
    (localRootDiscrExp_eq_one_sub_inv_iff _ _).2 htame',
    HeightOneSpectrum.ramificationIndex_adicCompletion,
    Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
  norm_num

end TauCeti.NumberField
