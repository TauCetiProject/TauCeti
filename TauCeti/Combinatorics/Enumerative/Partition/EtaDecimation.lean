/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Progression
import TauCeti.Algebra.Ring.Int.Parity

/-!
# Alternating eta decimation of the partition series

Let `ℓ` be prime to `6`, put `m = (ℓ ^ 2 - 1) / 24`, and let `P(X) = ∏_{n ≥ 1} (1 - Xⁿ)` be
Euler's product, whose inverse is the partition series `∑ p(n) Xⁿ`. The series
`TauCeti.etaRatioSeries R ℓ = X ^ m P(X ^ (ℓ ^ 2)) / P(X)` is the formal product of the
eta quotient `η(ℓ² τ) / η(τ) = q ^ m ∏ (1 - q ^ (ℓ² n)) / ∏ (1 - q ^ n)`. Writing
`U = PowerSeries.cartier R ℓ 0` for the operator keeping the coefficients at multiples of `ℓ`,
Watson's sequence `TauCeti.etaDecimation R ℓ` is

`L₀ = 1`, `L_{2a+1} = U (φ L_{2a})`, `L_{2a+2} = U L_{2a+1}`,

alternating a multiplication by the eta quotient with each extraction.

For `1 < ℓ ≤ 23` (that is, `ℓ ∈ {5, 7, 11, 13, 17, 19, 23}`) every term `L_r` with `r ≥ 1` is
`X` times an Euler
factor times the series `F_{ℓ^r} = ∑ₙ p(ℓ ^ r n + δ_r) Xⁿ` of
`Nat.Partition.progressionGenFun`, whose offset `δ_r` inverts `24` modulo `ℓ ^ r`:

* `etaDecimation_two_mul_add_one_eq`: `L_{2a+1} = X P(X ^ ℓ) F_{ℓ^(2a+1)}`;
* `etaDecimation_two_mul_add_two_eq`: `L_{2a+2} = X P(X) F_{ℓ^(2a+2)}`.

The offsets are explicit: `24 δ = 1 + (24 - ℓ) ℓ ^ r` for odd `r` and `24 δ = 1 + 23 ℓ ^ r` for
even `r ≥ 2`, so each extraction moves the offset to the inverse of `24` at the next power. For
`ℓ = 5, 7, 11`, Watson and Atkin prove Ramanujan's congruences modulo powers of `ℓ` by bounding the
`ℓ`-adic valuations of the coefficients of `L_r`; these identities turn such bounds into
divisibility of the partition numbers `p(ℓ ^ r n + δ_r)`. For `ℓ ≥ 25` the exponent `m` exceeds
`ℓ`, so the coefficient of `X` in `L₁` vanishes and the identities above fail.

The identities are formal and hold over every commutative ring.

## References

* G. N. Watson, *Ramanujans Vermutung über Zerfällungsanzahlen*, J. Reine Angew. Math. 179
  (1938), 97–128, §§1–4.
* A. O. L. Atkin, *Proof of a conjecture of Ramanujan*, Glasgow Math. J. 8 (1967), 14–32, §4.1,
  equations (29)–(33) and Lemma 10.
-/

public section

open PowerSeries Nat.Partition

/-! ### The offsets along the powers of `ℓ` -/

namespace Nat.Partition

variable {ℓ : ℕ}

/-- The offset at an even power `ℓ ^ (2 a + 2)` satisfies `24 δ = 1 + 23 ℓ ^ (2 a + 2)`. -/
theorem twentyFour_mul_progressionOffset_pow_two_mul_add_two (hℓ : ℓ.Coprime 6) (h1 : 1 < ℓ)
    (a : ℕ) : 24 * progressionOffset (ℓ ^ (2 * a + 2)) = 1 + 23 * ℓ ^ (2 * a + 2) := by
  refine twentyFour_mul_progressionOffset_eq (Nat.one_lt_pow (by omega) h1) (by norm_num) ?_
  have h := (Nat.sq_modEq_one_of_coprime_six hℓ).pow (a + 1)
  rw [one_pow, ← pow_mul, show 2 * (a + 1) = 2 * a + 2 by ring] at h
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.ModEq] at h; omega)

/-- For `ℓ` prime to `6` with `1 < ℓ ≤ 23`, the number `m = (ℓ ^ 2 - 1) / 24` satisfies
`24 m + 1 = ℓ ^ 2` and `0 < m < ℓ`. -/
private theorem decimationExponent_spec (hℓ : ℓ.Coprime 6) (h1 : 1 < ℓ) (h23 : ℓ ≤ 23) :
    24 * ((ℓ ^ 2 - 1) / 24) + 1 = ℓ ^ 2 ∧ 0 < (ℓ ^ 2 - 1) / 24 ∧ (ℓ ^ 2 - 1) / 24 < ℓ := by
  have h := Nat.sq_modEq_one_of_coprime_six hℓ
  have h2 : 1 < ℓ ^ 2 := Nat.one_lt_pow (by norm_num) h1
  have h3 : ℓ ^ 2 ≤ 23 * ℓ := by nlinarith
  rw [Nat.ModEq] at h
  omega

/-- For `1 < ℓ ≤ 23` prime to `6`, `1 + (24 - ℓ) ℓ = 24 (ℓ - m)` with `m = (ℓ ^ 2 - 1) / 24`. -/
private theorem one_add_twentyFour_sub_mul_self (hℓ : ℓ.Coprime 6) (h1 : 1 < ℓ) (h23 : ℓ ≤ 23) :
    1 + (24 - ℓ) * ℓ = 24 * (ℓ - (ℓ ^ 2 - 1) / 24) := by
  obtain ⟨hm, -, hmℓ⟩ := decimationExponent_spec hℓ h1 h23
  have : (24 - ℓ) * ℓ + ℓ ^ 2 = 24 * ℓ := by
    rw [sq, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  omega

/-- The offset at an odd power `ℓ ^ (2 a + 1)` satisfies `24 δ = 1 + (24 - ℓ) ℓ ^ (2 a + 1)`,
for `1 < ℓ ≤ 23` prime to `6`. -/
theorem twentyFour_mul_progressionOffset_pow_two_mul_add_one (hℓ : ℓ.Coprime 6) (h1 : 1 < ℓ)
    (h23 : ℓ ≤ 23) (a : ℕ) :
    24 * progressionOffset (ℓ ^ (2 * a + 1)) = 1 + (24 - ℓ) * ℓ ^ (2 * a + 1) := by
  refine twentyFour_mul_progressionOffset_eq (Nat.one_lt_pow (by omega) h1) (by omega) ?_
  have h : ℓ ^ (2 * a + 1) ≡ ℓ [MOD 24] := by
    simpa [pow_succ, pow_mul] using ((Nat.sq_modEq_one_of_coprime_six hℓ).pow a).mul_right ℓ
  have h' := (h.mul_left (24 - ℓ)).add_left 1
  rw [one_add_twentyFour_sub_mul_self hℓ h1 h23] at h'
  exact (Nat.modEq_zero_iff_dvd.mp (h'.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))))

/-- At the first power the offset is `δ(ℓ) = ℓ - m` with `m = (ℓ ^ 2 - 1) / 24`, for
`1 < ℓ ≤ 23` prime to `6`. -/
theorem progressionOffset_self_eq (hℓ : ℓ.Coprime 6) (h1 : 1 < ℓ) (h23 : ℓ ≤ 23) :
    progressionOffset ℓ = ℓ - (ℓ ^ 2 - 1) / 24 := by
  have h := twentyFour_mul_progressionOffset_pow_two_mul_add_one hℓ h1 h23 0
  rw [mul_zero, zero_add, pow_one, one_add_twentyFour_sub_mul_self hℓ h1 h23] at h
  omega

/-- **The offset after an even extraction.** Passing from `ℓ ^ (2 a + 1)` to `ℓ ^ (2 a + 2)`
adds `ℓ ^ (2 a + 1) (ℓ - 1)` to the offset, for `1 < ℓ ≤ 23` prime to `6`. -/
theorem progressionOffset_pow_two_mul_add_two_eq (hℓ : ℓ.Coprime 6) (h1 : 1 < ℓ) (h23 : ℓ ≤ 23)
    (a : ℕ) : progressionOffset (ℓ ^ (2 * a + 2)) =
      ℓ ^ (2 * a + 1) * (ℓ - 1) + progressionOffset (ℓ ^ (2 * a + 1)) := by
  have hodd := twentyFour_mul_progressionOffset_pow_two_mul_add_one hℓ h1 h23 a
  have heven := twentyFour_mul_progressionOffset_pow_two_mul_add_two hℓ h1 a
  have key : 23 * ℓ ^ (2 * a + 2) =
      24 * (ℓ ^ (2 * a + 1) * (ℓ - 1)) + (24 - ℓ) * ℓ ^ (2 * a + 1) := by
    rw [show 23 * ℓ ^ (2 * a + 2) = (24 * (ℓ - 1) + (24 - ℓ)) * ℓ ^ (2 * a + 1) by
      rw [show 24 * (ℓ - 1) + (24 - ℓ) = 23 * ℓ by omega]; ring]
    ring
  omega

/-- **The offset after an odd extraction.** Passing from `ℓ ^ (2 a + 2)` to `ℓ ^ (2 a + 3)`
adds `ℓ ^ (2 a + 2) (ℓ - m - 1)` to the offset, where `m = (ℓ ^ 2 - 1) / 24`, for
`1 < ℓ ≤ 23` prime to `6`. -/
theorem progressionOffset_pow_two_mul_add_three_eq (hℓ : ℓ.Coprime 6) (h1 : 1 < ℓ)
    (h23 : ℓ ≤ 23) (a : ℕ) : progressionOffset (ℓ ^ (2 * a + 3)) =
      ℓ ^ (2 * a + 2) * (ℓ - ((ℓ ^ 2 - 1) / 24 + 1)) + progressionOffset (ℓ ^ (2 * a + 2)) := by
  have hodd := twentyFour_mul_progressionOffset_pow_two_mul_add_one hℓ h1 h23 (a + 1)
  have heven := twentyFour_mul_progressionOffset_pow_two_mul_add_two hℓ h1 a
  rw [show 2 * (a + 1) + 1 = 2 * a + 3 by ring] at hodd
  have hk : (24 - ℓ) * ℓ = 24 * (ℓ - ((ℓ ^ 2 - 1) / 24 + 1)) + 23 := by
    have := one_add_twentyFour_sub_mul_self hℓ h1 h23
    have := (decimationExponent_spec hℓ h1 h23).2.2
    omega
  have key : (24 - ℓ) * ℓ ^ (2 * a + 3) =
      24 * (ℓ ^ (2 * a + 2) * (ℓ - ((ℓ ^ 2 - 1) / 24 + 1))) + 23 * ℓ ^ (2 * a + 2) := by
    rw [show (24 - ℓ) * ℓ ^ (2 * a + 3) = (24 - ℓ) * ℓ * ℓ ^ (2 * a + 2) by ring, hk]
    ring
  omega

end Nat.Partition

namespace TauCeti

/-! ### The eta quotient and the decimation sequence -/

variable (R : Type*) [CommRing R]

/-- The series `X ^ m P(X ^ (ℓ ^ 2)) / P(X)` with `m = (ℓ ^ 2 - 1) / 24` and Euler's product
`P(X) = ∏_{n ≥ 1} (1 - Xⁿ)`, whose inverse is the partition series. For `ℓ` prime to `6` it is
the formal product of the eta quotient `η(ℓ² τ) / η(τ)`. -/
noncomputable def etaRatioSeries (ℓ : ℕ) [NeZero ℓ] : R⟦X⟧ :=
  X ^ ((ℓ ^ 2 - 1) / 24) *
    expand ℓ (NeZero.ne ℓ) (expand ℓ (NeZero.ne ℓ) (formalQPochhammerTail (1 : R))) *
    partCountGenFun (1 : R)

/-- Watson's alternating decimation sequence: `L₀ = 1`, `L_{2a+1} = U (φ L_{2a})` and
`L_{2a+2} = U L_{2a+1}`, where `U` keeps the coefficients at multiples of `ℓ` and `φ` is
`etaRatioSeries R ℓ`. -/
noncomputable def etaDecimation (ℓ : ℕ) [NeZero ℓ] : ℕ → R⟦X⟧
  | 0 => 1
  | r + 1 => cartier R ℓ 0 (if Even r then etaRatioSeries R ℓ * etaDecimation ℓ r
      else etaDecimation ℓ r)

variable {R} {ℓ : ℕ} [NeZero ℓ]

/-- The eta quotient as a product: `φ = X ^ m P(X ^ (ℓ ^ 2)) P(X)⁻¹`, written with the partition
series `P(X)⁻¹ = ∑ p(n) Xⁿ`. -/
theorem etaRatioSeries_def : etaRatioSeries R ℓ = X ^ ((ℓ ^ 2 - 1) / 24) *
    expand ℓ (NeZero.ne ℓ) (expand ℓ (NeZero.ne ℓ) (formalQPochhammerTail (1 : R))) *
      partCountGenFun (1 : R) := (rfl)

/-- Multiplying the eta quotient by Euler's product clears its denominator:
`φ P(X) = X ^ m P(X ^ (ℓ ^ 2))`. -/
theorem etaRatioSeries_mul_formalQPochhammerTail :
    etaRatioSeries R ℓ * formalQPochhammerTail 1 = X ^ ((ℓ ^ 2 - 1) / 24) *
      expand ℓ (NeZero.ne ℓ) (expand ℓ (NeZero.ne ℓ) (formalQPochhammerTail (1 : R))) := by
  rw [etaRatioSeries, mul_assoc _ (partCountGenFun 1), partCountGenFun_mul_formalQPochhammerTail,
    mul_one]

/-- The eta quotient has no coefficients below its leading exponent `m = (ℓ ^ 2 - 1) / 24`. -/
theorem coeff_etaRatioSeries_of_lt {n : ℕ} (hn : n < (ℓ ^ 2 - 1) / 24) :
    coeff n (etaRatioSeries R ℓ) = 0 := by
  simp [etaRatioSeries, mul_assoc, coeff_X_pow_mul', hn.not_ge]

/-- The eta quotient has leading term `X ^ m` with `m = (ℓ ^ 2 - 1) / 24`. -/
theorem coeff_etaRatioSeries_self : coeff ((ℓ ^ 2 - 1) / 24) (etaRatioSeries R ℓ) = 1 := by
  simp [etaRatioSeries, mul_assoc, coeff_X_pow_mul', constantCoeff_expand]

/-- The eta quotient commutes with changing the coefficient ring. -/
@[simp]
theorem map_etaRatioSeries {S : Type*} [CommRing S] (f : R →+* S) :
    map f (etaRatioSeries R ℓ) = etaRatioSeries S ℓ := by
  simp [etaRatioSeries]

/-- The decimation sequence starts at `1`. -/
@[simp]
theorem etaDecimation_zero : etaDecimation R ℓ 0 = 1 := by
  rw [etaDecimation]

/-- An odd term extracts from the eta quotient times the previous term. -/
theorem etaDecimation_two_mul_add_one (a : ℕ) :
    etaDecimation R ℓ (2 * a + 1) =
      cartier R ℓ 0 (etaRatioSeries R ℓ * etaDecimation R ℓ (2 * a)) := by
  rw [etaDecimation]
  simp

/-- An even term extracts from the previous term. -/
theorem etaDecimation_two_mul_add_two (a : ℕ) :
    etaDecimation R ℓ (2 * a + 2) = cartier R ℓ 0 (etaDecimation R ℓ (2 * a + 1)) := by
  rw [etaDecimation]
  simp

/-- The decimation sequence commutes with changing the coefficient ring. -/
@[simp]
theorem map_etaDecimation {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ) :
    map f (etaDecimation R ℓ r) = etaDecimation S ℓ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [etaDecimation, etaDecimation, map_cartier]
    split_ifs <;> simp [ih]

/-! ### The decimation identities -/

/-- One extraction step: if `0 < s ≤ ℓ` and `δ(ℓ M) = M (ℓ - s) + δ(M)`, then
`U (A(X ^ ℓ) X ^ s F_M) = X A F_{ℓ M}`. -/
private theorem cartier_expand_mul_X_pow_mul_progressionGenFun {s M : ℕ} (hs : 0 < s)
    (hsℓ : s ≤ ℓ) (h : progressionOffset (ℓ * M) = M * (ℓ - s) + progressionOffset M)
    (A : R⟦X⟧) : cartier R ℓ 0 (expand ℓ (NeZero.ne ℓ) A * (X ^ s * progressionGenFun R M)) =
      X * A * progressionGenFun R (ℓ * M) := by
  rw [cartier_expand_mul _ _ _ (NeZero.pos ℓ), cartier_X_pow_mul _ _ _ hs (by omega), add_zero,
    cartier_progressionGenFun h]
  ring

/-- The first term: `L₁ = X P(X ^ ℓ) F_ℓ`. -/
private theorem etaDecimation_one_eq (hℓ : ℓ.Coprime 6) (h1 : 1 < ℓ) (h23 : ℓ ≤ 23) :
    etaDecimation R ℓ 1 = X * expand ℓ (NeZero.ne ℓ) (formalQPochhammerTail 1) *
      progressionGenFun R ℓ := by
  obtain ⟨-, hm0, hmℓ⟩ := decimationExponent_spec hℓ h1 h23
  have hδ : progressionOffset (ℓ * 1) = 1 * (ℓ - (ℓ ^ 2 - 1) / 24) + progressionOffset 1 := by
    rw [mul_one, one_mul, progressionOffset_one, add_zero, progressionOffset_self_eq hℓ h1 h23]
  have hφ : etaRatioSeries R ℓ =
      expand ℓ (NeZero.ne ℓ) (expand ℓ (NeZero.ne ℓ) (formalQPochhammerTail (1 : R))) *
        (X ^ ((ℓ ^ 2 - 1) / 24) * progressionGenFun R 1) := by
    rw [etaRatioSeries, progressionGenFun_one]
    ring
  have h0 := etaDecimation_two_mul_add_one (R := R) (ℓ := ℓ) 0
  simp only [mul_zero, zero_add] at h0
  rw [h0, etaDecimation_zero, mul_one, hφ,
    cartier_expand_mul_X_pow_mul_progressionGenFun hm0 hmℓ.le hδ, mul_one]

/-- An even step: if `L_{2a+1} = X P(X ^ ℓ) F_{ℓ^(2a+1)}` then `L_{2a+2} = X P(X) F_{ℓ^(2a+2)}`. -/
private theorem etaDecimation_two_mul_add_two_eq_of (hℓ : ℓ.Coprime 6) (h1 : 1 < ℓ)
    (h23 : ℓ ≤ 23) (a : ℕ)
    (h : etaDecimation R ℓ (2 * a + 1) = X * expand ℓ (NeZero.ne ℓ) (formalQPochhammerTail 1) *
      progressionGenFun R (ℓ ^ (2 * a + 1))) :
    etaDecimation R ℓ (2 * a + 2) =
      X * formalQPochhammerTail 1 * progressionGenFun R (ℓ ^ (2 * a + 2)) := by
  have hδ : progressionOffset (ℓ * ℓ ^ (2 * a + 1)) =
      ℓ ^ (2 * a + 1) * (ℓ - 1) + progressionOffset (ℓ ^ (2 * a + 1)) := by
    rw [← pow_succ', progressionOffset_pow_two_mul_add_two_eq hℓ h1 h23 a]
  have hX := cartier_expand_mul_X_pow_mul_progressionGenFun zero_lt_one h1.le hδ
    (formalQPochhammerTail (1 : R))
  rw [pow_one, ← pow_succ'] at hX
  rw [etaDecimation_two_mul_add_two, h, mul_comm X, mul_assoc, hX]

/-- An odd step: if `L_{2a+2} = X P(X) F_{ℓ^(2a+2)}` then
`L_{2a+3} = X P(X ^ ℓ) F_{ℓ^(2a+3)}`. -/
private theorem etaDecimation_two_mul_add_three_eq_of (hℓ : ℓ.Coprime 6) (h1 : 1 < ℓ)
    (h23 : ℓ ≤ 23) (a : ℕ)
    (h : etaDecimation R ℓ (2 * a + 2) =
      X * formalQPochhammerTail 1 * progressionGenFun R (ℓ ^ (2 * a + 2))) :
    etaDecimation R ℓ (2 * a + 3) = X * expand ℓ (NeZero.ne ℓ) (formalQPochhammerTail 1) *
      progressionGenFun R (ℓ ^ (2 * a + 3)) := by
  obtain ⟨-, -, hmℓ⟩ := decimationExponent_spec hℓ h1 h23
  have hδ : progressionOffset (ℓ * ℓ ^ (2 * a + 2)) = ℓ ^ (2 * a + 2) *
      (ℓ - ((ℓ ^ 2 - 1) / 24 + 1)) + progressionOffset (ℓ ^ (2 * a + 2)) := by
    rw [← pow_succ', progressionOffset_pow_two_mul_add_three_eq hℓ h1 h23 a]
  have hφ : etaRatioSeries R ℓ * etaDecimation R ℓ (2 * a + 2) =
      expand ℓ (NeZero.ne ℓ) (expand ℓ (NeZero.ne ℓ) (formalQPochhammerTail (1 : R))) *
        (X ^ ((ℓ ^ 2 - 1) / 24 + 1) * progressionGenFun R (ℓ ^ (2 * a + 2))) := by
    rw [h, show etaRatioSeries R ℓ * (X * formalQPochhammerTail 1 * progressionGenFun R _) =
      etaRatioSeries R ℓ * formalQPochhammerTail 1 * (X * progressionGenFun R _) by ring,
      etaRatioSeries_mul_formalQPochhammerTail]
    ring
  rw [show 2 * a + 3 = 2 * (a + 1) + 1 by ring, etaDecimation_two_mul_add_one,
    show 2 * (a + 1) = 2 * a + 2 by ring, hφ,
    cartier_expand_mul_X_pow_mul_progressionGenFun (by omega) hmℓ hδ, ← pow_succ']

/-- **Watson's decimation, odd steps.** For `1 < ℓ ≤ 23` prime to `6`,
`L_{2a+1} = X P(X ^ ℓ) F_{ℓ^(2a+1)}`, where `P(X) = ∏_{n ≥ 1} (1 - Xⁿ)` and
`F_M = ∑ₙ p(M n + δ_M) Xⁿ`. -/
theorem etaDecimation_two_mul_add_one_eq (hℓ : ℓ.Coprime 6) (h1 : 1 < ℓ) (h23 : ℓ ≤ 23)
    (a : ℕ) :
    etaDecimation R ℓ (2 * a + 1) = X * expand ℓ (NeZero.ne ℓ) (formalQPochhammerTail 1) *
      progressionGenFun R (ℓ ^ (2 * a + 1)) := by
  induction a with
  | zero => simpa using etaDecimation_one_eq hℓ h1 h23
  | succ a ih =>
    simpa [show 2 * (a + 1) + 1 = 2 * a + 3 by ring] using etaDecimation_two_mul_add_three_eq_of
      hℓ h1 h23 a (etaDecimation_two_mul_add_two_eq_of hℓ h1 h23 a ih)

/-- **Watson's decimation, even steps.** For `1 < ℓ ≤ 23` prime to `6`,
`L_{2a+2} = X P(X) F_{ℓ^(2a+2)}`, where `P(X) = ∏_{n ≥ 1} (1 - Xⁿ)` and
`F_M = ∑ₙ p(M n + δ_M) Xⁿ`. -/
theorem etaDecimation_two_mul_add_two_eq (hℓ : ℓ.Coprime 6) (h1 : 1 < ℓ) (h23 : ℓ ≤ 23)
    (a : ℕ) :
    etaDecimation R ℓ (2 * a + 2) =
      X * formalQPochhammerTail 1 * progressionGenFun R (ℓ ^ (2 * a + 2)) :=
  etaDecimation_two_mul_add_two_eq_of hℓ h1 h23 a (etaDecimation_two_mul_add_one_eq hℓ h1 h23 a)

/-- For `ℓ = 11` the eta quotient starts at `X ^ 5`. -/
example : coeff 5 (etaRatioSeries ℤ 11) = 1 ∧ ∀ n < 5, coeff n (etaRatioSeries ℤ 11) = 0 :=
  ⟨coeff_etaRatioSeries_self, fun _ hn ↦ coeff_etaRatioSeries_of_lt hn⟩

/-- For `ℓ = 11` the first extraction starts at `p(6) X`, since `δ(11) = 6`. -/
example : coeff 1 (etaDecimation ℤ 11 1) = Fintype.card (Nat.Partition 6) := by
  have h := etaDecimation_two_mul_add_one_eq (R := ℤ) (ℓ := 11) (by decide) (by norm_num)
    (by norm_num) 0
  simp only [mul_zero, zero_add, pow_one] at h
  simp [h, mul_assoc, constantCoeff_expand,
    ← eq_progressionOffset (M := 11) (d := 6) (by decide) (by decide)]

end TauCeti
