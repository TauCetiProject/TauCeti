/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# General linear group orders at a thickened modulus

Over a Dedekind domain, if `J ≤ √I` and the modulus `I * J` is nonzero with finite quotient
(`absNorm (I * J) ≠ 0`), then passing from the modulus `J` to `I * J` multiplies the order of
the residue general linear group by `absNorm(I) ^ n²`
(`Matrix.natCard_GL_quotient_mul_of_le_radical`). For a nonzero modulus `I ^ a * Q` with finite
quotient and `0 < a`, raising the exponent of `I` by `b` therefore multiplies it by
`absNorm(I) ^ (b n²)` (`Matrix.natCard_GL_quotient_pow_add_mul`). The formula compares the two
residue general linear group orders with `Q` held fixed, even when `I` and `Q` share prime
factors.

## Provenance

* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #51682](https://github.com/TauCetiProject/TauCeti/pull/51682).
-/

public section

namespace Matrix

open Ideal

/-- **Thickening a modulus inside the radical.** If `J ≤ √I` and the modulus `I * J` is nonzero
with finite quotient (`absNorm (I * J) ≠ 0`), then passing from the modulus `J` to `I * J`
multiplies the residue general linear group order by `absNorm(I) ^ n²`. Here `I` and `J` need
not be comaximal: for instance `#GL_n(R ⧸ 𝔭 ^ (k + 1)) = absNorm(𝔭) ^ n² · #GL_n(R ⧸ 𝔭 ^ k)`
for `k ≥ 1`. -/
theorem natCard_GL_quotient_mul_of_le_radical {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} (hIJ : J ≤ I.radical) (h : (I * J).absNorm ≠ 0)
    (n : Type*) [Fintype n] [DecidableEq n] :
    Nat.card (GL n (R ⧸ (I * J))) = I.absNorm ^ (Fintype.card n ^ 2) * Nat.card (GL n (R ⧸ J)) := by
  have hle : I * J ≤ J := Ideal.mul_le_inf.trans inf_le_right
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hIJ (IsNoetherian.noetherian J)
  have hpow : J ^ (k + 1) ≤ I * J := by
    rw [pow_succ]
    exact Ideal.mul_mono_left hk
  have : IsLocalHom (Ideal.Quotient.factor hle) := by
    refine RingHom.isLocalHom_of_surjective_of_isNilpotent_ker _
      (Ideal.Quotient.factor_surjective hle) fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    simpa only [Ideal.Quotient.factor_mk] using
      (Ideal.Quotient.isNilpotent_mk_pow_of_mem hx (k + 1)).map (Ideal.Quotient.factor hpow)
  have hbig : I * J ≠ ⊥ := fun he ↦ h (by simp [he])
  have hbot : J ≠ ⊥ := fun he ↦ hbig (by simp [he])
  have : Finite (R ⧸ J) := Submodule.finite_quotient_of_cardQuot_ne_zero
    (by rw [← Ideal.absNorm_of_ne_bot hbot]; exact right_ne_zero_of_mul (by rwa [← map_mul]))
  have hker : Nat.card (RingHom.ker (Ideal.Quotient.factor hle)) = I.absNorm := by
    apply Nat.mul_right_cancel (Nat.card_pos (α := R ⧸ J))
    have hk : Nat.card (RingHom.ker (Ideal.Quotient.factor hle)) =
        Nat.card (Ideal.Quotient.factor hle).toAddMonoidHom.ker :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [RingHom.mem_ker])
    calc
      _ = Nat.card (R ⧸ (I * J)) := by
        rw [hk]
        exact AddSubgroup.card_ker_mul_card_of_surjective (Ideal.Quotient.factor_surjective hle)
      _ = I.absNorm * Nat.card (R ⧸ J) := by
        rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot hbig, map_mul,
          Ideal.absNorm_of_ne_bot hbot, Submodule.cardQuot_apply]
  rw [natCard_GL_eq_natCard_ker_pow_mul (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle), hker, pow_two]

/-- Raising the exponent of the factor `I` of a nonzero modulus `I ^ a * Q` with finite quotient
(`absNorm (I ^ a * Q) ≠ 0`) from
`a > 0` to `a + b` multiplies the residue general linear group order by `absNorm(I) ^ (b n²)`:
the case `I ^ b` of `natCard_GL_quotient_mul_of_le_radical`. -/
theorem natCard_GL_quotient_pow_add_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I Q : Ideal R} {a : ℕ} (ha : 0 < a) (h : (I ^ a * Q).absNorm ≠ 0) (b : ℕ)
    (n : Type*) [Fintype n] [DecidableEq n] :
    Nat.card (GL n (R ⧸ (I ^ (a + b) * Q))) =
      I.absNorm ^ (b * Fintype.card n ^ 2) * Nat.card (GL n (R ⧸ (I ^ a * Q))) := by
  have he : I ^ (a + b) * Q = I ^ b * (I ^ a * Q) := by rw [pow_add, mul_comm (I ^ a), mul_assoc]
  have hrad : I ^ a * Q ≤ (I ^ b).radical := by
    rcases b.eq_zero_or_pos with rfl | hb
    · rw [pow_zero, Ideal.one_eq_top, Ideal.radical_top]
      exact le_top
    rw [Ideal.radical_pow (I := I) hb.ne']
    exact Ideal.mul_le_inf.trans (inf_le_left.trans ((Ideal.pow_le_self ha.ne').trans
      Ideal.le_radical))
  have h' : (I ^ b * (I ^ a * Q)).absNorm ≠ 0 := by
    rw [map_mul, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) h
    rw [map_mul, map_pow] at h
    exact (pow_ne_zero_iff ha.ne').mp (left_ne_zero_of_mul h)
  rw [he, natCard_GL_quotient_mul_of_le_radical hrad h', map_pow, ← pow_mul]

end Matrix
