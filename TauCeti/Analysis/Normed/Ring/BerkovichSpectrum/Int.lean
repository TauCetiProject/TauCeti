/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.AbsoluteValue.FractionRing
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Rpow
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Int.Basic
import TauCeti.Analysis.Normed.Group.Seminorm
import TauCeti.NumberTheory.Padics.PadicVal.Int

/-!
# The Berkovich spectrum of `ℤ`

This file describes every point of the Berkovich spectrum `M(ℤ)` of the integers with their usual
absolute value (`TauCeti.Spectrum ℤ`), following Berkovich's description of `M(ℤ)`. Its points are

* the trivial absolute value `TauCeti.Spectrum.Int.trivial`;
* the powers `|·| ^ t`, `0 < t ≤ 1`, of the usual absolute value;
* for every prime `p`, the powers `|·|_p ^ t`, `0 < t < ∞`, of the `p`-adic absolute value;
* for every prime `p`, the seminorm `n ↦ 0` for `p ∣ n` and `n ↦ 1` otherwise, the trivial
  absolute value of `𝔽_p` pulled back to `ℤ` (the `p`-adic point of exponent `∞`).

The points are organized into closed branches, each parametrized by the unit interval:

* `TauCeti.Spectrum.Int.archimedean t`, for `t ∈ [0, 1]`, is `n ↦ |n| ^ t` on nonzero `n`. Its
  endpoints are the trivial point (`t = 0`) and the norm point `|·|` (`t = 1`).
* `TauCeti.Spectrum.Int.padic p c`, for `c ∈ [0, 1]`, is `n ↦ c ^ v_p(n)` on nonzero `n`, so
  that `c` is its value at `p`. Its endpoints are the point of exponent `∞` (`c = 0`) and the
  trivial point (`c = 1`); for `c = p ^ (-t)` with `t > 0` it is `|·|_p ^ t`.

Every point lies on one of these branches
(`TauCeti.Spectrum.Int.exists_eq_archimedean_or_exists_eq_padic`), each branch is injectively
and continuously parametrized, and two distinct branches meet only at the trivial point. Thus
`M(ℤ)` is the union of the archimedean segment and one segment for each prime, glued at the trivial
point; in particular it is path-connected (`TauCeti.Spectrum.Int.instPathConnectedSpace`).

The classification of the points with trivial kernel is Ostrowski's theorem
(`Rat.AbsoluteValue.equiv_real_or_padic`), applied to their extension to `ℚ`; a point with
nontrivial kernel vanishes at a prime `p` and is the `p`-adic point of exponent `∞`, by Fermat's
little theorem.

## Main definitions

* `TauCeti.Spectrum.Int.trivial`: the trivial absolute value of `ℤ`.
* `TauCeti.Spectrum.Int.archimedean`: the archimedean branch `t ↦ |·| ^ t`, `t ∈ [0, 1]`.
* `TauCeti.Spectrum.Int.padic`: the `p`-adic branch `c ↦ c ^ v_p(·)`, `c ∈ [0, 1]`.
* `TauCeti.Spectrum.Int.padicParam`: the parameter `1 / p` of the `p`-adic branch.

## Main results

* `TauCeti.Spectrum.Int.exists_eq_archimedean_or_exists_eq_padic`: every point of `M(ℤ)` lies on
  the archimedean branch or on a `p`-adic branch.
* `TauCeti.Spectrum.Int.eq_padic_of_apply_lt_one`: a point taking a value `< 1` at a prime `p` is
  the point of the `p`-adic branch with that value.
* `TauCeti.Spectrum.Int.archimedean_injective`, `TauCeti.Spectrum.Int.padic_injective`,
  `TauCeti.Spectrum.Int.archimedean_eq_padic_iff`, `TauCeti.Spectrum.Int.padic_eq_padic_iff`:
  the branches are injectively parametrized and meet only at the trivial point.
* `TauCeti.Spectrum.Int.padic_apply_eq_padicNorm_rpow`: the `p`-adic branch consists of the
  powers of the `p`-adic absolute value, and `TauCeti.Spectrum.Int.padic_padicParam_apply`: its
  point with value `1 / p` at `p` is the `p`-adic absolute value.
* `TauCeti.Spectrum.Int.isNonarchimedean_padic`: every point of a `p`-adic branch is
  nonarchimedean.
* `TauCeti.Spectrum.Int.continuous_archimedean`, `TauCeti.Spectrum.Int.continuous_padic`,
  `TauCeti.Spectrum.Int.instPathConnectedSpace`: the branches are paths and `M(ℤ)` is
  path-connected.

## References

* V. G. Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, §1.4.1.
* X. Yuan and S.-W. Zhang, *Adelic line bundles on quasi-projective varieties*, §3.1.
-/

public section

open Set unitInterval

namespace TauCeti.Spectrum.Int

/-! ### The trivial point -/

/-- The trivial absolute value of `ℤ`, equal to `1` away from `0`, as a point of the Berkovich
spectrum of `ℤ`. -/
noncomputable def trivial : Spectrum ℤ where
  toMulRingSeminorm :=
    (MulRingNorm.mulRingNormEquivAbsoluteValue.symm AbsoluteValue.trivial).toMulRingSeminorm
  apply_le_norm' n := by
    -- The seminorm is built through `MulRingNorm`; unfold it to Mathlib's trivial absolute value.
    change AbsoluteValue.trivial (S := ℝ) n ≤ ‖n‖
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [AbsoluteValue.trivial_apply hn, Int.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hn

@[simp]
theorem coe_trivial : ⇑trivial = AbsoluteValue.trivial (R := ℤ) (S := ℝ) :=
  (rfl)

theorem trivial_apply_of_ne_zero {n : ℤ} (hn : n ≠ 0) : trivial n = 1 := by
  rw [coe_trivial, AbsoluteValue.trivial_apply hn]

theorem trivial_apply (n : ℤ) : trivial n = if n = 0 then 0 else 1 := by
  split_ifs with hn
  · rw [hn, map_zero]
  · exact trivial_apply_of_ne_zero hn

/-- A point of `M(ℤ)` is trivial exactly when it takes the value `1` at every nonzero integer. -/
theorem eq_trivial_iff {x : Spectrum ℤ} : x = trivial ↔ ∀ n ≠ 0, x n = 1 := by
  refine ⟨fun h n hn ↦ h ▸ trivial_apply_of_ne_zero hn, fun h ↦ ext fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [h n hn, trivial_apply_of_ne_zero hn]

/-! ### The archimedean branch -/

/-- The archimedean branch of the Berkovich spectrum of `ℤ`: for `t ∈ [0, 1]`, the point
`n ↦ |n| ^ t` for `n ≠ 0`, the power `MulRingSeminorm.rpow` of the usual absolute value. It is the
trivial point for `t = 0` (`archimedean_zero`) and the usual absolute value for `t = 1`
(`archimedean_one`). -/
noncomputable def archimedean (t : I) : Spectrum ℤ where
  toMulRingSeminorm := (normPoint : Spectrum ℤ).toMulRingSeminorm.rpow t
  apply_le_norm' n := by
    rw [MulRingSeminorm.rpow_apply, coe_toMulRingSeminorm, normPoint_apply]
    split_ifs with hn
    · exact norm_nonneg n
    calc ‖n‖ ^ (t : ℝ) ≤ ‖n‖ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le
            (by rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs (norm_ne_zero_iff.1 hn))
            (le_one t)
      _ = ‖n‖ := Real.rpow_one _

theorem toMulRingSeminorm_archimedean (t : I) :
    (archimedean t).toMulRingSeminorm = (normPoint : Spectrum ℤ).toMulRingSeminorm.rpow t :=
  (rfl)

theorem archimedean_apply (t : I) (n : ℤ) :
    archimedean t n = if n = 0 then 0 else |(n : ℝ)| ^ (t : ℝ) := by
  rw [← coe_toMulRingSeminorm, toMulRingSeminorm_archimedean]
  simp [MulRingSeminorm.rpow_apply, Int.norm_eq_abs]

@[simp]
theorem archimedean_apply_of_ne_zero (t : I) {n : ℤ} (hn : n ≠ 0) :
    archimedean t n = |(n : ℝ)| ^ (t : ℝ) :=
  (archimedean_apply t n).trans (ite_eq_right hn)

/-- Away from `t = 0` the archimedean branch is `n ↦ |n| ^ t` on all of `ℤ`. -/
theorem archimedean_apply_of_pos {t : I} (ht : 0 < t) (n : ℤ) :
    archimedean t n = |(n : ℝ)| ^ (t : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (Subtype.coe_lt_coe.2 ht).ne']
  exact archimedean_apply_of_ne_zero t hn

@[simp]
theorem archimedean_zero : archimedean 0 = trivial :=
  eq_trivial_iff.2 fun n hn ↦ by simp [hn]

@[simp]
theorem archimedean_one : archimedean 1 = normPoint :=
  eq_normPoint_iff.2 fun n ↦ by
    rw [archimedean_apply_of_pos zero_lt_one, Int.norm_eq_abs, Icc.coe_one, Real.rpow_one]

/-- The archimedean branch is injectively parametrized: `archimedean t 2 = 2 ^ t`. -/
theorem archimedean_injective : Function.Injective archimedean := by
  intro t s h
  have h2 := congr($h 2)
  simp only [archimedean_apply_of_ne_zero _ two_ne_zero, Int.cast_ofNat, abs_two] at h2
  exact Subtype.ext ((Real.rpow_right_inj (by norm_num) (by norm_num)).1 h2)

@[simp]
theorem archimedean_inj {t s : I} : archimedean t = archimedean s ↔ t = s :=
  archimedean_injective.eq_iff

/-! ### The `p`-adic branches -/

section Padic

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `p`-adic branch of the Berkovich spectrum of `ℤ`: for `c ∈ [0, 1]`, the point
`n ↦ c ^ v_p(n)` for `n ≠ 0`, whose value at `p` is `c` (`padic_apply_self`). For `c = p ^ (-t)`
with `t > 0` it is the power `|·|_p ^ t` of the `p`-adic absolute value
(`padic_apply_eq_padicNorm_rpow`); for `c = 1` it is the trivial point (`padic_one`); for `c = 0`
it vanishes exactly on `pℤ` (`padic_zero_apply`). -/
noncomputable def padic (c : I) : Spectrum ℤ where
  toMulRingSeminorm :=
    { toFun n := if n = 0 then 0 else (c : ℝ) ^ padicValInt p n
      map_zero' := ite_eq_left rfl
      add_le' a b := by
        rcases eq_or_ne a 0 with rfl | ha
        · simp
        rcases eq_or_ne b 0 with rfl | hb
        · simp
        simp only [ha, hb, ↓reduceIte]
        split_ifs with hab
        · exact add_nonneg (pow_nonneg (nonneg c) _) (pow_nonneg (nonneg c) _)
        -- The ultrametric inequality `min (v_p a) (v_p b) ≤ v_p (a + b)`, and `c ≤ 1`.
        have hle := padicValInt.min_le_padicValInt_add (p := p) hab
        rcases le_total (padicValInt p a) (padicValInt p b) with h | h
        · exact (pow_le_pow_of_le_one (nonneg c) (le_one c) (by omega)).trans
            (le_add_of_nonneg_right (pow_nonneg (nonneg c) _))
        · exact (pow_le_pow_of_le_one (nonneg c) (le_one c) (by omega)).trans
            (le_add_of_nonneg_left (pow_nonneg (nonneg c) _))
      neg' n := by simp [padicValInt]
      map_one' := by simp
      map_mul' a b := by
        rcases eq_or_ne a 0 with rfl | ha
        · simp
        rcases eq_or_ne b 0 with rfl | hb
        · simp
        simp [ha, hb, padicValInt.mul ha hb, pow_add] }
  apply_le_norm' n := by
    -- Unfold the anonymous seminorm above to its defining formula.
    change (if n = 0 then 0 else (c : ℝ) ^ padicValInt p n) ≤ ‖n‖
    rw [Int.norm_eq_abs]
    split_ifs with hn
    · simp
    exact (pow_le_one₀ (nonneg c) (le_one c)).trans (by exact_mod_cast Int.one_le_abs hn)

theorem padic_apply (c : I) (n : ℤ) :
    padic p c n = if n = 0 then 0 else (c : ℝ) ^ padicValInt p n :=
  (rfl)

@[simp]
theorem padic_apply_of_ne_zero (c : I) {n : ℤ} (hn : n ≠ 0) :
    padic p c n = (c : ℝ) ^ padicValInt p n :=
  ite_eq_right hn

/-- The point `padic p c` takes the value `c` at `p`. -/
@[simp]
theorem padic_apply_self (c : I) : padic p c p = c := by
  rw [padic_apply_of_ne_zero p c (by exact_mod_cast hp.out.ne_zero), padicValInt_self, pow_one]

/-- Every point of the `p`-adic branch takes the value `1` at integers prime to `p`. -/
theorem padic_apply_of_not_dvd (c : I) {n : ℤ} (hn : ¬(p : ℤ) ∣ n) : padic p c n = 1 := by
  rw [padic_apply_of_ne_zero p c (by rintro rfl; exact hn (dvd_zero _)),
    padicValInt.eq_zero_of_not_dvd hn, pow_zero]

/-- Every point of the `p`-adic branch takes the value `1` at a prime `q ≠ p`. -/
theorem padic_apply_prime_of_ne {q : ℕ} [hq : Fact q.Prime] (hqp : q ≠ p) (c : I) :
    padic p c q = 1 :=
  padic_apply_of_not_dvd p c
    (by exact_mod_cast (Nat.prime_dvd_prime_iff_eq hp.out hq.out).not.2 hqp.symm)

/-- The endpoint `c = 0` of the `p`-adic branch vanishes exactly on `pℤ`: it is the trivial
absolute value of `𝔽_p` pulled back to `ℤ`. -/
theorem padic_zero_apply (n : ℤ) : padic p 0 n = if (p : ℤ) ∣ n then 0 else 1 := by
  split_ifs with hn
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rw [padic_apply_of_ne_zero p 0 hn0, Icc.coe_zero, zero_pow]
    intro h
    rcases padicValInt.eq_zero_iff.1 h with h | h | h
    exacts [hp.out.ne_one h, hn0 h, h hn]
  · exact padic_apply_of_not_dvd p 0 hn

@[simp]
theorem padic_one : padic p 1 = trivial :=
  eq_trivial_iff.2 fun n hn ↦ by simp [hn]

/-- For `t > 0`, the point of the `p`-adic branch with value `p ^ (-t)` at `p` is the `t`-th power
of the `p`-adic absolute value. -/
theorem padic_apply_eq_padicNorm_rpow {c : I} {t : ℝ} (ht : 0 < t)
    (hc : (c : ℝ) = (p : ℝ) ^ (-t)) (n : ℤ) :
    padic p c n = (padicNorm p n : ℝ) ^ t := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow ht.ne']
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [padic_apply_of_ne_zero p c hn, hc,
    padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hn), padicValRat.of_int]
  push_cast
  rw [← Real.rpow_mul_natCast hp0.le, ← Real.rpow_intCast_mul hp0.le]
  congr 1
  push_cast
  ring

/-- The parameter `1 / p` of the `p`-adic branch, whose point is the `p`-adic absolute value
(`padic_padicParam_apply`). -/
noncomputable def padicParam : I :=
  ⟨(p : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg p),
    inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)⟩

@[simp]
theorem coe_padicParam : (padicParam p : ℝ) = (p : ℝ)⁻¹ :=
  (rfl)

/-- The point of the `p`-adic branch with value `1 / p` at `p` is the `p`-adic absolute value. -/
theorem padic_padicParam_apply (n : ℤ) : padic p (padicParam p) n = padicNorm p n := by
  rw [padic_apply_eq_padicNorm_rpow p one_pos (by simp [Real.rpow_neg_one]), Real.rpow_one]

/-- The `p`-adic branch is injectively parametrized by the value at `p`. -/
theorem padic_injective : Function.Injective (padic p) := fun c d h ↦
  Subtype.ext <| by simpa using congr($h p)

@[simp]
theorem padic_inj {c d : I} : padic p c = padic p d ↔ c = d :=
  (padic_injective p).eq_iff

/-- Every point of the `p`-adic branch is nonarchimedean. -/
theorem isNonarchimedean_padic (c : I) : IsNonarchimedean (padic p c) := by
  intro a b
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rcases eq_or_ne (a + b) 0 with hab | hab
  · rw [hab, map_zero]
    exact le_max_of_le_left (apply_nonneg _ _)
  -- The ultrametric inequality `min (v_p a) (v_p b) ≤ v_p (a + b)`, and `c ≤ 1`.
  have hle := padicValInt.min_le_padicValInt_add (p := p) hab
  simp only [padic_apply_of_ne_zero p c, ha, hb, hab, ne_eq, not_false_eq_true]
  rcases le_total (padicValInt p a) (padicValInt p b) with h | h
  · exact (pow_le_pow_of_le_one (nonneg c) (le_one c) (by omega)).trans (le_max_left _ _)
  · exact (pow_le_pow_of_le_one (nonneg c) (le_one c) (by omega)).trans (le_max_right _ _)

end Padic

/-! ### Distinct branches meet only at the trivial point -/

/-- The archimedean branch meets a `p`-adic branch only at the trivial point. -/
theorem archimedean_eq_padic_iff (p : ℕ) [hp : Fact p.Prime] {t c : I} :
    archimedean t = padic p c ↔ t = 0 ∧ c = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨ht, hc⟩ ↦ by simp [ht, hc]⟩
  -- Every point of a `p`-adic branch is at most `1` on `ℤ`, while `archimedean t 2 = 2 ^ t`.
  have ht : t = 0 := by
    have h2 := congr($h 2)
    rw [archimedean_apply_of_ne_zero _ two_ne_zero, padic_apply_of_ne_zero _ _ two_ne_zero] at h2
    have hle : (2 : ℝ) ^ (t : ℝ) ≤ 2 ^ (0 : ℝ) := by
      rw [Real.rpow_zero, ← abs_two, ← Int.cast_two, h2]
      exact pow_le_one₀ (nonneg c) (le_one c)
    exact Subtype.ext (le_antisymm ((Real.rpow_le_rpow_left_iff one_lt_two).1 hle) (nonneg t))
  subst ht
  refine ⟨rfl, Subtype.ext ?_⟩
  have := congr($h p)
  rw [archimedean_zero, trivial_apply_of_ne_zero (by exact_mod_cast hp.out.ne_zero),
    padic_apply_self] at this
  exact this.symm

/-- Two distinct `p`-adic branches meet only at the trivial point. -/
theorem padic_eq_padic_iff {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    {c d : I} : padic p c = padic q d ↔ c = 1 ∧ d = 1 := by
  refine ⟨fun h ↦ ⟨Subtype.ext ?_, Subtype.ext ?_⟩, fun ⟨hc, hd⟩ ↦ by simp [hc, hd]⟩
  · have := congr($h p)
    rwa [padic_apply_self, padic_apply_prime_of_ne q hpq d] at this
  · have := congr($h q)
    rwa [padic_apply_self, padic_apply_prime_of_ne p hpq.symm c, eq_comm] at this

/-! ### Points with nontrivial kernel -/

section Kernel

variable {x : Spectrum ℤ}

/-- A point of `M(ℤ)` vanishing at a nonzero integer vanishes at a prime. -/
theorem exists_prime_apply_eq_zero {n : ℤ} (hn : n ≠ 0) (hx : x n = 0) :
    ∃ p : ℕ, p.Prime ∧ x p = 0 := by
  induction n using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hn
  | h₂ u hu =>
    rcases Int.isUnit_iff.1 hu with rfl | rfl <;> simp at hx
  | h₃ a q ha hq ih =>
    rw [map_mul, mul_eq_zero] at hx
    rcases hx with hx | hx
    · refine ⟨q.natAbs, Int.prime_iff_natAbs_prime.1 hq, ?_⟩
      rcases Int.natAbs_eq q with h | h
      · rwa [← h]
      · rw [h, map_neg_eq_map] at hx
        exact hx
    · exact ih ha hx

/-- A point of `M(ℤ)` vanishing at `m` is constant on residue classes mod `m`. -/
theorem apply_eq_of_modEq {m a b : ℤ} (hx : x m = 0) (hab : a ≡ b [ZMOD m]) : x a = x b := by
  obtain ⟨k, hk⟩ := hab.dvd
  rw [show b = a + m * k by linarith, map_add_eq_left_of_map_eq_zero x a (by simp [hx])]

/-- A point of `M(ℤ)` vanishing at a prime `p` is the endpoint `c = 0` of the `p`-adic branch. -/
theorem eq_padic_zero_of_apply_eq_zero (p : ℕ) [hp : Fact p.Prime] (hx : x p = 0) :
    x = padic p 0 := by
  -- `x` is constant on residue classes mod `p`, so Fermat's little theorem gives
  -- `x n ^ (p - 1) = x 1 = 1` for `n` prime to `p`.
  ext n
  rw [padic_zero_apply]
  split_ifs with hpn
  · obtain ⟨k, rfl⟩ := hpn
    simp [hx]
  · have hcop : IsCoprime n p :=
      ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp.out)).2 hpn).symm
    have hpow := apply_eq_of_modEq hx (Int.ModEq.pow_card_sub_one_eq_one hp.out hcop)
    rw [map_pow, map_one] at hpow
    exact (pow_eq_one_iff_of_nonneg (apply_nonneg x n)
      (Nat.sub_ne_zero_of_lt hp.out.one_lt)).1 hpow

end Kernel

/-! ### The classification -/

/-- **Berkovich's description of `M(ℤ)`**: every point of the Berkovich spectrum of `ℤ` lies on the
archimedean branch or on a `p`-adic branch. With `archimedean_eq_padic_iff` and
`padic_eq_padic_iff`, the points of `M(ℤ)` are the trivial point, the powers `|·| ^ t` for
`0 < t ≤ 1`, the powers `|·|_p ^ t` for primes `p` and `t > 0`, and the points
`n ↦ if p ∣ n then 0 else 1`, each exactly once. -/
theorem exists_eq_archimedean_or_exists_eq_padic (x : Spectrum ℤ) :
    (∃ t, x = archimedean t) ∨ ∃ (p : ℕ) (_ : Fact p.Prime) (c : I), x = padic p c := by
  by_cases hker : ∃ n ≠ 0, x n = 0
  · obtain ⟨n, hn, hxn⟩ := hker
    obtain ⟨p, hp, hxp⟩ := exists_prime_apply_eq_zero hn hxn
    have := Fact.mk hp
    exact .inr ⟨p, this, 0, eq_padic_zero_of_apply_eq_zero p hxp⟩
  -- A point with trivial kernel is an absolute value on `ℤ`; Ostrowski's theorem classifies its
  -- extension `f` to `ℚ`.
  have hx : ∀ n, x n = 0 → n = 0 := fun n h ↦ by_contra fun hn ↦ hker ⟨n, hn, h⟩
  let v := MulRingNorm.toAbsoluteValue ⟨x.toMulRingSeminorm, hx⟩
  set f := fractionRingAbsoluteValue ℚ v
  have hf : ∀ n : ℤ, f n = x n := fun n ↦ by
    simpa [v] using fractionRingAbsoluteValue_algebraMap ℚ v n
  by_cases hnt : f.IsNontrivial
  swap
  · refine .inl ⟨0, ?_⟩
    rw [archimedean_zero, eq_trivial_iff]
    intro n hn
    rw [← hf]
    exact AbsoluteValue.not_isNontrivial_apply hnt (by exact_mod_cast hn)
  rcases Rat.AbsoluteValue.equiv_real_or_padic f hnt with h | ⟨p, ⟨hp, h⟩, -⟩
  · obtain ⟨c, hc, hfc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 (Setoid.symm h)
    have hxc : ∀ n : ℤ, x n = |(n : ℝ)| ^ c := fun n ↦ by
      rw [← hf, ← hfc]
      simp
    have hc1 : c ≤ 1 := by
      have h2 := (hxc 2).symm.le.trans (x.apply_le_norm 2)
      rw [Int.norm_eq_abs] at h2
      norm_num at h2
      exact (Real.rpow_le_rpow_left_iff one_lt_two).1 (h2.trans_eq (Real.rpow_one 2).symm)
    refine .inl ⟨⟨c, hc.le, hc1⟩, ext fun n ↦ ?_⟩
    rw [hxc, archimedean_apply_of_pos (Subtype.coe_lt_coe.1 hc)]
  · obtain ⟨c, hc, hfc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 (Setoid.symm h)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    refine .inr ⟨p, hp, ⟨(p : ℝ) ^ (-c), (Real.rpow_pos_of_pos hp0 _).le,
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.out.one_lt.le) (by linarith)⟩,
      ext fun n ↦ ?_⟩
    rw [padic_apply_eq_padicNorm_rpow p hc rfl, ← hf, ← hfc]
    simp

/-- A point of `M(ℤ)` whose value at a prime `p` is less than `1` is the point of the `p`-adic
branch with that value. -/
theorem eq_padic_of_apply_lt_one {x : Spectrum ℤ} (p : ℕ) [hp : Fact p.Prime] (h : x p < 1) :
    x = padic p ⟨x p, apply_nonneg x _, h.le⟩ := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rcases exists_eq_archimedean_or_exists_eq_padic x with ⟨t, rfl⟩ | ⟨q, hq, c, rfl⟩
  · rw [archimedean_apply_of_ne_zero _ hp0] at h
    exact absurd h (not_lt.2 (Real.one_le_rpow (by exact_mod_cast Int.one_le_abs hp0) (nonneg t)))
  rcases eq_or_ne q p with rfl | hqp
  · exact congrArg (padic q) (Subtype.ext (padic_apply_self q c).symm)
  rw [padic_apply_prime_of_ne q hqp.symm c] at h
  exact absurd h (lt_irrefl 1)

/-! ### Topology -/

/-- The archimedean branch is a continuous path from the trivial point to the usual absolute
value. -/
theorem continuous_archimedean : Continuous archimedean := by
  refine continuous_iff.2 fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [map_zero]
    exact continuous_const
  simp only [archimedean_apply_of_ne_zero _ hn]
  exact (continuous_const.rpow continuous_subtypeVal fun _ ↦
    .inl (abs_pos.2 (by exact_mod_cast hn)).ne')

/-- The `p`-adic branch is a continuous path from the point vanishing on `pℤ` to the trivial
point. -/
theorem continuous_padic (p : ℕ) [Fact p.Prime] : Continuous (padic p) := by
  refine continuous_iff.2 fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [map_zero]
    exact continuous_const
  simp only [padic_apply_of_ne_zero _ _ hn]
  exact continuous_subtypeVal.pow _

/-- The Berkovich spectrum of `ℤ` is path-connected: every point is joined to the trivial point
along its branch. -/
instance instPathConnectedSpace : PathConnectedSpace (Spectrum ℤ) := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.2 zero_le_one⟩)
  have key : ∀ x : Spectrum ℤ, Joined trivial x := by
    intro x
    rcases exists_eq_archimedean_or_exists_eq_padic x with ⟨t, rfl⟩ | ⟨p, hp, c, rfl⟩
    · rw [← archimedean_zero]
      exact ((isPathConnected_range continuous_archimedean).joinedIn _ ⟨0, rfl⟩ _
        ⟨t, rfl⟩).joined
    · rw [← padic_one p]
      exact ((isPathConnected_range (continuous_padic p)).joinedIn _ ⟨1, rfl⟩ _
        ⟨c, rfl⟩).joined
  exact ⟨⟨trivial⟩, fun x y ↦ (key x).symm.trans (key y)⟩

end TauCeti.Spectrum.Int
