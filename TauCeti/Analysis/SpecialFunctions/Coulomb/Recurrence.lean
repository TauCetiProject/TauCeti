/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.Bessel.I
public import TauCeti.Analysis.SpecialFunctions.Coulomb.RegularSolution
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.Bessel.J

/-!
# The regular Coulomb function: recurrence in `ℓ`, ladder relations and zero energy

For real `ε` and `ℓ : ℕ`, the regular Coulomb function `f(ε, ℓ; r) = r^{ℓ+1} ∑_k α_k r^k`
(`TauCeti.coulombEnergyF`, DLMF 33.19.1) satisfies the three-term recurrence in `ℓ`
(DLMF 33.17.1, written at `ℓ + 1`)

`(ℓ + 2) r f_ℓ - (2ℓ + 3)((ℓ + 1)(ℓ + 2) - r) f_{ℓ+1} + (ℓ + 1)(1 + (ℓ + 2)² ε) r f_{ℓ+2} = 0`

for every real `r`, where `f_ℓ = f(ε, ℓ; r)`. At zero energy `ε = 0` the coefficients are
`α_k = 2^{ℓ+1} (-2)^k/(k! (k + 2ℓ + 1)!)`, and `f` is a Bessel function (DLMF 33.20.1–33.20.2):

`f(0, ℓ; r) = (2r)^{1/2} J_{2ℓ+1}((8r)^{1/2})` for `r ≥ 0`, and
`f(0, ℓ; r) = (-1)^{ℓ+1} (2|r|)^{1/2} I_{2ℓ+1}((8|r|)^{1/2})` for `r ≤ 0`.

The recurrence is proved from the series. The coefficients `α^{(ℓ)}_k` of `f(ε, ℓ; ·)` and
`α^{(ℓ+1)}_k` of `f(ε, ℓ + 1; ·)` satisfy the lowering relation
`α^{(ℓ)}_{k+1} = (ℓ + 1)(k + 2ℓ + 4) α^{(ℓ+1)}_{k+1} - α^{(ℓ+1)}_k`, which does not involve `ε`
and holds by induction on `k`; it is the coefficient form of the lowering relation
`r f_ℓ = (ℓ + 1) r f'_{ℓ+1} + ((ℓ + 1)² - r) f_{ℓ+1}`. Together with the recurrence of the
`α^{(ℓ+1)}_k` it gives the coefficient form of the raising relation (DLMF 33.17.3), and the two
combine to the recurrence, coefficient by coefficient. The two ladder relations themselves follow
from their coefficient forms and the series `r f'_ℓ = r^{ℓ+1} ∑_k (k + ℓ + 1) α_k r^k` of the
derivative.

## Main results

* `TauCeti.coulombEnergyF_recurrence`: the three-term recurrence in `ℓ` (DLMF 33.17.1).
* `TauCeti.coulombEnergyF_raising`: the raising relation
  `(ℓ + 1) r f'_ℓ = ((ℓ + 1)² - r) f_ℓ - (1 + (ℓ + 1)² ε) r f_{ℓ+1}` (DLMF 33.17.3).
* `TauCeti.coulombEnergyF_lowering`: the lowering relation
  `r f_ℓ = (ℓ + 1) r f'_{ℓ+1} + ((ℓ + 1)² - r) f_{ℓ+1}`.
* `TauCeti.coulombEnergyCoeff_zero_left`: the coefficients `α_k` at `ε = 0`.
* `TauCeti.coulombEnergyF_zero_left`: `f(0, ℓ; r) = (2r)^{1/2} J_{2ℓ+1}((8r)^{1/2})` for `r ≥ 0`
  (DLMF 33.20.1).
* `TauCeti.coulombEnergyF_zero_left_of_nonpos`:
  `f(0, ℓ; r) = (-1)^{ℓ+1} (2|r|)^{1/2} I_{2ℓ+1}((8|r|)^{1/2})` for `r ≤ 0` (DLMF 33.20.2).

## References

* *NIST Digital Library of Mathematical Functions*, [§33.17](https://dlmf.nist.gov/33.17),
  [§33.19](https://dlmf.nist.gov/33.19) and [§33.20](https://dlmf.nist.gov/33.20).

The statements follow the lean-DLMF project (B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>): `coulombEnergyF_recurrence` in
`DLMF/Coulomb/Energy/Recurrence.lean`, proved there for `ℓ ≥ 1` from the Kummer form of `f`, and
`coulombEnergyF_zero_eq_besselJ`, `coulombEnergyF_zero_eq_besselI` in
`DLMF/Coulomb/Energy/Series.lean`, whose term-by-term comparison of the Bessel series is adapted
here; the proof of the recurrence from the series is new. The raising relation is
`coulombEnergyF_deriv` in `DLMF/Coulomb/Energy/Recurrence.lean`, proved there from the Kummer
form.
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace TauCeti

/-! ### The lowering relation of the coefficients -/

/-- The lowering relation of the coefficients at index `0`:
`α^{(ℓ)}_0 = (ℓ + 1)(2ℓ + 3) α^{(ℓ+1)}_0`. -/
private theorem coulombEnergyCoeff_zero_eq_succ (ε : ℝ) (ℓ : ℕ) :
    coulombEnergyCoeff ε ℓ 0 =
      ((ℓ : ℝ) + 1) * (2 * ℓ + 3) * coulombEnergyCoeff ε (ℓ + 1) 0 := by
  rw [coulombEnergyCoeff_zero, coulombEnergyCoeff_zero,
    show 2 * (ℓ + 1) + 1 = 2 * ℓ + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * ℓ + 1 + 1),
    Nat.factorial_succ (2 * ℓ + 1)]
  push_cast
  field_simp
  ring

/-- The lowering relation of the coefficients:
`α^{(ℓ)}_{k+1} = (ℓ + 1)(k + 2ℓ + 4) α^{(ℓ+1)}_{k+1} - α^{(ℓ+1)}_k`. -/
private theorem coulombEnergyCoeff_succ_eq_succ (ε : ℝ) (ℓ k : ℕ) :
    coulombEnergyCoeff ε ℓ (k + 1) =
      ((ℓ : ℝ) + 1) * ((k : ℝ) + 2 * ℓ + 4) * coulombEnergyCoeff ε (ℓ + 1) (k + 1) -
        coulombEnergyCoeff ε (ℓ + 1) k := by
  have hβ := fun j ↦ coulombEnergyCoeff_recurrence ε (ℓ + 1) j
  have h1 := coulombEnergyCoeff_one_mul ε (ℓ + 1)
  have h0 := coulombEnergyCoeff_zero_eq_succ ε ℓ
  push_cast at hβ h1
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      apply mul_left_cancel₀ (show (ℓ : ℝ) + 1 ≠ 0 by positivity)
      push_cast
      linear_combination coulombEnergyCoeff_one_mul ε ℓ - h0 - 2 * ((ℓ : ℝ) + 1) ^ 2 * h1
    | 1 =>
      have i0 := ih 0 (by omega)
      apply mul_left_cancel₀ (show 2 * (2 * (ℓ : ℝ) + 3) ≠ 0 by positivity)
      push_cast at i0 ⊢
      linear_combination coulombEnergyCoeff_recurrence ε ℓ 0 - 2 * i0 - ε * h0 -
        ((ℓ : ℝ) + 1) * (2 * ℓ + 3) * hβ 0 + 2 * h1
    | k + 2 =>
      have h := coulombEnergyCoeff_recurrence ε ℓ (k + 1)
      have i1 := ih (k + 1) (by omega)
      have i0 := ih k (by omega)
      have b1 := hβ (k + 1)
      apply mul_left_cancel₀ (show ((k : ℝ) + 3) * (k + 2 * ℓ + 4) ≠ 0 by positivity)
      simp only [add_assoc, Nat.reduceAdd, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h i1 b1 ⊢
      linear_combination h - 2 * i1 - ε * i0 - ((ℓ : ℝ) + 1) * (k + 2 * ℓ + 4) * b1 + hβ k

/-- The coefficient form of the raising relation (DLMF 33.17.3):
`(ℓ + 1)(k + 2) α^{(ℓ)}_{k+2} + α^{(ℓ)}_{k+1} + (1 + (ℓ + 1)² ε) α^{(ℓ+1)}_k = 0`. -/
private theorem coulombEnergyCoeff_raise (ε : ℝ) (ℓ k : ℕ) :
    ((ℓ : ℝ) + 1) * ((k : ℝ) + 2) * coulombEnergyCoeff ε ℓ (k + 2) +
        coulombEnergyCoeff ε ℓ (k + 1) +
      (1 + ((ℓ : ℝ) + 1) ^ 2 * ε) * coulombEnergyCoeff ε (ℓ + 1) k = 0 := by
  have hβ := coulombEnergyCoeff_recurrence ε (ℓ + 1) k
  have h2 := coulombEnergyCoeff_succ_eq_succ ε ℓ (k + 1)
  push_cast at hβ h2
  linear_combination ((ℓ : ℝ) + 1) * ((k : ℝ) + 2) * h2 + coulombEnergyCoeff_succ_eq_succ ε ℓ k +
    ((ℓ : ℝ) + 1) ^ 2 * hβ

/-! ### The recurrence in `ℓ` -/

/-- The three-term recurrence of the regular Coulomb function in `ℓ` (DLMF 33.17.1, written at
`ℓ + 1`): for every real `ε` and `r`,
`(ℓ + 2) r f(ε, ℓ; r) - (2ℓ + 3)((ℓ + 1)(ℓ + 2) - r) f(ε, ℓ + 1; r)
+ (ℓ + 1)(1 + (ℓ + 2)² ε) r f(ε, ℓ + 2; r) = 0`. -/
theorem coulombEnergyF_recurrence (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    ((ℓ : ℝ) + 2) * r * coulombEnergyF ε ℓ r -
        (2 * ℓ + 3) * (((ℓ : ℝ) + 1) * (ℓ + 2) - r) * coulombEnergyF ε (ℓ + 1) r +
      ((ℓ : ℝ) + 1) * (1 + ((ℓ : ℝ) + 2) ^ 2 * ε) * r * coulombEnergyF ε (ℓ + 2) r = 0 := by
  have ha := (summable_coulombEnergyCoeff_mul_pow_real ε ℓ r).hasSum
  have hb := (summable_coulombEnergyCoeff_mul_pow_real ε (ℓ + 1) r).hasSum
  have hc := (summable_coulombEnergyCoeff_mul_pow_real ε (ℓ + 2) r).hasSum
  -- The coefficients of `r^{k+2}` in the series of `(f_ℓ, f_{ℓ+1}, r f_{ℓ+1}, r² f_{ℓ+2})/r^{ℓ+2}`
  -- combine to `0`, by the lowering relation at `ℓ` and the raising relation at `ℓ + 1`.
  have hsum := ((((hasSum_nat_add_iff' 2).2 ha).mul_left ((ℓ : ℝ) + 2)).sub
    (((hasSum_nat_add_iff' 2).2 hb).mul_left
      ((2 * (ℓ : ℝ) + 3) * (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2))))).add
    ((((hasSum_nat_add_iff' 1).2 hb).mul_left ((2 * (ℓ : ℝ) + 3) * r)).add
      (hc.mul_left (((ℓ : ℝ) + 1) * (1 + ((ℓ : ℝ) + 2) ^ 2 * ε) * r ^ 2)))
  have hterm : ∀ k : ℕ, ((ℓ : ℝ) + 2) * (coulombEnergyCoeff ε ℓ (k + 2) * r ^ (k + 2)) -
      (2 * (ℓ : ℝ) + 3) * (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) *
        (coulombEnergyCoeff ε (ℓ + 1) (k + 2) * r ^ (k + 2)) +
      ((2 * (ℓ : ℝ) + 3) * r * (coulombEnergyCoeff ε (ℓ + 1) (k + 1) * r ^ (k + 1)) +
        ((ℓ : ℝ) + 1) * (1 + ((ℓ : ℝ) + 2) ^ 2 * ε) * r ^ 2 *
          (coulombEnergyCoeff ε (ℓ + 2) k * r ^ k)) = 0 := fun k ↦ by
    have hr := coulombEnergyCoeff_raise ε (ℓ + 1) k
    have hl := coulombEnergyCoeff_succ_eq_succ ε ℓ (k + 1)
    push_cast at hr hl
    linear_combination r ^ (k + 2) * (((ℓ : ℝ) + 2) * hl + ((ℓ : ℝ) + 1) * hr)
  simp only [hterm, sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add, mul_one] at hsum
  have h0 := coulombEnergyCoeff_zero_eq_succ ε ℓ
  have h1 := coulombEnergyCoeff_succ_eq_succ ε ℓ 0
  have h1' := coulombEnergyCoeff_one_mul ε (ℓ + 1)
  push_cast at h1 h1'
  simp only [coulombEnergyF_def]
  linear_combination (-r ^ (ℓ + 2)) * (hasSum_zero.unique hsum) +
    r ^ (ℓ + 2) * (((ℓ : ℝ) + 2) * h0 + ((ℓ : ℝ) + 2) * r * h1 + ((ℓ : ℝ) + 1) * r * h1')

/-! ### The ladder relations -/

/-- The derivative of `f(ε, ℓ; ·)` from the series: `∑_k k α_k r^k` converges, with sum `S`, and
`r f'(r) = (ℓ + 1) f(r) + r^{ℓ+1} S`. -/
private theorem exists_hasSum_natCast_mul_coulombEnergyCoeff (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    ∃ S : ℝ, HasSum (fun k : ℕ ↦ k * coulombEnergyCoeff ε ℓ k * r ^ k) S ∧
      r * deriv (coulombEnergyF ε ℓ) r =
        ((ℓ : ℝ) + 1) * coulombEnergyF ε ℓ r + r ^ (ℓ + 1) * S := by
  have hg := hasFPowerSeriesOnBall_tsum_mul_pow (coulombEnergyCoeff ε ℓ) (r := ⊤) (by simp)
    (FormalMultilinearSeries.le_radius_ofScalars_of_summable _
      fun x _ _ ↦ summable_coulombEnergyCoeff_mul_pow_real ε ℓ x)
  refine ⟨_, hg.hasSum_mul_deriv_ofScalars (y := r) (by simp), ?_⟩
  have hd := (hasDerivAt_pow (ℓ + 1) r).fun_mul
    (hg.analyticAt_of_mem (y := r) (by simp)).differentiableAt.hasDerivAt
  rw [funext (coulombEnergyF_def ε ℓ), hd.deriv, Nat.add_sub_cancel]
  push_cast
  ring

/-- **The raising relation** of the regular Coulomb function (DLMF 33.17.3): for every real `ε`
and `r`, `(ℓ + 1) r f'(ε, ℓ; r) = ((ℓ + 1)² - r) f(ε, ℓ; r) - (1 + (ℓ + 1)² ε) r f(ε, ℓ + 1; r)`,
the derivative being in `r`. -/
theorem coulombEnergyF_raising (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    ((ℓ : ℝ) + 1) * r * deriv (coulombEnergyF ε ℓ) r =
      (((ℓ : ℝ) + 1) ^ 2 - r) * coulombEnergyF ε ℓ r -
        (1 + ((ℓ : ℝ) + 1) ^ 2 * ε) * r * coulombEnergyF ε (ℓ + 1) r := by
  obtain ⟨S, hS, hd⟩ := exists_hasSum_natCast_mul_coulombEnergyCoeff ε ℓ r
  have ha := (summable_coulombEnergyCoeff_mul_pow_real ε ℓ r).hasSum
  have hb := (summable_coulombEnergyCoeff_mul_pow_real ε (ℓ + 1) r).hasSum
  -- The coefficients of `r^{k+2}` in `(ℓ + 1) r ψ_ℓ' + r ψ_ℓ + (1 + (ℓ + 1)² ε) r² ψ_{ℓ+1}`
  -- vanish by the raising relation of the coefficients.
  have hsum := ((((hasSum_nat_add_iff' 2).2 hS).mul_left ((ℓ : ℝ) + 1)).add
    (((hasSum_nat_add_iff' 1).2 ha).mul_left r)).add
      (hb.mul_left ((1 + ((ℓ : ℝ) + 1) ^ 2 * ε) * r ^ 2))
  have hterm : ∀ k : ℕ, ((ℓ : ℝ) + 1) * (((k + 2 : ℕ) : ℝ) * coulombEnergyCoeff ε ℓ (k + 2) *
        r ^ (k + 2)) + r * (coulombEnergyCoeff ε ℓ (k + 1) * r ^ (k + 1)) +
      (1 + ((ℓ : ℝ) + 1) ^ 2 * ε) * r ^ 2 * (coulombEnergyCoeff ε (ℓ + 1) k * r ^ k) = 0 :=
    fun k ↦ by
      push_cast
      linear_combination r ^ (k + 2) * coulombEnergyCoeff_raise ε ℓ k
  simp only [hterm, sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add, mul_one,
    Nat.cast_zero, Nat.cast_one, zero_mul, one_mul] at hsum
  simp only [coulombEnergyF_def] at hd ⊢
  linear_combination ((ℓ : ℝ) + 1) * hd - r ^ (ℓ + 1) * (hasSum_zero.unique hsum) +
    r ^ (ℓ + 2) * coulombEnergyCoeff_one_mul ε ℓ

/-- **The lowering relation** of the regular Coulomb function: for every real `ε` and `r`,
`r f(ε, ℓ; r) = (ℓ + 1) r f'(ε, ℓ + 1; r) + ((ℓ + 1)² - r) f(ε, ℓ + 1; r)`, the derivative being
in `r`. -/
theorem coulombEnergyF_lowering (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    r * coulombEnergyF ε ℓ r =
      ((ℓ : ℝ) + 1) * r * deriv (coulombEnergyF ε (ℓ + 1)) r +
        (((ℓ : ℝ) + 1) ^ 2 - r) * coulombEnergyF ε (ℓ + 1) r := by
  obtain ⟨T, hT, hd⟩ := exists_hasSum_natCast_mul_coulombEnergyCoeff ε (ℓ + 1) r
  have ha := (summable_coulombEnergyCoeff_mul_pow_real ε ℓ r).hasSum
  have hb := (summable_coulombEnergyCoeff_mul_pow_real ε (ℓ + 1) r).hasSum
  -- The coefficients of `r^{k+1}` in `ψ_ℓ` and in `(ℓ + 1)(2ℓ + 3) ψ_{ℓ+1} + (ℓ + 1) r ψ_{ℓ+1}'
  -- - r ψ_{ℓ+1}` agree by the lowering relation of the coefficients.
  have hsum := ((((hasSum_nat_add_iff' 1).2 hb).mul_left (((ℓ : ℝ) + 1) * (2 * ℓ + 3))).add
    (((hasSum_nat_add_iff' 1).2 hT).mul_left ((ℓ : ℝ) + 1))).sub (hb.mul_left r)
  have hterm : ∀ k : ℕ, ((ℓ : ℝ) + 1) * (2 * ℓ + 3) *
        (coulombEnergyCoeff ε (ℓ + 1) (k + 1) * r ^ (k + 1)) +
      ((ℓ : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) * coulombEnergyCoeff ε (ℓ + 1) (k + 1) * r ^ (k + 1)) -
        r * (coulombEnergyCoeff ε (ℓ + 1) k * r ^ k) =
      coulombEnergyCoeff ε ℓ (k + 1) * r ^ (k + 1) := fun k ↦ by
    push_cast
    linear_combination (-r ^ (k + 1)) * coulombEnergyCoeff_succ_eq_succ ε ℓ k
  simp only [hterm, sum_range_succ, sum_range_zero, pow_zero, zero_add, mul_one,
    Nat.cast_zero, zero_mul] at hsum
  have h := ((hasSum_nat_add_iff' 1).2 ha).unique hsum
  simp only [sum_range_succ, sum_range_zero, pow_zero, zero_add, mul_one] at h
  have hd' : r * deriv (coulombEnergyF ε (ℓ + 1)) r = ((ℓ : ℝ) + 2) * coulombEnergyF ε (ℓ + 1) r +
      r ^ (ℓ + 2) * T := by
    rw [hd]
    push_cast
    ring
  simp only [coulombEnergyF_def] at hd' ⊢
  linear_combination r ^ (ℓ + 2) * h - ((ℓ : ℝ) + 1) * hd' +
    r ^ (ℓ + 2) * coulombEnergyCoeff_zero_eq_succ ε ℓ

/-! ### Zero energy -/

/-- At zero energy the coefficients of `f(0, ℓ; r)` are
`α_k = 2^{ℓ+1} (-2)^k/(k! (k + 2ℓ + 1)!)`. -/
theorem coulombEnergyCoeff_zero_left (ℓ k : ℕ) :
    coulombEnergyCoeff 0 ℓ k = 2 ^ (ℓ + 1) * (-2) ^ k / (k ! * (k + (2 * ℓ + 1))! : ℝ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 =>
      rw [coulombEnergyCoeff_one, show 1 + (2 * ℓ + 1) = 2 * ℓ + 1 + 1 by ring,
        Nat.factorial_succ (2 * ℓ + 1)]
      push_cast
      field_simp
      ring
    | k + 2 =>
      rw [coulombEnergyCoeff_add_two, ih (k + 1) (by omega),
        show k + 2 + (2 * ℓ + 1) = k + 1 + (2 * ℓ + 1) + 1 by ring, Nat.factorial_succ (k + 1),
        Nat.factorial_succ (k + 1 + (2 * ℓ + 1))]
      push_cast
      field_simp
      ring

/-- The series of `f(0, ℓ; r) = ∑_j (-1)^j (2r)^{j+ℓ+1}/(j! (j + 2ℓ + 1)!)` (DLMF 33.20.1 and
33.20.2 expanded). -/
private theorem hasSum_coulombEnergyF_zero_left (ℓ : ℕ) (r : ℝ) :
    HasSum (fun j : ℕ ↦ (-1) ^ j * (2 * r) ^ (j + ℓ + 1) / (j ! * (j + (2 * ℓ + 1))! : ℝ))
      (coulombEnergyF 0 ℓ r) := by
  rw [coulombEnergyF_def]
  refine ((summable_coulombEnergyCoeff_mul_pow_real 0 ℓ r).hasSum.mul_left
    (r ^ (ℓ + 1))).congr_fun fun j ↦ ?_
  rw [coulombEnergyCoeff_zero_left, neg_pow (2 : ℝ)]
  ring

/-- At zero energy the regular Coulomb function is a Bessel function (DLMF 33.20.1):
`f(0, ℓ; r) = (2r)^{1/2} J_{2ℓ+1}((8r)^{1/2})` for `r ≥ 0`. -/
theorem coulombEnergyF_zero_left (ℓ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (coulombEnergyF 0 ℓ r : ℂ) =
      Real.sqrt (2 * r) * Complex.besselJ (2 * ℓ + 1 : ℕ) (Real.sqrt (8 * r)) := by
  have hs : ((Real.sqrt (8 * r) : ℝ) : ℂ) / 2 = (Real.sqrt (2 * r) : ℂ) := by
    rw [show 8 * r = 2 ^ 2 * (2 * r) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
    push_cast
    ring
  have hsq : ((Real.sqrt (2 * r) : ℝ) : ℂ) ^ 2 = 2 * r := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  refine (Complex.hasSum_ofReal.2 (hasSum_coulombEnergyF_zero_left ℓ r)).unique
    (((Complex.hasSum_besselJ_natCast (2 * ℓ + 1) _).mul_left _).congr_fun fun j ↦ ?_)
  rw [hs, show ∀ x : ℂ, x * ((-1) ^ j * x ^ (2 * j + (2 * ℓ + 1)) /
      (j ! * (j + (2 * ℓ + 1))! : ℂ)) =
      (-1) ^ j * (x ^ 2) ^ (j + ℓ + 1) / (j ! * (j + (2 * ℓ + 1))! : ℂ) from fun x ↦ by ring, hsq]
  push_cast
  ring

/-- At zero energy and `r ≤ 0` the regular Coulomb function is a modified Bessel function
(DLMF 33.20.2): `f(0, ℓ; r) = (-1)^{ℓ+1} (2|r|)^{1/2} I_{2ℓ+1}((8|r|)^{1/2})`. -/
theorem coulombEnergyF_zero_left_of_nonpos (ℓ : ℕ) {r : ℝ} (hr : r ≤ 0) :
    coulombEnergyF 0 ℓ r =
      (-1) ^ (ℓ + 1) * Real.sqrt (2 * |r|) *
        Real.besselI (2 * ℓ + 1 : ℕ) (Real.sqrt (8 * |r|)) := by
  have hs : Real.sqrt (8 * |r|) / 2 = Real.sqrt (2 * |r|) := by
    rw [show 8 * |r| = 2 ^ 2 * (2 * |r|) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
    ring
  have hsq : Real.sqrt (2 * |r|) ^ 2 = -(2 * r) := by
    rw [Real.sq_sqrt (by positivity), abs_of_nonpos hr]
    ring
  refine (hasSum_coulombEnergyF_zero_left ℓ r).unique
    (((Real.hasSum_besselI_natCast (2 * ℓ + 1) _).mul_left _).congr_fun fun j ↦ ?_)
  have hsign : ((-1 : ℝ) ^ ℓ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [hs, show ∀ x : ℝ, (-1) ^ (ℓ + 1) * x * (x ^ (2 * j + (2 * ℓ + 1)) /
      (j ! * (j + (2 * ℓ + 1))! : ℝ)) =
      (-1) ^ (ℓ + 1) * (x ^ 2) ^ (j + ℓ + 1) / (j ! * (j + (2 * ℓ + 1))! : ℝ) from fun x ↦ by ring,
    hsq, neg_pow (2 * r)]
  linear_combination (-(-1) ^ j * (2 * r) ^ (j + ℓ + 1) / (j ! * (j + (2 * ℓ + 1))! : ℝ)) * hsign

end TauCeti
