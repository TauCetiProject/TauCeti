/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.Periodic
public import TauCeti.NumberTheory.Padics.Measure.Residue
public import TauCeti.NumberTheory.Padics.Measure.Smoothing.Moments
public import TauCeti.NumberTheory.Padics.Measure.Translation
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# The residue masses of the smoothed Bernoulli measure

Let `a` be a natural number prime to `p`, and let `μ_a` be the smoothed Bernoulli measure on
`ℤ_p`, the integral measure whose Amice transform `F_a` satisfies `T f_a F_a = f_a - a` for the
cyclotomic series `f_a = ∑_{i < a} (1 + T) ^ i`. This file computes the mass `c_m(r)` that `μ_a`
gives to each residue class `r` modulo `q = p ^ m`:

`c_m(r) = (a - 1) / 2 + (r.val - a v_r) / q`, where `v_r = (a⁻¹ r).val`.

Here `r.val` is the least nonnegative representative of `r`, and the inverse of `a` is taken in
`ZMod q`. These are the finite projections of `μ_a`: over all depths they determine it, and they
are the finite data through which the twists of `μ_a` by characters of `p`-power level are
computed.

Since `(1 + T) ^ a - 1 = T f_a`, the equation for `F_a` says that translating `μ_a` by `a` changes
it by `∑_{i < a} δ_i - a δ_0`. Projecting to `ZMod q` gives the recurrence

`c_m(r - a) - c_m(r) = #{i < a | i ≡ r} - a [r = 0]`.

The candidate satisfies the same recurrence, because of the two least-residue carries
`(r - a).val = r.val - a + q #{i < a | i ≡ r}` (`ZMod.val_sub_natCast`) and
`1 + (v - 1).val = if v = 0 then q else v.val` (`ZMod.one_add_val_sub_one`). Both families also
have total mass `(a - 1) / 2`. Since `a` is a unit modulo `q`, a function on `ZMod q` with values in
a torsion-free additive group, such as `ℚ_p`, is determined by its differences along `a` and its sum
(`ZMod.eq_of_apply_add_sub_eq_of_sum_eq`), so the masses equal the candidate. The modulus
`q = p ^ m` is inverted in `ℚ`; depth `m = 0` is allowed, and gives the single mass `(a - 1) / 2`.

## Main definitions

* `TauCeti.smoothingResidueCandidate a q r`: the rational number
  `(a - 1) / 2 + (r.val - a (a⁻¹ r).val) / q`.

## Main results

* `AbstractMeasure.map_addRight_natCast_sub_self_of_smoothing`: translating `μ_a` by `a` changes
  it by `∑_{i < a} δ_i - a δ_0`.
* `AbstractMeasure.finiteProjection_sub_natCast_sub_of_smoothing`: the recurrence for the residue
  masses of `μ_a`.
* `TauCeti.smoothingResidueCandidate_sub_natCast_sub`: the same recurrence for the candidate.
* `TauCeti.sum_smoothingResidueCandidate`: the candidate masses sum to `(a - 1) / 2`.
* `AbstractMeasure.finiteProjection_eq_smoothingResidueCandidate`: the residue masses of `μ_a` are
  the candidate masses.
* `TauCeti.smoothingResidueCandidate_eq_sum`: the candidate mass of a residue class modulo `p ^ m`
  is the sum of the candidate masses of its lifts modulo `p ^ n`, `m ≤ n`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), Proposition 3.16 and Propositions 4.4–4.6.
-/

public noncomputable section

open Finset PowerSeries
open scoped AbstractMeasure

namespace TauCeti

/-- The candidate mass `(a - 1) / 2 + (r.val - a (a⁻¹ r).val) / q` of the residue class `r` modulo
`q` under the smoothed Bernoulli measure `μ_a`; the inverse of `a` is taken in `ZMod q`. When `a`
is prime to `p` and `q = p ^ m`, it is the mass that `μ_a` gives to `r`
(`AbstractMeasure.finiteProjection_eq_smoothingResidueCandidate`). -/
def smoothingResidueCandidate (a q : ℕ) (r : ZMod q) : ℚ :=
  ((a : ℚ) - 1) / 2 + ((r.val : ℚ) - a * (((a : ZMod q)⁻¹ * r).val : ℚ)) / q

theorem smoothingResidueCandidate_def (a q : ℕ) (r : ZMod q) :
    smoothingResidueCandidate a q r =
      ((a : ℚ) - 1) / 2 + ((r.val : ℚ) - a * (((a : ZMod q)⁻¹ * r).val : ℚ)) / q := (rfl)

/-- The trivial smoothing `a = 1` gives every residue class mass zero. -/
@[simp]
theorem smoothingResidueCandidate_one_left (q : ℕ) (r : ZMod q) :
    smoothingResidueCandidate 1 q r = 0 := by
  simp [smoothingResidueCandidate_def, ZMod.inv_one]

/-- **The residue recurrence for the candidate masses**: for `a` a unit modulo `q`,
`c(r - a) - c(r) = #{i < a | i ≡ r} - a [r = 0]`. -/
theorem smoothingResidueCandidate_sub_natCast_sub {a q : ℕ} [NeZero q] (ha : IsUnit (a : ZMod q))
    (r : ZMod q) :
    smoothingResidueCandidate a q (r - a) - smoothingResidueCandidate a q r =
      #{i ∈ range a | ((i : ℕ) : ZMod q) = r} - a * if r = 0 then 1 else 0 := by
  rw [smoothingResidueCandidate_def, smoothingResidueCandidate_def]
  set v := (a : ZMod q)⁻¹ * r
  have hv : (a : ZMod q)⁻¹ * (r - a) = v - 1 := by
    rw [mul_sub, ZMod.inv_mul_of_unit _ ha]
  have hv0 : v = 0 ↔ r = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [v, h]⟩
    have hr : r = a * v := by simp only [v, ← mul_assoc, ZMod.mul_inv_of_unit _ ha, one_mul]
    rw [hr, h, mul_zero]
  -- the two least-residue carries, in `ℚ`
  have h₁ : (((r - a : ZMod q)).val : ℚ) =
      r.val - a + q * #{i ∈ range a | ((i : ℕ) : ZMod q) = r} := by
    exact_mod_cast ZMod.val_sub_natCast r a
  have h₂ : (1 : ℚ) + (v - 1).val = if r = 0 then (q : ℚ) else v.val := by
    have h := ZMod.one_add_val_sub_one v
    simp only [hv0] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  rw [hv, h₁, add_sub_add_left_eq_sub, ← sub_div, div_eq_iff hq]
  by_cases hr : r = 0
  · have hv : v.val = 0 := by simp [hv0.2 hr]
    simp only [hr, ↓reduceIte] at h₂ ⊢
    rw [hv]
    linear_combination -(a : ℚ) * h₂
  · simp only [hr, ↓reduceIte] at h₂ ⊢
    linear_combination -(a : ℚ) * h₂

/-- The candidate masses modulo `q` sum to the total mass `(a - 1) / 2`, for `a` a unit modulo
`q`. -/
theorem sum_smoothingResidueCandidate {a q : ℕ} [NeZero q] (ha : IsUnit (a : ZMod q)) :
    ∑ r : ZMod q, smoothingResidueCandidate a q r = ((a : ℚ) - 1) / 2 := by
  -- multiplication by the unit `a⁻¹` permutes the residues
  have hperm : ∑ r : ZMod q, ((((a : ZMod q)⁻¹ * r).val : ℕ) : ℚ) = ∑ r : ZMod q, (r.val : ℚ) := by
    rw [← ha.unit_spec, ZMod.inv_coe_unit]
    exact Equiv.sum_comp (Units.mulLeft ha.unit⁻¹) fun r ↦ (r.val : ℚ)
  -- the representatives are `0, …, q - 1`
  have hgauss : 2 * ∑ r : ZMod q, (r.val : ℚ) = q * (q - 1) := by
    rw [ZMod.sum_val_eq_sum_range fun i ↦ (i : ℚ)]
    have h := congrArg (Nat.cast (R := ℚ)) (Finset.sum_range_id_mul_two q)
    push_cast [Nat.cast_sub (NeZero.one_le : 1 ≤ q)] at h
    linear_combination h
  have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  simp only [smoothingResidueCandidate_def, sum_add_distrib, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, ← sum_div, sum_sub_distrib, ← mul_sum, hperm]
  field_simp
  linear_combination (1 - (a : ℚ)) * hgauss

end TauCeti

namespace AbstractMeasure

open TauCeti

variable {p : ℕ} [Fact p.Prime]

section Normed

variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
  [IsBoundedSMul ℤ_[p] R]

/-- **Translating the smoothed Bernoulli measure**: if the Amice transform `A` of `μ` satisfies
`T f_a A = f_a - a`, then translating `μ` by `a` changes it by `∑_{i < a} δ_i - a δ_0`. This is the
equation for `A` read through `(1 + T) ^ a - 1 = T f_a`. -/
theorem map_addRight_natCast_sub_self_of_smoothing (μ : D(ℤ_[p], R)) {a : ℕ}
    (hμ : X * cyclotomicSeries a * μ.amiceTransform = cyclotomicSeries a - C (a : R)) :
    map (ContinuousMap.addRight (a : ℤ_[p])) μ - μ =
      ∑ i ∈ range a, dirac R (i : ℤ_[p]) - a • dirac R 0 := by
  apply injective_amiceTransform
  rw [map_sub, map_sub, map_sum, map_nsmul, amiceTransform_map_addRight, binomialSeries_nat,
    ← sub_one_mul, ← X_mul_cyclotomicSeries, hμ]
  simp only [amiceTransform_dirac, binomialSeries_nat, binomialSeries_zero, ← cyclotomicSeries_def,
    nsmul_eq_mul, mul_one, map_natCast]

/-- **The residue recurrence for the smoothed Bernoulli measure**: if the Amice transform `A` of `μ`
satisfies `T f_a A = f_a - a`, then the masses `c(r)` of `μ` on the residue classes modulo `p ^ m`
satisfy `c(r - a) - c(r) = #{i < a | i ≡ r} - a [r = 0]`. -/
theorem finiteProjection_sub_natCast_sub_of_smoothing (μ : D(ℤ_[p], R)) {a : ℕ}
    (hμ : X * cyclotomicSeries a * μ.amiceTransform = cyclotomicSeries a - C (a : R)) (m : ℕ)
    (r : ZMod (p ^ m)) :
    finiteProjection ⟨PadicInt.toZModPow m, PadicInt.continuous_toZModPow m⟩ μ (r - a) -
        finiteProjection ⟨PadicInt.toZModPow m, PadicInt.continuous_toZModPow m⟩ μ r =
      #{i ∈ range a | ((i : ℕ) : ZMod (p ^ m)) = r} - a * if r = 0 then 1 else 0 := by
  classical
  -- the fibre of `x ↦ x + a` over `r` is the fibre over `r - a`
  have hfib : ContinuousMap.fiberIndicator (R := R)
      ((⟨PadicInt.toZModPow m, PadicInt.continuous_toZModPow m⟩ : C(ℤ_[p], ZMod (p ^ m))).comp
        (ContinuousMap.addRight (a : ℤ_[p]))) r =
      ContinuousMap.fiberIndicator ⟨PadicInt.toZModPow m, PadicInt.continuous_toZModPow m⟩
        (r - (a : ZMod (p ^ m))) := by
    ext x
    simp [ContinuousMap.fiberIndicator_apply, eq_sub_iff_add_eq]
  have h := congrArg
    (fun ν ↦ finiteProjection ⟨PadicInt.toZModPow m, PadicInt.continuous_toZModPow m⟩ ν r)
    (map_addRight_natCast_sub_self_of_smoothing μ hμ)
  simp only [map_sub, map_sum, map_nsmul, finiteProjection_map, Finsupp.sub_apply,
    Finset.sum_apply', Finsupp.smul_apply, finiteProjection_dirac, Finsupp.single_apply,
    ContinuousMap.coe_mk, map_natCast, map_zero] at h
  rw [finiteProjection_apply, ← hfib, ← finiteProjection_apply, h, sum_boole, nsmul_eq_mul]
  simp [eq_comm]

end Normed

/-- **The residue masses of the smoothed Bernoulli measure**: if the Amice transform `A` of a
`ℤ_p`-valued measure `μ` on `ℤ_p` satisfies `T f_a A = f_a - a`, with `a` prime to `p`, then, in
`ℚ_p`, the mass of `μ` on the residue class `r` modulo `q = p ^ m` is
`(a - 1) / 2 + (r.val - a (a⁻¹ r).val) / q`. -/
theorem finiteProjection_eq_smoothingResidueCandidate (μ : D(ℤ_[p], ℤ_[p])) {a : ℕ}
    (ha : IsUnit (a : ℤ_[p]))
    (hμ : X * cyclotomicSeries a * μ.amiceTransform = cyclotomicSeries a - C (a : ℤ_[p]))
    (m : ℕ) (r : ZMod (p ^ m)) :
    (finiteProjection ⟨PadicInt.toZModPow m, PadicInt.continuous_toZModPow m⟩ μ r : ℚ_[p]) =
      smoothingResidueCandidate a (p ^ m) r := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  -- `a` is a unit modulo `p ^ m`, witnessed by reduction from `ℤ_p`
  have ham : IsUnit (a : ZMod (p ^ m)) := by
    simpa only [map_natCast] using ha.map (PadicInt.toZModPow m)
  -- both families have the same differences along `-a` and the same sum, so they agree
  refine congrFun (ZMod.eq_of_apply_add_sub_eq_of_sum_eq (M := ℚ_[p]) ham.neg
    (c := fun r ↦ (finiteProjection ⟨PadicInt.toZModPow m, PadicInt.continuous_toZModPow m⟩ μ r :
      ℚ_[p]))
    (c' := fun r ↦ (smoothingResidueCandidate a (p ^ m) r : ℚ_[p])) (fun r ↦ ?_) ?_) r
  · rw [← sub_eq_add_neg, ← PadicInt.coe_sub, finiteProjection_sub_natCast_sub_of_smoothing μ hμ,
      ← Rat.cast_sub, smoothingResidueCandidate_sub_natCast_sub ham]
    push_cast
    split_ifs <;> simp
  · have hsum : ∑ r, finiteProjection ⟨PadicInt.toZModPow m, PadicInt.continuous_toZModPow m⟩
        μ r = μ 1 := by
      rw [← sum_finiteProjection ⟨PadicInt.toZModPow m, PadicInt.continuous_toZModPow m⟩,
        Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    rw [← Rat.cast_sum, sum_smoothingResidueCandidate ham, ← PadicInt.coe_sum, hsum]
    simpa using ordinaryMoment_eq_smoothingMoment μ ha hμ 0

end AbstractMeasure

namespace TauCeti

open AbstractMeasure

/-- **Refining the candidate masses**: for `a` prime to `p` and `m ≤ n`, the candidate mass of a
residue class modulo `p ^ m` is the sum of the candidate masses of the residue classes modulo
`p ^ n` above it. Both sides are masses of the smoothed Bernoulli measure. -/
theorem smoothingResidueCandidate_eq_sum {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : ¬p ∣ a)
    {m n : ℕ} (hmn : m ≤ n) (r : ZMod (p ^ m)) :
    smoothingResidueCandidate a (p ^ m) r =
      ∑ s : ZMod (p ^ n) with ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) s = r,
        smoothingResidueCandidate a (p ^ n) s := by
  have ha' : IsUnit (a : ℤ_[p]) := PadicInt.isUnit_natCast_iff.2 ha
  have hμ : X * cyclotomicSeries a * (invTransform (smoothingSeries a ha')).amiceTransform =
      cyclotomicSeries a - C (a : ℤ_[p]) := by
    rw [amiceTransform_invTransform, smoothingSeries_spec]
  apply Rat.cast_injective (α := ℚ_[p])
  simp only [Rat.cast_sum, ← finiteProjection_eq_smoothingResidueCandidate _ ha' hμ,
    ← PadicInt.coe_sum, ← restrictResidue_mass]
  rw [restrictResidue_refinement hmn, ← coe_toCLMEquiv, map_sum, _root_.sum_apply]
  simp

-- At `p = 3`, `a = 2`, `m = 1` the masses of the residues `0, 1, 2` are `1/2, -1/2, 1/2`, summing
-- to `1/2`; the numerator `a v_r - r.val` instead of `r.val - a v_r` would give `3/2` at `1`.
example : smoothingResidueCandidate 2 3 0 = 1 / 2 := by
  rw [smoothingResidueCandidate_def, ZMod.inv_eq_of_mul_eq_one _ _ 2 (by decide),
    show (0 : ZMod 3).val = 0 by decide,
    show ((2 : ZMod 3) * 0).val = 0 by decide]
  norm_num

example : smoothingResidueCandidate 2 3 1 = -1 / 2 := by
  rw [smoothingResidueCandidate_def, ZMod.inv_eq_of_mul_eq_one _ _ 2 (by decide),
    show (1 : ZMod 3).val = 1 by decide,
    show ((2 : ZMod 3) * 1).val = 2 by decide]
  norm_num

example : smoothingResidueCandidate 2 3 2 = 1 / 2 := by
  rw [smoothingResidueCandidate_def, ZMod.inv_eq_of_mul_eq_one _ _ 2 (by decide),
    show (2 : ZMod 3).val = 2 by decide,
    show ((2 : ZMod 3) * 2).val = 1 by decide]
  norm_num

-- At `p = 2`, `a = 3`, `m = 1` the two masses are `1` and `0`: integral, though `2` is not a unit.
example : smoothingResidueCandidate 3 2 0 = 1 := by
  rw [smoothingResidueCandidate_def, ZMod.inv_eq_of_mul_eq_one _ _ 1 (by decide),
    show (0 : ZMod 2).val = 0 by decide,
    show ((1 : ZMod 2) * 0).val = 0 by decide]
  norm_num

example : smoothingResidueCandidate 3 2 1 = 0 := by
  rw [smoothingResidueCandidate_def, ZMod.inv_eq_of_mul_eq_one _ _ 1 (by decide),
    show (1 : ZMod 2).val = 1 by decide,
    show ((1 : ZMod 2) * 1).val = 1 by decide]
  norm_num

-- At depth `m = 0` the single residue class carries the whole mass `(a - 1) / 2`.
example : smoothingResidueCandidate 5 1 0 = 2 := by
  rw [smoothingResidueCandidate_def, ZMod.inv_eq_of_mul_eq_one _ _ 0 (by decide),
    show (0 : ZMod 1).val = 0 by decide,
    show ((0 : ZMod 1) * 0).val = 0 by decide]
  norm_num

end TauCeti

namespace AbstractMeasure

-- The actual smoothed Bernoulli measure `μ_2` on `ℤ_3` gives the residue class `1 mod 3` mass
-- `-1/2`.
example (h : IsUnit ((2 : ℕ) : ℤ_[3])) :
    (finiteProjection ⟨PadicInt.toZModPow 1, PadicInt.continuous_toZModPow 1⟩
      (invTransform (smoothingSeries 2 h)) (1 : ZMod (3 ^ 1)) : ℚ_[3]) = -1 / 2 := by
  rw [finiteProjection_eq_smoothingResidueCandidate _ h
    (by rw [amiceTransform_invTransform, smoothingSeries_spec])]
  rw [TauCeti.smoothingResidueCandidate_def, ZMod.inv_eq_of_mul_eq_one _ _ 2 (by decide),
    show (1 : ZMod (3 ^ 1)).val = 1 by decide, show ((2 : ZMod (3 ^ 1)) * 1).val = 2 by decide]
  norm_num

end AbstractMeasure
