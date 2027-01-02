/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Pseudomeasure
public import TauCeti.NumberTheory.Padics.Measure.Smoothing.Numerator
public import TauCeti.NumberTheory.Padics.Measure.Units.Pseudomeasure
public import TauCeti.RingTheory.Idempotents.SquareRootOne
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The Kubota–Leopoldt zeta pseudo-measure

Let `M = D(ℤ_pˣ, ℤ_p)` be the convolution algebra of measures on the unit group and `Q` its total
quotient ring. For a unit `u` of `ℤ_p`, the smoothed Bernoulli measure `μ_u` restricted to `ℤ_pˣ`
and weighted by `x⁻¹` is the intrinsic numerator `λ_u = Units.padicIntrinsicNumerator u ∈ M`, and
these numerators satisfy the cross-relation `(δ_v - 1) λ_u = (δ_u - 1) λ_v`
(`Units.padicIntrinsicNumerator_cross`). This file removes the smoothing parameter: it constructs
the **Kubota–Leopoldt zeta pseudo-measure** `ζ_p ∈ Q`, characterised by

`(δ_u - 1) ζ_p = λ_u`  for every unit `u` of `ℤ_p`.

It is defined as the quotient `λ_a / (δ_a - 1)` for the unit `a = 1 + p`, for which `δ_a - 1` is a
non-zero-divisor of `M`. The cross-relation then gives the clearing equation at every unit `u`,
including the units of finite order such as `-1`, for which `δ_u - 1` is a zero divisor, so `ζ_p`
is a pseudo-measure; and the same quotient `λ_u / (δ_u - 1)` is obtained from every unit `u` of
infinite order. No topological generator of `ℤ_pˣ` is used, so the construction covers `p = 2`,
where `ℤ_2ˣ` is not procyclic.

Evaluated at a nontrivial continuous character `χ` with values in a complete ultrametric field,
such as a finite extension of `ℚ_p`, the pseudo-measure has the value `λ_u(χ) / (χ u - 1)` for any
`u` with `χ u ≠ 1`. At the power characters `x ↦ x ^ (k + 1)` the
moment formula for `λ_u` gives the interpolation property

`∫ x ^ (k + 1) dζ_p = -(1 - p ^ k) B_(k+1) / (k + 1) = (1 - p ^ k) ζ(-k)`,

with the Euler factor at `p` removed from the Riemann zeta value. At `k = 0` the Euler factor
vanishes, so the two conventions for `B₁` give the same value. Since `λ_(-1) = 0`, the
pseudo-measure is even: `δ_(-1) ζ_p = ζ_p`, and it vanishes at every odd character. By positive
moment separation, the interpolation property determines `ζ_p` among pseudo-measures.

## Main definitions

* `AbstractMeasure.kubotaLeopoldtPseudomeasure p`: the Kubota–Leopoldt zeta pseudo-measure `ζ_p`
  on `ℤ_pˣ`.

## Main results

* `AbstractMeasure.numerator_kubotaLeopoldtPseudomeasure`,
  `AbstractMeasure.dirac_sub_one_smul_kubotaLeopoldtPseudomeasure`: the clearing equation
  `(δ_u - 1) ζ_p = λ_u` at every unit `u`.
* `AbstractMeasure.coe_kubotaLeopoldtPseudomeasure_eq_mk'`: `ζ_p = λ_u / (δ_u - 1)` in `Q` for
  every unit `u` of infinite order.
* `AbstractMeasure.eq_kubotaLeopoldtPseudomeasure_of_dirac_sub_one_smul`: a pseudo-measure
  satisfying the clearing equation at one unit of infinite order is `ζ_p`.
* `ContinuousMonoidHom.extendedPseudoCharacterEval_kubotaLeopoldtPseudomeasure`: the value at a
  nontrivial character `χ` with values in a complete ultrametric field is `λ_u(χ) / (χ u - 1)`.
* `AbstractMeasure.unitCharacterEval_unitsPowCharacter_kubotaLeopoldtPseudomeasure`,
  `AbstractMeasure.kubotaLeopoldtPseudomeasure_interpolation`: the positive moments, as rational
  numbers and as `(1 - p ^ k) ζ(-k)`.
* `AbstractMeasure.eq_kubotaLeopoldtPseudomeasure_of_moments`: uniqueness from the positive
  moments.
* `AbstractMeasure.dirac_neg_one_smul_kubotaLeopoldtPseudomeasure`: `δ_(-1) ζ_p = ζ_p`.
* `TauCeti.halfOneAdd_dirac_neg_one_smul_kubotaLeopoldtPseudomeasure`: the plus projector fixes
  `ζ_p` when 2 is invertible.
* `ContinuousMonoidHom.extendedPseudoCharacterEval_kubotaLeopoldtPseudomeasure_eq_zero`: `ζ_p`
  vanishes at every character with `χ (-1) ≠ 1`.
* `ContinuousMonoidHom.unitCharacterEval_kubotaLeopoldtPseudomeasure_eq_zero_of_odd`: vanishing
  for odd integral-valued characters at every prime.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), Theorem 4.1, Definitions 4.9–4.10 and Proposition 4.11, and §3.6.
-/

public noncomputable section

open scoped AbstractMeasure nonZeroDivisors

open TauCeti.Iwasawa PadicInt Units ContinuousMonoidHom

variable {p : ℕ} [Fact p.Prime]

namespace AbstractMeasure

/-- The clearing step behind the construction: if `δ_v - 1` is a non-zero-divisor, then
`(δ_u - 1) (λ_v / (δ_v - 1)) = λ_u` in the total quotient ring, by the cross-relation
`(δ_v - 1) λ_u = (δ_u - 1) λ_v`. -/
private theorem algebraMap_dirac_sub_one_mul_mk' (u v : ℤ_[p]ˣ)
    (hv : dirac ℤ_[p] v - 1 ∈ D(ℤ_[p]ˣ, ℤ_[p])⁰) :
    algebraMap D(ℤ_[p]ˣ, ℤ_[p]) (FractionRing D(ℤ_[p]ˣ, ℤ_[p])) (dirac ℤ_[p] u - 1) *
        IsLocalization.mk' (FractionRing D(ℤ_[p]ˣ, ℤ_[p])) (padicIntrinsicNumerator v)
          ⟨dirac ℤ_[p] v - 1, hv⟩ =
      algebraMap D(ℤ_[p]ˣ, ℤ_[p]) (FractionRing D(ℤ_[p]ˣ, ℤ_[p])) (padicIntrinsicNumerator u) := by
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, ← padicIntrinsicNumerator_cross]
  exact IsLocalization.mk'_mul_cancel_left _ ⟨_, hv⟩

/-- The unit `1 + p` of `ℤ_p`, whose clearing factor `δ_(1+p) - 1` is a non-zero-divisor. It is
the smoothing parameter used to define the zeta pseudo-measure; the result does not depend on this
choice (`AbstractMeasure.coe_kubotaLeopoldtPseudomeasure_eq_mk'`). -/
private def zetaClearingUnit : ℤ_[p]ˣ :=
  (exists_val_eq_one_add_dirac_sub_one_mem_nonZeroDivisors (p := p)).choose

private theorem dirac_zetaClearingUnit_sub_one_mem_nonZeroDivisors :
    dirac ℤ_[p] (zetaClearingUnit (p := p)) - 1 ∈ D(ℤ_[p]ˣ, ℤ_[p])⁰ :=
  (exists_val_eq_one_add_dirac_sub_one_mem_nonZeroDivisors (p := p)).choose_spec.2

variable (p) in
/-- The **Kubota–Leopoldt zeta pseudo-measure** `ζ_p` on `ℤ_pˣ`: the element of the total quotient
ring of `D(ℤ_pˣ, ℤ_p)` with `(δ_u - 1) ζ_p = λ_u` for every unit `u`, where
`λ_u = Units.padicIntrinsicNumerator u` is the intrinsic numerator of the smoothed Bernoulli
measure (`AbstractMeasure.dirac_sub_one_smul_kubotaLeopoldtPseudomeasure`). It is the quotient
`λ_u / (δ_u - 1)` for any unit `u` of infinite order
(`AbstractMeasure.coe_kubotaLeopoldtPseudomeasure_eq_mk'`), and its positive moments are
`∫ x ^ (k + 1) dζ_p = (1 - p ^ k) ζ(-k)`
(`AbstractMeasure.kubotaLeopoldtPseudomeasure_interpolation`). -/
def kubotaLeopoldtPseudomeasure : unitsPseudomeasures p :=
  ⟨IsLocalization.mk' _ (padicIntrinsicNumerator zetaClearingUnit)
      ⟨_, dirac_zetaClearingUnit_sub_one_mem_nonZeroDivisors⟩,
    mem_pseudomeasures_iff.2 fun u ↦ ⟨padicIntrinsicNumerator u, by
      rw [diracHom_apply, algebraMap_dirac_sub_one_mul_mk']⟩⟩

/-- `ζ_p` is the quotient `λ_a / (δ_a - 1)` at the clearing unit `a = 1 + p`. -/
private theorem coe_kubotaLeopoldtPseudomeasure_def :
    (kubotaLeopoldtPseudomeasure p : FractionRing D(ℤ_[p]ˣ, ℤ_[p])) =
      IsLocalization.mk' _ (padicIntrinsicNumerator zetaClearingUnit)
        ⟨_, dirac_zetaClearingUnit_sub_one_mem_nonZeroDivisors (p := p)⟩ :=
  (rfl)

/-- **The clearing equation** in the total quotient ring: `(δ_u - 1) ζ_p = λ_u` for every unit
`u` of `ℤ_p`. -/
theorem algebraMap_dirac_sub_one_mul_kubotaLeopoldtPseudomeasure (u : ℤ_[p]ˣ) :
    algebraMap D(ℤ_[p]ˣ, ℤ_[p]) (FractionRing D(ℤ_[p]ˣ, ℤ_[p])) (dirac ℤ_[p] u - 1) *
        (kubotaLeopoldtPseudomeasure p : FractionRing D(ℤ_[p]ˣ, ℤ_[p])) =
      algebraMap D(ℤ_[p]ˣ, ℤ_[p]) (FractionRing D(ℤ_[p]ˣ, ℤ_[p])) (padicIntrinsicNumerator u) := by
  rw [coe_kubotaLeopoldtPseudomeasure_def, algebraMap_dirac_sub_one_mul_mk']

/-- The cleared numerator of `ζ_p` at a unit `u` is the intrinsic numerator `λ_u` of the smoothed
Bernoulli measure. -/
@[simp]
theorem numerator_kubotaLeopoldtPseudomeasure (u : ℤ_[p]ˣ) :
    numerator (diracHom (R := ℤ_[p])) _ u (kubotaLeopoldtPseudomeasure p) =
      padicIntrinsicNumerator u :=
  numerator_eq_of_algebraMap_eq <| by
    rw [diracHom_apply, algebraMap_dirac_sub_one_mul_kubotaLeopoldtPseudomeasure]

/-- **The clearing equation** for the pseudo-measure: `(δ_u - 1) ζ_p` is the integral
pseudo-measure `λ_u`, for every unit `u` of `ℤ_p`. -/
theorem dirac_sub_one_smul_kubotaLeopoldtPseudomeasure (u : ℤ_[p]ˣ) :
    (dirac ℤ_[p] u - 1) • kubotaLeopoldtPseudomeasure p =
      integral (diracHom (R := ℤ_[p])) _ (padicIntrinsicNumerator u) := by
  rw [← diracHom_apply, sub_one_smul_eq_integral_numerator, numerator_kubotaLeopoldtPseudomeasure]

/-- **Independence of the smoothing parameter**: for every unit `u` of infinite order, `δ_u - 1` is
a non-zero-divisor and `ζ_p = λ_u / (δ_u - 1)` in the total quotient ring. -/
theorem coe_kubotaLeopoldtPseudomeasure_eq_mk' {u : ℤ_[p]ˣ} (hu : ¬IsOfFinOrder u) :
    (kubotaLeopoldtPseudomeasure p : FractionRing D(ℤ_[p]ˣ, ℤ_[p])) =
      IsLocalization.mk' _ (padicIntrinsicNumerator u)
        ⟨_, (dirac_sub_one_mem_nonZeroDivisors_iff u).2 hu⟩ := by
  rw [IsLocalization.eq_mk'_iff_mul_eq, mul_comm]
  exact algebraMap_dirac_sub_one_mul_kubotaLeopoldtPseudomeasure u

/-- **Uniqueness**: a pseudo-measure `z` with `(δ_u - 1) z = λ_u` for a single unit `u` of infinite
order is the zeta pseudo-measure. -/
theorem eq_kubotaLeopoldtPseudomeasure_of_dirac_sub_one_smul {z : unitsPseudomeasures p}
    {u : ℤ_[p]ˣ} (hu : ¬IsOfFinOrder u)
    (h : (dirac ℤ_[p] u - 1) • z = integral (diracHom (R := ℤ_[p])) _ (padicIntrinsicNumerator u)) :
    z = kubotaLeopoldtPseudomeasure p := by
  have hz := congrArg Subtype.val h
  rw [Submodule.coe_smul, coe_integral, Algebra.smul_def] at hz
  refine Subtype.ext ?_
  rw [coe_kubotaLeopoldtPseudomeasure_eq_mk' hu, IsLocalization.eq_mk'_iff_mul_eq, mul_comm, hz]

/-- **The positive moments of the zeta pseudo-measure**: in `ℚ_p`,
`∫ x ^ (k + 1) dζ_p = (1 - p ^ k) (-B_(k+1) / (k + 1))`, the value at `-k` of the Riemann zeta
function with its Euler factor at `p` removed
(`AbstractMeasure.kubotaLeopoldtPseudomeasure_interpolation`). -/
@[simp]
theorem unitCharacterEval_unitsPowCharacter_kubotaLeopoldtPseudomeasure (k : ℕ) :
    (unitsPowCharacter p (k + 1)).unitCharacterEval (unitsPowCharacter_ne_one k.succ_pos)
        (kubotaLeopoldtPseudomeasure p) =
      (1 - (p : ℚ_[p]) ^ k) * ((-(bernoulli (k + 1) / (k + 1)) : ℚ) : ℚ_[p]) := by
  -- Clear the denominator with a unit `a` such that `a ^ (k + 1) ≠ 1`.
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 (unitsPowCharacter_ne_one (p := p) k.succ_pos)
  have hne : ((a : ℤ_[p]) : ℚ_[p]) ^ (k + 1) - 1 ≠ 0 := by
    rw [unitsPowCharacter_apply, FunLike.coe_one, Pi.one_apply] at ha
    exact sub_ne_zero.2 fun h ↦ ha (PadicInt.ext (by simpa using h))
  have h := unitCharacterEval_spec _ (unitsPowCharacter_ne_one k.succ_pos) a
    (kubotaLeopoldtPseudomeasure p)
  rw [numerator_kubotaLeopoldtPseudomeasure, ordinaryMoment_padicIntrinsicNumerator,
    unitsPowCharacter_apply] at h
  push_cast at h hne ⊢
  -- `(a ^ (k + 1) - 1) ζ_p(x ^ (k + 1)) = (1 - p ^ k) (1 - a ^ (k + 1)) B_(k+1) / (k + 1)`
  refine mul_left_cancel₀ hne (h.trans ?_)
  ring

/-- **Interpolation of the Riemann zeta function**: for every `k : ℕ` there is a rational number
whose image in `ℚ_p` is the moment `∫ x ^ (k + 1) dζ_p` and whose image in `ℂ` is
`(1 - p ^ k) ζ(-k)`. At `k = 0` both values vanish, because of the Euler factor. -/
theorem kubotaLeopoldtPseudomeasure_interpolation (k : ℕ) :
    ∃ r : ℚ, (r : ℚ_[p]) = (unitsPowCharacter p (k + 1)).unitCharacterEval
        (unitsPowCharacter_ne_one k.succ_pos) (kubotaLeopoldtPseudomeasure p) ∧
      (r : ℂ) = (1 - (p : ℂ) ^ k) * riemannZeta (-k) := by
  refine ⟨(1 - (p : ℚ) ^ k) * -(bernoulli (k + 1) / (k + 1)), ?_, ?_⟩
  · rw [unitCharacterEval_unitsPowCharacter_kubotaLeopoldtPseudomeasure]
    push_cast
    ring
  · rw [riemannZeta_neg_nat_eq_bernoulli']
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]
      push_cast
      ring

/-- **Uniqueness from the positive moments**: a pseudo-measure on `ℤ_pˣ` whose positive moments
are `∫ x ^ (k + 1) dz = (1 - p ^ k) (-B_(k+1) / (k + 1))` for every `k` is the zeta
pseudo-measure. -/
theorem eq_kubotaLeopoldtPseudomeasure_of_moments (z : unitsPseudomeasures p)
    (hz : ∀ k : ℕ, (unitsPowCharacter p (k + 1)).unitCharacterEval
        (unitsPowCharacter_ne_one k.succ_pos) z =
      (1 - (p : ℚ_[p]) ^ k) * ((-(bernoulli (k + 1) / (k + 1)) : ℚ) : ℚ_[p])) :
    z = kubotaLeopoldtPseudomeasure p := by
  refine sub_eq_zero.1 <| unitsPseudomeasure_eq_zero_of_positive_moments _ fun k hk ↦ ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [map_sub, hz j, unitCharacterEval_unitsPowCharacter_kubotaLeopoldtPseudomeasure, sub_self]

/-- **The reflection symmetry** `δ_(-1) ζ_p = ζ_p`: the zeta pseudo-measure is even, because the
intrinsic numerator `λ_(-1)` vanishes. Since `δ_(-1) - 1` is a zero divisor, this does not
determine `ζ_p`. -/
@[simp]
theorem dirac_neg_one_smul_kubotaLeopoldtPseudomeasure :
    dirac ℤ_[p] (-1 : ℤ_[p]ˣ) • kubotaLeopoldtPseudomeasure p = kubotaLeopoldtPseudomeasure p := by
  have h := dirac_sub_one_smul_kubotaLeopoldtPseudomeasure (p := p) (-1)
  rwa [padicIntrinsicNumerator_neg_one, map_zero, sub_smul (M := unitsPseudomeasures p), one_smul,
    sub_eq_zero] at h

/-- Over `ℤ_p` with 2 invertible, the plus projector `(1 + δ₋₁) / 2` fixes the zeta
pseudomeasure. -/
@[simp]
theorem _root_.TauCeti.halfOneAdd_dirac_neg_one_smul_kubotaLeopoldtPseudomeasure
    [Invertible (2 : ℤ_[p])] :
    TauCeti.halfOneAdd ℤ_[p] (dirac ℤ_[p] (-1 : ℤ_[p]ˣ)) • kubotaLeopoldtPseudomeasure p =
      kubotaLeopoldtPseudomeasure p :=
  (TauCeti.halfOneAdd_smul_eq_self_iff ℤ_[p] (ω := dirac ℤ_[p] (-1 : ℤ_[p]ˣ))
    (m := kubotaLeopoldtPseudomeasure p)).mpr dirac_neg_one_smul_kubotaLeopoldtPseudomeasure

end AbstractMeasure

open AbstractMeasure

namespace ContinuousMonoidHom

/-- **Evaluation at a nontrivial character**: for a nontrivial continuous character `χ` of `ℤ_pˣ`
with values in a complete ultrametric field `K` (for example a finite extension of `ℚ_p`), a
coefficient map `j : ℤ_p → K` into the unit ball, and a unit `u` with `χ u ≠ 1`, the value of
`ζ_p` at `χ` is `λ_u(χ) / (χ u - 1)`. -/
theorem extendedPseudoCharacterEval_kubotaLeopoldtPseudomeasure {K : Type*} [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (χ : ℤ_[p]ˣ →ₜ* K) (j : ℤ_[p] →+* K)
    (hj : ∀ a, ‖j a‖ ≤ 1) (hχ : χ ≠ 1) {u : ℤ_[p]ˣ} (hu : χ u ≠ 1) :
    χ.extendedPseudoCharacterEval j hj _ hχ (kubotaLeopoldtPseudomeasure p) =
      χ.extendedCharacterRingHom j hj (padicIntrinsicNumerator u) / (χ u - 1) := by
  rw [extendedPseudoCharacterEval_eq_div χ j hj _ hχ hu, numerator_kubotaLeopoldtPseudomeasure]

/-- The cleared form of the evaluation, valid at every unit `u`: `(χ u - 1) ζ_p(χ) = λ_u(χ)`. -/
theorem sub_one_mul_extendedPseudoCharacterEval_kubotaLeopoldtPseudomeasure {K : Type*}
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K] (χ : ℤ_[p]ˣ →ₜ* K)
    (j : ℤ_[p] →+* K) (hj : ∀ a, ‖j a‖ ≤ 1) (hχ : χ ≠ 1) (u : ℤ_[p]ˣ) :
    (χ u - 1) * χ.extendedPseudoCharacterEval j hj _ hχ (kubotaLeopoldtPseudomeasure p) =
      χ.extendedCharacterRingHom j hj (padicIntrinsicNumerator u) := by
  rw [extendedPseudoCharacterEval_spec, numerator_kubotaLeopoldtPseudomeasure]

/-- **Vanishing at odd characters**: if a continuous character `χ` of `ℤ_pˣ` with values in a
complete ultrametric field `K` has `χ (-1) ≠ 1`, that is `χ (-1) = -1`, then `ζ_p(χ) = 0`. -/
theorem extendedPseudoCharacterEval_kubotaLeopoldtPseudomeasure_eq_zero {K : Type*}
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K] (χ : ℤ_[p]ˣ →ₜ* K)
    (j : ℤ_[p] →+* K) (hj : ∀ a, ‖j a‖ ≤ 1) (hχ : χ ≠ 1) (h : χ (-1) ≠ 1) :
    χ.extendedPseudoCharacterEval j hj _ hχ (kubotaLeopoldtPseudomeasure p) = 0 := by
  rw [extendedPseudoCharacterEval_kubotaLeopoldtPseudomeasure χ j hj hχ h,
    padicIntrinsicNumerator_neg_one, map_zero, zero_div]

/-- The zeta pseudomeasure vanishes at odd integral-valued characters, also at the prime 2. -/
theorem unitCharacterEval_kubotaLeopoldtPseudomeasure_eq_zero_of_odd
    (κ : ℤ_[p]ˣ →ₜ* ℤ_[p]) (hκ : κ ≠ 1) (hodd : κ (-1) = -1) :
    κ.unitCharacterEval hκ (kubotaLeopoldtPseudomeasure p) = 0 := by
  have hneg : κ (-1) ≠ 1 := by norm_num [hodd]
  rw [κ.unitCharacterEval_eq_div hκ hneg, numerator_kubotaLeopoldtPseudomeasure,
    Units.padicIntrinsicNumerator_neg_one, ← ContinuousMonoidHom.characterIntegralAlgHom_apply]
  simp only [map_zero, PadicInt.coe_zero, zero_div]

end ContinuousMonoidHom

/-! ### Examples -/

/-- At `p = 3` the second moment of `ζ_3` is `(1 - 3) ζ(-1) = 1/6`; it is `λ_2(x²) = 1/2` divided by
the smoothing factor `2² - 1 = 3`. -/
example : (unitsPowCharacter 3 (1 + 1)).unitCharacterEval (unitsPowCharacter_ne_one (by simp))
    (kubotaLeopoldtPseudomeasure 3) = 1 / 6 := by
  rw [unitCharacterEval_unitsPowCharacter_kubotaLeopoldtPseudomeasure, bernoulli_two]
  norm_num

/-- At `p = 2` the second moment of `ζ_2` is `(1 - 2) ζ(-1) = 1/12`. -/
example : (unitsPowCharacter 2 (1 + 1)).unitCharacterEval (unitsPowCharacter_ne_one (by simp))
    (kubotaLeopoldtPseudomeasure 2) = 1 / 12 := by
  rw [unitCharacterEval_unitsPowCharacter_kubotaLeopoldtPseudomeasure, bernoulli_two]
  norm_num

/-- The first moment of `ζ_p` vanishes at every prime, `p = 2` included, because of the Euler
factor `1 - p⁰`. -/
example : (unitsPowCharacter p (0 + 1)).unitCharacterEval (unitsPowCharacter_ne_one (by simp))
    (kubotaLeopoldtPseudomeasure p) = 0 := by
  simp

/-- The odd moments of `ζ_p` vanish by parity: clearing with `-1`, where `λ_(-1) = 0` and
`(-1)³ - 1 = -2 ≠ 0`, recovers `B₃ = 0`. -/
example : (unitsPowCharacter p 3).unitCharacterEval (unitsPowCharacter_ne_one (by simp))
    (kubotaLeopoldtPseudomeasure p) = 0 := by
  have h := unitCharacterEval_spec (unitsPowCharacter p 3) (unitsPowCharacter_ne_one (by simp))
    (-1) (kubotaLeopoldtPseudomeasure p)
  rw [numerator_kubotaLeopoldtPseudomeasure, padicIntrinsicNumerator_neg_one,
    unitsPowCharacter_apply] at h
  refine (mul_eq_zero.1 (h.trans ?_)).resolve_left ?_
  · rw [← characterIntegralAlgHom_apply, map_zero, PadicInt.coe_zero]
  · norm_num

/-- At `p = 2`, the scalar evaluation of `ζ_2` vanishes at every `ℚ_2`-valued character sending
`-1` to `-1`, where the clearing factor `χ (-1) - 1 = -2` is a nonzero scalar. -/
example (χ : ℤ_[2]ˣ →ₜ* ℚ_[2]) (hχ : χ ≠ 1) (hneg : χ (-1) = -1) :
    χ.extendedPseudoCharacterEval PadicInt.Coe.ringHom PadicInt.norm_coe_ringHom_le_one _ hχ
      (kubotaLeopoldtPseudomeasure 2) = 0 :=
  χ.extendedPseudoCharacterEval_kubotaLeopoldtPseudomeasure_eq_zero _ _ hχ <| by
    rw [hneg]
    norm_num
