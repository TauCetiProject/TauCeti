/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.CompletedGroupAlgebra.Basic
public import TauCeti.NumberTheory.Padics.Measure.Smoothing.Numerator
public import TauCeti.NumberTheory.Padics.Measure.Units.Pseudomeasure
public import TauCeti.RingTheory.Idempotents.SquareRootOne

/-!
# The Kubota–Leopoldt zeta pseudomeasure

The Kubota–Leopoldt zeta pseudomeasure on the multiplicative group of p-adic units is the
quotient of the inverse-weighted Bernoulli smoothing numerator `λ_a` by `δ_a - 1`, where
`a` is any unit of infinite order. The cross-relation for the smoothing numerators gives
the clearing identity for every unit, including at the prime 2. At a nontrivial continuous
character this identity gives the value using any smoothing unit on which the character is
nontrivial.

The pseudomeasure is invariant under multiplication by the Dirac measure at `-1`. Its
positive power evaluations interpolate the zeta values with the Euler factor at `p` removed.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  Essential Number Theory 4 (2025), Definition 4.9 and Propositions 4.8 and 4.11.
-/

public noncomputable section

open scoped AbstractMeasure nonZeroDivisors
open AbstractMeasure PadicInt TauCeti.Iwasawa

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

private theorem exists_zeta_with_numerator :
    ∃ z : unitsPseudomeasures p, ∀ u : ℤ_[p]ˣ,
      numerator (diracHom (R := ℤ_[p])) _ u z = u.padicIntrinsicNumerator := by
  obtain ⟨a, -, ha⟩ := exists_val_eq_one_add_dirac_sub_one_mem_nonZeroDivisors (p := p)
  let R := D(ℤ_[p]ˣ, ℤ_[p])
  let F := FractionRing R
  let d : R⁰ := ⟨dirac ℤ_[p] a - 1, ha⟩
  let z := IsLocalization.mk' F a.padicIntrinsicNumerator d
  have hclear (u : ℤ_[p]ˣ) : algebraMap R F u.padicIntrinsicNumerator =
      algebraMap R F (diracHom u - 1) * z := by
    rw [diracHom_apply, IsLocalization.mul_mk'_eq_mk'_of_mul, Units.padicIntrinsicNumerator_cross,
      IsLocalization.mk'_mul_cancel_left u.padicIntrinsicNumerator d]
  exact ⟨⟨z, mem_pseudomeasures_iff.mpr fun u => ⟨u.padicIntrinsicNumerator, hclear u⟩⟩,
    fun u => numerator_eq_of_algebraMap_eq (hclear u)⟩

variable (p) in
/-- The Kubota–Leopoldt zeta pseudomeasure on `ℤ_pˣ`. Clearing at any unit `u` yields the
inverse-weighted restriction of the Bernoulli smoothing measure with parameter `u`. -/
def kubotaLeopoldtPseudomeasure : unitsPseudomeasures p :=
  (exists_zeta_with_numerator (p := p)).choose

/-- Every smoothing unit clears the zeta pseudomeasure to its intrinsic Bernoulli numerator. -/
@[simp]
theorem numerator_kubotaLeopoldtPseudomeasure (u : ℤ_[p]ˣ) :
    numerator (diracHom (R := ℤ_[p])) _ u (kubotaLeopoldtPseudomeasure p) =
      u.padicIntrinsicNumerator :=
  (exists_zeta_with_numerator (p := p)).choose_spec u

/-- A single clearing equation at a regular denominator determines the zeta pseudomeasure. -/
theorem eq_kubotaLeopoldtPseudomeasure_iff {z : unitsPseudomeasures p} {u : ℤ_[p]ˣ}
    (hu : dirac ℤ_[p] u - 1 ∈ D(ℤ_[p]ˣ, ℤ_[p])⁰) :
    z = kubotaLeopoldtPseudomeasure p ↔
      numerator (diracHom (R := ℤ_[p])) _ u z = u.padicIntrinsicNumerator := by
  rw [← numerator_kubotaLeopoldtPseudomeasure]
  constructor
  · rintro rfl
    rfl
  · intro h
    have h' := congrArg (algebraMap D(ℤ_[p]ˣ, ℤ_[p]) (FractionRing D(ℤ_[p]ˣ, ℤ_[p]))) h
    simp only [algebraMap_numerator, diracHom_apply] at h'
    exact Subtype.ext ((IsLocalization.map_units _ ⟨_, hu⟩).mul_left_cancel h')

/-- The zeta pseudomeasure has the same fraction presentation at every regular smoothing factor. -/
theorem coe_kubotaLeopoldtPseudomeasure_eq_mk' {u : ℤ_[p]ˣ}
    (hu : dirac ℤ_[p] u - 1 ∈ D(ℤ_[p]ˣ, ℤ_[p])⁰) :
    (kubotaLeopoldtPseudomeasure p : FractionRing D(ℤ_[p]ˣ, ℤ_[p])) =
      IsLocalization.mk' _ u.padicIntrinsicNumerator ⟨_, hu⟩ := by
  apply IsLocalization.eq_mk'_iff_mul_eq.mpr
  simpa only [numerator_kubotaLeopoldtPseudomeasure, diracHom_apply, mul_comm] using
    (algebraMap_numerator u (kubotaLeopoldtPseudomeasure p)).symm

/-- The zeta pseudomeasure is invariant under convolution by the Dirac measure at `-1`. -/
@[simp]
theorem dirac_neg_one_smul_kubotaLeopoldtPseudomeasure :
    dirac ℤ_[p] (-1 : ℤ_[p]ˣ) • kubotaLeopoldtPseudomeasure p =
      kubotaLeopoldtPseudomeasure p := by
  have h := sub_one_smul_eq_integral_numerator (-1 : ℤ_[p]ˣ) (kubotaLeopoldtPseudomeasure p)
  have hs : (dirac ℤ_[p] (-1 : ℤ_[p]ˣ) - 1) • kubotaLeopoldtPseudomeasure p = 0 := by
    simpa only [diracHom_apply, numerator_kubotaLeopoldtPseudomeasure,
      Units.padicIntrinsicNumerator_neg_one, map_zero] using h
  have he := sub_smul (dirac ℤ_[p] (-1 : ℤ_[p]ˣ)) (1 : D(ℤ_[p]ˣ, ℤ_[p]))
    (kubotaLeopoldtPseudomeasure p)
  exact sub_eq_zero.mp (by simpa only [one_smul] using he.symm.trans hs)

/-- Over `ℤ_p` with 2 invertible, the plus projector `(1 + δ₋₁) / 2` fixes the zeta
pseudomeasure. -/
@[simp]
theorem halfOneAdd_dirac_neg_one_smul_kubotaLeopoldtPseudomeasure [Invertible (2 : ℤ_[p])] :
    halfOneAdd ℤ_[p] (dirac ℤ_[p] (-1 : ℤ_[p]ˣ)) • kubotaLeopoldtPseudomeasure p =
      kubotaLeopoldtPseudomeasure p :=
  (halfOneAdd_smul_eq_self_iff ℤ_[p] (ω := dirac ℤ_[p] (-1 : ℤ_[p]ˣ))
    (m := kubotaLeopoldtPseudomeasure p)).mpr dirac_neg_one_smul_kubotaLeopoldtPseudomeasure

local notation "Λ" => completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ

/-- Under the canonical identification with the completed group algebra, clearing the zeta
pseudomeasure by `[u] - 1` gives the completed group algebra image of the intrinsic numerator. -/
theorem completedGroupAlgebra_mul_kubotaLeopoldtPseudomeasure (u : ℤ_[p]ˣ) :
    let f : Λ →+* FractionRing Λ := algebraMap Λ (FractionRing Λ)
    let e : FractionRing D(ℤ_[p]ˣ, ℤ_[p]) ≃+* FractionRing Λ :=
      IsFractionRing.ringEquivOfRingEquiv (A := D(ℤ_[p]ˣ, ℤ_[p])) (B := Λ)
        (K := FractionRing D(ℤ_[p]ˣ, ℤ_[p])) (L := FractionRing Λ)
        (completedGroupAlgebraEquiv (Γ := ℤ_[p]ˣ) (p := p)).toRingEquiv
    f (completedGroupAlgebra.of ℤ_[p] ℤ_[p]ˣ u - 1) * e (kubotaLeopoldtPseudomeasure p) =
      f (toCompletedGroupAlgebra u.padicIntrinsicNumerator) := by
  intro f e
  have h := (algebraMap_numerator u (kubotaLeopoldtPseudomeasure p)).symm
  rw [numerator_kubotaLeopoldtPseudomeasure, diracHom_apply] at h
  simpa only [e, f, map_mul, IsFractionRing.ringEquivOfRingEquiv_algebraMap, map_sub, map_one,
    AlgEquiv.coe_toRingEquiv,
    completedGroupAlgebraEquiv_apply, toCompletedGroupAlgebra_dirac] using congrArg e h

/-- The zeta pseudomeasure vanishes at odd characters, also at the prime 2. -/
theorem unitCharacterEval_kubotaLeopoldtPseudomeasure_eq_zero_of_odd
    {κ : ℤ_[p]ˣ →ₜ* ℤ_[p]} (hκ : κ ≠ 1) (hodd : κ (-1) = -1) :
    κ.unitCharacterEval hκ (kubotaLeopoldtPseudomeasure p) = 0 := by
  have h := κ.unitCharacterEval_smul hκ (dirac ℤ_[p] (-1 : ℤ_[p]ˣ))
    (kubotaLeopoldtPseudomeasure p)
  rw [dirac_neg_one_smul_kubotaLeopoldtPseudomeasure, dirac_apply,
    ContinuousMonoidHom.coe_toContinuousMap, hodd, PadicInt.coe_neg, PadicInt.coe_one,
    neg_one_mul] at h
  linear_combination h / 2

/-- The moment of degree `k + 1` is the Euler factor `1 - p ^ k` times the rational zeta value
`-B'_(k+1)/(k+1)` at `-k`. The convention `bernoulli' 1 = 1/2` gives the zeta value at zero. -/
theorem unitCharacterEval_kubotaLeopoldtPseudomeasure_pow (k : ℕ) :
    (unitsPowCharacter p (k + 1)).unitCharacterEval
      (unitsPowCharacter_ne_one (Nat.succ_pos k)) (kubotaLeopoldtPseudomeasure p) =
        -(1 - (p : ℚ_[p]) ^ k) * ((bernoulli' (k + 1) / (k + 1) : ℚ) : ℚ_[p]) := by
  let κ := unitsPowCharacter p (k + 1)
  have hκ : κ ≠ 1 := unitsPowCharacter_ne_one (Nat.succ_pos k)
  obtain ⟨u, hu⟩ : ∃ u, κ u ≠ 1 := by simpa using DFunLike.ne_iff.mp hκ
  rw [κ.unitCharacterEval_eq_div hκ hu, numerator_kubotaLeopoldtPseudomeasure,
    Units.ordinaryMoment_padicIntrinsicNumerator]
  have hu' : ((κ u : ℤ_[p]) : ℚ_[p]) ≠ 1 :=
    fun h => hu (PadicInt.ext (h.trans PadicInt.coe_one.symm))
  have hden : ((κ u : ℤ_[p]) : ℚ_[p]) - 1 ≠ 0 := sub_ne_zero.mpr hu'
  apply (div_eq_iff hden).mpr
  have hval : ((κ u : ℤ_[p]) : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) ^ (k + 1) := by
    simp [κ]
  rw [hval]
  rcases k with _ | k
  · simp
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by omega : k + 1 + 1 ≠ 1)]
    ring

/-- The Euler-deleted positive Bernoulli moments characterize the zeta pseudomeasure. -/
theorem eq_kubotaLeopoldtPseudomeasure_of_positive_moments (z : unitsPseudomeasures p)
    (hz : ∀ k : ℕ, (unitsPowCharacter p (k + 1)).unitCharacterEval
      (unitsPowCharacter_ne_one (Nat.succ_pos k)) z =
        -(1 - (p : ℚ_[p]) ^ k) * ((bernoulli' (k + 1) / (k + 1) : ℚ) : ℚ_[p])) :
    z = kubotaLeopoldtPseudomeasure p := by
  apply sub_eq_zero.mp
  apply unitsPseudomeasure_eq_zero_of_positive_moments
  intro k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [map_sub, hz, unitCharacterEval_kubotaLeopoldtPseudomeasure_pow, sub_self]

end TauCeti

open TauCeti

-- Evaluation at the square character checks the sign and Euler factor, including at 2.
example : (unitsPowCharacter 2 2).unitCharacterEval (unitsPowCharacter_ne_one (by decide))
    (kubotaLeopoldtPseudomeasure 2) = 1 / 12 := by
  rw [unitCharacterEval_kubotaLeopoldtPseudomeasure_pow (p := 2) 1, bernoulli'_two]
  norm_num

example : (unitsPowCharacter 3 2).unitCharacterEval (unitsPowCharacter_ne_one (by decide))
    (kubotaLeopoldtPseudomeasure 3) = 1 / 6 := by
  rw [unitCharacterEval_kubotaLeopoldtPseudomeasure_pow (p := 3) 1, bernoulli'_two]
  norm_num
