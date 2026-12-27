/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.GaloisRepresentation.Purity
public import TauCeti.NumberTheory.Padics.PadicInt.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Analysis.Complex.FieldEmbedding
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.Padics.Cardinality
import TauCeti.NumberTheory.Padics.Hensel
import TauCeti.NumberTheory.Padics.UnitsCharacter
import TauCeti.NumberTheory.WeilNumber.Embedding

/-!
# `ℓ`-adic characters of the Galois group of a finite field

The absolute Galois group of a finite field `𝔽_q` is the profinite integers `ℤ̂`, with geometric
Frobenius as the topological generator `TauCeti.zHat.gen`. Since `ℤ_ℓˣ` is a profinite group, every
unit `u ∈ ℤ_ℓˣ` is the value at `zHat.gen` of a unique continuous homomorphism `ℤ̂ → ℤ_ℓˣ`
(`TauCeti.zHat.existsUnique_lift`). Composing with `ℤ_ℓˣ → ℚ_ℓˣ` gives the continuous character
`TauCeti.zHat.padicCharacter u : ℤ̂ → ℚ_ℓˣ`, a one-dimensional continuous `ℓ`-adic representation
of the absolute Galois group of `𝔽_q` on which geometric Frobenius acts by `u`. Compactness is why
`u` must be a unit of `ℤ_ℓ`: a continuous character of the compact group `ℤ̂` takes values of
norm `1`.

For the single place of `𝔽_q`, with trivial inertia, Frobenius `zHat.gen` and residue size `q`,
this line is pure of weight `w` exactly when `u` is a Weil `q`-number of weight `w`, and `ι`-pure
of weight `r` exactly when `‖ι u‖ = q ^ (r / 2)`. So continuity and finite dimension do not make
Frobenius eigenvalues algebraic, nor give them an integer weight:

* some `u ∈ ℤ_ℓˣ` is transcendental over `ℚ`, because the algebraic elements of `ℚ_ℓ` form a
  countable set; its character is pure of no integer weight, yet for every embedding
  `ι : ℚ_ℓ →+* ℂ` it is `ι`-pure of the real weight `2 log_q ‖ι u‖`;
* for a rational eigenvalue `u = r`, purity of weight `w` means `r ^ 2 = q ^ w`. For odd `ℓ` the
  algebraic eigenvalue `u = 2` has no integer weight when `q` is odd, since `4` is not a power of an
  odd number. The eigenvalue `u = 1 + ℓ` has `ι`-weight `2 log_q (1 + ℓ)` for every `ι`, and an
  integer weight `w` only when `(1 + ℓ) ^ 2 = q ^ w`.

An algebraic Frobenius eigenvalue can moreover be `ι`-pure of an integer weight for one embedding
`ι` and not for another. For a character `χ` of `ℤ̂` with values in a field of characteristic zero
and cardinality at most `𝔠`, with `χ gen` algebraic over `ℚ`, the embeddings `ι` send `χ gen` to
every complex root of its minimal polynomial, so the `ι`-weights of its line are those of the
complex conjugates of `χ gen`. The complex roots of the irreducible quartic
`X⁴ - X³ - X² - X + 1` are a conjugate pair of absolute value `1` and two reciprocal positive
reals. So if `χ gen` is a root of it, the line of `χ` is `ι`-pure of weight `0` for an embedding
sending `χ gen` to the unit circle, it is not for one sending `χ gen` to the real root greater than
`1`, and it is pure of no integer weight. The quartic has a root `u` in `ℤ_43`, by Hensel's lemma
at `3`, and `u` is a unit, so `padicCharacter u` is such a character.

## Main definitions

* `TauCeti.zHat.padicCharacter u`: the continuous character `ℤ̂ → ℚ_ℓˣ` sending `zHat.gen` to the
  unit `u` of `ℤ_ℓ`.

## Main results

* `TauCeti.zHat.coe_padicCharacter_gen`, `TauCeti.zHat.eq_padicCharacter`: the character sends
  `zHat.gen` to `u`, and is the only continuous character to do so.
* `Representation.isPureOutside_ofLinearCharacter_zHat_iff`,
  `Representation.isIotaPureOutside_ofLinearCharacter_zHat_iff`: the purity predicates for the
  line of a character `χ` of `ℤ̂` with values in any field, in terms of `χ gen`.
* `Representation.isIotaPureOutside_ofLinearCharacter_zHat_iotaWeight`: that line is `ι`-pure of
  the `ι`-weight of `χ gen`.
* `Representation.isPureOutside_padicCharacter_iff`,
  `Representation.isIotaPureOutside_padicCharacter_iotaWeight`: the case of `padicCharacter u`.
* `Representation.exists_padicCharacter_not_isPureOutside`: some continuous `ℓ`-adic character of
  `ℤ̂`, with Frobenius eigenvalue transcendental over `ℚ`, is pure of no integer weight, while it
  is `ι`-pure of a real weight for every `ι`.
* `Representation.isPureOutside_padicCharacter_iff_of_coe_eq_ratCast`,
  `Representation.isIotaPureOutside_padicCharacter_of_coe_eq_ratCast`: the weights of a rational
  Frobenius eigenvalue `r`.
* `Representation.not_isPureOutside_padicCharacter_two`,
  `Representation.isPureOutside_padicCharacter_one_add_iff`,
  `Representation.isIotaPureOutside_padicCharacter_one_add`: the eigenvalues `2` and `1 + ℓ`.
* `Representation.exists_isIotaPureOutside_ofLinearCharacter_zHat_iff_of_aeval_minpoly_eq_zero`:
  for an algebraic value `χ gen`, each complex conjugate `z` of it is `ι (χ gen)` for some `ι`, and
  the line of `χ` is then `ι`-pure of weight `r` exactly when `‖z‖ = q ^ (r / 2)`.
*
  `Representation.exists_isIotaPureOutside_zero_not_isPureOutside_ofLinearCharacter_zHat_of_aeval_eq_zero`:
  if `χ gen` is a root of `X⁴ - X³ - X² - X + 1`, the line of `χ` is `ι`-pure of weight `0` for
  some embedding `ι` and not for another, and pure of no integer weight.
* `Representation.exists_padicCharacter_isIotaPureOutside_zero_not_isPureOutside`: for `ℓ = 43`,
  the character of a root `u ∈ ℤ_ℓˣ` of `X⁴ - X³ - X² - X + 1` is `ι`-pure of weight `0` for some
  embedding `ι : ℚ_ℓ →+* ℂ` and not for another, and pure of no integer weight.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), (1.2.3) and
  (1.2.6)–(1.2.7).
-/

public section

open Cardinal Polynomial Real

universe v

namespace TauCeti.zHat

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The continuous `ℓ`-adic character of `ℤ̂`, the Galois group of a finite field, sending the
generator `zHat.gen` (geometric Frobenius) to the unit `u` of `ℤ_ℓ`: the lift `ℤ̂ → ℤ_ℓˣ` of `u`
followed by the inclusion `ℤ_ℓˣ → ℚ_ℓˣ`. -/
noncomputable def padicCharacter (u : ℤ_[ℓ]ˣ) : zHat.{v} →ₜ* ℚ_[ℓ]ˣ :=
  (padicIntUnitsInclusion ℓ).comp (lift u)

/-- The values of `padicCharacter u` are those of the lift of `u` to `ℤ̂ → ℤ_ℓˣ`. -/
theorem coe_padicCharacter_apply (u : ℤ_[ℓ]ˣ) (x : zHat.{v}) :
    (padicCharacter u x : ℚ_[ℓ]) = ((lift u x : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) := by
  simp [padicCharacter]

/-- The character `padicCharacter u` sends the generator `zHat.gen` to `u`. -/
@[simp]
theorem coe_padicCharacter_gen (u : ℤ_[ℓ]ˣ) :
    (padicCharacter.{v} u gen : ℚ_[ℓ]) = ((u : ℤ_[ℓ]) : ℚ_[ℓ]) := by
  rw [coe_padicCharacter_apply, lift_gen]

/-- A continuous character `ℤ̂ → ℚ_ℓˣ` sending `zHat.gen` to a unit `u` of `ℤ_ℓ` is
`padicCharacter u`. -/
theorem eq_padicCharacter {u : ℤ_[ℓ]ˣ} {ψ : zHat.{v} →ₜ* ℚ_[ℓ]ˣ}
    (hψ : (ψ gen : ℚ_[ℓ]) = ((u : ℤ_[ℓ]) : ℚ_[ℓ])) : ψ = padicCharacter u :=
  hom_ext (Units.ext (by rw [hψ, coe_padicCharacter_gen]))

end TauCeti.zHat

namespace Representation

open TauCeti TauCeti.zHat

variable {ℓ : ℕ} [Fact ℓ.Prime] {q : ℕ}

/-! ### Purity of the line of a character of `ℤ̂`

The finite field `𝔽_q` has a single place, with trivial inertia, Frobenius `zHat.gen` and residue
size `q`, and no exceptional set. -/

section LinearCharacter

variable {E : Type*} [Field E]

/-- The line of a character `χ` of `ℤ̂` with values in a field `E` of characteristic zero is pure of
weight `w` exactly when `χ gen` is a Weil `q`-number of weight `w`. -/
theorem isPureOutside_ofLinearCharacter_zHat_iff [Algebra ℚ E] (χ : zHat.{v} →* Eˣ) {w : ℤ} :
    (ofLinearCharacter χ).IsPureOutside (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q) ∅ w ↔
      IsWeilNumber (q : ℝ) w (χ gen : E) := by
  simp [isPureOutside_ofLinearCharacter_iff]

/-- The line of a character `χ` of `ℤ̂` is `ι`-pure of weight `r` exactly when
`‖ι (χ gen)‖ = q ^ (r / 2)`. -/
theorem isIotaPureOutside_ofLinearCharacter_zHat_iff (ι : E →+* ℂ) (χ : zHat.{v} →* Eˣ)
    {r : ℝ} :
    (ofLinearCharacter χ).IsIotaPureOutside ι (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q) ∅ r ↔
      ‖ι (χ gen)‖ = (q : ℝ) ^ (r / 2) := by
  simp [isIotaPureOutside_ofLinearCharacter_iff]

/-- For `q > 1`, the line of a character `χ` of `ℤ̂` is `ι`-pure of the `ι`-weight
`2 log_q ‖ι (χ gen)‖` of `χ gen`, for every embedding `ι : E →+* ℂ`. -/
theorem isIotaPureOutside_ofLinearCharacter_zHat_iotaWeight (ι : E →+* ℂ) (χ : zHat.{v} →* Eˣ)
    (hq : 1 < q) :
    (ofLinearCharacter χ).IsIotaPureOutside ι (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q) ∅
      (iotaWeight ι q (χ gen : E)) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [isIotaPureOutside_ofLinearCharacter_zHat_iff]
  exact norm_apply_eq_rpow_iotaWeight (zero_lt_one.trans hq') hq'.ne' (χ gen).ne_zero

/-- If `χ gen` is transcendental over `ℚ`, the line of the character `χ` of `ℤ̂` is pure of no
integer weight: a Weil number is algebraic. -/
theorem not_isPureOutside_ofLinearCharacter_zHat_of_transcendental [Algebra ℚ E]
    {χ : zHat.{v} →* Eˣ} (hχ : Transcendental ℚ (χ gen : E)) (w : ℤ) :
    ¬(ofLinearCharacter χ).IsPureOutside (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q) ∅ w :=
  fun h ↦ hχ ((isPureOutside_ofLinearCharacter_zHat_iff χ).mp h).isIntegral.isAlgebraic

/-- Let `χ` be a character of `ℤ̂` with values in a field `E` of characteristic zero with
`#E ≤ 𝔠`, such as `ℚ_ℓ` or a finite extension of it, and suppose `χ gen` is algebraic over `ℚ`.
For every complex root `z` of the minimal polynomial of `χ gen` over `ℚ`, some embedding
`ι : E →+* ℂ` sends `χ gen` to `z`, and for it the line of `χ` is `ι`-pure of weight `r` exactly
when `‖z‖ = q ^ (r / 2)`. So as `ι` varies, the `ι`-weights of this line are those of the complex
conjugates of `χ gen`. -/
theorem exists_isIotaPureOutside_ofLinearCharacter_zHat_iff_of_aeval_minpoly_eq_zero
    [Algebra ℚ E] (hE : #E ≤ 𝔠) (χ : zHat.{v} →* Eˣ) (hχ : IsAlgebraic ℚ (χ gen : E)) {z : ℂ}
    (hz : aeval z (minpoly ℚ (χ gen : E)) = 0) :
    ∃ ι : E →+* ℂ, ι (χ gen) = z ∧ ∀ r : ℝ,
      (ofLinearCharacter χ).IsIotaPureOutside ι (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q) ∅ r ↔
        ‖z‖ = (q : ℝ) ^ (r / 2) := by
  obtain ⟨φ, -, hφ⟩ := Complex.exists_algHom_apply_eq_of_isAlgebraic hE hχ hz
  exact ⟨φ, hφ, fun r ↦ by rw [isIotaPureOutside_ofLinearCharacter_zHat_iff]; simp [hφ]⟩

/-- **`ι`-purity for one embedding does not give purity.** Let `χ` be a character of `ℤ̂` with
values in a field `E` of characteristic zero with `#E ≤ 𝔠`, such that `χ gen` is a root of the
irreducible quartic `X⁴ - X³ - X² - X + 1`. The line of `χ` is pure of no integer weight, since
`χ gen` is not a Weil number. Yet it is `ι`-pure of weight `0` for an embedding `ι : E →+* ℂ`
sending `χ gen` to a complex root of absolute value `1`, and it is not `ι`-pure of weight `0` for an
embedding sending `χ gen` to the real root greater than `1`. -/
theorem exists_isIotaPureOutside_zero_not_isPureOutside_ofLinearCharacter_zHat_of_aeval_eq_zero
    [Algebra ℚ E] (hE : #E ≤ 𝔠) (χ : zHat.{v} →* Eˣ)
    (hχ : aeval (χ gen : E) (X ^ 4 - X ^ 3 - X ^ 2 - X + 1 : ℚ[X]) = 0) :
    (∀ w : ℤ, ¬(ofLinearCharacter χ).IsPureOutside (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q)
        ∅ w) ∧
      (∃ ι : E →+* ℂ, (ofLinearCharacter χ).IsIotaPureOutside ι (fun _ : Unit ↦ ⊥) (fun _ ↦ gen)
        (fun _ ↦ q) ∅ 0) ∧
      ∃ ι : E →+* ℂ, ¬(ofLinearCharacter χ).IsIotaPureOutside ι (fun _ : Unit ↦ ⊥) (fun _ ↦ gen)
        (fun _ ↦ q) ∅ 0 := by
  have hmin : X ^ 4 - X ^ 3 - X ^ 2 - X + 1 = minpoly ℚ (χ gen : E) :=
    minpoly.eq_of_irreducible_of_monic
      irreducible_X_pow_four_sub_X_pow_three_sub_X_sq_sub_X_add_one hχ (by monicity!)
  have halg : IsAlgebraic ℚ (χ gen : E) := ⟨_, Monic.ne_zero (by monicity!), hχ⟩
  obtain ⟨z, hz, hz1⟩ :=
    exists_aeval_X_pow_four_sub_X_pow_three_sub_X_sq_sub_X_add_one_eq_zero_and_norm_eq_one
  obtain ⟨r, hr1, hr⟩ :=
    exists_one_lt_and_aeval_X_pow_four_sub_X_pow_three_sub_X_sq_sub_X_add_one_eq_zero
  obtain ⟨ι₁, -, h₁⟩ := exists_isIotaPureOutside_ofLinearCharacter_zHat_iff_of_aeval_minpoly_eq_zero
    (q := q) hE χ halg (hmin ▸ hz)
  obtain ⟨ι₂, -, h₂⟩ := exists_isIotaPureOutside_ofLinearCharacter_zHat_iff_of_aeval_minpoly_eq_zero
    (q := q) hE χ halg (hmin ▸ hr)
  refine ⟨fun w ↦ ?_, ⟨ι₁, (h₁ 0).mpr (by simp [hz1])⟩, ι₂, fun h ↦ ?_⟩
  · rw [isPureOutside_ofLinearCharacter_zHat_iff]
    exact not_isWeilNumber_of_aeval_X_pow_four_sub_X_pow_three_sub_X_sq_sub_X_add_one_eq_zero hχ
  · have := (h₂ 0).mp h
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    simp [hr1.ne'] at this

end LinearCharacter

/-- The line of `padicCharacter u` is pure of weight `w` exactly when `u` is a Weil `q`-number of
weight `w`. -/
theorem isPureOutside_padicCharacter_iff (u : ℤ_[ℓ]ˣ) {w : ℤ} :
    (ofLinearCharacter (padicCharacter.{v} u).toMonoidHom).IsPureOutside (fun _ : Unit ↦ ⊥)
      (fun _ ↦ gen) (fun _ ↦ q) ∅ w ↔ IsWeilNumber (q : ℝ) w ((u : ℤ_[ℓ]) : ℚ_[ℓ]) := by
  simp [isPureOutside_ofLinearCharacter_zHat_iff]

/-- For `q > 1`, the line of `padicCharacter u` is `ι`-pure of the `ι`-weight `2 log_q ‖ι u‖`
of `u`, for every embedding `ι : ℚ_ℓ →+* ℂ`. -/
theorem isIotaPureOutside_padicCharacter_iotaWeight (ι : ℚ_[ℓ] →+* ℂ) (u : ℤ_[ℓ]ˣ)
    (hq : 1 < q) :
    (ofLinearCharacter (padicCharacter.{v} u).toMonoidHom).IsIotaPureOutside ι
      (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q) ∅ (iotaWeight ι q ((u : ℤ_[ℓ]) : ℚ_[ℓ])) := by
  simpa using isIotaPureOutside_ofLinearCharacter_zHat_iotaWeight ι
    (padicCharacter.{v} u).toMonoidHom hq

/-- If `u` is transcendental over `ℚ`, the line of `padicCharacter u` is pure of no integer
weight: a Weil number is algebraic. -/
theorem not_isPureOutside_padicCharacter_of_transcendental {u : ℤ_[ℓ]ˣ}
    (hu : Transcendental ℚ ((u : ℤ_[ℓ]) : ℚ_[ℓ])) (w : ℤ) :
    ¬(ofLinearCharacter (padicCharacter.{v} u).toMonoidHom).IsPureOutside (fun _ : Unit ↦ ⊥)
      (fun _ ↦ gen) (fun _ ↦ q) ∅ w :=
  not_isPureOutside_ofLinearCharacter_zHat_of_transcendental (by simpa using hu) w

/-- **Continuous Frobenius eigenvalues need not be algebraic.** For `q > 1` there is a continuous
`ℓ`-adic character of `ℤ̂`, the absolute Galois group of `𝔽_q`, namely `padicCharacter u` for a
unit `u` of `ℤ_ℓ` transcendental over `ℚ`, whose line is pure of no integer weight, while it is
`ι`-pure of the real weight `2 log_q ‖ι u‖` for every embedding `ι : ℚ_ℓ →+* ℂ`. -/
theorem exists_padicCharacter_not_isPureOutside (hq : 1 < q) :
    ∃ u : ℤ_[ℓ]ˣ, Transcendental ℚ ((u : ℤ_[ℓ]) : ℚ_[ℓ]) ∧
      (∀ w : ℤ, ¬(ofLinearCharacter (padicCharacter.{v} u).toMonoidHom).IsPureOutside
        (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q) ∅ w) ∧
      ∀ ι : ℚ_[ℓ] →+* ℂ, (ofLinearCharacter (padicCharacter.{v} u).toMonoidHom).IsIotaPureOutside
        ι (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q) ∅ (iotaWeight ι q ((u : ℤ_[ℓ]) : ℚ_[ℓ])) :=
  have ⟨u, hu⟩ := PadicInt.exists_units_transcendental ℓ
  ⟨u, hu, not_isPureOutside_padicCharacter_of_transcendental hu, fun ι ↦
    isIotaPureOutside_padicCharacter_iotaWeight ι u hq⟩

/-! ### Rational Frobenius eigenvalues -/

/-- If `u` is the rational number `r`, the line of `padicCharacter u` is pure of weight `w` exactly
when `q > 1` and `r ^ 2 = q ^ w`. -/
theorem isPureOutside_padicCharacter_iff_of_coe_eq_ratCast {u : ℤ_[ℓ]ˣ} {r : ℚ}
    (hu : ((u : ℤ_[ℓ]) : ℚ_[ℓ]) = r) {w : ℤ} :
    (ofLinearCharacter (padicCharacter.{v} u).toMonoidHom).IsPureOutside (fun _ : Unit ↦ ⊥)
      (fun _ ↦ gen) (fun _ ↦ q) ∅ w ↔ 1 < q ∧ (r : ℝ) ^ 2 = (q : ℝ) ^ w := by
  rw [isPureOutside_padicCharacter_iff, hu, isWeilNumber_ratCast_iff, Nat.one_lt_cast]
  refine and_congr_right fun _ ↦ ?_
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hsq : ((q : ℝ) ^ ((w : ℝ) / 2)) ^ 2 = (q : ℝ) ^ w := by
    rw [Real.rpow_div_two_sq hq0, Real.rpow_intCast]
  rw [← pow_left_inj₀ (abs_nonneg _) (Real.rpow_nonneg hq0 _) two_ne_zero, sq_abs, hsq]

/-- If `u` is the rational number `r` and `q > 1`, the line of `padicCharacter u` is `ι`-pure of
weight `2 log_q |r|` for every embedding `ι : ℚ_ℓ →+* ℂ`. -/
theorem isIotaPureOutside_padicCharacter_of_coe_eq_ratCast (ι : ℚ_[ℓ] →+* ℂ) {u : ℤ_[ℓ]ˣ}
    {r : ℚ} (hu : ((u : ℤ_[ℓ]) : ℚ_[ℓ]) = r) (hq : 1 < q) :
    (ofLinearCharacter (padicCharacter.{v} u).toMonoidHom).IsIotaPureOutside ι
      (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q) ∅ (2 * logb q |(r : ℝ)|) := by
  have h := isIotaPureOutside_padicCharacter_iotaWeight.{v} ι u hq
  rwa [hu, iotaWeight_ratCast] at h

/-- For odd `ℓ` and odd `q`, the line of `padicCharacter 2` is pure of no integer weight, although
its Frobenius eigenvalue is algebraic: a weight `w` would give `4 = q ^ w`. -/
theorem not_isPureOutside_padicCharacter_two (hℓ : ℓ ≠ 2) (hq : Odd q) (w : ℤ) :
    ¬(ofLinearCharacter (padicCharacter.{v} (PadicInt.isUnit_two hℓ).unit).toMonoidHom
      ).IsPureOutside (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q) ∅ w := by
  rw [isPureOutside_padicCharacter_iff_of_coe_eq_ratCast (r := 2)
    (by simpa using PadicInt.coe_natCast (p := ℓ) 2)]
  rintro ⟨hq1, h⟩
  rcases le_or_gt w 0 with hw | hw
  · have : (q : ℝ) ^ w ≤ 1 := zpow_le_one_of_nonpos₀ (by exact_mod_cast hq1.le) hw
    norm_num at h
    linarith
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hw.le
    have h' : 2 ^ 2 = q ^ m := by exact_mod_cast h
    have hodd := hq.pow (n := m)
    rw [← h'] at hodd
    exact absurd hodd (by decide)

/-- The line of `padicCharacter (1 + ℓ)` is pure of weight `w` exactly when `q > 1` and
`(1 + ℓ) ^ 2 = q ^ w`, that is, when `1 + ℓ` is the power `√q ^ w`. -/
theorem isPureOutside_padicCharacter_one_add_iff {w : ℤ} :
    (ofLinearCharacter (padicCharacter.{v}
      (PadicInt.isUnit_one_add_of_dvd (dvd_refl (ℓ : ℤ_[ℓ]))).unit).toMonoidHom).IsPureOutside
      (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q) ∅ w ↔
        1 < q ∧ (1 + ℓ : ℝ) ^ 2 = (q : ℝ) ^ w := by
  rw [isPureOutside_padicCharacter_iff_of_coe_eq_ratCast (r := 1 + ℓ) (by simp), Rat.cast_add,
    Rat.cast_one, Rat.cast_natCast]

/-- For `q > 1`, the line of `padicCharacter (1 + ℓ)` is `ι`-pure of weight `2 log_q (1 + ℓ)` for
every embedding `ι : ℚ_ℓ →+* ℂ`. -/
theorem isIotaPureOutside_padicCharacter_one_add (ι : ℚ_[ℓ] →+* ℂ) (hq : 1 < q) :
    (ofLinearCharacter (padicCharacter.{v}
      (PadicInt.isUnit_one_add_of_dvd (dvd_refl (ℓ : ℤ_[ℓ]))).unit).toMonoidHom).IsIotaPureOutside
      ι (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q) ∅ (2 * logb q (1 + ℓ)) := by
  have h := isIotaPureOutside_padicCharacter_of_coe_eq_ratCast.{v} ι
    (u := (PadicInt.isUnit_one_add_of_dvd (dvd_refl (ℓ : ℤ_[ℓ]))).unit) (r := 1 + ℓ) (by simp) hq
  rwa [Rat.cast_add, Rat.cast_one, Rat.cast_natCast, abs_of_pos (by positivity)] at h

/-! ### An algebraic Frobenius eigenvalue pure at one embedding and not at another -/

/-- The quartic `X⁴ - X³ - X² - X + 1` has a root in `ℤ_43`, and this root is a unit. -/
private theorem exists_padicInt_forty_three_aeval_eq_zero :
    letI : Fact (Nat.Prime 43) := ⟨by norm_num⟩
    ∃ u : ℤ_[43]ˣ, aeval ((u : ℤ_[43]) : ℚ_[43]) (X ^ 4 - X ^ 3 - X ^ 2 - X + 1 : ℚ[X]) = 0 := by
  have : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  have h43 : padicValInt 43 43 = 1 := by exact_mod_cast padicValInt_self (p := 43)
  -- Hensel's lemma at `3`: the value there is `43` and the derivative `74` is prime to `43`.
  obtain ⟨x, hx, -⟩ := hensels_lemma (F := (X ^ 4 - X ^ 3 - X ^ 2 - X + 1 : ℤ[X]))
    (a := ((3 : ℤ) : ℤ_[43])) <| (norm_aeval_intCast_lt_sq_iff _ 3).mpr
      ⟨by norm_num, Or.inr <| by norm_num [padicValInt.eq_zero_of_not_dvd, h43]⟩
  simp only [map_add, map_sub, map_pow, aeval_X, map_one] at hx
  have hunit : IsUnit x := .of_mul_eq_one (1 + x + x ^ 2 - x ^ 3) (by linear_combination -hx)
  refine ⟨hunit.unit, ?_⟩
  simpa using congrArg ((↑) : ℤ_[43] → ℚ_[43]) hx

/-- For the prime `ℓ = 43`, some unit `u` of `ℤ_ℓ` is a root of the irreducible quartic
`X⁴ - X³ - X² - X + 1`. The line of the continuous character `padicCharacter u` of `ℤ̂`, the
absolute Galois group of `𝔽_q`, is pure of no integer weight, since `u` is not a Weil number. Yet
it is `ι`-pure of weight `0` for an embedding `ι : ℚ_ℓ →+* ℂ` sending `u` to a complex root of
absolute value `1`, and it is not `ι`-pure of weight `0` for an embedding sending `u` to the real
root greater than `1`. -/
theorem exists_padicCharacter_isIotaPureOutside_zero_not_isPureOutside :
    letI : Fact (Nat.Prime 43) := ⟨by norm_num⟩
    ∃ u : ℤ_[43]ˣ, aeval ((u : ℤ_[43]) : ℚ_[43]) (X ^ 4 - X ^ 3 - X ^ 2 - X + 1 : ℚ[X]) = 0 ∧
      (∀ w : ℤ, ¬(ofLinearCharacter (padicCharacter.{v} u).toMonoidHom).IsPureOutside
        (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q) ∅ w) ∧
      (∃ ι : ℚ_[43] →+* ℂ, (ofLinearCharacter (padicCharacter.{v} u).toMonoidHom).IsIotaPureOutside
        ι (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q) ∅ 0) ∧
      ∃ ι : ℚ_[43] →+* ℂ, ¬(ofLinearCharacter (padicCharacter.{v} u).toMonoidHom).IsIotaPureOutside
        ι (fun _ : Unit ↦ ⊥) (fun _ ↦ gen) (fun _ ↦ q) ∅ 0 := by
  have : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  obtain ⟨u, hu⟩ := exists_padicInt_forty_three_aeval_eq_zero
  have hχ : ((padicCharacter.{v} u).toMonoidHom gen : ℚ_[43]) = ((u : ℤ_[43]) : ℚ_[43]) := by simp
  exact ⟨u, hu,
    exists_isIotaPureOutside_zero_not_isPureOutside_ofLinearCharacter_zHat_of_aeval_eq_zero
      (Padic.cardinalMk_eq_continuum 43).le _ (hχ ▸ hu)⟩

end Representation
