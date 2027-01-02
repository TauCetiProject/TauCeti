/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Character

import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Quasi-characters of a nonarchimedean local field

Let `K` be a nonarchimedean local field with residue field of cardinality `q`, normalized
valuation `v_K` and normalized absolute value `|x| = q ^ (-v_K(x))`. A *quasi-character* of `K` is
a continuous homomorphism `ω : Kˣ → ℂˣ`. This file develops the invariants of quasi-characters
that Tate's local theory uses.

* For `s : ℂ` the **norm-power character** `ω_s(x) = |x| ^ s` is the unramified character
  `x ↦ (q ^ (-s)) ^ v_K(x)`, so `ω_s(ϖ) = q ^ (-s)` at a uniformizer `ϖ`.
* A quasi-character is **unramified**, that is trivial on `U(K,0) = 𝒪[K]ˣ`, exactly when it is
  `ω_s` for some `s`; and `ω_s = ω_t` exactly when `s - t` is an integer multiple of
  `2πi / log q`. So the unramified quasi-characters are the `ω_s` with `s` determined modulo
  `2πi / log q`, equivalently by `t = q ^ (-s) ∈ ℂˣ`.
* Twisting by `ω_s` does not change the character conductor exponent
  `TauCeti.ClassFieldTheory.characterConductorExp`: `c(ω ω_s) = c(ω)`.
* Every quasi-character has a unique real **exponent** `σ` with `‖ω(x)‖ = |x| ^ σ`, because
  `‖ω‖` is trivial on the compact group `U(K,0)`. The exponent of `ω_s` is `re s`, exponents add
  under multiplication, and `ω ω_{-σ}` is unitary, so that `ω = (ω ω_{-σ}) ω_σ` is a unitary
  character times a norm-power character.
* Every quasi-character has finite order on `U(K,0)`, hence is a character of finite order times
  a norm-power character.

## Main definitions

* `TauCeti.normalizedAbsCpowCharacter K s`: the quasi-character `ω_s(x) = |x| ^ s`, built as
  `MonoidHom.cpowCharacter` of the normalized absolute value.
* `TauCeti.characterExponent K ω`: the real exponent `σ` with `‖ω(x)‖ = |x| ^ σ`.

## Main results

* `TauCeti.coe_normalizedAbsCpowCharacter_apply`: `ω_s(x) = |x| ^ s`.
* `TauCeti.coe_normalizedAbsCpowCharacter_apply_of_isUniformizer`: `ω_s(ϖ) = q ^ (-s)`.
* `TauCeti.unramifiedCharacter_inv_sq_eq_normalizedAbsCpowCharacter_one`: if `r² = q`, then
  `x ↦ r ^ (-v_K(x))` is a square root of `ω_1`.
* `TauCeti.exists_eq_normalizedAbsCpowCharacter_iff`: a quasi-character is unramified exactly
  when it is some `ω_s`.
* `TauCeti.normalizedAbsCpowCharacter_eq_iff`: `ω_s = ω_t` exactly when
  `s ∈ t + (2πi / log q) ℤ`.
* `TauCeti.characterConductorExp_mul_normalizedAbsCpowCharacter`: `c(ω ω_s) = c(ω)`.
* `TauCeti.existsUnique_norm_coe_apply_eq_normalizedAbsoluteValue_rpow`: the exponent exists and
  is unique.
* `TauCeti.characterExponent_normalizedAbsCpowCharacter`, `TauCeti.characterExponent_mul`,
  `TauCeti.characterExponent_inv`: the exponent of `ω_s` is `re s`, exponents add, and the
  exponent of `ω⁻¹` is minus that of `ω`.
* `TauCeti.norm_coe_mul_normalizedAbsCpowCharacter_neg_characterExponent`: `ω ω_{-σ}` is
  unitary.
* `TauCeti.norm_coe_normalizedAbsCpowCharacter_pow_mul_eq_one`: `x ↦ ω_{-σ/n}(x ^ n) ω(x)` is
  unitary. So `ω_{-σ/n} ∘ det` makes `ω` unitary on the scalar matrices of size `n`.
* `TauCeti.exists_isOfFinOrder_mul_normalizedAbsCpowCharacter`: some twist `ω ω_s` has finite
  order.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory*, §2.3.
* S. S. Kudla, *Tate's thesis*, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3.
-/

public section

noncomputable section

open ValuativeRel Complex
open scoped NNReal

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-! ### Positivity of `q` -/

private theorem log_natCard_residueField_ne_zero : Real.log (Nat.card 𝓀[K]) ≠ 0 :=
  Real.log_ne_zero_of_pos_of_ne_one (natCard_residueField_pos (K := K) (R := ℝ))
    (one_lt_natCard_residueField (K := K) (R := ℝ)).ne'

private theorem log_natCard_residueField_complex :
    log (Nat.card 𝓀[K] : ℂ) = Real.log (Nat.card 𝓀[K]) := by
  rw [← ofReal_natCast, ofReal_log (Nat.cast_nonneg _)]

private theorem log_natCard_residueField_ne_zero_complex : log (Nat.card 𝓀[K] : ℂ) ≠ 0 := by
  rw [log_natCard_residueField_complex, ofReal_ne_zero]
  exact log_natCard_residueField_ne_zero K

/-! ### The norm-power characters `ω_s` -/

/-- The normalized absolute value, as a homomorphism `Kˣ →* ℝ≥0ˣ`, is continuous: it factors
through the normalized valuation, whose target is discrete. -/
private theorem continuous_unitsMap_normalizedAbsoluteValue :
    Continuous (Units.map ((NNRat.castHom ℝ≥0).toMonoidHom.comp
      (normalizedAbsoluteValue K).toMonoidHom)) := by
  have hq : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h : ⇑(Units.map ((NNRat.castHom ℝ≥0).toMonoidHom.comp
      (normalizedAbsoluteValue K).toMonoidHom)) =
      (fun n : Multiplicative ℤ ↦ Units.mk0 ((Nat.card 𝓀[K] : ℝ≥0) ^ (-n.toAdd))
        (zpow_ne_zero _ hq)) ∘ normalizedValuation K := by
    ext x
    simp
  rw [h]
  exact continuous_of_discreteTopology.comp (continuous_normalizedValuation K)

/-- The **norm-power character** `ω_s(x) = |x| ^ s` of a nonarchimedean local field, for `s : ℂ`,
where `|x|` is the normalized absolute value `TauCeti.normalizedAbsoluteValue`. It is the
unramified character `x ↦ (q ^ (-s)) ^ v_K(x)`, where `q` is the cardinality of the residue
field (`TauCeti.normalizedAbsCpowCharacter_eq_unramifiedCharacter`). -/
def normalizedAbsCpowCharacter (s : ℂ) : Kˣ →ₜ* ℂˣ :=
  (Units.map ((NNRat.castHom ℝ≥0).toMonoidHom.comp
    (normalizedAbsoluteValue K).toMonoidHom)).cpowCharacter
    (continuous_unitsMap_normalizedAbsoluteValue K) s

variable {K}

/-- `ω_s(x) = |x| ^ s`, for the normalized absolute value `|x| = q ^ (-v_K(x))`. -/
@[simp]
theorem coe_normalizedAbsCpowCharacter_apply (s : ℂ) (x : Kˣ) :
    (normalizedAbsCpowCharacter K s x : ℂ) =
      (((normalizedAbsoluteValue K (x : K) : ℚ≥0) : ℝ) : ℂ) ^ s := by
  simp [normalizedAbsCpowCharacter]

/-- `ω₁(x) = |x|`. -/
theorem coe_normalizedAbsCpowCharacter_one_apply (x : Kˣ) :
    (normalizedAbsCpowCharacter K 1 x : ℂ) = ((normalizedAbsoluteValue K (x : K) : ℝ) : ℂ) := by
  rw [coe_normalizedAbsCpowCharacter_apply, Complex.cpow_one]

/-- The absolute value of `ω_s(x)` is `|x| ^ re s`. -/
theorem norm_coe_normalizedAbsCpowCharacter_apply (s : ℂ) (x : Kˣ) :
    ‖(normalizedAbsCpowCharacter K s x : ℂ)‖ =
      ((normalizedAbsoluteValue K (x : K) : ℚ≥0) : ℝ) ^ s.re :=
  (MonoidHom.norm_coe_cpowCharacter_apply _ _ s x).trans (by simp)

variable (K) in
/-- `ω_0` is the trivial character. -/
@[simp]
theorem normalizedAbsCpowCharacter_zero : normalizedAbsCpowCharacter K 0 = 1 :=
  MonoidHom.cpowCharacter_zero _ _

variable (K) in
/-- `ω_{s + t} = ω_s ω_t`. -/
theorem normalizedAbsCpowCharacter_add (s t : ℂ) :
    normalizedAbsCpowCharacter K (s + t) =
      normalizedAbsCpowCharacter K s * normalizedAbsCpowCharacter K t :=
  MonoidHom.cpowCharacter_add _ _ s t

variable (K) in
/-- `ω_{-s} = ω_s⁻¹`. -/
theorem normalizedAbsCpowCharacter_neg (s : ℂ) :
    normalizedAbsCpowCharacter K (-s) = (normalizedAbsCpowCharacter K s)⁻¹ :=
  MonoidHom.cpowCharacter_neg _ _ s

variable (K) in
/-- `ω_{n s} = ω_s ^ n`. -/
theorem normalizedAbsCpowCharacter_natCast_mul (n : ℕ) (s : ℂ) :
    normalizedAbsCpowCharacter K (n * s) = normalizedAbsCpowCharacter K s ^ n :=
  MonoidHom.cpowCharacter_natCast_mul _ _ n s

variable (K) in
/-- `ω_s` is the unramified character `x ↦ (q ^ (-s)) ^ v_K(x)`. -/
theorem normalizedAbsCpowCharacter_eq_unramifiedCharacter (s : ℂ) :
    normalizedAbsCpowCharacter K s =
      unramifiedCharacter K (Units.mk0 ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (by simp [Nat.card_pos.ne'])) :=
  ContinuousMonoidHom.ext fun x ↦ Units.ext <| by
    -- Both sides are `q` to a complex power: `q ^ (-v_K(x) * s)` and `q ^ (v_K(x) * (-s))`.
    rw [coe_normalizedAbsCpowCharacter_apply, unramifiedCharacter_apply,
      Units.val_zpow_eq_zpow_val, Units.val_mk0,
      coe_normalizedAbsoluteValue_eq_zpow, ← Real.rpow_intCast,
      ← cpow_mul_ofReal_nonneg (Nat.cast_nonneg _), ofReal_natCast, ← cpow_int_mul]
    congr 1
    push_cast
    ring

/-- If `r² = q`, then the unramified character `x ↦ r ^ (-v_K(x))` is a square root of the
normalized absolute value `ω_1`. -/
theorem unramifiedCharacter_inv_sq_eq_normalizedAbsCpowCharacter_one {r : ℂˣ}
    (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[K]) :
    (unramifiedCharacter K r⁻¹ : Kˣ →* ℂˣ) ^ 2 = normalizedAbsCpowCharacter K 1 := by
  have h : normalizedAbsCpowCharacter K 1 = unramifiedCharacter K (r⁻¹ * r⁻¹) := by
    rw [normalizedAbsCpowCharacter_eq_unramifiedCharacter]
    congr 1
    ext
    simp [cpow_neg, ← hr, sq]
  ext x
  simp [h, sq]

/-- `ω_s(x) = (q ^ (-s)) ^ v_K(x)`. -/
theorem coe_normalizedAbsCpowCharacter_apply_eq_zpow (s : ℂ) (x : Kˣ) :
    (normalizedAbsCpowCharacter K s x : ℂ) =
      ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ (normalizedValuation K x).toAdd := by
  simp [normalizedAbsCpowCharacter_eq_unramifiedCharacter]

/-- `ω_s` sends a uniformizer `ϖ` to `q ^ (-s)`. -/
theorem coe_normalizedAbsCpowCharacter_apply_of_isUniformizer (s : ℂ) {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) :
    (normalizedAbsCpowCharacter K s ϖ : ℂ) = (Nat.card 𝓀[K] : ℂ) ^ (-s) := by
  rw [normalizedAbsCpowCharacter_eq_unramifiedCharacter,
    unramifiedCharacter_apply_of_isUniformizer _ hϖ, Units.val_mk0]

/-- **`ω_s` determines `s` modulo `2πi / log q`.** -/
theorem normalizedAbsCpowCharacter_eq_iff {s t : ℂ} :
    normalizedAbsCpowCharacter K s = normalizedAbsCpowCharacter K t ↔
      ∃ n : ℤ, s = t + n * (2 * Real.pi * I / Real.log (Nat.card 𝓀[K])) := by
  have hq := natCard_residueField_ne_zero (K := K) (R := ℂ)
  have hlog := log_natCard_residueField_ne_zero_complex K
  rw [normalizedAbsCpowCharacter_eq_unramifiedCharacter,
    normalizedAbsCpowCharacter_eq_unramifiedCharacter, (unramifiedCharacter_injective K).eq_iff,
    Units.ext_iff, Units.val_mk0, Units.val_mk0,
    cpow_def_of_ne_zero hq, cpow_def_of_ne_zero hq, exp_eq_exp_iff_exists_int,
    log_natCard_residueField_complex]
  rw [log_natCard_residueField_complex] at hlog
  generalize (Real.log (Nat.card 𝓀[K]) : ℂ) = L at hlog ⊢
  constructor
  · rintro ⟨n, h⟩
    refine ⟨-n, ?_⟩
    field_simp
    push_cast
    linear_combination (-1 : ℂ) * h
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    field_simp
    push_cast
    ring

/-- **Unramified quasi-characters are norm-power characters.** A quasi-character of `K` is
trivial on `U(K,0) = 𝒪[K]ˣ` exactly when it is `ω_s` for some `s : ℂ`. -/
theorem exists_eq_normalizedAbsCpowCharacter_iff {ω : Kˣ →ₜ* ℂˣ} :
    (∃ s : ℂ, ω = normalizedAbsCpowCharacter K s) ↔ unitFiltration K 0 ≤ ω.ker := by
  have hq := natCard_residueField_ne_zero (K := K) (R := ℂ)
  have hlog := log_natCard_residueField_ne_zero_complex K
  have hker : unitFiltration K 0 ≤ ω.ker ↔ ∀ u : Kˣ, valuation K (u : K) = 1 → ω u = 1 :=
    ⟨fun h u hu ↦ h ((mem_unitFiltration_zero u).2 hu),
      fun h u hu ↦ h u ((mem_unitFiltration_zero u).1 hu)⟩
  rw [hker, ← exists_eq_unramifiedCharacter_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨_, hs.trans (normalizedAbsCpowCharacter_eq_unramifiedCharacter K s)⟩,
    fun ⟨a, ha⟩ ↦ ⟨-(log a / log (Nat.card 𝓀[K] : ℂ)), ?_⟩⟩
  rw [ha, normalizedAbsCpowCharacter_eq_unramifiedCharacter]
  congr 1
  ext
  rw [Units.val_mk0, neg_neg, cpow_def_of_ne_zero hq, mul_div_cancel₀ _ hlog, exp_log a.ne_zero]

variable (K) in
/-- The norm-power character `ω_s` is unramified. -/
theorem unitFiltration_zero_le_ker_normalizedAbsCpowCharacter (s : ℂ) :
    unitFiltration K 0 ≤ (normalizedAbsCpowCharacter K s).ker :=
  exists_eq_normalizedAbsCpowCharacter_iff.1 ⟨s, rfl⟩

variable (K) in
/-- The norm-power character `ω_s` has conductor exponent `0`. -/
@[simp]
theorem characterConductorExp_normalizedAbsCpowCharacter (s : ℂ) :
    ClassFieldTheory.characterConductorExp K (normalizedAbsCpowCharacter K s) = 0 :=
  (ClassFieldTheory.characterConductorExp_eq_zero_iff K _).2
    (unitFiltration_zero_le_ker_normalizedAbsCpowCharacter K s)

/-- **Twisting by `ω_s` preserves the conductor exponent**: `c(ω ω_s) = c(ω)`. -/
@[simp]
theorem characterConductorExp_mul_normalizedAbsCpowCharacter (ω : Kˣ →ₜ* ℂˣ) (s : ℂ) :
    ClassFieldTheory.characterConductorExp K (ω * normalizedAbsCpowCharacter K s) =
      ClassFieldTheory.characterConductorExp K ω :=
  ClassFieldTheory.characterConductorExp_mul_of_unitFiltration_zero_le_ker K ω _
    (unitFiltration_zero_le_ker_normalizedAbsCpowCharacter K s)

/-! ### The exponent of a quasi-character -/

/-- A quasi-character has absolute value one on the compact group `U(K,0) = 𝒪[K]ˣ`. -/
theorem norm_coe_apply_eq_one_of_mem_unitFiltration_zero (ω : Kˣ →ₜ* ℂˣ) {u : Kˣ}
    (hu : u ∈ unitFiltration K 0) : ‖(ω u : ℂ)‖ = 1 := by
  have : CompactSpace (unitFiltration K 0) :=
    isCompact_iff_compactSpace.1 (isCompact_unitFiltration 0)
  exact ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace
    (ω.comp (ContinuousMonoidHom.subgroupSubtype (unitFiltration K 0))) ⟨u, hu⟩

/-- The absolute value of a quasi-character is determined by its value at a uniformizer:
`‖ω(x)‖ = ‖ω(ϖ)‖ ^ v_K(x)`. -/
theorem norm_coe_apply_eq_zpow_of_isUniformizer (ω : Kˣ →ₜ* ℂˣ) {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) (x : Kˣ) :
    ‖(ω x : ℂ)‖ = ‖(ω ϖ : ℂ)‖ ^ (normalizedValuation K x).toAdd := by
  -- `‖ω‖ : Kˣ → ℝˣ` is trivial on `U(K,0)`, so it is the unramified character of `‖ω(ϖ)‖`.
  let δ : Kˣ →* ℝˣ := (Units.map (normHom : ℂ →*₀ ℝ).toMonoidHom).comp ω.toMonoidHom
  have hδ (u : Kˣ) (hu : valuation K (u : K) = 1) : δ u = 1 := Units.ext <|
    norm_coe_apply_eq_one_of_mem_unitFiltration_zero ω ((mem_unitFiltration_zero u).2 hu)
  simpa [δ, unramifiedCharacter_apply] using
    congrArg Units.val (apply_eq_unramifiedCharacter_of_isUniformizer hδ hϖ x)

/-- **The exponent of a quasi-character.** For every quasi-character `ω` of `K` there is a unique
real `σ` with `‖ω(x)‖ = |x| ^ σ` for all `x ∈ Kˣ`. -/
theorem existsUnique_norm_coe_apply_eq_normalizedAbsoluteValue_rpow (ω : Kˣ →ₜ* ℂˣ) :
    ∃! σ : ℝ, ∀ x : Kˣ,
      ‖(ω x : ℂ)‖ = ((normalizedAbsoluteValue K (x : K) : ℚ≥0) : ℝ) ^ σ := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  have hq := one_lt_natCard_residueField (K := K) (R := ℝ)
  have hq₀ := natCard_residueField_pos (K := K) (R := ℝ)
  have hϖabs : ((normalizedAbsoluteValue K (ϖ : K) : ℚ≥0) : ℝ) = (Nat.card 𝓀[K] : ℝ)⁻¹ := by
    rw [coe_normalizedAbsoluteValue_eq_zpow, (isUniformizer_def ϖ).1 hϖ, toAdd_ofAdd,
      zpow_neg_one]
  refine ⟨-Real.logb (Nat.card 𝓀[K]) ‖(ω ϖ : ℂ)‖, fun x ↦ ?_, fun σ hσ ↦ ?_⟩
  · -- Both sides are `q` to a real power: `q ^ (logb q ‖ω(ϖ)‖ * v_K(x))` and
    -- `q ^ (-v_K(x) * -logb q ‖ω(ϖ)‖)`.
    rw [norm_coe_apply_eq_zpow_of_isUniformizer ω hϖ, coe_normalizedAbsoluteValue_eq_zpow,
      ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul hq₀.le]
    nth_rw 1 [← Real.rpow_logb hq₀ hq.ne' (norm_pos_iff.2 (ω ϖ).ne_zero)]
    rw [← Real.rpow_mul hq₀.le]
    congr 1
    push_cast
    ring
  · have h := hσ ϖ
    rw [hϖabs, Real.inv_rpow hq₀.le, ← Real.rpow_neg hq₀.le] at h
    rw [h, Real.logb_rpow hq₀ hq.ne', neg_neg]

variable (K) in
/-- The **exponent** of a quasi-character `ω` of `K`: the unique real `σ` with
`‖ω(x)‖ = |x| ^ σ` for all `x ∈ Kˣ` (`TauCeti.norm_coe_apply_eq_rpow_characterExponent`). -/
def characterExponent (ω : Kˣ →ₜ* ℂˣ) : ℝ :=
  (existsUnique_norm_coe_apply_eq_normalizedAbsoluteValue_rpow ω).exists.choose

/-- The characterizing property of the exponent: `‖ω(x)‖ = |x| ^ σ`. -/
theorem norm_coe_apply_eq_rpow_characterExponent (ω : Kˣ →ₜ* ℂˣ) (x : Kˣ) :
    ‖(ω x : ℂ)‖ = ((normalizedAbsoluteValue K (x : K) : ℚ≥0) : ℝ) ^ characterExponent K ω :=
  (existsUnique_norm_coe_apply_eq_normalizedAbsoluteValue_rpow ω).exists.choose_spec x

/-- The exponent is the only real `σ` with `‖ω(x)‖ = |x| ^ σ` for all `x`. -/
theorem characterExponent_eq_iff (ω : Kˣ →ₜ* ℂˣ) (σ : ℝ) :
    characterExponent K ω = σ ↔
      ∀ x : Kˣ, ‖(ω x : ℂ)‖ = ((normalizedAbsoluteValue K (x : K) : ℚ≥0) : ℝ) ^ σ :=
  ⟨by rintro rfl; exact norm_coe_apply_eq_rpow_characterExponent ω,
    fun h ↦ (existsUnique_norm_coe_apply_eq_normalizedAbsoluteValue_rpow ω).unique
      (norm_coe_apply_eq_rpow_characterExponent ω) h⟩

/-- The exponent of `ω_s` is `re s`. -/
@[simp]
theorem characterExponent_normalizedAbsCpowCharacter (s : ℂ) :
    characterExponent K (normalizedAbsCpowCharacter K s) = s.re :=
  (characterExponent_eq_iff _ _).2 (norm_coe_normalizedAbsCpowCharacter_apply s)

/-- Exponents add under multiplication of quasi-characters. -/
@[simp]
theorem characterExponent_mul (ω χ : Kˣ →ₜ* ℂˣ) :
    characterExponent K (ω * χ) = characterExponent K ω + characterExponent K χ := by
  refine (characterExponent_eq_iff _ _).2 fun x ↦ ?_
  rw [mul_apply, Units.val_mul, norm_mul,
    norm_coe_apply_eq_rpow_characterExponent, norm_coe_apply_eq_rpow_characterExponent,
    Real.rpow_add (coe_normalizedAbsoluteValue_pos x)]

variable (K) in
/-- The trivial character has exponent `0`. -/
@[simp]
theorem characterExponent_one : characterExponent K (1 : Kˣ →ₜ* ℂˣ) = 0 := by
  simpa using characterExponent_normalizedAbsCpowCharacter (K := K) 0

/-- The exponent of `ω⁻¹` is minus that of `ω`. -/
@[simp]
theorem characterExponent_inv (ω : Kˣ →ₜ* ℂˣ) :
    characterExponent K ω⁻¹ = -characterExponent K ω := by
  have h := characterExponent_mul ω ω⁻¹
  rw [mul_inv_cancel, characterExponent_one] at h
  linarith

/-- The reflection `s ↦ 1 - s` maps the half-plane `re s + r < 1`, where `r` is the exponent of
`ω`, into the half-plane `0 < re s' + r'` for the exponent `r' = -r` of `ω⁻¹`. -/
theorem one_sub_re_add_characterExponent_inv_pos {ω : Kˣ →ₜ* ℂˣ} {s : ℂ}
    (hs : s.re + characterExponent K ω < 1) : 0 < (1 - s).re + characterExponent K ω⁻¹ := by
  rw [characterExponent_inv, sub_re, one_re]
  linarith

/-- A quasi-character has exponent `0` exactly when it is unitary. -/
theorem characterExponent_eq_zero_iff (ω : Kˣ →ₜ* ℂˣ) :
    characterExponent K ω = 0 ↔ ∀ x : Kˣ, ‖(ω x : ℂ)‖ = 1 := by
  simp [characterExponent_eq_iff]

/-- **Unitary part of a quasi-character.** Twisting `ω` by `ω_{-σ}`, for `σ` its exponent, gives
a unitary character; thus `ω` is a unitary character times `ω_σ`. -/
theorem norm_coe_mul_normalizedAbsCpowCharacter_neg_characterExponent (ω : Kˣ →ₜ* ℂˣ)
    (x : Kˣ) :
    ‖((ω * normalizedAbsCpowCharacter K (-(characterExponent K ω : ℂ))) x : ℂ)‖ = 1 :=
  (characterExponent_eq_zero_iff _).1
    (by rw [characterExponent_mul, characterExponent_normalizedAbsCpowCharacter]; simp) x

/-- Let `σ` be the exponent of `ω` and `n ≠ 0`. Then `x ↦ ω_{-σ/n}(x ^ n) ω(x)` is unitary. As
`x ^ n` is the determinant of the scalar matrix `x` of size `n`, the character `ω_{-σ/n} ∘ det` of
`GLₙ(K)` twists a representation with central character `ω` into one with unitary central
character. -/
theorem norm_coe_normalizedAbsCpowCharacter_pow_mul_eq_one (ω : Kˣ →ₜ* ℂˣ) {n : ℕ} (hn : n ≠ 0)
    (x : Kˣ) :
    ‖(normalizedAbsCpowCharacter K (-(characterExponent K ω / n : ℂ)) (x ^ n) * ω x : ℂ)‖ = 1 := by
  have h := norm_coe_mul_normalizedAbsCpowCharacter_neg_characterExponent ω x
  rwa [← mul_div_cancel₀ (characterExponent K ω : ℂ) (Nat.cast_ne_zero.2 hn), ← mul_neg,
    normalizedAbsCpowCharacter_natCast_mul, mul_apply, Units.val_mul, pow_apply, ← map_pow,
    mul_comm] at h

/-- **A quasi-character has finite order on the unit group**: some positive power of `ω` is trivial
on `U(K,0) = 𝒪[K]ˣ`, since `ω` is trivial on a subgroup `U(K,n)`, of finite index in `U(K,0)`. -/
theorem exists_ne_zero_forall_pow_eq_one_of_mem_unitFiltration_zero (ω : Kˣ →ₜ* ℂˣ) :
    ∃ n ≠ 0, ∀ u ∈ unitFiltration K 0, ω u ^ n = 1 :=
  ⟨_, Subgroup.IsFiniteRelIndex.relIndex_ne_zero, fun u hu ↦ (map_pow ω u _).symm.trans <|
    MonoidHom.mem_ker.1 <| ClassFieldTheory.unitFiltration_characterConductorExp_le_ker K ω
      (Subgroup.pow_relIndex_mem _ hu)⟩

/-- **Every quasi-character is of finite order up to a norm power**: for each `ω` there is `s : ℂ`
such that `ω ω_s` has finite order. -/
theorem exists_isOfFinOrder_mul_normalizedAbsCpowCharacter (ω : Kˣ →ₜ* ℂˣ) :
    ∃ s : ℂ, IsOfFinOrder (ω * normalizedAbsCpowCharacter K s) := by
  obtain ⟨n, hn, h⟩ := exists_ne_zero_forall_pow_eq_one_of_mem_unitFiltration_zero ω
  obtain ⟨t, ht⟩ := exists_eq_normalizedAbsCpowCharacter_iff.2
    (show unitFiltration K 0 ≤ (ω ^ n).ker from fun u hu ↦ by
      simpa [MonoidHom.mem_ker] using h u hu)
  refine ⟨-(t / n), isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, ?_⟩⟩
  rw [mul_pow, ht, ← normalizedAbsCpowCharacter_natCast_mul, ← normalizedAbsCpowCharacter_add,
    mul_neg, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), add_neg_cancel,
    normalizedAbsCpowCharacter_zero]

end TauCeti
