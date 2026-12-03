/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice

/-!
# Lattice laws on the real line

A measure `P` on `ℝ` is a *lattice law* when it is carried by a translated lattice `a + hℤ` for
some `a` and some `h > 0`; such an `h` is a span of `P`. Point masses are lattice laws under this
definition. This notion allows a shift `a` and arbitrary real atoms, unlike the unshifted lattices
`a ℕ` of renewal theory (`MeasureTheory.Measure.IsLatticeSpan`).

For a probability law, a span `h ≠ 0` is detected by the characteristic function: `P` is carried by
some `a + hℤ` exactly when `‖charFun P (2π/h)‖ = 1`. Hence `P` is lattice exactly when its
characteristic function has modulus one at some nonzero frequency, and a nonlattice law has
`‖charFun P t‖ < 1` for all `t ≠ 0`. By continuity and compactness, the characteristic function of
a nonlattice law is then bounded away from modulus one on `δ ≤ |t| ≤ T` for every `δ > 0`.

## Main definitions

* `MeasureTheory.Measure.IsLatticeLaw P`: `P` is carried by `a + hℤ` for some `a` and `h > 0`.

## Main results

* `MeasureTheory.Measure.norm_charFun_two_pi_div_eq_one_iff`: for `h ≠ 0`, the characteristic
  function has modulus one at `2π/h` iff `P` is carried by some `a + hℤ`.
* `MeasureTheory.Measure.isLatticeLaw_iff_exists_norm_charFun_eq_one`: a probability law on `ℝ` is
  lattice iff `‖charFun P t‖ = 1` for some `t ≠ 0`.
* `MeasureTheory.Measure.norm_charFun_lt_one_of_not_isLatticeLaw`: a nonlattice law has
  `‖charFun P t‖ < 1` for every `t ≠ 0`.
* `MeasureTheory.Measure.exists_lt_one_norm_charFun_le_of_not_isLatticeLaw`: for a nonlattice law
  and `δ > 0`, there is `c < 1` with `‖charFun P t‖ ≤ c` whenever `δ ≤ |t| ≤ T`; the compact form
  is `MeasureTheory.Measure.exists_lt_one_forall_norm_charFun_le_of_not_isLatticeLaw`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, §3.5, Theorem 3.5.2.
-/

public section

open Complex Real Set

namespace MeasureTheory.Measure

/-- A measure on `ℝ` is a lattice law when it is carried by a translated lattice `a + hℤ` for some
`a` and some `h > 0`. Point masses are lattice laws. -/
def IsLatticeLaw (P : Measure ℝ) : Prop :=
  ∃ a : ℝ, ∃ h > 0, P (range fun k : ℤ ↦ a + h * k)ᶜ = 0

/-- Unfolding `IsLatticeLaw`. -/
theorem isLatticeLaw_def (P : Measure ℝ) :
    P.IsLatticeLaw ↔ ∃ a : ℝ, ∃ h > 0, P (range fun k : ℤ ↦ a + h * k)ᶜ = 0 :=
  Iff.rfl

/-- A point mass is a lattice law, with every positive span. -/
@[simp]
theorem isLatticeLaw_dirac (b : ℝ) : (dirac b).IsLatticeLaw :=
  ⟨b, 1, one_pos, by
    rw [← mem_ae_iff]
    exact (ae_dirac_iff (countable_range _).measurableSet).2 ⟨0, by simp⟩⟩

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- For `h ≠ 0`, the characteristic function of a probability law on `ℝ` has modulus one at the
frequency `2π/h` exactly when the law is carried by a translated lattice `a + hℤ`. -/
theorem norm_charFun_two_pi_div_eq_one_iff {h : ℝ} (hh : h ≠ 0) :
    ‖charFun P (2 * π / h)‖ = 1 ↔ ∃ a : ℝ, P (range fun k : ℤ ↦ a + h * k)ᶜ = 0 := by
  rw [norm_charFun_eq_one_iff]
  simp only [← mem_ae_iff, RCLike.inner_apply, conj_trivial]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c * h / (2 * π), ?_⟩
    filter_upwards [hc] with x ⟨n, hn⟩
    refine ⟨n, ?_⟩
    field_simp at hn ⊢
    linear_combination -hn
  · rintro ⟨a, ha⟩
    refine ⟨a * (2 * π / h), ?_⟩
    filter_upwards [ha] with x ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← hn]
    field_simp

variable (P) in
/-- A probability law on `ℝ` is lattice exactly when its characteristic function has modulus one
at some nonzero frequency. -/
theorem isLatticeLaw_iff_exists_norm_charFun_eq_one :
    P.IsLatticeLaw ↔ ∃ t ≠ 0, ‖charFun P t‖ = 1 := by
  constructor
  · rintro ⟨a, h, hh, ha⟩
    exact ⟨2 * π / h, by positivity, (norm_charFun_two_pi_div_eq_one_iff hh.ne').2 ⟨a, ha⟩⟩
  · rintro ⟨t, ht, h1⟩
    -- The modulus is even in `t`, since `charFun P (-t)` is the conjugate of `charFun P t`.
    have h1' : ‖charFun P (2 * π / (2 * π / |t|))‖ = 1 := by
      rw [div_div_cancel₀ two_pi_pos.ne']
      rcases abs_choice t with h | h <;> simp [h, charFun_neg, h1]
    obtain ⟨a, ha⟩ := (norm_charFun_two_pi_div_eq_one_iff (by positivity)).1 h1'
    exact ⟨a, 2 * π / |t|, by positivity, ha⟩

/-- The characteristic function of a nonlattice probability law on `ℝ` has modulus less than one
at every nonzero frequency. -/
theorem norm_charFun_lt_one_of_not_isLatticeLaw (hP : ¬ P.IsLatticeLaw) {t : ℝ} (ht : t ≠ 0) :
    ‖charFun P t‖ < 1 :=
  (norm_charFun_le_one t).lt_of_ne fun h1 ↦
    hP ((isLatticeLaw_iff_exists_norm_charFun_eq_one P).2 ⟨t, ht, h1⟩)

/-- The characteristic function of a nonlattice probability law on `ℝ` is bounded away from
modulus one on every compact set of frequencies not containing `0`. -/
theorem exists_lt_one_forall_norm_charFun_le_of_not_isLatticeLaw (hP : ¬ P.IsLatticeLaw)
    {K : Set ℝ} (hK : IsCompact K) (hK₀ : (0 : ℝ) ∉ K) :
    ∃ c < 1, ∀ t ∈ K, ‖charFun P t‖ ≤ c := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, zero_lt_one, by simp⟩
  obtain ⟨t₀, ht₀, hmax⟩ := hK.exists_isMaxOn hne
    (by fun_prop : Continuous fun t ↦ ‖charFun P t‖).continuousOn
  exact ⟨_, norm_charFun_lt_one_of_not_isLatticeLaw hP (ne_of_mem_of_not_mem ht₀ hK₀),
    fun t ht ↦ hmax ht⟩

variable (P) in
/-- The nonlattice bound: for a nonlattice probability law on `ℝ` and `δ > 0`, the characteristic
function is bounded by some `c < 1` on `δ ≤ |t| ≤ T`. -/
theorem exists_lt_one_norm_charFun_le_of_not_isLatticeLaw (hP : ¬ P.IsLatticeLaw) {δ : ℝ}
    (hδ : 0 < δ) (T : ℝ) :
    ∃ c < 1, ∀ t : ℝ, δ ≤ |t| → |t| ≤ T → ‖charFun P t‖ ≤ c := by
  have hK : IsCompact {t : ℝ | δ ≤ |t| ∧ |t| ≤ T} :=
    (isCompact_Icc (a := -T) (b := T)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const))
      fun t ht ↦ abs_le.1 ht.2
  obtain ⟨c, hc, hle⟩ := exists_lt_one_forall_norm_charFun_le_of_not_isLatticeLaw hP hK
    fun h ↦ by simp only [mem_ofPred_eq, abs_zero] at h; linarith [h.1]
  exact ⟨c, hc, fun t h₁ h₂ ↦ hle t ⟨h₁, h₂⟩⟩

end MeasureTheory.Measure
