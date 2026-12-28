/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus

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
a nonlattice law is then bounded away from modulus one on `δ ≤ |t| ≤ T` for every `δ > 0`. When the
characteristic function moreover tends to `0` at infinity, for example by the Riemann-Lebesgue
lemma, the law is not a lattice law.

## Main definitions

* `MeasureTheory.Measure.IsLatticeLaw P`: `P` is carried by `a + hℤ` for some `a` and `h > 0`.

## Main results

* `MeasureTheory.Measure.not_isLatticeLaw`: a nonzero measure without atoms is not a lattice law.
* `MeasureTheory.Measure.not_isLatticeLaw_of_strictAntiOn_real_Ioi`: a measure whose upper tail is
  strictly decreasing on some half-line is not a lattice law.
* `MeasureTheory.Measure.norm_charFun_two_pi_div_eq_one_iff`: for `h ≠ 0`, the characteristic
  function has modulus one at `2π/h` iff `P` is carried by some `a + hℤ`.
* `MeasureTheory.Measure.isLatticeLaw_iff_exists_norm_charFun_eq_one`: a probability law on `ℝ` is
  lattice iff `‖charFun P t‖ = 1` for some `t ≠ 0`.
* `MeasureTheory.Measure.norm_charFun_lt_one_of_not_isLatticeLaw`: a nonlattice law has
  `‖charFun P t‖ < 1` for every `t ≠ 0`.
* `MeasureTheory.Measure.exists_lt_one_norm_charFun_le_of_not_isLatticeLaw`: for a nonlattice law
  and `δ > 0`, there is `c < 1` with `‖charFun P t‖ ≤ c` whenever `δ ≤ |t| ≤ T`; the compact form
  is `MeasureTheory.Measure.exists_lt_one_forall_norm_charFun_le_of_not_isLatticeLaw`.
* `MeasureTheory.Measure.not_isLatticeLaw_of_tendsto_cocompact`: a finite nonzero measure whose
  characteristic function tends to `0` at infinity is not a lattice law.
* `ProbabilityTheory.variance_pos_of_not_isLatticeLaw`: a square-integrable random variable
  whose law is not a lattice law has positive variance.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, §3.5, Theorem 3.5.2.
-/

public section

open Complex Filter Real Set
open scoped Topology

namespace MeasureTheory.Measure

/-- A measure on `ℝ` is a lattice law when it is carried by a translated lattice `a + hℤ` for some
`a` and some `h > 0`. Point masses are lattice laws. -/
def IsLatticeLaw (P : Measure ℝ) : Prop :=
  ∃ a : ℝ, ∃ h > 0, P (range fun k : ℤ ↦ a + h * k)ᶜ = 0

/-- Unfolding `IsLatticeLaw`. -/
theorem isLatticeLaw_def (P : Measure ℝ) :
    P.IsLatticeLaw ↔ ∃ a : ℝ, ∃ h > 0, P (range fun k : ℤ ↦ a + h * k)ᶜ = 0 :=
  Iff.rfl

/-- A point mass is a lattice law. -/
@[simp]
theorem isLatticeLaw_dirac (b : ℝ) : (dirac b).IsLatticeLaw :=
  ⟨b, 1, one_pos, by
    rw [← mem_ae_iff]
    exact (ae_dirac_iff (countable_range _).measurableSet).2 ⟨0, by simp⟩⟩

/-- A nonzero measure on `ℝ` without atoms is not a lattice law: it gives no mass to any countable
set. -/
theorem not_isLatticeLaw {μ : Measure ℝ} [NullSingletonClass μ] (hμ : μ ≠ 0) :
    ¬ μ.IsLatticeLaw := by
  rintro ⟨a, h, -, ha⟩
  refine hμ (measure_univ_eq_zero.1 ?_)
  rw [← union_compl_self (range fun k : ℤ ↦ a + h * k)]
  exact measure_union_null ((countable_range _).measure_zero μ) ha

/-- A measure on `ℝ` whose upper tail is strictly decreasing on some half-line is not a lattice law:
the tail of a law carried by `a + hℤ` is constant between two consecutive points of `a + hℤ`. -/
theorem not_isLatticeLaw_of_strictAntiOn_real_Ioi {μ : Measure ℝ} {b : ℝ}
    (hμ : StrictAntiOn (fun x ↦ μ.real (Ioi x)) (Ici b)) : ¬ μ.IsLatticeLaw := by
  rintro ⟨a, h, hh, ha⟩
  obtain ⟨k, hk⟩ := exists_int_gt ((b - a) / h)
  have hb : b < a + h * k := by linarith [(div_lt_iff₀' hh).1 hk]
  -- No point of `a + hℤ` lies in `(a + h k + h / 3, a + h k + h / 2]`.
  refine (hμ (a := a + h * k + h / 3) (b := a + h * k + h / 2) (mem_Ici.2 (by linarith))
    (mem_Ici.2 (by linarith)) (by linarith)).ne' (measureReal_congr ?_)
  filter_upwards [mem_ae_iff.2 ha] with x hx
  obtain ⟨j, rfl⟩ := hx
  simp only [mem_Ioi]
  refine ⟨fun hj ↦ ?_, fun hj ↦ by linarith⟩
  have hkj : k < j := by
    by_contra! hjk
    have : h * j ≤ h * k := by gcongr
    linarith
  have : h * (k + 1) ≤ h * j := by
    gcongr
    exact_mod_cast hkj
  linarith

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
    -- The modulus is even in `t`, so it is also one at `|t|`.
    have h1' : ‖charFun P (2 * π / (2 * π / |t|))‖ = 1 := by
      rw [div_div_cancel₀ two_pi_pos.ne', norm_charFun_abs, h1]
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
  exact hK.exists_forall_le' (α := ℝᵒᵈ) (by fun_prop)
    fun t ht ↦ norm_charFun_lt_one_of_not_isLatticeLaw hP (ne_of_mem_of_not_mem ht hK₀)

variable (P) in
/-- The nonlattice bound: for a nonlattice probability law on `ℝ` and `δ > 0`, the characteristic
function is bounded by some `c < 1` on `δ ≤ |t| ≤ T`. -/
theorem exists_lt_one_norm_charFun_le_of_not_isLatticeLaw (hP : ¬ P.IsLatticeLaw) {δ : ℝ}
    (hδ : 0 < δ) (T : ℝ) :
    ∃ c < 1, ∀ t : ℝ, δ ≤ |t| → |t| ≤ T → ‖charFun P t‖ ≤ c := by
  have hK : IsCompact {t : ℝ | δ ≤ |t| ∧ |t| ≤ T} := by
    convert (isCompact_closedBall (0 : ℝ) T).diff (Metric.isOpen_ball (x := 0) (ε := δ)) using 1
    ext t
    simp [Real.norm_eq_abs, and_comm]
  obtain ⟨c, hc, hle⟩ := exists_lt_one_forall_norm_charFun_le_of_not_isLatticeLaw hP hK
    fun h ↦ by simp only [mem_ofPred_eq, abs_zero] at h; linarith [h.1]
  exact ⟨c, hc, fun t h₁ h₂ ↦ hle t ⟨h₁, h₂⟩⟩

/-- A finite nonzero measure on `ℝ` whose characteristic function tends to `0` at infinity is not a
lattice law: a law carried by `a + hℤ` is also carried by `a + (h / k)ℤ`, so the characteristic
function of its normalization has modulus one at every frequency `2πk / h`. -/
theorem not_isLatticeLaw_of_tendsto_cocompact {μ : Measure ℝ} [IsFiniteMeasure μ] [NeZero μ]
    (hdecay : Tendsto (charFun μ) (cocompact ℝ) (𝓝 0)) : ¬ μ.IsLatticeLaw := by
  intro hP
  obtain ⟨a, h, hh, ha⟩ := (isLatticeLaw_def μ).1 hP
  -- Pass to the probability measure `Q = (μ univ)⁻¹ • μ`.
  set Q := (μ univ)⁻¹ • μ
  have hQ : Tendsto (charFun Q) (cocompact ℝ) (𝓝 0) := by
    have h₀ := hdecay.const_mul (((μ univ)⁻¹.toReal : ℝ) : ℂ)
    rw [mul_zero] at h₀
    exact h₀.congr fun t ↦ (TauCeti.charFun_smul_measure _ t).symm
  have hQa : Q (range fun k : ℤ ↦ a + h * k)ᶜ = 0 := by simp [Q, ha]
  have h1 (k : ℕ) : ‖charFun Q (2 * π / (h / (k + 1)))‖ = 1 := by
    refine (norm_charFun_two_pi_div_eq_one_iff (by positivity)).2 ⟨a, measure_mono_null
      (compl_subset_compl.2 (range_subset_iff.2 fun j ↦ ⟨j * (k + 1), ?_⟩)) hQa⟩
    push_cast
    field_simp
  have ht : Tendsto (fun k : ℕ ↦ 2 * π / (h / (k + 1))) atTop atTop := by
    have h₀ := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    refine (h₀.atTop_mul_const (div_pos Real.two_pi_pos hh)).congr fun k ↦ ?_
    field_simp
  have hlim := (hQ.comp (ht.mono_right atTop_le_cocompact)).norm
  rw [norm_zero] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (hlim.congr h1))

end MeasureTheory.Measure

namespace ProbabilityTheory

open MeasureTheory

/-- A square-integrable real random variable whose law is not a lattice law has positive
variance: a variance `0` would make it almost surely constant, and a point mass is a lattice
law. -/
theorem variance_pos_of_not_isLatticeLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (h : ¬ (μ.map X).IsLatticeLaw) :
    0 < Var[X; μ] := by
  refine (variance_nonneg X μ).lt_of_ne fun h0 ↦ h ?_
  rw [Measure.map_congr (ae_eq_integral_of_variance_eq_zero hX h0.symm), Measure.map_const]
  obtain ⟨a, b, hb, hab⟩ := (Measure.isLatticeLaw_def _).1 (Measure.isLatticeLaw_dirac μ[X])
  exact (Measure.isLatticeLaw_def _).2 ⟨a, b, hb, by simp [hab]⟩

end ProbabilityTheory
