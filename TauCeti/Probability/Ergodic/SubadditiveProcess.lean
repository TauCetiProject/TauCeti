/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Probability.HasLaw
import TauCeti.Analysis.Subadditive
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Topology.Instances.EReal

/-!
# Subadditive processes

This file defines subadditive processes over a transformation `T : Ω → Ω` and proves their basic
closure properties, characterizing bounds for `subadditiveRate`, Birkhoff-sum upper bounds, and
the expectation growth theorem via `TauCeti.tendsto_div_ereal_of_subadditive`. It supplies the
shared interface feeding Kingman's subadditive ergodic theorem
(`TauCeti.Probability.Ergodic.Kingman`) and subadditive cocycles such as logarithmic norms and
logarithmic exterior-power norms of linear cocycles.

## Main definitions

* `TauCeti.IsSubadditiveProcess`: a sequence `f : ℕ → Ω → ℝ` of almost everywhere strongly
  measurable functions for `n ≥ 1` satisfying `f (m + n) ≤ f m + f n ∘ T^[m]` almost everywhere
  for `m, n ≥ 1` (leaving `f 0` unconstrained).
* `TauCeti.subadditiveRate`: the growth constant `⨅ n > 0, (∫ x, f n x ∂μ) / n` in `EReal`,
  using the Bochner integral (defaulting to `0` on non-integrable terms) and intended for sequences
  integrable for `n ≥ 1`.

## Main results

* `TauCeti.subadditiveRate_def`, `TauCeti.subadditiveRate_le_div`,
  `TauCeti.le_subadditiveRate_iff`, `TauCeti.subadditiveRate_lt_iff`,
  `TauCeti.subadditiveRate_lt_top`, `TauCeti.subadditiveRate_ne_top`,
  `TauCeti.coe_toReal_subadditiveRate`, `TauCeti.subadditiveRate_nonneg`,
  `TauCeti.coe_toReal_subadditiveRate_of_nonneg`,
  `TauCeti.iInf_lintegral_div_eq_ofReal_toReal_subadditiveRate`,
  `TauCeti.bot_lt_subadditiveRate_of_eventually_mul_le_integral`,
  `TauCeti.bot_lt_subadditiveRate_of_eventually_ae_mul_le`,
  `TauCeti.subadditiveRate_eq_of_forall_integral_div_eq`,
  `TauCeti.subadditiveRate_neg_eq_neg_iSup`,
  `TauCeti.subadditiveRate_zero`, `TauCeti.subadditiveRate_zero_measure`,
  `TauCeti.subadditiveRate_const_mul_natCast`, `TauCeti.subadditiveRate_congr_ae`,
  `TauCeti.subadditiveRate_mono_ae`, and
  `MeasureTheory.MeasurePreserving.subadditiveRate_birkhoffSum`: unfolding, order, strict witness
  extraction, finiteness, constant-ratio evaluation, normal forms, congruence, monotonicity, and
  Birkhoff-sum evaluation of `subadditiveRate`.
* `TauCeti.isSubadditiveProcess_zero_measure`, `TauCeti.isSubadditiveProcess_const_mul_natCast`,
  `TauCeti.isSubadditiveProcess_zero`,
  `MeasureTheory.QuasiMeasurePreserving.isSubadditiveProcess_birkhoffSum` (for a
  quasi-measure-preserving map `T` and an almost everywhere strongly measurable function `φ`),
  `TauCeti.IsSubadditiveProcess.congr` (for a quasi-measure-preserving map `T`), and
  `TauCeti.IsSubadditiveProcess.iterate` (for a positive step `m`): basic constructors, congruence,
  and iterate subsequences for subadditive processes.
* `TauCeti.IsSubadditiveProcess.add`, `TauCeti.IsSubadditiveProcess.max`, and
  `TauCeti.IsSubadditiveProcess.max_const_mul_natCast`: closure of subadditive processes under
  addition, pointwise maximum, and lower truncation `max (f n) (c * n)`.
* `TauCeti.IsSubadditiveProcess.ae_le_birkhoffSum`,
  `TauCeti.IsSubadditiveProcess.ae_le_birkhoffSum_max_zero`,
  `TauCeti.IsSubadditiveProcess.integrable_of_ae_le` (over a measure-preserving map `T`),
  `TauCeti.IsSubadditiveProcess.ae_le_birkhoffSum_iterate`, and
  `TauCeti.IsSubadditiveProcess.ae_le_birkhoffSum_iterate_add_birkhoffSum_mod`:
  `f n ≤ birkhoffSum T (f 1) n` and `f n ≤ birkhoffSum T (max (f 1 ·) 0) n` almost everywhere for
  all `n > 0`, integrability from an integrable lower bound when `max (f 1 ·) 0` is integrable,
  `f (q * m) ≤ birkhoffSum T^[m] (f m) q` almost everywhere for `m, q > 0`, and block-remainder
  upper bounds almost everywhere for `m > 0` and all `n > 0`.
* `TauCeti.IsSubadditiveProcess.tendsto_integral_div`,
  `TauCeti.IsSubadditiveProcess.tendsto_integral_div_of_coe_eq_subadditiveRate`,
  `TauCeti.IsSubadditiveProcess.subadditiveRate_iterate`, and
  `TauCeti.IsSubadditiveProcess.subadditiveRate_add`: for subadditive processes over a
  measure-preserving map `T` integrable for all `n > 0`, `(∫ f n) / n → subadditiveRate μ f` in
  `EReal` (and in `ℝ` when finite), positive-integer scaling under `iterate` (`m > 0`), and
  additivity of `subadditiveRate`.

## References

* M. Viana, Lectures on Lyapunov Exponents, Cambridge University Press, 2014, Example 3.1, p. 21.
* O. Kallenberg, Foundations of Modern Probability, 3rd ed., Springer, 2021, Thm. 25.20,
  part (i), p. 570, and p. 572 (for the lower truncation).
* R. Durrett, Probability: Theory and Examples, 5th ed., Cambridge University Press, 2019,
  Thm. 6.4.1, part (a), pp. 296–297.
-/

public section

noncomputable section

open Filter Function MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

section SubadditiveProcess

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

/-- A subadditive process over `T`: almost everywhere strongly measurable functions `f n`, `n ≥ 1`,
satisfying `f (m + n) ≤ f m + f n ∘ T^[m]` almost everywhere for `m, n ≥ 1`. The term `f 0` is
unconstrained. -/
structure IsSubadditiveProcess (μ : Measure Ω) (T : Ω → Ω) (f : ℕ → Ω → ℝ) : Prop where
  /-- Each `f n` for `n > 0` is almost everywhere strongly measurable with respect to `μ`. -/
  aestronglyMeasurable : ∀ n, 0 < n → AEStronglyMeasurable (f n) μ
  /-- Almost-everywhere subadditivity `f (m + n) ≤ f m + f n ∘ T^[m]` for all `m, n > 0`. -/
  ae_le : ∀ m n, 0 < m → 0 < n → ∀ᵐ x ∂μ, f (m + n) x ≤ f m x + f n (T^[m] x)

/-- The growth constant `γ = inf_{n ≥ 1} (∫ f n) / n` of a subadditive process, in `EReal`.
Defined via the Bochner integral (which defaults to `0` on non-integrable terms) and intended for
sequences `f` with `Integrable (f n) μ` for all `n ≥ 1`. -/
def subadditiveRate (μ : Measure Ω) (f : ℕ → Ω → ℝ) : EReal :=
  ⨅ (n : ℕ) (_ : 0 < n), (((∫ x, f n x ∂μ) / n : ℝ) : EReal)

/-- Unfolding lemma for `subadditiveRate`. -/
theorem subadditiveRate_def (μ : Measure Ω) (f : ℕ → Ω → ℝ) :
    subadditiveRate μ f = ⨅ (n : ℕ) (_ : 0 < n), (((∫ x, f n x ∂μ) / n : ℝ) : EReal) := by
  rfl

/-- For every `n > 0`, `subadditiveRate μ f` is at most `(∫ x, f n x ∂μ) / n`. -/
theorem subadditiveRate_le_div {f : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n) :
    subadditiveRate μ f ≤ (((∫ x, f n x ∂μ) / n : ℝ) : EReal) := by
  rw [subadditiveRate_def]
  exact iInf₂_le (f := fun k _ ↦ (((∫ x, f k x ∂μ) / k : ℝ) : EReal)) n hn

/-- `a ≤ subadditiveRate μ f` holds iff `a` is bounded above by every normalized expectation
`(∫ x, f n x ∂μ) / n` for `n > 0`. -/
theorem le_subadditiveRate_iff {f : ℕ → Ω → ℝ} {a : EReal} :
    a ≤ subadditiveRate μ f ↔ ∀ n, 0 < n → a ≤ (((∫ x, f n x ∂μ) / n : ℝ) : EReal) := by
  rw [subadditiveRate_def]
  exact le_iInf₂_iff

/-- `subadditiveRate μ f < a` holds iff some normalized expectation `(∫ x, f n x ∂μ) / n` with
`n > 0` is strictly less than `a`. -/
theorem subadditiveRate_lt_iff {f : ℕ → Ω → ℝ} {a : EReal} :
    subadditiveRate μ f < a ↔ ∃ n, 0 < n ∧ (((∫ x, f n x ∂μ) / n : ℝ) : EReal) < a := by
  simp only [subadditiveRate_def, iInf_lt_iff, exists_prop]

/-- `subadditiveRate μ f` is never `⊤`. -/
@[simp]
theorem subadditiveRate_lt_top (μ : Measure Ω) (f : ℕ → Ω → ℝ) : subadditiveRate μ f < ⊤ :=
  (subadditiveRate_le_div one_pos).trans_lt (EReal.coe_lt_top _)

/-- `subadditiveRate μ f` is not equal to `⊤`. -/
@[simp]
theorem subadditiveRate_ne_top (μ : Measure Ω) (f : ℕ → Ω → ℝ) : subadditiveRate μ f ≠ ⊤ :=
  (subadditiveRate_lt_top μ f).ne

/-- When `⊥ < subadditiveRate μ f`, `subadditiveRate μ f` is the coercion of its `.toReal`
value. -/
theorem coe_toReal_subadditiveRate {f : ℕ → Ω → ℝ} (hγ : ⊥ < subadditiveRate μ f) :
    ((subadditiveRate μ f).toReal : EReal) = subadditiveRate μ f :=
  EReal.coe_toReal (subadditiveRate_ne_top μ f) hγ.ne'

/-- If the expectations eventually satisfy a linear lower bound `c * n ≤ ∫ x, f n x ∂μ`, then
`⊥ < subadditiveRate μ f`. -/
theorem bot_lt_subadditiveRate_of_eventually_mul_le_integral {f : ℕ → Ω → ℝ} {c : ℝ}
    (hc : ∀ᶠ n in atTop, c * n ≤ ∫ x, f n x ∂μ) :
    ⊥ < subadditiveRate μ f := by
  have hb : IsBoundedUnder (· ≥ ·) atTop fun n : ℕ ↦ (∫ x, f n x ∂μ) / n :=
    ⟨c, (hc.and (eventually_gt_atTop 0)).mono fun _ ⟨hcn, hn⟩ ↦
      (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr hcn⟩
  obtain ⟨m, hm⟩ := hb.bddBelow_range
  exact lt_of_lt_of_le (EReal.bot_lt_coe m)
    (le_subadditiveRate_iff.mpr fun n _ ↦ EReal.coe_le_coe_iff.mpr (hm (Set.mem_range_self n)))

/-- If an integrable function `u` satisfies `u x * n ≤ f n x` almost everywhere for all
sufficiently large `n`, then `⊥ < subadditiveRate μ f`. -/
theorem bot_lt_subadditiveRate_of_eventually_ae_mul_le {f : ℕ → Ω → ℝ} {u : Ω → ℝ}
    (hu : Integrable u μ) (hc : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, u x * n ≤ f n x) :
    ⊥ < subadditiveRate μ f := by
  refine bot_lt_subadditiveRate_of_eventually_mul_le_integral (c := min (∫ x, u x ∂μ) 0) ?_
  filter_upwards [hc] with n hcn
  by_cases hi : Integrable (f n) μ
  · have h1 := integral_mono_ae (hu.mul_const (n : ℝ)) hi hcn
    rw [integral_mul_const] at h1
    nlinarith [min_le_left (∫ x, u x ∂μ) 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · rw [integral_undef hi]
    exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (Nat.cast_nonneg n)

/-- If every normalized expectation `(∫ x, f n x ∂μ) / n` for `n > 0` equals `c`, then
`subadditiveRate μ f = (c : EReal)`. -/
theorem subadditiveRate_eq_of_forall_integral_div_eq {f : ℕ → Ω → ℝ} {c : ℝ}
    (hc : ∀ n, 0 < n → (∫ x, f n x ∂μ) / n = c) :
    subadditiveRate μ f = (c : EReal) :=
  le_antisymm ((subadditiveRate_le_div one_pos).trans_eq (by rw [hc 1 one_pos]))
    (le_subadditiveRate_iff.mpr fun n hn ↦ by rw [hc n hn])

/-- If the normalized expectations of `f` for positive indices are nonnegative and bounded
above, the subadditive rate of `-f` is minus their real supremum. Nonnegativity makes the
empty inner supremum at `n = 0`, whose value in `ℝ` is `0`, harmless. -/
theorem subadditiveRate_neg_eq_neg_iSup {f : ℕ → Ω → ℝ} {c : ℝ}
    (hf : ∀ n, 0 < n → 0 ≤ (∫ x, f n x ∂μ) / n ∧ (∫ x, f n x ∂μ) / n ≤ c) :
    subadditiveRate μ (fun n x ↦ -f n x) =
      ((-⨆ (n : ℕ) (_ : 0 < n), (∫ x, f n x ∂μ) / n : ℝ) : EReal) := by
  set a : ℕ → ℝ := fun n ↦ (∫ x, f n x ∂μ) / n
  have ha : ∀ n, 0 < n → 0 ≤ a n ∧ a n ≤ c := hf
  have hc : 0 ≤ c := (ha 1 one_pos).1.trans (ha 1 one_pos).2
  have hfa : ∀ n, (∫ x, -f n x ∂μ) / n = -a n := fun n ↦ by
    rw [integral_neg, neg_div]
  have hbdd : BddAbove (Set.range fun n ↦ ⨆ (_ : 0 < n), a n) :=
    ⟨c, Set.forall_mem_range.mpr fun n ↦ Real.iSup_le (fun hn ↦ (ha n hn).2) hc⟩
  have hle : ∀ n, 0 < n → a n ≤ ⨆ (k : ℕ) (_ : 0 < k), a k := fun n hn ↦
    le_ciSup_of_le hbdd n (ciSup_pos (f := fun _ ↦ a n) hn).ge
  refine le_antisymm ?_ (le_subadditiveRate_iff.mpr fun n hn ↦
    EReal.coe_le_coe_iff.mpr ((hfa n).symm ▸ neg_le_neg (hle n hn)))
  have hbot : ⊥ < subadditiveRate μ (fun n x ↦ -f n x) :=
    (EReal.bot_lt_coe (-c)).trans_le (le_subadditiveRate_iff.mpr fun n hn ↦ by
      rw [hfa n, EReal.coe_le_coe_iff]
      exact neg_le_neg (ha n hn).2)
  rw [← coe_toReal_subadditiveRate hbot, EReal.coe_le_coe_iff]
  have hr : ∀ n, 0 < n → (subadditiveRate μ (fun n x ↦ -f n x)).toReal ≤ -a n :=
    fun n hn ↦ EReal.coe_le_coe_iff.mp
      ((coe_toReal_subadditiveRate hbot).trans_le ((subadditiveRate_le_div hn).trans_eq
        (by rw [hfa n])))
  have h0 : 0 ≤ -(subadditiveRate μ (fun n x ↦ -f n x)).toReal := by
    linarith [hr 1 one_pos, (ha 1 one_pos).1]
  have hγ : ⨆ (k : ℕ) (_ : 0 < k), a k ≤
      -(subadditiveRate μ (fun n x ↦ -f n x)).toReal :=
    Real.iSup_le (fun n ↦ Real.iSup_le (fun hn ↦ by linarith [hr n hn]) h0) h0
  linarith

/-- The subadditive rate with respect to the zero measure is `0`. -/
@[simp]
theorem subadditiveRate_zero_measure (f : ℕ → Ω → ℝ) : subadditiveRate (0 : Measure Ω) f = 0 :=
  subadditiveRate_eq_of_forall_integral_div_eq fun _ _ ↦ by simp

/-- The subadditive rate of the linear constant process `n ↦ c * n` is `c * μ.real Set.univ`. -/
@[simp]
theorem subadditiveRate_const_mul_natCast (μ : Measure Ω) (c : ℝ) :
    subadditiveRate μ (fun n _ ↦ c * n) = ((c * μ.real Set.univ : ℝ) : EReal) :=
  subadditiveRate_eq_of_forall_integral_div_eq fun n hn ↦ by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [integral_const, smul_eq_mul]
    field_simp

/-- The subadditive rate of the identically zero process is `0`. -/
@[simp]
theorem subadditiveRate_zero (μ : Measure Ω) : subadditiveRate μ (fun _ _ ↦ 0) = 0 := by
  simpa using subadditiveRate_const_mul_natCast μ 0

/-- Almost-everywhere equal sequences for `n > 0` have the same subadditive rate. -/
theorem subadditiveRate_congr_ae {f g : ℕ → Ω → ℝ} (hfg : ∀ n, 0 < n → f n =ᵐ[μ] g n) :
    subadditiveRate μ f = subadditiveRate μ g := by
  simp only [subadditiveRate_def]
  refine iInf_congr fun n ↦ iInf_congr fun hn ↦ ?_
  rw [integral_congr_ae (hfg n hn)]

/-- Monotonicity of `subadditiveRate`: if `f n ≤ g n` almost everywhere for all `n > 0` and both
processes are integrable, then `subadditiveRate μ f ≤ subadditiveRate μ g`. -/
theorem subadditiveRate_mono_ae {f g : ℕ → Ω → ℝ} (hfg : ∀ n, 0 < n → f n ≤ᵐ[μ] g n)
    (hf : ∀ n, 0 < n → Integrable (f n) μ) (hg : ∀ n, 0 < n → Integrable (g n) μ) :
    subadditiveRate μ f ≤ subadditiveRate μ g := by
  rw [subadditiveRate_def, subadditiveRate_def]
  exact iInf₂_mono fun n hn ↦ EReal.coe_le_coe_iff.mpr
    (div_le_div_of_nonneg_right (integral_mono_ae (hf n hn) (hg n hn) (hfg n hn))
      (Nat.cast_nonneg n))

/-- Every sequence is a subadditive process with respect to the zero measure. -/
@[simp]
theorem isSubadditiveProcess_zero_measure (T : Ω → Ω) (f : ℕ → Ω → ℝ) :
    IsSubadditiveProcess (0 : Measure Ω) T f where
  aestronglyMeasurable _ _ := aestronglyMeasurable_zero_measure _
  ae_le _ _ _ _ := by simp

/-- The deterministic linear sequence `(n, x) ↦ c * n` is a subadditive process over any map
`T`. -/
@[simp]
theorem isSubadditiveProcess_const_mul_natCast (μ : Measure Ω) (T : Ω → Ω) (c : ℝ) :
    IsSubadditiveProcess μ T (fun n _ ↦ c * n) where
  aestronglyMeasurable _ _ := aestronglyMeasurable_const
  ae_le _ _ _ _ := ae_of_all _ fun _ ↦ le_of_eq (by push_cast; ring)

/-- The identically zero sequence is a subadditive process over any map `T`. -/
@[simp]
theorem isSubadditiveProcess_zero (μ : Measure Ω) (T : Ω → Ω) :
    IsSubadditiveProcess μ T (fun _ _ ↦ 0) := by
  simpa only [zero_mul] using isSubadditiveProcess_const_mul_natCast μ T 0

/-- Over a quasi-measure-preserving map `T`, a sequence that agrees almost everywhere with a
subadditive process for all `n > 0` is itself a subadditive process. -/
theorem IsSubadditiveProcess.congr (hT : QuasiMeasurePreserving T μ μ) {f g : ℕ → Ω → ℝ}
    (hf : IsSubadditiveProcess μ T f) (hfg : ∀ n, 0 < n → f n =ᵐ[μ] g n) :
    IsSubadditiveProcess μ T g where
  aestronglyMeasurable n hn := (hf.aestronglyMeasurable n hn).congr (hfg n hn)
  ae_le m n hm hn := by
    filter_upwards [hf.ae_le m n hm hn, hfg (m + n) (Nat.add_pos_left hm n), hfg m hm,
      (hT.iterate m).ae (hfg n hn)] with x hle hmn hmx hnx
    linarith

/-- Passing to multiples of a positive step `m` yields a subadditive process over the iterate
`T^[m]`. -/
theorem IsSubadditiveProcess.iterate {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    {m : ℕ} (hm : 0 < m) : IsSubadditiveProcess μ T^[m] (fun k x ↦ f (k * m) x) where
  aestronglyMeasurable k hk := hf.aestronglyMeasurable (k * m) (Nat.mul_pos hk hm)
  ae_le k l hk hl :=
    (hf.ae_le (k * m) (l * m) (Nat.mul_pos hk hm) (Nat.mul_pos hl hm)).mono fun x hx ↦ by
      rw [Nat.add_mul, ← iterate_mul, Nat.mul_comm m k]
      exact hx

/-- For a quasi-measure-preserving map `T` and an almost everywhere strongly measurable function
`φ`, the Birkhoff sums `n ↦ birkhoffSum T φ n` satisfy `IsSubadditiveProcess`. -/
theorem _root_.MeasureTheory.QuasiMeasurePreserving.isSubadditiveProcess_birkhoffSum
    (hT : QuasiMeasurePreserving T μ μ) {φ : Ω → ℝ} (hφ : AEStronglyMeasurable φ μ) :
    IsSubadditiveProcess μ T (fun n ↦ birkhoffSum T φ n) where
  aestronglyMeasurable _ _ := aestronglyMeasurable_birkhoffSum hT hφ
  ae_le m n _ _ := ae_of_all _ fun x ↦ (birkhoffSum_add_right_apply T φ m n x).le

/-- For a measure-preserving map `T` and an integrable function `φ`, the subadditive rate of the
Birkhoff sum sequence `n ↦ birkhoffSum T φ n` equals `∫ φ`. -/
@[simp]
theorem _root_.MeasureTheory.MeasurePreserving.subadditiveRate_birkhoffSum
    (hT : MeasurePreserving T μ μ) {φ : Ω → ℝ} (hφ : Integrable φ μ) :
    subadditiveRate μ (fun n ↦ birkhoffSum T φ n) = ((∫ x, φ x ∂μ : ℝ) : EReal) :=
  subadditiveRate_eq_of_forall_integral_div_eq fun n hn ↦ by
    rw [hT.integral_birkhoffSum hφ n, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- The sum of two subadditive processes is a subadditive process. -/
theorem IsSubadditiveProcess.add {f g : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hg : IsSubadditiveProcess μ T g) :
    IsSubadditiveProcess μ T (fun n x ↦ f n x + g n x) where
  aestronglyMeasurable n hn := (hf.aestronglyMeasurable n hn).add (hg.aestronglyMeasurable n hn)
  ae_le m n hm hn := by
    filter_upwards [hf.ae_le m n hm hn, hg.ae_le m n hm hn] with x hfx hgx; linarith

/-- The pointwise maximum of two subadditive processes is a subadditive process. -/
protected theorem IsSubadditiveProcess.max {f g : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hg : IsSubadditiveProcess μ T g) :
    IsSubadditiveProcess μ T (fun n x ↦ max (f n x) (g n x)) where
  aestronglyMeasurable n hn := (hf.aestronglyMeasurable n hn).sup (hg.aestronglyMeasurable n hn)
  ae_le m n hm hn := by
    filter_upwards [hf.ae_le m n hm hn, hg.ae_le m n hm hn] with x hfx hgx
    exact max_le (hfx.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (hgx.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Truncating a subadditive process from below by `n ↦ c * n` yields a subadditive process. -/
theorem IsSubadditiveProcess.max_const_mul_natCast {f : ℕ → Ω → ℝ}
    (hf : IsSubadditiveProcess μ T f) (c : ℝ) :
    IsSubadditiveProcess μ T (fun n x ↦ max (f n x) (c * n)) :=
  hf.max (isSubadditiveProcess_const_mul_natCast μ T c)

/-- Every term `f n` (`n ≥ 1`) of a subadditive process is almost everywhere bounded above by the
`n`-th Birkhoff sum of `f 1`. -/
theorem IsSubadditiveProcess.ae_le_birkhoffSum {f : ℕ → Ω → ℝ}
    (hf : IsSubadditiveProcess μ T f) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x ∂μ, f n x ≤ birkhoffSum T (f 1) n x := by
  induction n with
  | zero => exact (hn.ne rfl).elim
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [birkhoffSum_one_apply]
    · filter_upwards [hf.ae_le n 1 (Nat.pos_of_ne_zero hn0) one_pos,
        ih (Nat.pos_of_ne_zero hn0)] with x h1 h2
      rw [birkhoffSum_succ_apply]
      exact h1.trans (add_le_add h2 le_rfl)

/-- Every term `f n` (`n ≥ 1`) of a subadditive process is almost everywhere bounded above by the
`n`-th Birkhoff sum of `max (f 1 ·) 0`. -/
theorem IsSubadditiveProcess.ae_le_birkhoffSum_max_zero {f : ℕ → Ω → ℝ}
    (hf : IsSubadditiveProcess μ T f) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x ∂μ, f n x ≤ birkhoffSum T (fun y ↦ max (f 1 y) 0) n x :=
  (hf.ae_le_birkhoffSum hn).mono fun _ hx ↦ by
    simp_rw [birkhoffSum] at hx ⊢
    exact hx.trans (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _)

/-- A term `f n` (`n ≥ 1`) of a subadditive process over a measure-preserving map `T` with
integrable `max (f 1 ·) 0` is integrable whenever it is bounded below almost everywhere by an
integrable function `u`. -/
theorem IsSubadditiveProcess.integrable_of_ae_le (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hf1 : Integrable (fun x ↦ max (f 1 x) 0) μ)
    {u : Ω → ℝ} (hu : Integrable u μ) {n : ℕ} (hn : 0 < n) (huf : u ≤ᵐ[μ] f n) :
    Integrable (f n) μ :=
  integrable_of_le_of_le (hf.aestronglyMeasurable n hn) huf (hf.ae_le_birkhoffSum_max_zero hn)
    hu (integrable_birkhoffSum hT hf1)

/-- Block subadditivity over `T^[m]`: `f (q * m)` (`q, m ≥ 1`) is almost everywhere bounded above by
the `q`-th Birkhoff sum of `f m` under `T^[m]`. -/
theorem IsSubadditiveProcess.ae_le_birkhoffSum_iterate {f : ℕ → Ω → ℝ}
    (hf : IsSubadditiveProcess μ T f) {m : ℕ} (hm : 0 < m) {q : ℕ} (hq : 0 < q) :
    ∀ᵐ x ∂μ, f (q * m) x ≤ birkhoffSum T^[m] (f m) q x := by
  simpa only [one_mul] using (hf.iterate hm).ae_le_birkhoffSum hq

/-- Block-remainder upper bound for a subadditive process: for `m > 0` and all `n > 0`,
`f n ≤ birkhoffSum T^[m] (f m) (n / m) + birkhoffSum T (f 1) (n % m) ∘ T^[m]^[n / m]` almost
everywhere. -/
theorem IsSubadditiveProcess.ae_le_birkhoffSum_iterate_add_birkhoffSum_mod {f : ℕ → Ω → ℝ}
    (hf : IsSubadditiveProcess μ T f) {m : ℕ} (hm : 0 < m) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → f n x ≤ birkhoffSum T^[m] (f m) (n / m) x +
      birkhoffSum T (f 1) (n % m) (T^[m]^[n / m] x) := by
  have hsmall : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → f n x ≤ birkhoffSum T (f 1) n x :=
    (ae_ball_iff (Set.to_countable (Set.Ioi (0 : ℕ)))).mpr fun _ hn ↦ hf.ae_le_birkhoffSum hn
  have hstep : ∀ᵐ x ∂μ, ∀ q : ℕ, 0 < q → ∀ j : ℕ,
      f (q * m + (j + 1)) x ≤ f (q * m + j) x + f 1 (T^[q * m + j] x) :=
    (ae_ball_iff (Set.to_countable (Set.Ioi (0 : ℕ)))).mpr fun q hq ↦ ae_all_iff.mpr fun j ↦
      hf.ae_le (q * m + j) 1 (Nat.add_pos_left (Nat.mul_pos hq hm) j) one_pos
  have hblk : ∀ᵐ x ∂μ, ∀ q : ℕ, 0 < q → f (q * m) x ≤ birkhoffSum T^[m] (f m) q x :=
    (ae_ball_iff (Set.to_countable (Set.Ioi (0 : ℕ)))).mpr fun _ hq ↦
      hf.ae_le_birkhoffSum_iterate hm hq
  filter_upwards [hsmall, hstep, hblk] with x hx_small hx_step hx_blk n hn
  rcases lt_or_ge n m with hnm | hmn
  · simpa only [Nat.div_eq_of_lt hnm, Nat.mod_eq_of_lt hnm, birkhoffSum_zero_apply, zero_add,
      iterate_zero, id_eq] using hx_small n hn
  have hq : 0 < n / m := Nat.div_pos hmn hm
  have hr : ∀ r : ℕ, f (n / m * m + r) x ≤
      birkhoffSum T^[m] (f m) (n / m) x + birkhoffSum T (f 1) r (T^[m]^[n / m] x) := fun r ↦ by
    induction r with
    | zero => simpa using hx_blk (n / m) hq
    | succ r ih =>
      have h2 := hx_step (n / m) hq r
      have h4 : birkhoffSum T (f 1) (r + 1) (T^[m]^[n / m] x) =
          birkhoffSum T (f 1) r (T^[m]^[n / m] x) + f 1 (T^[n / m * m + r] x) := by
        rw [birkhoffSum_succ_apply, ← iterate_mul, Nat.mul_comm m (n / m),
          ← iterate_add_apply, Nat.add_comm r]
      linarith [ih]
  simpa only [Nat.div_add_mod' n m] using hr (n % m)

/-- Over a measure-preserving map `T`, the expectations of an integrable subadditive process grow at
the rate `subadditiveRate μ f`. -/
theorem IsSubadditiveProcess.tendsto_integral_div (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ) :
    Tendsto (fun n : ℕ ↦ (((∫ x, f n x ∂μ) / n : ℝ) : EReal)) atTop
      (𝓝 (subadditiveRate μ f)) :=
  tendsto_div_ereal_of_subadditive fun m n hm hn ↦ by
    have hcomp := (hT.iterate m).integrable_comp_of_integrable (hint n hn)
    have hle := integral_mono_ae (hint (m + n) (Nat.add_pos_left hm n)) ((hint m hm).add hcomp)
      (hf.ae_le m n hm hn)
    simpa only [Pi.add_apply, integral_add (hint m hm) hcomp,
      (hT.iterate m).hasLaw.integral_comp (hint n hn).aestronglyMeasurable] using hle

/-- For a subadditive process over a measure-preserving map `T` with `f n` integrable for all
`n > 0`, if `subadditiveRate μ f` equals a real value `r`, then `(∫ x, f n x ∂μ) / n → r` in
`ℝ`. -/
theorem IsSubadditiveProcess.tendsto_integral_div_of_coe_eq_subadditiveRate
    (hT : MeasurePreserving T μ μ) {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hint : ∀ n, 0 < n → Integrable (f n) μ) {r : ℝ} (hr : (r : EReal) = subadditiveRate μ f) :
    Tendsto (fun n : ℕ ↦ (∫ x, f n x ∂μ) / n) atTop (𝓝 r) := by
  refine EReal.tendsto_coe.mp ?_
  rw [hr]
  exact hf.tendsto_integral_div hT hint

/-- Over a measure-preserving map `T`, passing to multiples of a positive step `m` scales the
subadditive rate of a subadditive process integrable for all `n > 0` by `m`. -/
theorem IsSubadditiveProcess.subadditiveRate_iterate (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {m : ℕ} (hm : 0 < m) :
    subadditiveRate μ (fun k x ↦ f (k * m) x) = (m : EReal) * subadditiveRate μ f := by
  have hm_tendsto : Tendsto (fun k : ℕ ↦ k * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ hk.trans (Nat.le_mul_of_pos_right k hm)⟩
  have hsub := (hf.tendsto_integral_div hT hint).comp hm_tendsto
  have hmul : Tendsto (fun k : ℕ ↦ (((∫ x, f (k * m) x ∂μ) / k : ℝ) : EReal)) atTop
      (𝓝 ((m : EReal) * subadditiveRate μ f)) := by
    refine (EReal.Tendsto.const_mul hsub (.inl (EReal.coe_ne_bot (m : ℝ)))
      (.inl (EReal.coe_ne_top (m : ℝ)))).congr' ((eventually_gt_atTop 0).mono fun k hk ↦ ?_)
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    dsimp only [Function.comp_def]
    rw [← EReal.coe_mul, EReal.coe_eq_coe_iff]
    push_cast
    field_simp
  exact tendsto_nhds_unique
    ((hf.iterate hm).tendsto_integral_div (hT.iterate m) fun k hk ↦ hint _ (Nat.mul_pos hk hm))
    hmul

/-- Over a measure-preserving map `T`, `subadditiveRate` is additive on sums of integrable
subadditive processes. -/
theorem IsSubadditiveProcess.subadditiveRate_add (hT : MeasurePreserving T μ μ)
    {f g : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hg : IsSubadditiveProcess μ T g)
    (hf_int : ∀ n, 0 < n → Integrable (f n) μ)
    (hg_int : ∀ n, 0 < n → Integrable (g n) μ) :
    subadditiveRate μ (fun n x ↦ f n x + g n x) = subadditiveRate μ f + subadditiveRate μ g := by
  have hsum : Tendsto (fun n : ℕ ↦ (((∫ x, f n x + g n x ∂μ) / n : ℝ) : EReal)) atTop
      (𝓝 (subadditiveRate μ f + subadditiveRate μ g)) := by
    refine (EReal.Tendsto.add (hf.tendsto_integral_div hT hf_int)
      (hg.tendsto_integral_div hT hg_int) (.inl (subadditiveRate_ne_top μ f))
      (.inr (subadditiveRate_ne_top μ g))).congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff, integral_add (hf_int n hn) (hg_int n hn), add_div]
  exact tendsto_nhds_unique
    ((hf.add hg).tendsto_integral_div hT fun n hn ↦ (hf_int n hn).add (hg_int n hn)) hsum

/-- The subadditive rate is nonnegative if each positive-time term is a.e. nonnegative. -/
theorem subadditiveRate_nonneg {f : ℕ → Ω → ℝ} (hf : ∀ n, 0 < n → 0 ≤ᵐ[μ] f n) :
    0 ≤ subadditiveRate μ f :=
  le_subadditiveRate_iff.2 fun n hn ↦ EReal.coe_nonneg.2
    (div_nonneg (integral_nonneg_of_ae (hf n hn)) n.cast_nonneg)

/-- If each positive-time term is a.e. nonnegative, `subadditiveRate μ f` is the coercion of its
`.toReal`. -/
theorem coe_toReal_subadditiveRate_of_nonneg {f : ℕ → Ω → ℝ} (hf : ∀ n, 0 < n → 0 ≤ᵐ[μ] f n) :
    ((subadditiveRate μ f).toReal : EReal) = subadditiveRate μ f :=
  coe_toReal_subadditiveRate (EReal.bot_lt_zero.trans_le (subadditiveRate_nonneg hf))

/-- For a sequence of `ℝ≥0`-valued functions whose positive-time terms are integrable, the infimum
of `(∫⁻ f n) / n` over `n ≥ 1` is the subadditive rate, which is then finite and nonnegative. -/
theorem iInf_lintegral_div_eq_ofReal_toReal_subadditiveRate {f : ℕ → Ω → ℝ≥0}
    (hint : ∀ n, 0 < n → Integrable (fun x ↦ (f n x : ℝ)) μ) :
    ⨅ (n : ℕ) (_ : 0 < n), (∫⁻ x, (f n x : ℝ≥0∞) ∂μ) / n =
      ENNReal.ofReal (subadditiveRate μ fun n x ↦ (f n x : ℝ)).toReal := by
  -- `(∫⁻ f n) / n = ofReal ((∫ f n) / n)` for `n ≥ 1`.
  have hdiv (n : ℕ) (hn : 0 < n) : (∫⁻ x, (f n x : ℝ≥0∞) ∂μ) / n =
      ENNReal.ofReal ((∫ x, (f n x : ℝ) ∂μ) / n) := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hn), ENNReal.ofReal_natCast,
      ofReal_integral_eq_lintegral_ofReal (hint n hn) (.of_forall fun x ↦ NNReal.coe_nonneg _)]
    simp only [ENNReal.ofReal_coe_nnreal]
  have hnn (n : ℕ) : 0 ≤ (∫ x, (f n x : ℝ) ∂μ) / n :=
    div_nonneg (integral_nonneg fun x ↦ NNReal.coe_nonneg _) n.cast_nonneg
  have hf0 : ∀ n, 0 < n → 0 ≤ᵐ[μ] fun x ↦ (f n x : ℝ) :=
    fun _ _ ↦ .of_forall fun _ ↦ NNReal.coe_nonneg _
  have h0 := subadditiveRate_nonneg hf0
  have hℓ := coe_toReal_subadditiveRate_of_nonneg hf0
  set ℓ := (subadditiveRate μ fun n x ↦ (f n x : ℝ)).toReal
  rw [iInf_congr fun n ↦ iInf_congr fun hn ↦ hdiv n hn]
  refine le_antisymm (not_lt.1 fun h ↦ ?_)
    (le_iInf₂ fun n hn ↦ ENNReal.ofReal_le_ofReal (EReal.coe_le_coe_iff.1
      (hℓ ▸ subadditiveRate_le_div hn)))
  -- Otherwise the infimum `c` exceeds some `(∫ f n) / n`, since `ℓ < c` is their infimum.
  set c := ⨅ (n : ℕ) (_ : 0 < n), ENNReal.ofReal ((∫ x, (f n x : ℝ) ∂μ) / n)
  have hc : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf₂_le 1 one_pos)
  have hℓc := (ENNReal.ofReal_lt_iff_lt_toReal (EReal.coe_nonneg.1 (hℓ ▸ h0)) hc).1 h
  obtain ⟨n, hn, hlt⟩ := subadditiveRate_lt_iff.1 (hℓ ▸ EReal.coe_lt_coe_iff.2 hℓc)
  exact ((ENNReal.ofReal_lt_iff_lt_toReal (hnn n) hc).2 (EReal.coe_lt_coe_iff.1 hlt)).not_ge
    (iInf₂_le n hn)

end SubadditiveProcess

end TauCeti
