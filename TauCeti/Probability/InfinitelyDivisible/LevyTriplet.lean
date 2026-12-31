/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Algebra.Order.Interval.Set.Group
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Lévy–Khintchine triplets

We define `LevyTriplet` on the real line, using Mathlib's measures and Lebesgue integral.

For `c : ℝ≥0` and a triplet `T = (b, σ², ν)`, the triplet `c • T = (c b, c σ², c ν)` is again a
triplet: `c ν` has no atom at `0`, and `∫ min 1 x² d(c ν) = c ∫ min 1 x² dν` is finite. This is
the triplet of the law at time `c` of a Lévy process whose law at time `1` has triplet `T`.

Triplets are also added componentwise, `T + S = (b + b', σ² + σ'², ν + ν')`: this is the triplet of
the convolution of a law with triplet `T` and a law with triplet `S`. With these operations and the
zero triplet `(0, 0, 0)`, the triplets form a module over `ℝ≥0`.

## Main definitions

* `TauCeti.LevyTriplet`: a real Lévy–Khintchine triplet `(b, σ², ν)`.
* `TauCeti.LevyTriplet.instAddCommMonoid`: the componentwise addition of triplets.
* `TauCeti.LevyTriplet.instModule`: the componentwise action of `ℝ≥0` on triplets.
* `TauCeti.LevyTriplet.sigmaFiniteCover n`: the set `{0} ∪ {x | 1 / (n + 1) ≤ |x|}`. These sets
  exhaust the line, and every Lévy measure is finite on each of them.
* `TauCeti.LevyTriplet.restrict T s`: the triplet `(b, σ², ν|_s)`.
* `TauCeti.LevyTriplet.jumpPart T`: the triplet `(0, 0, ν)`.

## Main results

* `TauCeti.LevyTriplet.measure_abs_ge_lt_top`: `ν {x | r ≤ |x|} < ∞` for `r > 0`, so that
  `T.restrict {x | r ≤ |x|}` has a finite Lévy measure
  (`TauCeti.LevyTriplet.isFiniteMeasure_restrict_levyMeasure`).
* `TauCeti.LevyTriplet.isFiniteMeasure_restrict_compl_Icc`: `ν` is finite on the complement of
  `[-r, r]` for `r > 0`.
* `TauCeti.LevyTriplet.measure_lt_top_of_eventually_notMem`: `ν A < ∞` for every set `A` bounded
  away from `0`.
* `TauCeti.LevyTriplet.integrable_of_norm_le`: a bounded function which vanishes near `0` is
  integrable against `ν`.
* `TauCeti.LevyTriplet.setLIntegral_sq_lt_top`: `∫_{|x| ≤ 1} x² dν < ∞`.
* `TauCeti.LevyTriplet.tendsto_measureReal_abs_gt_atTop`: `ν {x | r < |x|} → 0` as `r → ∞`.
* `TauCeti.LevyTriplet.levyMeasure_eq_of_measureReal_eq`: a Lévy measure is determined by its
  masses on the rays `(x, ∞)` and `(-∞, -x)`, `x > 0`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- A real Lévy–Khintchine triplet with truncation `x * 1_{|x| ≤ 1}`
(Kallenberg, *Foundations of Modern Probability*, Corollary 7.6). The Lévy-measure
conditions are those of Klenke, *Probability Theory*, Definition 16.16. -/
@[ext]
structure LevyTriplet where
  /-- The drift coefficient for the chosen truncation. -/
  drift : ℝ
  /-- The Gaussian variance. -/
  gaussVar : ℝ≥0
  /-- The jump measure on `ℝ`. -/
  levyMeasure : Measure ℝ
  /-- The jump measure has no atom at `0`. This is independent of the moment bound:
`δ₀` satisfies the bound but not this field. -/
  measure_zero : levyMeasure {0} = 0
  /-- The jump measure integrates `min 1 (x ^ 2)`. Counting measure on the positive
integers has no atom at `0` but violates this bound. -/
  lintegral_min_lt_top : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂levyMeasure < ∞

namespace LevyTriplet

/-- The triplet `c • T = (c b, c σ², c ν)` of a nonnegative multiple. -/
instance : SMul ℝ≥0 LevyTriplet where
  smul c T :=
    { drift := c * T.drift
      gaussVar := c * T.gaussVar
      levyMeasure := c • T.levyMeasure
      measure_zero := by simp [T.measure_zero]
      lintegral_min_lt_top := by
        rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top T.lintegral_min_lt_top }

variable (c : ℝ≥0) (T : LevyTriplet)

/-- The drift of `c • T` is `c` times the drift of `T`. -/
@[simp]
theorem smul_drift : (c • T).drift = c * T.drift :=
  (rfl)

/-- The Gaussian variance of `c • T` is `c` times the Gaussian variance of `T`. -/
@[simp]
theorem smul_gaussVar : (c • T).gaussVar = c * T.gaussVar :=
  (rfl)

/-- The Lévy measure of `c • T` is `c` times the Lévy measure of `T`. -/
@[simp]
theorem smul_levyMeasure : (c • T).levyMeasure = c • T.levyMeasure :=
  (rfl)

/-- The zero triplet `(0, 0, 0)`, the triplet of the Dirac mass at `0`. -/
instance : Zero LevyTriplet where
  zero :=
    { drift := 0
      gaussVar := 0
      levyMeasure := 0
      measure_zero := by simp
      lintegral_min_lt_top := by simp }

/-- The drift of the zero triplet is `0`. -/
@[simp]
theorem zero_drift : (0 : LevyTriplet).drift = 0 :=
  (rfl)

/-- The Gaussian variance of the zero triplet is `0`. -/
@[simp]
theorem zero_gaussVar : (0 : LevyTriplet).gaussVar = 0 :=
  (rfl)

/-- The Lévy measure of the zero triplet is `0`. -/
@[simp]
theorem zero_levyMeasure : (0 : LevyTriplet).levyMeasure = 0 :=
  (rfl)

/-- The componentwise sum `(b + b', σ² + σ'², ν + ν')` of two triplets. -/
instance : Add LevyTriplet where
  add T S :=
    { drift := T.drift + S.drift
      gaussVar := T.gaussVar + S.gaussVar
      levyMeasure := T.levyMeasure + S.levyMeasure
      measure_zero := by simp [T.measure_zero, S.measure_zero]
      lintegral_min_lt_top := by
        rw [lintegral_add_measure]
        exact ENNReal.add_lt_top.2 ⟨T.lintegral_min_lt_top, S.lintegral_min_lt_top⟩ }

variable (S : LevyTriplet)

/-- The drift of `T + S` is the sum of the drifts. -/
@[simp]
theorem add_drift : (T + S).drift = T.drift + S.drift :=
  (rfl)

/-- The Gaussian variance of `T + S` is the sum of the Gaussian variances. -/
@[simp]
theorem add_gaussVar : (T + S).gaussVar = T.gaussVar + S.gaussVar :=
  (rfl)

/-- The Lévy measure of `T + S` is the sum of the Lévy measures. -/
@[simp]
theorem add_levyMeasure : (T + S).levyMeasure = T.levyMeasure + S.levyMeasure :=
  (rfl)

/-- Triplets form a commutative monoid under componentwise addition. -/
instance instAddCommMonoid : AddCommMonoid LevyTriplet where
  add_assoc T S R := by ext1 <;> simp [add_assoc]
  add_comm T S := by ext1 <;> simp [add_comm]
  zero_add T := by ext1 <;> simp
  add_zero T := by ext1 <;> simp
  nsmul := nsmulRec

/-- Triplets form a module over the nonnegative reals, with the componentwise operations. -/
instance instModule : Module ℝ≥0 LevyTriplet where
  one_smul T := by ext1 <;> simp
  mul_smul c d T := by ext1 <;> simp [mul_assoc, mul_smul]
  smul_zero c := by ext1 <;> simp
  smul_add c T S := by ext1 <;> simp [mul_add]
  add_smul c d T := by ext1 <;> simp [add_mul, add_smul]
  zero_smul T := by ext1 <;> simp

/-- A Lévy measure gives finite mass to `{x | r ≤ |x|}` for every `r > 0`, since `min 1 x²` is
at least `min 1 r² > 0` there. -/
theorem measure_abs_ge_lt_top (T : LevyTriplet) {r : ℝ} (hr : 0 < r) :
    T.levyMeasure {x | r ≤ |x|} < ∞ := by
  have hpos : ENNReal.ofReal (min 1 (r ^ 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (lt_min one_pos (by positivity))).ne'
  have hsub : {x : ℝ | r ≤ |x|} ⊆
      {x | ENNReal.ofReal (min 1 (r ^ 2)) ≤ ENNReal.ofReal (min 1 (x ^ 2))} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [← sq_abs x]
    gcongr
  refine ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top T.lintegral_min_lt_top.ne
    ((mul_le_mul_right (measure_mono hsub) _).trans
      (mul_meas_ge_le_lintegral₀ (by fun_prop) _))) hpos

/-- A Lévy measure gives finite mass to `{x | r < |x|}` for every `r > 0`. -/
theorem measure_abs_gt_lt_top (T : LevyTriplet) {r : ℝ} (hr : 0 < r) :
    T.levyMeasure {x | r < |x|} < ∞ :=
  (measure_mono fun _ hx ↦ (Set.mem_ofPred.1 hx).le).trans_lt (T.measure_abs_ge_lt_top hr)

/-- A Lévy measure is finite on the jumps of absolute value larger than `r`, for every `r > 0`. -/
theorem isFiniteMeasure_restrict_compl_Icc (T : LevyTriplet) {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure (T.levyMeasure.restrict (Set.Icc (-r) r)ᶜ) := by
  rw [show (Set.Icc (-r) r)ᶜ = {x | r < |x|} from Set.ext fun _ ↦ Set.mem_compl_Icc_neg_self_iff]
  exact isFiniteMeasure_restrict.2 (T.measure_abs_gt_lt_top hr).ne

/-- A Lévy measure gives finite mass to every set bounded away from `0`. -/
theorem measure_lt_top_of_eventually_notMem (T : LevyTriplet) {A : Set ℝ}
    (hA : ∀ᶠ r in 𝓝 0, r ∉ A) : T.levyMeasure A < ∞ := by
  obtain ⟨ε, hε, hεA⟩ := Metric.eventually_nhds_iff.1 hA
  refine (measure_mono fun r hr ↦ Set.mem_ofPred.2 (not_lt.1 fun h ↦ ?_)).trans_lt
    (T.measure_abs_ge_lt_top hε)
  exact hεA (by rwa [Real.dist_0_eq_abs]) hr

/-- A bounded function which vanishes near `0` is integrable against a Lévy measure. -/
theorem integrable_of_norm_le (T : LevyTriplet) {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hf : AEStronglyMeasurable f T.levyMeasure) {C : ℝ} (hC : ∀ᵐ x ∂T.levyMeasure, ‖f x‖ ≤ C)
    (h0 : ∀ᶠ x in 𝓝 0, f x = 0) : Integrable f T.levyMeasure :=
  (integrableOn_iff_integrable_of_support_subset subset_rfl).1
    (Measure.integrableOn_of_bounded (T.measure_lt_top_of_eventually_notMem
      (h0.mono fun _ hx ↦ Function.notMem_support.2 hx)).ne hf (ae_restrict_of_ae hC))

/-- A Lévy measure gives finite mass to `(r, ∞)` for every `r > 0`. -/
theorem measure_Ioi_lt_top (T : LevyTriplet) {r : ℝ} (hr : 0 < r) :
    T.levyMeasure (Set.Ioi r) < ∞ :=
  (measure_mono fun _ hx ↦ lt_abs.2 (Or.inl hx)).trans_lt (T.measure_abs_gt_lt_top hr)

/-- If the Lévy measure of `T` integrates `x` over `(1, ∞)`, then it integrates `x` over `(c, ∞)`
for every `c > 0`. -/
theorem integrableOn_id_Ioi (T : LevyTriplet)
    (hint : IntegrableOn (fun r : ℝ => r) (Set.Ioi (1 : ℝ)) T.levyMeasure)
    {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ => r) (Set.Ioi c) T.levyMeasure := by
  rcases le_or_gt 1 c with hc1 | hc1
  · exact hint.mono_set (Set.Ioi_subset_Ioi hc1)
  · have hIoc : IntegrableOn (fun r : ℝ => r) (Set.Ioc c 1) T.levyMeasure := by
      refine Measure.integrableOn_of_bounded (f := fun r : ℝ => r) (s := Set.Ioc c 1)
        (μ := T.levyMeasure) (M := 1) ?_ ?_ ?_
      · exact (lt_of_le_of_lt (measure_mono Set.Ioc_subset_Ioi_self)
          (T.measure_Ioi_lt_top hc)).ne
      · exact (measurable_id : Measurable fun r : ℝ => r).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_eq_abs, abs_of_pos (lt_trans hc hr.1)]
        exact hr.2
    have hunion : IntegrableOn (fun r : ℝ => r) (Set.Ioc c 1 ∪ Set.Ioi 1) T.levyMeasure :=
      hIoc.union hint
    rwa [Set.Ioc_union_Ioi_eq_Ioi hc1.le] at hunion

/-- A Lévy measure gives finite mass to `(-∞, -r)` for every `r > 0`. -/
theorem measure_Iio_neg_lt_top (T : LevyTriplet) {r : ℝ} (hr : 0 < r) :
    T.levyMeasure (Set.Iio (-r)) < ∞ :=
  (measure_mono fun _ hx ↦ lt_abs.2 (Or.inr (lt_neg_of_lt_neg hx))).trans_lt
    (T.measure_abs_gt_lt_top hr)

/-- For `r > 0`, the mass of `{x | r < |x|}` is the sum of the masses of the two rays `(r, ∞)` and
`(-∞, -r)`. -/
theorem measureReal_abs_gt_eq_add (T : LevyTriplet) {r : ℝ} (hr : 0 < r) :
    T.levyMeasure.real {x | r < |x|} =
      T.levyMeasure.real (Set.Ioi r) + T.levyMeasure.real (Set.Iio (-r)) := by
  rw [Set.setOf_lt_abs, measureReal_union (Set.Iio_disjoint_Ioi_of_le (neg_le_self hr.le))
    measurableSet_Ioi (T.measure_Iio_neg_lt_top hr).ne (T.measure_Ioi_lt_top hr).ne, add_comm]

/-- The tail `ν {x | r < |x|}` of a Lévy measure tends to `0` as `r → ∞`. -/
theorem tendsto_measureReal_abs_gt_atTop (T : LevyTriplet) :
    Tendsto (fun r ↦ T.levyMeasure.real {x | r < |x|}) atTop (𝓝 0) := by
  have hempty : ⋂ r : ℝ, {x : ℝ | r < |x|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ lt_irrefl |x| (Set.mem_iInter.1 hx |x|)
  have h := tendsto_measure_iInter_atTop (μ := T.levyMeasure) (s := fun r : ℝ ↦ {x | r < |x|})
    (fun r ↦ (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet)
    (fun r r' hr x hx ↦ hr.trans_lt hx) ⟨1, (T.measure_abs_gt_lt_top one_pos).ne⟩
  rw [hempty, measure_empty] at h
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- **A Lévy measure is determined by its tails.** Let `ν` have no atom at `0` and finite mass on
`(x, ∞)` and `(-∞, -x)` for every `x > 0`. If the Lévy measure of `T` has the same mass as `ν` on
all these rays, it is equal to `ν`. -/
theorem levyMeasure_eq_of_measureReal_eq (T : LevyTriplet) {ν : Measure ℝ} (hν0 : ν {0} = 0)
    (hν_Ioi : ∀ x, 0 < x → ν (Set.Ioi x) ≠ ∞) (hν_Iio : ∀ x, 0 < x → ν (Set.Iio (-x)) ≠ ∞)
    (hIoi : ∀ x, 0 < x → T.levyMeasure.real (Set.Ioi x) = ν.real (Set.Ioi x))
    (hIio : ∀ x, 0 < x → T.levyMeasure.real (Set.Iio (-x)) = ν.real (Set.Iio (-x))) :
    T.levyMeasure = ν := by
  have hneg (x : ℝ) (hx : 0 < x) : T.levyMeasure (Set.Iio (-x)) = ν (Set.Iio (-x)) :=
    (measureReal_eq_measureReal_iff (T.measure_Iio_neg_lt_top hx).ne (hν_Iio x hx)).1 (hIio x hx)
  refine Measure.ext_of_Iio_of_Ioi 0 (by rw [T.measure_zero, hν0]) (fun x hx ↦ ?_)
    (fun x hx ↦ (T.measure_Ioi_lt_top hx).ne) (fun x hx ↦ ?_) fun x hx ↦
      (measureReal_eq_measureReal_iff (T.measure_Ioi_lt_top hx).ne (hν_Ioi x hx)).1 (hIoi x hx)
  · simpa using (T.measure_Iio_neg_lt_top (neg_pos.2 hx)).ne
  · simpa using hneg (-x) (neg_pos.2 hx)

/-- A nonzero Lévy measure charges `{y | x < |y|}` for some `x > 0`. -/
theorem exists_measureReal_abs_gt_pos {T : LevyTriplet} (h : T.levyMeasure ≠ 0) :
    ∃ x, 0 < x ∧ 0 < T.levyMeasure.real {y | x < |y|} := by
  by_contra! hcon
  have hzero {x : ℝ} (hx : 0 < x) {s : Set ℝ} (hs : s ⊆ {y | x < |y|}) :
      T.levyMeasure.real s = (0 : Measure ℝ).real s := by
    rw [measureReal_zero_apply]
    exact ((measureReal_mono hs (T.measure_abs_gt_lt_top hx).ne).trans (hcon x hx)).antisymm
      measureReal_nonneg
  exact h (T.levyMeasure_eq_of_measureReal_eq (by simp) (by simp) (by simp)
    (fun x hx ↦ hzero hx fun _ hy ↦ lt_abs.2 (Or.inl hy))
    fun x hx ↦ hzero hx fun _ hy ↦ lt_abs.2 (Or.inr (lt_neg_of_lt_neg hy)))

/-- The set `{0} ∪ {x | 1 / (n + 1) ≤ |x|}`. These sets increase to the whole line, and every Lévy
measure is finite on each of them. -/
def sigmaFiniteCover (n : ℕ) : Set ℝ := {0} ∪ {x | 1 / (n + 1 : ℝ) ≤ |x|}

/-- A point lies in `sigmaFiniteCover n` when it is `0` or has absolute value at least
`1 / (n + 1)`. -/
@[simp]
theorem mem_sigmaFiniteCover {n : ℕ} {x : ℝ} :
    x ∈ sigmaFiniteCover n ↔ x = 0 ∨ 1 / (n + 1 : ℝ) ≤ |x| := by
  simp [sigmaFiniteCover]

/-- The sets `sigmaFiniteCover n` are measurable. -/
theorem measurableSet_sigmaFiniteCover (n : ℕ) : MeasurableSet (sigmaFiniteCover n) :=
  (measurableSet_singleton 0).union (measurableSet_le measurable_const (by fun_prop))

/-- The sets `sigmaFiniteCover n` increase with `n`. -/
theorem monotone_sigmaFiniteCover : Monotone sigmaFiniteCover := fun _ _ hmn _ hx ↦
  mem_sigmaFiniteCover.2 ((mem_sigmaFiniteCover.1 hx).imp_right (Nat.one_div_le_one_div hmn).trans)

/-- The sets `sigmaFiniteCover n` exhaust the line. -/
@[simp]
theorem iUnion_sigmaFiniteCover : ⋃ n, sigmaFiniteCover n = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ?_
  rcases eq_or_ne x 0 with hx | hx
  · exact ⟨0, mem_sigmaFiniteCover.2 (.inl hx)⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
    exact ⟨n, mem_sigmaFiniteCover.2 (.inr hn.le)⟩

/-- Up to the point `0`, the set `sigmaFiniteCover n` is bounded away from `0`. -/
theorem eventually_notMem_sigmaFiniteCover_sdiff_singleton (n : ℕ) :
    ∀ᶠ x in 𝓝 0, x ∉ sigmaFiniteCover n \ {0} := by
  have h : Tendsto (fun x : ℝ ↦ |x|) (𝓝 0) (𝓝 0) := by simpa using continuous_abs.tendsto (0 : ℝ)
  filter_upwards [h.eventually_lt_const (Nat.one_div_pos_of_nat (n := n))] with x hx hmem
  exact (mem_sigmaFiniteCover.1 hmem.1).elim hmem.2 (not_le.2 hx)

/-- Every Lévy measure is finite on `sigmaFiniteCover n`. -/
theorem measure_sigmaFiniteCover_lt_top (T : LevyTriplet) (n : ℕ) :
    T.levyMeasure (sigmaFiniteCover n) < ∞ :=
  measure_union_lt_top (by simp [T.measure_zero]) (T.measure_abs_ge_lt_top (by positivity))

/-- Every Lévy measure is σ-finite, since it is finite away from zero and has no atom there. -/
instance : SigmaFinite T.levyMeasure :=
  ⟨⟨⟨sigmaFiniteCover, fun _ ↦ trivial, T.measure_sigmaFiniteCover_lt_top,
    iUnion_sigmaFiniteCover⟩⟩⟩

/-- The triplet `(b, σ², ν|_s)`: the Lévy measure of `T` restricted to `s`, with the same drift
and Gaussian variance. -/
def restrict (T : LevyTriplet) (s : Set ℝ) : LevyTriplet where
  drift := T.drift
  gaussVar := T.gaussVar
  levyMeasure := T.levyMeasure.restrict s
  measure_zero := nonpos_iff_eq_zero.1 (T.measure_zero ▸ Measure.restrict_apply_le s {0})
  lintegral_min_lt_top :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt T.lintegral_min_lt_top

variable (s : Set ℝ)

/-- The drift of `T.restrict s` is the drift of `T`. -/
@[simp]
theorem restrict_drift : (T.restrict s).drift = T.drift :=
  (rfl)

/-- The Gaussian variance of `T.restrict s` is the Gaussian variance of `T`. -/
@[simp]
theorem restrict_gaussVar : (T.restrict s).gaussVar = T.gaussVar :=
  (rfl)

/-- The Lévy measure of `T.restrict s` is the restriction of the Lévy measure of `T`. -/
@[simp]
theorem restrict_levyMeasure : (T.restrict s).levyMeasure = T.levyMeasure.restrict s :=
  (rfl)

/-- Restricting the zero triplet gives the zero triplet. -/
@[simp]
theorem restrict_zero : (0 : LevyTriplet).restrict s = 0 := by
  ext1 <;> simp

/-- Restriction is additive, with drifts and Gaussian variances added as in `T + S`. -/
@[simp]
theorem restrict_add : (T + S).restrict s = T.restrict s + S.restrict s := by
  ext1 <;> simp

/-- Restriction commutes with nonnegative multiples. -/
@[simp]
theorem restrict_smul : (c • T).restrict s = c • T.restrict s := by
  ext1 <;> simp

/-- Restricting a triplet to `{x | r ≤ |x|}`, `r > 0`, leaves a finite Lévy measure. -/
theorem isFiniteMeasure_restrict_levyMeasure {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure (T.restrict {x | r ≤ |x|}).levyMeasure :=
  ⟨by
    rw [restrict_levyMeasure, Measure.restrict_apply_univ]
    exact T.measure_abs_ge_lt_top hr⟩

/-- The Lévy measure `ν` of a triplet satisfies `∫_{|x| ≤ 1} x² dν < ∞`: the identity function is
square integrable against the restriction of `ν` to `{x | |x| ≤ 1}`. -/
theorem setLIntegral_sq_lt_top (T : LevyTriplet) :
    ∫⁻ x in {x : ℝ | |x| ≤ 1}, ENNReal.ofReal (x ^ 2) ∂T.levyMeasure < ∞ := by
  refine (setLIntegral_mono' (measurableSet_le (by fun_prop) measurable_const) fun x hx ↦ ?_)
    |>.trans_lt ((setLIntegral_le_lintegral _ _).trans_lt T.lintegral_min_lt_top)
  exact ENNReal.ofReal_le_ofReal (le_min (sq_le_one_iff_abs_le_one x |>.2 hx) le_rfl)

/-- The pure-jump part `(0, 0, ν)` of a triplet `(b, σ², ν)`: the triplet with the same Lévy
measure, without drift and without Gaussian variance. -/
def jumpPart (T : LevyTriplet) : LevyTriplet where
  drift := 0
  gaussVar := 0
  levyMeasure := T.levyMeasure
  measure_zero := T.measure_zero
  lintegral_min_lt_top := T.lintegral_min_lt_top

/-- The pure-jump part has no drift. -/
@[simp]
theorem jumpPart_drift : T.jumpPart.drift = 0 :=
  (rfl)

/-- The pure-jump part has no Gaussian variance. -/
@[simp]
theorem jumpPart_gaussVar : T.jumpPart.gaussVar = 0 :=
  (rfl)

/-- The Lévy measure of the pure-jump part of `T` is the Lévy measure of `T`. -/
@[simp]
theorem jumpPart_levyMeasure : T.jumpPart.levyMeasure = T.levyMeasure :=
  (rfl)

/-- Taking the pure-jump part commutes with scaling. -/
@[simp]
theorem jumpPart_smul (c : ℝ≥0) : (c • T).jumpPart = c • T.jumpPart := by
  ext <;> simp

/-- Restricting the jumps commutes with taking the pure-jump part. -/
@[simp]
theorem restrict_jumpPart : T.jumpPart.restrict s = (T.restrict s).jumpPart := by
  ext <;> simp

end LevyTriplet

end TauCeti
