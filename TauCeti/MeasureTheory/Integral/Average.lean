/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Convex.Continuous
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Norms and basic inequalities for averages

The extended norm of the average of a function is at most the average of its extended norm, and
consequently the measure of a set times the norm of the average over it is at most the integral of
the norm over it. These are the estimates used to bound a function that has been replaced by its
averages on the pieces of a partition, as in the Calderón–Zygmund decomposition.

Both hold without any integrability or finiteness assumption: when the codomain is not complete
or the integrand is not integrable, the average is `0` by convention
(`MeasureTheory.average_of_not_completeSpace`, `MeasureTheory.average_undef`).

The average of a function over a set `s` is also controlled by its average over a larger set
`t ⊇ s`, at the cost of the ratio `μ t / μ s` of their measures.

Since some point of a set lies at or above the average, a set of measure below `δ / c`, with
`c > 0`, over which a real function has integral at least `δ` contains a point where the function
exceeds `c`. No integrability assumption is needed, since otherwise the integral is `0`.

Hölder's inequality also bounds the average by the `Lᵖ` seminorm on the set, with the
normalizing factor `μ s ^ (-1/p)`, and bounds its `q`-th power by `(μ s)⁻¹ ∫⁻_s ‖f‖ₑ ^ q`.
These estimates hold for arbitrary sets, including zero or infinite measure, with only the
exponent restrictions `1 ≤ p ≤ ∞` or `1 ≤ q`.

Jensen's inequality holds for powers of lower and Bochner averages, and for a function that is
convex and monotone on a half-line `[a, ∞)` applied to an integrable function that is almost
everywhere at least `a`.

Related topics live in sibling modules under `TauCeti.MeasureTheory.Integral.Average`:
mean oscillation about the average (`Oscillation`), orthogonal splitting and best constants in
inner product spaces (`InnerProduct`), change of variables and scalar multiples of measures
(`ChangeOfVariables`), convergence along sets (`Tendsto`), and averages of real powers
(`Rpow.Basic`, `Rpow.Vanishing`).

## Main results

* `MeasureTheory.average_of_not_completeSpace`: `⨍ x, f x ∂μ = 0` when `¬CompleteSpace E`.
* `MeasureTheory.average_undef`: `⨍ x, f x ∂μ = 0` when `¬Integrable f μ`.
* `MeasureTheory.setAverage_singleton`: the average over a point of positive finite mass is the
  value there, for a function with values in a Banach space.

* `ConvexOn.map_average_le_of_monotoneOn_Ici`: for `g` almost everywhere at least `a` over a
  finite nonzero measure, `Φ (⨍ g) ≤ ⨍ Φ ∘ g` when `Φ` is convex and monotone on `[a, ∞)` and
  `g`, `Φ ∘ g` are integrable; it rests on `ConvexOn.continuousOn_Ici_of_monotoneOn`.
* `TauCeti.enorm_setAverage_rpow_le`, `TauCeti.enorm_setAverage_le`: Hölder's bounds on an
  average over an arbitrary set, in `∫⁻` and `Lᵖ` form.
* `TauCeti.eLpNorm_const_setAverage_le`: the `L^q` norm of an average over `s`, as a constant
  function on `s`, is at most `μ s ^ (1/q - 1/p)` times the `Lᵖ` norm.
* `TauCeti.measure_mul_enorm_setAverage_rpow_le`: the measure form of Hölder's bound,
  `μ s * ‖⨍_s f‖ₑ ^ q ≤ ∫⁻_s ‖f‖ₑ ^ q` for `q ≥ 1`.
* `TauCeti.enorm_setAverage_le_eLpNorm_top`: the extended norm of the average over a set is at
  most the `L^∞` seminorm of `f` on the set, `‖⨍_s f‖ₑ ≤ eLpNorm f ∞ (μ.restrict s)`.
* `TauCeti.enorm_setAverage_le_setLAverage`: the extended norm of an average over a set is at most
  the average of the extended norm over the set.
* `TauCeti.measure_mul_enorm_setAverage_le`: the measure of a set times the extended norm of the
  average over it is at most the integral of the extended norm over it.
* `TauCeti.average_mono_ae`: the average of integrable real functions is monotone under an almost
  everywhere inequality.
* `TauCeti.setAverage_const_add`: on a set of positive finite measure, adding a constant `c` to an
  integrable function adds `c` to its average.
* `ContinuousOn.setAverage_pos_of_mem_closure_interior`: a real function continuous, almost
  everywhere nonnegative and integrable on a set of finite measure, and positive at one of its
  points adherent to the interior of the set, has positive average over it.
* `TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm`: the mean of the extended norm of an
  integrable function over a set is the `ENNReal.ofReal` of the mean of its norm.
* `TauCeti.ofReal_setAverage_norm_le_setLAverage_enorm`: without integrability, the
  `ENNReal.ofReal` of the mean of the norm is still at most the mean of the extended norm.
* `TauCeti.ofReal_setAverage_norm_rpow`: the same for the power `‖h‖ ^ k`, `k ≥ 0`.
* `ContinuousLinearMap.average_apply`: an average of continuous linear maps, applied to a vector,
  is the average of the applications.
* `TauCeti.norm_setAverage_sub_le_of_subset`: the average over a subset `s ⊆ t`
  differs from a constant `c` by at most `μ t / μ s` times the average of `‖f - c‖` over `t`.
* `TauCeti.norm_sub_le_setAverage_add_div_mul_setAverage_of_subset`: two constants `c` and `d`
  approximating `g` on `s ⊆ t` and on `t` satisfy
  `‖c - d‖ ≤ ⨍_s ‖g - c‖ + (μ t / μ s) ⨍_t ‖g - d‖`.
* `TauCeti.setLAverage_le_div_mul_setLAverage_of_subset`: the average of a nonnegative function
  over a subset `s ⊆ t` is at most `μ t / μ s` times its average over `t`.
* `TauCeti.rpow_setLAverage_le_mul_rpow_setLAverage_of_subset`: if moreover `t` has finite
  measure and `μ t ≤ K μ s`, the `r`-th power of the average over `s` is at most `K ^ r` times that
  over `t`, for `r ≥ 0`.
* `TauCeti.enorm_setAverage_sub_le_of_subset`: the extended-norm form of
  `TauCeti.norm_setAverage_sub_le_of_subset`.
* `TauCeti.norm_setAverage_le_of_norm_le_const_ae'` and
  `TauCeti.norm_setAverage_le_of_norm_le_const`: an average of a function bounded in norm by `C`
  on `s`, almost everywhere or everywhere, is bounded in norm by `C`.
* `TauCeti.enorm_setAverage_sub_le_setLAverage`: on a set of finite positive measure, the average
  differs from a constant `c` by at most the average of `‖f - c‖ₑ`, with no integrability
  assumption.
* `TauCeti.sq_setAverage_norm_le_setAverage_norm_sq`: Jensen's inequality
  `(⨍_s ‖g‖)² ≤ ⨍_s ‖g‖²`, bounding the mean oscillation by the square mean oscillation.
* `TauCeti.measureReal_mul_sq_norm_setAverage_le`: the real form `μ s ‖f_s‖² ≤ ∫_s ‖f‖²`, for
  `f ∈ L²(s)`, of Hölder's bound `TauCeti.enorm_setAverage_rpow_le` at exponent `2`.
* `TauCeti.norm_le_add_sqrt_of_ae_eq`: a pointwise bound from `L²` and oscillation bounds.
* `TauCeti.laverage_const_mul`: a finite constant factor comes out of the lower average.
* `TauCeti.setLAverage_add_const`: a constant term comes out of the lower average over a set of
  finite nonzero measure.
* `TauCeti.setLAverage_ne_zero_of_ae_pos`: the lower average of an a.e. positive measurable
  function over a set of finite nonzero measure is nonzero.
* `TauCeti.laverage_enorm_add_le`: the lower average of the extended norm is subadditive.
* `TauCeti.laverage_rpow_enorm_rpow_inv_eq_eLpNorm_smul_measure`: `(⨍ ‖f‖ ^ p) ^ (1/p)` is the `Lᵖ`
  seminorm for the normalized measure.
* `TauCeti.laverage_rpow_enorm_rpow_inv_eq`: `(⨍ ‖f‖ ^ p) ^ (1/p)` is the `Lᵖ` seminorm divided by
  the `p`-th root of the total mass.
* `TauCeti.setLAverage_enorm_sq_le_of_setIntegral_le`: an estimate between Bochner integrals of
  squared norms over sets `s` and `t` with `μ t = k μ s`, read between averages in `ℝ≥0∞`.
* `TauCeti.ofReal_div_sq_mul_setLAverage_eq`: a factor `1 / λ²` in front of the average of `f²`
  moves inside it as `(f / λ)²`.
* `TauCeti.setLAverage_div_rpow_lt_top`: the average of `(f / c) ^ p` over `S` is finite when
  the integral of `f ^ p` over `S` is.
* `TauCeti.rpow_laverage_le_laverage_rpow`: Jensen's inequality `(⨍ u) ^ r ≤ ⨍ u ^ r` for a
  nonnegative function and `r ≥ 1`.
* `TauCeti.sq_setLAverage_enorm_le_ofReal_setAverage_norm_sq`: Jensen's inequality
  `(⨍_s ‖h‖ₑ)² ≤ ofReal (⨍_s ‖h‖²)` between a lower average and a Bochner average.
* `TauCeti.setLAverage_enorm_sq_le_of_ae_eq_zero`: the mean of `‖f‖²` is at most
  `2 (1 + θ⁻¹)` times the mean of `‖f - c‖²` when `f` vanishes on a proportion `θ` of the set.
* `TauCeti.exists_lt_of_measure_lt_of_le_setIntegral`: a set of measure below `δ / c` with
  integral at least `δ` contains a point where the function exceeds `c`.
* `TauCeti.measure_le_two_mul_measure_inter_of_two_mul_setLIntegral_le`: a set that contains almost
  every point of `s` where `f < c` contains half of `s`, if `f` has average at most `c / 2` on `s`.
* `TauCeti.setAverage_mul_setAverage_le_of_setLIntegral_mul_le`: a bound `C μ(B)²` on the product of
  the integrals of two almost everywhere nonnegative functions over `B` is a bound `C` on the
  product of their averages.
* `TauCeti.setLIntegral_enorm_sub_setAverage_le_add_of_integrableOn`: the deviation of `u` from its
  mean over `T` on `A ⊆ U` is at most that of an approximation `v`, plus `(1 + μ(U) / μ(T))` times
  the `L¹(U)` distance from `v` to `u`.
* `TauCeti.enorm_sub_setAverage_eq_zero_of_subsingleton`: the deviation from the mean vanishes on a
  subsingleton domain.
-/

public section

namespace MeasureTheory

/-- In an incomplete codomain every average is `0`, by convention
(`MeasureTheory.integral_of_not_completeSpace`). -/
theorem average_of_not_completeSpace {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} (hE : ¬CompleteSpace E) :
    ⨍ x, f x ∂μ = 0 := by
  rw [average, integral_of_not_completeSpace hE]

/-- The average of a function that is not integrable is `0`, by convention
(`MeasureTheory.integral_undef`). Since `IntegrableOn f s μ` is `Integrable f (μ.restrict s)`,
this applies to set averages `⨍ x in s, f x ∂μ` as well. -/
theorem average_undef {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} (h : ¬Integrable f μ) :
    ⨍ x, f x ∂μ = 0 := by
  rw [average_eq, integral_undef h, smul_zero]

/-- The average over a point of positive finite mass is the value there, for a function with values
in a Banach space. -/
theorem setAverage_singleton {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {t : α} (h : α → E)
    (h0 : μ {t} ≠ 0) (htop : μ {t} ≠ ⊤) : ⨍ u in {t}, h u ∂μ = h t := by
  rw [setAverage_eq, integral_singleton, smul_smul,
    inv_mul_cancel₀ ((measureReal_ne_zero_iff htop).2 h0), one_smul]

end MeasureTheory

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal

section ENorm

variable {α E : Type*} {_ : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The extended norm of an average is at most the average of the extended norm. -/
theorem enorm_average_le_laverage (μ : Measure α) (f : α → E) :
    ‖⨍ x, f x ∂μ‖ₑ ≤ ⨍⁻ x, ‖f x‖ₑ ∂μ := by
  rw [average_eq', laverage_eq']
  exact eNorm_integral_le_lintegral_eNorm _

/-- The extended norm of an average over a set is at most the average of the extended norm over
the set. -/
theorem enorm_setAverage_le_setLAverage (μ : Measure α) (f : α → E) (s : Set α) :
    ‖⨍ x in s, f x ∂μ‖ₑ ≤ ⨍⁻ x in s, ‖f x‖ₑ ∂μ :=
  enorm_average_le_laverage _ _

/-- The measure of a set times the extended norm of the average over it is at most the integral of
the extended norm over it. -/
theorem measure_mul_enorm_setAverage_le (μ : Measure α) (f : α → E) (s : Set α) :
    μ s * ‖⨍ x in s, f x ∂μ‖ₑ ≤ ∫⁻ x in s, ‖f x‖ₑ ∂μ := by
  by_cases hs : μ s = ∞
  · simp [setAverage_eq, measureReal_def, hs]
  · rw [← measure_mul_setLAverage _ hs]
    gcongr
    exact enorm_setAverage_le_setLAverage μ f s

section
open Set

variable {ι : Type*} {u : Set ι} {s : ι → Set α} {μ : Measure α} {f g : α → E}

/-- Replacing a function by its average on each of a countable disjoint family of measurable
sets does not increase the integral of its extended norm. -/
theorem lintegral_enorm_le_of_eq_setAverage (hu : u.Countable) (hm : ∀ i ∈ u, MeasurableSet (s i))
    (hd : u.PairwiseDisjoint s) (hin : ∀ i ∈ u, ∀ x ∈ s i, g x = ⨍ y in s i, f y ∂μ)
    (hout : ∀ x, (∀ i ∈ u, x ∉ s i) → g x = f x) :
    ∫⁻ x, ‖g x‖ₑ ∂μ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hΩ : MeasurableSet (⋃ i ∈ u, s i) := .biUnion hu hm
  rw [← lintegral_add_compl _ hΩ, ← lintegral_add_compl (fun x ↦ ‖f x‖ₑ) hΩ]
  refine add_le_add ?_ (setLIntegral_congr_fun hΩ.compl fun x hx ↦ ?_).le
  · rw [lintegral_biUnion hu hm hd, lintegral_biUnion hu hm hd]
    refine tsum_le_tsum fun i ↦ ?_
    rw [setLIntegral_congr_fun (hm i i.property) fun x hx ↦ by rw [hin i i.property x hx],
      setLIntegral_const, mul_comm]
    exact measure_mul_enorm_setAverage_le _ _ _
  · rw [hout x fun i hi hxi ↦ hx (mem_biUnion hi hxi)]

end

omit [NormedSpace ℝ E] in
/-- The mean of the extended norm of an integrable function over a set is the `ENNReal.ofReal` of
the mean of its norm. -/
theorem setLAverage_enorm_eq_ofReal_setAverage_norm {μ : Measure α} {s : Set α} {g : α → E}
    (hg : IntegrableOn g s μ) :
    ⨍⁻ x in s, ‖g x‖ₑ ∂μ = ENNReal.ofReal (⨍ x in s, ‖g x‖ ∂μ) := by
  rw [setLAverage_eq, ofReal_setAverage hg.norm (ae_of_all _ fun _ => norm_nonneg _)]
  simp only [ofReal_norm]

omit [NormedSpace ℝ E] in
/-- The `ENNReal.ofReal` of the mean of the norm of a function over a set is at most the mean of
its extended norm. Unlike `TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm`, this needs no
integrability. -/
theorem ofReal_setAverage_norm_le_setLAverage_enorm (μ : Measure α) (g : α → E) (s : Set α) :
    ENNReal.ofReal (⨍ x in s, ‖g x‖ ∂μ) ≤ ⨍⁻ x in s, ‖g x‖ₑ ∂μ := by
  simpa only [Real.eNorm_of_nonneg (average_nonneg fun _ ↦ norm_nonneg _), eNorm_norm] using
    enorm_setAverage_le_setLAverage μ (fun x ↦ ‖g x‖) s

omit [NormedSpace ℝ E] in
/-- The `ENNReal.ofReal` of the mean of `‖h‖ ^ k` over a set, for `k ≥ 0` and `‖h‖ ^ k`
integrable there, is the mean of `‖h‖ₑ ^ k`. -/
theorem ofReal_setAverage_norm_rpow {μ : Measure α} {s : Set α} {h : α → E} {k : ℝ} (hk : 0 ≤ k)
    (hi : IntegrableOn (fun x => ‖h x‖ ^ k) s μ) :
    ENNReal.ofReal (⨍ x in s, ‖h x‖ ^ k ∂μ) = ⨍⁻ x in s, ‖h x‖ₑ ^ k ∂μ := by
  rw [ofReal_setAverage hi (ae_of_all _ fun x => by positivity), setLAverage_eq]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hk, ofReal_norm]

end ENorm

section Mono

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The average of integrable real functions is monotone: if `f ≤ g` almost everywhere, then
`⨍ f ≤ ⨍ g`. This is the Bochner companion of `MeasureTheory.laverage_mono_ae`; applied to
`μ.restrict s` it compares averages over a set `s`. -/
theorem average_mono_ae {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : f ≤ᵐ[μ] g) : ⨍ x, f x ∂μ ≤ ⨍ x, g x ∂μ := by
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hf hg h) (inv_nonneg.2 measureReal_nonneg)

/-- A real function continuous, almost everywhere nonnegative and integrable on a set `s` of
finite measure has positive average over `s` once it is positive at a point of `s` adherent to
the interior of `s`, as is every point of an open set. -/
theorem _root_.ContinuousOn.setAverage_pos_of_mem_closure_interior [TopologicalSpace X]
    [μ.IsOpenPosMeasure] {s : Set X} {g : X → ℝ} {y : X} (hg : ContinuousOn g s)
    (hfin : μ s ≠ ⊤) (hi : IntegrableOn g s μ) (hnn : 0 ≤ᵐ[μ.restrict s] g) (hy : y ∈ s)
    (hy' : y ∈ closure (interior s)) (hpos : 0 < g y) : 0 < ⨍ z in s, g z ∂μ := by
  have hint : 0 < ∫ z in s, g z ∂μ := hg.setIntegral_pos_of_mem_closure_interior hi hnn hy hy' hpos
  have hμ : 0 < μ s := (isOpen_interior.measure_pos μ (closure_nonempty_iff.1 ⟨y, hy'⟩)).trans_le
    (measure_mono interior_subset)
  rw [setAverage_eq, smul_eq_mul]
  exact mul_pos (inv_pos.2 (ENNReal.toReal_pos hμ.ne' hfin)) hint

end Mono

section ConstAdd

/-- On a set of positive finite measure, adding a constant to an integrable function adds it to
the average. -/
theorem setAverage_const_add {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure X} {s : Set X} {g : X → E} (c : E)
    (hg : IntegrableOn g s μ) (h₀ : μ s ≠ 0) (hfin : μ s ≠ ∞) :
    ⨍ x in s, (c + g x) ∂μ = c + ⨍ x in s, g x ∂μ := by
  rw [setAverage_fun_add (integrableOn_const hfin) hg, setAverage_const h₀ hfin]

end ConstAdd

section Holder

variable {α F : Type*} [MeasurableSpace α] {mu : Measure α} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : α → F} {p : ℝ≥0∞} {s : Set α}

/-- **Hölder's bound on an average**, in `∫⁻` form: the `q`-th power of the average of `f` over a
set `s` is at most `(μ s)⁻¹` times the integral of `‖f‖ ^ q` over `s`.
The single factor `(μ s)⁻¹` is what survives after the `q`-th power of the normalization
`(μ s)⁻¹` cancels against the `(μ s) ^ (q - 1)` of Hölder's inequality.
No measurability or integrability hypothesis is needed, since a function not integrable on `s`
has average zero. -/
theorem enorm_setAverage_rpow_le {q : ℝ} (hq : 1 ≤ q) :
    ‖⨍ y in s, f y ∂mu‖ₑ ^ q ≤ (mu s)⁻¹ * ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu := by
  have hq0 : (0 : ℝ) < q := one_pos.trans_le hq
  by_cases hs0 : mu s = 0
  · simp [setAverage_eq, measureReal_def, hs0, ENNReal.zero_rpow_of_pos hq0]
  by_cases hs : mu s = ∞
  · simp [setAverage_eq, measureReal_def, hs, ENNReal.zero_rpow_of_pos hq0]
  -- Jensen's inequality for the integral over `s`, normalized by `μ s`.
  have hJ := enorm_integral_rpow_le_measure_univ_rpow_mul (μ := mu.restrict s) f hq
  rw [Measure.restrict_apply_univ] at hJ
  have hnorm : ‖(mu.real s)⁻¹‖ₑ = (mu s)⁻¹ := by
    rw [eNorm_inv (by simp [measureReal_def, ENNReal.toReal_eq_zero_iff, hs0, hs]),
      Real.eNorm_of_nonneg measureReal_nonneg, measureReal_def, ENNReal.ofReal_toReal hs]
  have hexp : -q + (q - 1) = (-1 : ℝ) := by ring
  calc ‖⨍ y in s, f y ∂mu‖ₑ ^ q
      = (mu s)⁻¹ ^ q * ‖∫ y in s, f y ∂mu‖ₑ ^ q := by
        rw [setAverage_eq, eNorm_smul, hnorm, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    _ ≤ (mu s)⁻¹ ^ q * (mu s ^ (q - 1) * ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu) := mul_le_mul' le_rfl hJ
    _ = (mu s)⁻¹ * ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu := by
        rw [← mul_assoc, ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ hs0 hs,
          hexp, ENNReal.rpow_neg_one]

/-- **Hölder's bound on an average**, in measure form: for `q ≥ 1`,
`μ s * ‖⨍_s f‖ₑ ^ q ≤ ∫⁻_s ‖f‖ₑ ^ q`, that is, the measure of a set `s` times the `q`-th power of
the extended norm of the average of `f` over `s` is at most the lower integral of `‖f‖ₑ ^ q` over
`s`. This is the `q`-th power version of `measure_mul_enorm_setAverage_le`. No finiteness,
measurability or integrability hypothesis is needed, since the average is zero on a set of infinite
measure and for a function not integrable on `s`. -/
theorem measure_mul_enorm_setAverage_rpow_le {q : ℝ} (hq : 1 ≤ q) :
    mu s * ‖⨍ y in s, f y ∂mu‖ₑ ^ q ≤ ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu := by
  by_cases hs : mu s = ∞
  · simp [setAverage_eq, measureReal_def, hs, ENNReal.zero_rpow_of_pos (one_pos.trans_le hq)]
  rcases eq_or_ne (mu s) 0 with hs0 | hs0
  · simp [hs0]
  calc mu s * ‖⨍ y in s, f y ∂mu‖ₑ ^ q
      ≤ mu s * ((mu s)⁻¹ * ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu) := by
        gcongr
        exact enorm_setAverage_rpow_le hq
    _ = ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hs0 hs, one_mul]

/-- The extended norm of the average of `f` over a set `s` is at most the essential supremum of
`‖f‖ₑ` on `s`, that is, the `L^∞` seminorm of `f` on `s`:
`‖⨍_s f‖ₑ ≤ eLpNorm f ∞ (μ.restrict s)`. This is the `p = ∞` case of `enorm_setAverage_le`. -/
theorem enorm_setAverage_le_eLpNorm_top :
    ‖⨍ y in s, f y ∂mu‖ₑ ≤ eLpNorm f ∞ (mu.restrict s) :=
  ((enorm_setAverage_le_setLAverage mu f s).trans
    (laverage_le_essSup (μ := mu.restrict s) fun x ↦ ‖f x‖ₑ)).trans eLpNormEssSup_le_eLpNorm_top

/-- **Hölder's bound on an average**: the average of `f` over a set `s` is at most
`μ s ^ (-1/p)` times the `Lᵖ` seminorm of `f` on `s`, for `1 ≤ p ≤ ∞`. At `p = 1` this is the
bound by the average of `‖f‖`, and the volume factor sharpens as `p` grows because a larger
exponent controls the mass of `s` more efficiently; at `p = ∞` the factor is `1` and the bound is
the essential supremum of `‖f‖` on `s`. No measurability or integrability hypothesis
is needed, since a function not integrable on `s` has average zero. -/
theorem enorm_setAverage_le (hp : 1 ≤ p) :
    ‖⨍ y in s, f y ∂mu‖ₑ ≤ mu s ^ (-(p.toReal)⁻¹) * eLpNorm f p (mu.restrict s) := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · simpa using enorm_setAverage_le_eLpNorm_top
  by_cases hf : IntegrableOn f s mu
  swap
  · simp [setAverage_eq, integral_undef hf]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hq0 : (0 : ℝ) < p.toReal := one_pos.trans_le hq
  have hroot := ENNReal.rpow_le_rpow
    (enorm_setAverage_rpow_le (f := f) (mu := mu) (s := s) (q := p.toReal) hq) (inv_pos.mpr hq0).le
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq0.ne', ENNReal.rpow_one] at hroot
  refine hroot.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.inv_rpow, ← ENNReal.rpow_neg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hf.aestronglyMeasurable, one_div]

/-- **The `L^q` norm of an average.** For `1 ≤ p`, the average of `f` over a set `s`, as a constant
function on `s`, has `L^q` seminorm at most `μ s ^ (1/q - 1/p)` times the `Lᵖ` seminorm of `f` on
`s`. Nothing is assumed about `s`: if its measure is `0` or `∞`, the left-hand side is zero. -/
theorem eLpNorm_const_setAverage_le (hp : 1 ≤ p) (q : ℝ≥0∞) :
    eLpNorm (fun _ : α => ⨍ y in s, f y ∂mu) q (mu.restrict s) ≤
      mu s ^ (-p.toReal⁻¹ + 1 / q.toReal) * eLpNorm f p (mu.restrict s) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [eLpNorm_exponent_zero aestronglyMeasurable_const]
    exact zero_le
  rcases eq_or_ne (mu s) 0 with hs0 | hs0
  · simp [Measure.restrict_eq_zero.2 hs0]
  by_cases hs : mu s = ∞
  · simp [setAverage_eq, measureReal_def, hs]
  rw [eLpNorm_const _ hq (by simpa using hs0), Measure.restrict_apply_univ,
    ENNReal.rpow_add _ _ hs0 hs, mul_right_comm]
  gcongr
  exact enorm_setAverage_le hp

end Holder

section LAverage

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- If a function takes values in a closed interval almost everywhere for a finite
nonzero measure, its average belongs to that interval. -/
theorem laverage_mem_Icc
    [IsFiniteMeasure μ] [NeZero μ] {g : X → ℝ≥0∞} {a b : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, g x ∈ Set.Icc a b) : (⨍⁻ x, g x ∂μ) ∈ Set.Icc a b := by
  constructor
  · exact (laverage_const (μ := μ) a).symm.trans_le
      (laverage_mono_ae (h.mono fun _ hx ↦ hx.1))
  · exact (laverage_mono_ae (h.mono fun _ hx ↦ hx.2)).trans_eq (laverage_const (μ := μ) b)

/-- A finite constant factor comes out of the lower average, as it does out of the average
(`MeasureTheory.average_const_mul`). -/
theorem laverage_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (f : X → ℝ≥0∞) :
    ⨍⁻ x, c * f x ∂μ = c * ⨍⁻ x, f x ∂μ := by
  rw [laverage_eq, laverage_eq, lintegral_const_mul' _ _ hc, mul_div_assoc]

/-- A set over which the lower average of `f` exceeds some `t` has positive measure. -/
theorem measure_pos_of_lt_setLAverage {s : Set X} {f : X → ℝ≥0∞} {t : ℝ≥0∞}
    (h : t < ⨍⁻ x in s, f x ∂μ) : 0 < μ s := by
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  rw [setLAverage_eq, setLIntegral_measure_zero _ _ h0, ENNReal.zero_div] at h
  exact ENNReal.not_lt_zero h

/-- A lower bound `t` on the lower average of `f` over `s` gives `t μ(s) ≤ ∫⁻_s f`. -/
theorem mul_measure_le_setLIntegral_of_le_setLAverage {s : Set X} {f : X → ℝ≥0∞} {t : ℝ≥0∞}
    (h : t ≤ ⨍⁻ x in s, f x ∂μ) : t * μ s ≤ ∫⁻ x in s, f x ∂μ :=
  ENNReal.mul_le_of_le_div (by rwa [setLAverage_eq] at h)

/-- A lower bound on the lower average over each of a countable disjoint family of measurable
sets gives the corresponding integral bound on their union. -/
theorem mul_measure_biUnion_le_setLIntegral_of_le_setLAverage {ι : Type*} {u : Set ι}
    {s : ι → Set X} {f : X → ℝ≥0∞} {t : ℝ≥0∞} (hu : u.Countable)
    (hm : ∀ i ∈ u, MeasurableSet (s i)) (hd : u.PairwiseDisjoint s)
    (h : ∀ i ∈ u, t ≤ ⨍⁻ x in s i, f x ∂μ) :
    t * μ (⋃ i ∈ u, s i) ≤ ∫⁻ x in ⋃ i ∈ u, s i, f x ∂μ := by
  rw [measure_biUnion hu hd hm, lintegral_biUnion hu hm hd, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i ↦ mul_measure_le_setLIntegral_of_le_setLAverage (h i i.property)

/-- A constant term comes out of the lower average over a set of finite nonzero measure. -/
theorem setLAverage_add_const {s : Set X} (hs0 : μ s ≠ 0) (hs : μ s ≠ ∞) (f : X → ℝ≥0∞)
    (c : ℝ≥0∞) : ⨍⁻ x in s, (f x + c) ∂μ = ⨍⁻ x in s, f x ∂μ + c := by
  rw [setLAverage_eq, setLAverage_eq, lintegral_add_right _ measurable_const, setLIntegral_const,
    ENNReal.add_div, ENNReal.mul_div_cancel_right hs0 hs]

/-- The lower average of an a.e. positive measurable function over a set of finite nonzero measure
is nonzero. -/
theorem setLAverage_ne_zero_of_ae_pos {s : Set X} {f : X → ℝ≥0∞}
    (hs0 : μ s ≠ 0) (hs : μ s ≠ ∞) (hf : AEMeasurable f (μ.restrict s))
    (hpos : ∀ᵐ x ∂(μ.restrict s), 0 < f x) : ⨍⁻ x in s, f x ∂μ ≠ 0 := by
  rw [setLAverage_eq, ENNReal.div_ne_zero]
  refine ⟨?_, hs⟩
  have hlt := lintegral_strict_mono (Measure.restrict_eq_zero.not.mpr hs0) hf (by simp) hpos
  simpa using hlt.ne'

/-- **Chebyshev's inequality on half of a set.** If the average of `f` over a set `s` of finite
measure is at most `c / 2`, with `0 < c < ∞`, and almost every point of `s` with `f x < c` lies in
`t`, then `t` contains at least half of `s`. Neither `s` nor `t` needs to be measurable. -/
theorem measure_le_two_mul_measure_inter_of_two_mul_setLIntegral_le {s t : Set X} {f : X → ℝ≥0∞}
    {c : ℝ≥0∞} (hs : μ s ≠ ∞) (hf : AEMeasurable f (μ.restrict s)) (hc0 : c ≠ 0) (hc : c ≠ ∞)
    (hint : 2 * ∫⁻ x in s, f x ∂μ ≤ c * μ s) (ht : ∀ᵐ x ∂μ, x ∈ s → f x < c → x ∈ t) :
    μ s ≤ 2 * μ (s ∩ t) := by
  have hbad : 2 * μ (s ∩ {x | c ≤ f x}) ≤ μ s := by
    refine (ENNReal.mul_le_mul_iff_right hc0 hc).1 ?_
    calc c * (2 * μ (s ∩ {x | c ≤ f x})) ≤ 2 * (c * μ.restrict s {x | c ≤ f x}) := by
          rw [mul_left_comm, Set.inter_comm s]
          exact mul_le_mul_right (mul_le_mul_right (Measure.le_restrict_apply _ _) c) 2
      _ ≤ 2 * ∫⁻ x in s, f x ∂μ := by gcongr; exact mul_meas_ge_le_lintegral₀ hf c
      _ ≤ c * μ s := hint
  have hcov : μ s ≤ μ (s ∩ {x | c ≤ f x}) + μ (s ∩ t) := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [ht] with x hx hxs
    exact (le_or_gt c (f x)).imp (fun h ↦ ⟨hxs, h⟩) fun h ↦ ⟨hxs, hx hxs h⟩
  refine (ENNReal.add_le_add_iff_left hs).1 ?_
  calc μ s + μ s ≤ 2 * (μ (s ∩ {x | c ≤ f x}) + μ (s ∩ t)) := by rw [← two_mul]; gcongr
    _ ≤ μ s + 2 * μ (s ∩ t) := by rw [mul_add]; gcongr

/-- The lower average of the extended norm is subadditive. Only the norm of the first summand need
be measurable. -/
theorem laverage_enorm_add_le {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    {g h : X → G} (hg : AEMeasurable (fun x => ‖g x‖ₑ) μ) :
    ⨍⁻ x, ‖(g + h) x‖ₑ ∂μ ≤ ⨍⁻ x, ‖g x‖ₑ ∂μ + ⨍⁻ x, ‖h x‖ₑ ∂μ := by
  rw [laverage_eq, laverage_eq, laverage_eq, ← ENNReal.add_div, ← lintegral_add_left' hg]
  gcongr with x
  exact eNorm_add_le (g x) (h x)

/-- For `0 < p < ∞` and an a.e. strongly measurable `f`, the `p`-th root of the lower average of
`‖f‖ₑ ^ p` is the `Lᵖ` seminorm of `f` for the normalized measure `(μ univ)⁻¹ • μ`. -/
theorem laverage_rpow_enorm_rpow_inv_eq_eLpNorm_smul_measure {F : Type*} [TopologicalSpace F]
    [ENorm F] {f : X → F} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (hf : AEStronglyMeasurable f μ) :
    (⨍⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ p.toReal⁻¹ = eLpNorm f p ((μ Set.univ)⁻¹ • μ) := by
  rw [laverage_eq', eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hf.smul_measure _), one_div]

/-- For `0 < p < ∞`, the `p`-th root of the lower average of `‖f‖ₑ ^ p` is the `Lᵖ` seminorm of
`f` divided by the `p`-th root of the total mass. -/
theorem laverage_rpow_enorm_rpow_inv_eq {F : Type*} [TopologicalSpace F] [ENorm F] {f : X → F}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (hf : AEStronglyMeasurable f μ) :
    (⨍⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ p.toReal⁻¹ = eLpNorm f p μ / μ Set.univ ^ p.toReal⁻¹ := by
  rw [laverage_rpow_enorm_rpow_inv_eq_eLpNorm_smul_measure hp0 hp hf,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hp, smul_eq_mul, one_div, ENNReal.toReal_inv,
    ENNReal.inv_rpow, ENNReal.div_eq_inv_mul]

/-- An estimate `∫_s ‖g‖² ≤ α ∫_t ‖f‖² + β ∫_t ‖G‖²` between Bochner integrals, read as one
between averages in `ℝ≥0∞`, when the measure of `t` is finite and `k` times that of `s`. -/
theorem setLAverage_enorm_sq_le_of_setIntegral_le {V W Y : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup W] [NormedAddCommGroup Y] {g : X → V} {f : X → W} {G : X → Y}
    {s t : Set X} {k : ℝ≥0∞} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hst : μ t = k * μ s)
    (ht : μ t ≠ ∞) (hg : IntegrableOn (fun x => ‖g x‖ ^ 2) s μ)
    (hf : IntegrableOn (fun x => ‖f x‖ ^ 2) t μ) (hG : IntegrableOn (fun x => ‖G x‖ ^ 2) t μ)
    (h : ∫ x in s, ‖g x‖ ^ 2 ∂μ ≤ α * ∫ x in t, ‖f x‖ ^ 2 ∂μ + β * ∫ x in t, ‖G x‖ ^ 2 ∂μ) :
    ⨍⁻ x in s, ‖g x‖ₑ ^ (2 : ℝ) ∂μ ≤
      k * (ENNReal.ofReal α * ⨍⁻ x in t, ‖f x‖ₑ ^ (2 : ℝ) ∂μ +
        ENNReal.ofReal β * ⨍⁻ x in t, ‖G x‖ₑ ^ (2 : ℝ) ∂μ) := by
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← MeasureTheory.ofReal_setIntegral_norm_sq_eq hg]
  calc ENNReal.ofReal (∫ x in s, ‖g x‖ ^ 2 ∂μ)
      ≤ ENNReal.ofReal (α * ∫ x in t, ‖f x‖ ^ 2 ∂μ + β * ∫ x in t, ‖G x‖ ^ 2 ∂μ) :=
        ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal α * ENNReal.ofReal (∫ x in t, ‖f x‖ ^ 2 ∂μ)
          + ENNReal.ofReal β * ENNReal.ofReal (∫ x in t, ‖G x‖ ^ 2 ∂μ) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hα,
          ENNReal.ofReal_mul hβ]
    _ = ENNReal.ofReal α * (μ t * ⨍⁻ x in t, ‖f x‖ₑ ^ (2 : ℝ) ∂μ)
          + ENNReal.ofReal β * (μ t * ⨍⁻ x in t, ‖G x‖ₑ ^ (2 : ℝ) ∂μ) := by
        rw [MeasureTheory.ofReal_setIntegral_norm_sq_eq hf,
          MeasureTheory.ofReal_setIntegral_norm_sq_eq hG, measure_mul_setLAverage _ ht,
          measure_mul_setLAverage _ ht]
    _ = _ := by
        rw [hst]
        ring

/-- A factor `1 / λ²` in front of the average of `f²` moves inside it as `(f / λ)²`. -/
theorem ofReal_div_sq_mul_setLAverage_eq {S : Set X} (f : X → ℝ≥0∞) {lam : ℝ} (hlam : 0 < lam)
    (c : ℝ) :
    ENNReal.ofReal (c / lam ^ 2) * ⨍⁻ x in S, f x ^ (2 : ℝ) ∂μ =
      ENNReal.ofReal c * ⨍⁻ x in S, (f x / ENNReal.ofReal lam) ^ (2 : ℝ) ∂μ := by
  rw [← laverage_const_mul ENNReal.ofReal_ne_top, ← laverage_const_mul ENNReal.ofReal_ne_top]
  congr 1
  funext x
  rw [ENNReal.div_rpow_of_nonneg _ _ zero_le_two, ENNReal.ofReal_rpow_of_pos hlam, Real.rpow_two,
    ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- For `c ≠ 0` and `p ≥ 0`, the average of `(f / c) ^ p` over `S` is finite when the integral of
`f ^ p` over `S` is. -/
theorem setLAverage_div_rpow_lt_top {S : Set X} {f : X → ℝ≥0∞} {c : ℝ≥0∞} {p : ℝ} (hc : c ≠ 0)
    (hp : 0 ≤ p) (hf : ∫⁻ x in S, f x ^ p ∂μ ≠ ∞) :
    ⨍⁻ x in S, (f x / c) ^ p ∂μ < ∞ := by
  have hcp : c⁻¹ ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp (ENNReal.inv_ne_top.2 hc)
  refine setLAverage_lt_top ?_
  simp only [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hp]
  rw [lintegral_mul_const' _ _ hcp]
  exact ENNReal.mul_ne_top hf hcp

end LAverage

section Jensen

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Jensen's inequality for the average of a nonnegative function**: for `r ≥ 1`, the `r`-th
power of the average of `u` is at most the average of `u ^ r`. No finiteness is assumed: if the
measure is zero or infinite, both averages vanish. -/
theorem rpow_laverage_le_laverage_rpow {u : X → ℝ≥0∞} {r : ℝ}
    (hr : 1 ≤ r) : (⨍⁻ x, u x ∂μ) ^ r ≤ ⨍⁻ x, u x ^ r ∂μ := by
  have hr0 : 0 < r := one_pos.trans_le hr
  rw [laverage_eq, laverage_eq]
  rcases eq_or_ne (μ Set.univ) 0 with h0 | h0
  · rw [Measure.measure_univ_eq_zero.1 h0]
    simp [ENNReal.zero_rpow_of_pos hr0]
  rcases eq_or_ne (μ Set.univ) ∞ with htop | htop
  · simp [htop, ENNReal.zero_rpow_of_pos hr0]
  have key := rpow_lintegral_le_measure_univ_rpow_mul (μ := μ) (u := u) hr
  have hpow0 : μ Set.univ ^ r ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) htop).ne'
  have hpowtop : μ Set.univ ^ r ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr0.le htop
  rw [ENNReal.div_rpow_of_nonneg _ _ hr0.le, ENNReal.div_le_iff hpow0 hpowtop]
  calc (∫⁻ x, u x ∂μ) ^ r ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, u x ^ r ∂μ := key
    _ = (∫⁻ x, u x ^ r ∂μ) / μ Set.univ * μ Set.univ ^ r := by
      rw [ENNReal.rpow_sub _ _ h0 htop, ENNReal.rpow_one, ENNReal.div_eq_inv_mul,
        ENNReal.div_eq_inv_mul]
      ring

/-- **Jensen's inequality for the square of a mean, in `ℝ≥0∞`.** If `‖h‖²` is integrable on `s`,
the square of the mean of `‖h‖ₑ` over `s` is at most the mean of `‖h‖²`. No finiteness of the
measure of `s` is assumed. -/
theorem sq_setLAverage_enorm_le_ofReal_setAverage_norm_sq {E : Type*} [NormedAddCommGroup E]
    {s : Set X} {h : X → E} (hi : IntegrableOn (fun x => ‖h x‖ ^ 2) s μ) :
    (⨍⁻ x in s, ‖h x‖ₑ ∂μ) ^ 2 ≤ ENNReal.ofReal (⨍ x in s, ‖h x‖ ^ 2 ∂μ) := by
  have h2 := ofReal_setAverage_norm_rpow zero_le_two (by simpa only [Real.rpow_two] using hi)
  simp only [Real.rpow_two, ENNReal.rpow_two] at h2
  rw [h2]
  simpa only [ENNReal.rpow_two] using
    rpow_laverage_le_laverage_rpow (μ := μ.restrict s) (u := fun x => ‖h x‖ₑ) one_le_two

/-- **Jensen's inequality for the square of a mean.** The square of the mean of `‖g‖` over `s` is
at most the mean of `‖g‖²`. If `μ s` is `0` or `∞`, both averages are `0`. -/
theorem sq_setAverage_norm_le_setAverage_norm_sq {E : Type*} [NormedAddCommGroup E]
    {s : Set X} {g : X → E} (hg2 : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) s μ) :
    (⨍ x in s, ‖g x‖ ∂μ) ^ 2 ≤ ⨍ x in s, ‖g x‖ ^ 2 ∂μ := by
  have h1 := pow_le_pow_left (enorm_setAverage_le_setLAverage μ (fun x ↦ ‖g x‖) s) 2
  simp only [eNorm_norm] at h1
  have h := h1.trans (sq_setLAverage_enorm_le_ofReal_setAverage_norm_sq hg2)
  have ha : 0 ≤ ⨍ x in s, ‖g x‖ ∂μ := average_nonneg fun _ ↦ norm_nonneg _
  simp only [Real.eNorm_of_nonneg ha, ← ENNReal.ofReal_pow ha] at h
  exact (ENNReal.ofReal_le_ofReal_iff (average_nonneg fun _ ↦ by positivity)).1 h

/-- The measure of a set `s` of finite measure times the squared norm of the average of `f` over
`s` is at most `∫_s ‖f‖²`. This is the real-valued form of `enorm_setAverage_rpow_le` at
exponent `2`. -/
theorem measureReal_mul_sq_norm_setAverage_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set X} {f : X → F} (hs : μ s ≠ ⊤) (hf : MemLp f 2 (μ.restrict s)) :
    μ.real s * ‖⨍ y in s, f y ∂μ‖ ^ 2 ≤ ∫ x in s, ‖f x‖ ^ 2 ∂μ := by
  have hf2 : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) s μ := by
    simpa only [sub_zero] using hf.integrableOn_norm_sub_sq_of_subset subset_rfl hs 0
  have h := (enorm_setAverage_rpow_le (f := f) (mu := μ) (s := s) one_le_two).trans_eq <| by
    rw [← ENNReal.div_eq_inv_mul, ← setLAverage_eq,
      ← ofReal_setAverage_norm_rpow zero_le_two (by simpa only [Real.rpow_two] using hf2)]
  simp only [Real.rpow_two, ENNReal.rpow_two] at h
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (average_nonneg fun _ ↦ by positivity)] at h
  calc μ.real s * ‖⨍ y in s, f y ∂μ‖ ^ 2
      ≤ μ.real s * ⨍ x in s, ‖f x‖ ^ 2 ∂μ := by gcongr
    _ ≤ ∫ x in s, ‖f x‖ ^ 2 ∂μ := by
        rcases eq_or_ne (μ s) 0 with h0 | h0
        · simp [Measure.real, h0]
        · rw [measureReal_def, setAverage_eq, smul_eq_mul, measureReal_def, ← mul_assoc,
            mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨h0, hs⟩), one_mul]

end Jensen

section VanishingProportion

open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **The mean of `‖f‖²` is controlled by the mean oscillation when `f` vanishes on a fixed
proportion of the set.** If `f` vanishes almost everywhere on a subset `S` of `s` with
`θ μ(s) ≤ μ(S)`, `θ > 0`, then for every constant `c`

`⨍_s ‖f‖² ≤ 2 (1 + θ⁻¹) ⨍_s ‖f - c‖²`.

Taking for `c` the mean of `f` turns a Poincaré inequality for `f - c` into one for `f` itself,
as for a Sobolev function vanishing on a part of a ball outside the domain. -/
theorem setLAverage_enorm_sq_le_of_ae_eq_zero {E : Type*} [NormedAddCommGroup E] {f : X → E}
    {s S : Set X} {θ : ℝ≥0} (hθ : θ ≠ 0) (hSs : S ⊆ s) (hS : θ * μ s ≤ μ S)
    (hf : ∀ᵐ x ∂μ.restrict S, f x = 0) (c : E) :
    ⨍⁻ x in s, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ≤
      2 * (1 + (θ : ℝ≥0∞)⁻¹) * ⨍⁻ x in s, ‖f x - c‖ₑ ^ (2 : ℝ) ∂μ := by
  -- If `μ s` is `0` or `∞`, the left side vanishes.
  rcases eq_or_ne (μ s) 0 with hs0 | hs0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hs0, ENNReal.zero_div]
    exact zero_le
  rcases eq_or_ne (μ s) ∞ with hst | hst
  · rw [setLAverage_eq, hst, ENNReal.div_top]
    exact zero_le
  set D := ⨍⁻ x in s, ‖f x - c‖ₑ ^ (2 : ℝ) ∂μ
  -- On `S` the deviation from `c` is `‖c‖`, so `θ ‖c‖² ≤ ⨍_s ‖f - c‖²`.
  have hc : ‖c‖ₑ ^ (2 : ℝ) ≤ (θ : ℝ≥0∞)⁻¹ * D := by
    have hS' : ‖c‖ₑ ^ (2 : ℝ) * μ S ≤ D * μ s := by
      calc ‖c‖ₑ ^ (2 : ℝ) * μ S = ∫⁻ x in S, ‖f x - c‖ₑ ^ (2 : ℝ) ∂μ := by
            rw [← setLIntegral_const]
            exact lintegral_congr_ae (hf.mono fun x hx => by simp [hx])
        _ ≤ ∫⁻ x in s, ‖f x - c‖ₑ ^ (2 : ℝ) ∂μ := lintegral_mono_set hSs
        _ = D * μ s := by rw [mul_comm, measure_mul_setLAverage _ hst]
    have hθc : (θ : ℝ≥0∞) * ‖c‖ₑ ^ (2 : ℝ) ≤ D := by
      rw [← ENNReal.mul_le_mul_iff_left hs0 hst]
      calc (θ : ℝ≥0∞) * ‖c‖ₑ ^ (2 : ℝ) * μ s = ‖c‖ₑ ^ (2 : ℝ) * (θ * μ s) := by ring
        _ ≤ ‖c‖ₑ ^ (2 : ℝ) * μ S := mul_le_mul_right hS _
        _ ≤ D * μ s := hS'
    calc ‖c‖ₑ ^ (2 : ℝ) = (θ : ℝ≥0∞)⁻¹ * (θ * ‖c‖ₑ ^ (2 : ℝ)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hθ) ENNReal.coe_ne_top,
            one_mul]
      _ ≤ _ := by gcongr
  -- Pointwise `‖f‖² ≤ 2 ‖f - c‖² + 2 ‖c‖²`.
  have hpt : ∀ x, ‖f x‖ₑ ^ (2 : ℝ) ≤ 2 * ‖f x - c‖ₑ ^ (2 : ℝ) + 2 * ‖c‖ₑ ^ (2 : ℝ) := fun x => by
    have h1 : ‖f x‖ₑ ≤ ‖f x - c‖ₑ + ‖c‖ₑ := by
      simpa using eNorm_add_le (f x - c) c
    calc ‖f x‖ₑ ^ (2 : ℝ) ≤ (‖f x - c‖ₑ + ‖c‖ₑ) ^ (2 : ℝ) := by gcongr
      _ ≤ 2 * (‖f x - c‖ₑ ^ (2 : ℝ) + ‖c‖ₑ ^ (2 : ℝ)) := by
        simpa only [ENNReal.rpow_two] using ENNReal.add_sq_le _ _
      _ = _ := mul_add _ _ _
  calc ⨍⁻ x in s, ‖f x‖ₑ ^ (2 : ℝ) ∂μ
      ≤ ⨍⁻ x in s, (2 * ‖f x - c‖ₑ ^ (2 : ℝ) + 2 * ‖c‖ₑ ^ (2 : ℝ)) ∂μ :=
        setLAverage_mono_ae s (Filter.Eventually.of_forall hpt)
    _ = 2 * D + 2 * ‖c‖ₑ ^ (2 : ℝ) := by
        rw [setLAverage_add_const hs0 hst, laverage_const_mul ENNReal.ofNat_ne_top]
    _ ≤ 2 * D + 2 * ((θ : ℝ≥0∞)⁻¹ * D) := by gcongr
    _ = 2 * (1 + (θ : ℝ≥0∞)⁻¹) * D := by ring

end VanishingProportion

section Subset

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {f : X → F} {s t : Set X}

/-- The average of a nonnegative function over a subset `s` of `t` is at most `μ t / μ s` times
its average over `t`. -/
theorem setLAverage_le_div_mul_setLAverage_of_subset {g : X → ℝ≥0∞} (hst : s ⊆ t)
    (ht : μ t ≠ ⊤) : ⨍⁻ x in s, g x ∂μ ≤ μ t / μ s * ⨍⁻ x in t, g x ∂μ := by
  rcases eq_or_ne (μ t) 0 with ht0 | ht0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ (measure_mono_null hst ht0),
      ENNReal.zero_div]
    exact zero_le
  have h : μ t / μ s * ((∫⁻ x in t, g x ∂μ) / μ t) = (∫⁻ x in t, g x ∂μ) / μ s := by
    rw [ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.mul_div_cancel ht0 ht,
      ← ENNReal.div_eq_inv_mul]
  rw [setLAverage_eq, setLAverage_eq, h]
  exact ENNReal.div_le_div_right (lintegral_mono_set hst) _

/-- If `s ⊆ t`, `t` has finite measure and `μ t ≤ K μ s`, then for `r ≥ 0` the `r`-th power of
the average of a nonnegative function over `s` is at most `K ^ r` times the `r`-th power of its
average over `t`.
Taking `r = 1 / q` and the integrand `g ^ q`, passing from `s` to `t` costs at most the factor
`K ^ (1 / q)` in a `q`-th power mean. -/
theorem rpow_setLAverage_le_mul_rpow_setLAverage_of_subset {g : X → ℝ≥0∞} {r : ℝ} {K : ℝ≥0∞}
    (hr : 0 ≤ r) (hst : s ⊆ t) (ht : μ t ≠ ⊤) (hK : μ t ≤ K * μ s) :
    (⨍⁻ x in s, g x ∂μ) ^ r ≤ K ^ r * (⨍⁻ x in t, g x ∂μ) ^ r := by
  have havg : ⨍⁻ x in s, g x ∂μ ≤ K * ⨍⁻ x in t, g x ∂μ :=
    (setLAverage_le_div_mul_setLAverage_of_subset hst ht).trans
      (mul_le_mul_left (ENNReal.div_le_of_le_mul hK) _)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hr]
  exact ENNReal.rpow_le_rpow havg hr

/-- The average of `f` over a subset `s` of `t` differs from a constant `c` by at most `μ t / μ s`
times the average of `‖f - c‖ₑ` over `t`. This is the extended-norm form of
`TauCeti.norm_setAverage_sub_le_of_subset`. No integrability is assumed: if `f` is not integrable
on `s`, the right-hand side is infinite. -/
theorem enorm_setAverage_sub_le_of_subset (hst : s ⊆ t) (hs : μ s ≠ 0) (ht : μ t ≠ ⊤)
    (hf : AEStronglyMeasurable f (μ.restrict s)) (c : F) :
    ‖(⨍ x in s, f x ∂μ) - c‖ₑ ≤ μ t / μ s * ⨍⁻ x in t, ‖f x - c‖ₑ ∂μ := by
  have hs' : μ s ≠ ⊤ := ne_top_of_le_ne_top ht (measure_mono hst)
  by_cases hfi : IntegrableOn f s μ
  · calc ‖(⨍ x in s, f x ∂μ) - c‖ₑ = ‖⨍ x in s, (f x - c) ∂μ‖ₑ := by
          rw [setAverage_fun_sub hfi (integrableOn_const hs'), setAverage_const hs hs']
      _ ≤ ⨍⁻ x in s, ‖f x - c‖ₑ ∂μ := enorm_setAverage_le_setLAverage _ _ _
      _ ≤ μ t / μ s * ⨍⁻ x in t, ‖f x - c‖ₑ ∂μ :=
          setLAverage_le_div_mul_setLAverage_of_subset hst ht
  -- If `f` is not integrable on `s`, then `‖f - c‖ₑ` has infinite integral over `s ⊆ t`.
  have htop : ∫⁻ x in t, ‖f x - c‖ₑ ∂μ = ⊤ := by
    refine top_le_iff.1 ((top_le_iff.2 ?_).trans (lintegral_mono_set hst))
    by_contra h
    have hfc : IntegrableOn (fun x => f x - c) s μ :=
      ⟨hf.sub aestronglyMeasurable_const, lt_top_iff_ne_top.2 h⟩
    exact hfi ((hfc.add (integrableOn_const hs')).congr (.of_forall fun x => by simp))
  have hts : μ t / μ s ≠ 0 := by
    rw [Ne, ENNReal.div_eq_zero_iff, not_or]
    exact ⟨fun h => hs (measure_mono_null hst h), hs'⟩
  rw [setLAverage_eq, htop, ENNReal.top_div_of_ne_top ht, ENNReal.mul_top hts]
  exact le_top

omit [CompleteSpace F] in
/-- The average of a function almost everywhere bounded in norm by `C` on `s` is bounded in norm by
`C`. This is the average form of `MeasureTheory.norm_setIntegral_le_of_norm_le_const_ae'`; no
finiteness of `μ s` is needed, since the average over a set of infinite measure is zero. -/
theorem norm_setAverage_le_of_norm_le_const_ae' {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂μ, x ∈ s → ‖f x‖ ≤ C) : ‖⨍ x in s, f x ∂μ‖ ≤ C := by
  rw [setAverage_eq, norm_smul, norm_inv, Real.norm_of_nonneg measureReal_nonneg]
  rcases eq_or_ne (μ.real s) 0 with h0 | h0
  · simpa [h0] using hC
  calc (μ.real s)⁻¹ * ‖∫ x in s, f x ∂μ‖ ≤ (μ.real s)⁻¹ * (C * μ.real s) := by
        gcongr
        exact norm_setIntegral_le_of_norm_le_const_ae'
          (ENNReal.toReal_ne_zero.1 h0).2.lt_top hf
    _ = C := by field_simp

omit [CompleteSpace F] in
/-- The average of a function bounded in norm by `C` on `s` is bounded in norm by `C`. This is the
average form of `MeasureTheory.norm_setIntegral_le_of_norm_le_const`. -/
theorem norm_setAverage_le_of_norm_le_const {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x ∈ s, ‖f x‖ ≤ C) :
    ‖⨍ x in s, f x ∂μ‖ ≤ C :=
  norm_setAverage_le_of_norm_le_const_ae' hC (Filter.Eventually.of_forall hf)

/-- **A pointwise bound from `L²` and oscillation bounds.** If `f = P` a.e. on a measurable set
`s` of finite positive measure, `‖P z - P y‖ ≤ M` on `s` and `∫_s ‖f‖² ≤ C`, then
`‖P y‖ ≤ M + √(C / μ s)`. -/
theorem norm_le_add_sqrt_of_ae_eq (hs : MeasurableSet s) (hs0 : μ s ≠ 0) (hst : μ s ≠ ⊤)
    {P : X → F} (hf : MemLp f 2 (μ.restrict s)) (hfP : ∀ᵐ z ∂μ.restrict s, f z = P z) {y : X}
    {M C : ℝ} (hPM : ∀ z ∈ s, ‖P z - P y‖ ≤ M)
    (hC : ∫ z in s, ‖f z‖ ^ 2 ∂μ ≤ C) : ‖P y‖ ≤ M + √(C / μ.real s) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hPM _ (nonempty_of_measure_ne_zero hs0).some_mem)
  have hsr : 0 < μ.real s := ENNReal.toReal_pos hs0 hst
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hst
  have hsub := setAverage_sub (hf.integrable (by norm_num)) (integrableOn_const (C := P y) hst)
  simp only [Pi.sub_apply, setAverage_const hs0 hst] at hsub
  have h1 : ‖(⨍ z in s, f z ∂μ) - P y‖ ≤ M := by
    refine hsub ▸ norm_setAverage_le_of_norm_le_const_ae' hM ?_
    filter_upwards [(ae_restrict_iff' hs).1 hfP] with z hz hzs
    simpa only [hz hzs] using hPM z hzs
  have h := measureReal_mul_sq_norm_setAverage_le hst hf
  have h2 : ‖⨍ z in s, f z ∂μ‖ ≤ √(C / μ.real s) := by
    rw [Real.le_sqrt (norm_nonneg _) (div_nonneg ((by positivity : 0 ≤ μ.real s *
      ‖⨍ z in s, f z ∂μ‖ ^ 2).trans (h.trans hC)) hsr.le), le_div_iff₀ hsr]
    linarith
  linarith [norm_le_insert' (P y) (⨍ z in s, f z ∂μ), norm_sub_rev (P y) (⨍ z in s, f z ∂μ)]

/-- On a set of finite positive measure, the average of an almost everywhere strongly measurable
`f` differs from a constant `c` by at most the average of `‖f - c‖ₑ`. No integrability is assumed:
if `f` is not integrable on `s`, the right-hand side is infinite. -/
theorem enorm_setAverage_sub_le_setLAverage (hf : AEStronglyMeasurable f (μ.restrict s))
    (hs : μ s ≠ 0) (hs' : μ s ≠ ⊤) (c : F) :
    ‖(⨍ x in s, f x ∂μ) - c‖ₑ ≤ ⨍⁻ x in s, ‖f x - c‖ₑ ∂μ := by
  simpa [ENNReal.div_self hs hs'] using enorm_setAverage_sub_le_of_subset subset_rfl hs hs' hf c

/-- The average of `f` over a subset `s` of `t` differs from a constant `c` by at most
`μ t / μ s` times the average of `‖f - c‖` over `t`. -/
theorem norm_setAverage_sub_le_of_subset (hst : s ⊆ t) (hs : μ s ≠ 0) (ht : μ t ≠ ⊤)
    (hf : IntegrableOn f t μ) (c : F) :
    ‖(⨍ x in s, f x ∂μ) - c‖ ≤ μ.real t / μ.real s * ⨍ x in t, ‖f x - c‖ ∂μ := by
  have hfc : IntegrableOn (fun x => f x - c) t μ := hf.sub (integrableOn_const ht)
  have hav : (⨍⁻ x in t, ‖f x - c‖ₑ ∂μ).toReal = ⨍ x in t, ‖f x - c‖ ∂μ := by
    simpa using toReal_setLAverage hfc.1.eNorm (ae_of_all _ fun _ => eNorm_ne_top)
  rw [← toReal_eNorm, measureReal_def, measureReal_def, ← ENNReal.toReal_div, ← hav,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.div_ne_top ht hs) (setLAverage_lt_top hfc.2.ne).ne)
    (enorm_setAverage_sub_le_of_subset hst hs ht (hf.mono_set hst).1 c)

/-- Two constants `c` and `d` approximating `g` on average over `s ⊆ t` and over `t` are close:
`‖c - d‖` is at most the average of `‖g - c‖` over `s` plus `μ t / μ s` times the average of
`‖g - d‖` over `t`. Only the real-valued functions `‖g - c‖` and `‖g - d‖` are integrated. -/
theorem norm_sub_le_setAverage_add_div_mul_setAverage_of_subset {E : Type*}
    [SeminormedAddCommGroup E] {g : X → E} {c d : E} (hst : s ⊆ t) (hs : μ s ≠ 0) (ht : μ t ≠ ⊤)
    (hc : IntegrableOn (fun x => ‖g x - c‖) s μ) (hd : IntegrableOn (fun x => ‖g x - d‖) t μ) :
    ‖c - d‖ ≤ ⨍ x in s, ‖g x - c‖ ∂μ + μ.real t / μ.real s * ⨍ x in t, ‖g x - d‖ ∂μ := by
  have hs' : μ s ≠ ⊤ := ne_top_of_le_ne_top ht (measure_mono hst)
  have hs0 : 0 < μ.real s := ENNReal.toReal_pos hs hs'
  have ht0 : μ.real t ≠ 0 := (measureReal_ne_zero_iff ht).2 fun h => hs (measure_mono_null hst h)
  -- Integrate `‖c - d‖ ≤ ‖g - c‖ + ‖g - d‖` over `s`, and enlarge the second integral to `t`.
  have key : μ.real s * ‖c - d‖ ≤ (∫ x in s, ‖g x - c‖ ∂μ) + ∫ x in t, ‖g x - d‖ ∂μ :=
    calc μ.real s * ‖c - d‖ = ∫ _ in s, ‖c - d‖ ∂μ := by simp
      _ ≤ ∫ x in s, (‖g x - c‖ + ‖g x - d‖) ∂μ :=
          setIntegral_mono (integrableOn_const hs') (hc.add (hd.mono_set hst)) fun x => by
            rw [← norm_neg (g x - c), neg_sub]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = (∫ x in s, ‖g x - c‖ ∂μ) + ∫ x in s, ‖g x - d‖ ∂μ := integral_add hc (hd.mono_set hst)
      _ ≤ _ := add_le_add_right (setIntegral_mono_set hd (.of_forall fun _ => norm_nonneg _)
          (.of_forall hst)) _
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
    show μ.real t / μ.real s * ((μ.real t)⁻¹ * ∫ x in t, ‖g x - d‖ ∂μ) =
      (μ.real s)⁻¹ * ∫ x in t, ‖g x - d‖ ∂μ by field_simp, ← mul_add, le_inv_mul_iff₀ hs0]
  exact key

end Subset

section LargeValue

/-- **Large energy on a small set forces a large density.** If a set `S` of measure less than
`δ / c`, with `c > 0`, carries energy `∫_S f ≥ δ`, then `f` exceeds `c` at some point of `S`. No
integrability, measurability or sign condition on `f` is needed. -/
theorem exists_lt_of_measure_lt_of_le_setIntegral {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ} {S : Set α} {δ c : ℝ} (hc : 0 < c)
    (hS : ν S < ENNReal.ofReal (δ / c)) (hδS : δ ≤ ∫ y in S, f y ∂ν) : ∃ y ∈ S, c < f y := by
  have hδ : 0 < δ := (div_pos_iff_of_pos_right hc).1 (ENNReal.ofReal_pos.1 (pos_of_gt hS))
  have hint : IntegrableOn f S ν := by
    by_contra h
    rw [integral_undef h] at hδS
    linarith
  have hν0 : ν S ≠ 0 := fun h ↦ by
    rw [setIntegral_measure_zero _ h] at hδS
    linarith
  have hνS : ν S ≠ ⊤ := (hS.trans ENNReal.ofReal_lt_top).ne
  obtain ⟨y, hy, hle⟩ := exists_setAverage_le hν0 hνS hint
  have hpos : 0 < ν.real S := ENNReal.toReal_pos hν0 hνS
  have hlt : ν.real S * c < δ := by
    rw [← lt_div_iff₀ hc]
    exact ENNReal.toReal_lt_of_lt_ofReal hS
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div] at hle
  refine ⟨y, hy, lt_of_lt_of_le ?_ hle⟩
  rw [lt_div_iff₀ hpos]
  linarith

end LargeValue

section ContinuousLinearMap

variable {X 𝕜 E F : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- Applying an average of continuous linear maps to a vector is the average of the
applications. -/
theorem _root_.ContinuousLinearMap.average_apply {H : X → E →L[𝕜] F} (hH : Integrable H μ)
    (v : E) : (⨍ y, H y ∂μ) v = ⨍ y, H y v ∂μ := by
  rw [average_eq, average_eq, smul_apply, ContinuousLinearMap.integral_apply hH]

end ContinuousLinearMap

section Product

/-- If two almost everywhere nonnegative functions on `B` have a product of integrals at most
`C μ(B)²`, then the product of their averages over `B` is at most `C`. A function which is not
almost everywhere strongly measurable on `B` has average zero. -/
theorem setAverage_mul_setAverage_le_of_setLIntegral_mul_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {B : Set α} {f₁ f₂ : α → ℝ} {C : NNReal}
    (h₁ : ∀ᵐ x ∂μ.restrict B, 0 ≤ f₁ x) (h₂ : ∀ᵐ x ∂μ.restrict B, 0 ≤ f₂ x)
    (h : (∫⁻ x in B, ENNReal.ofReal (f₁ x) ∂μ) * ∫⁻ x in B, ENNReal.ofReal (f₂ x) ∂μ ≤
      C * μ B ^ 2) :
    (⨍ x in B, f₁ x ∂μ) * (⨍ x in B, f₂ x ∂μ) ≤ C := by
  have havg {f : α → ℝ} (hf : ∀ᵐ x ∂μ.restrict B, 0 ≤ f x)
      (hm : AEStronglyMeasurable f (μ.restrict B)) :
      ⨍ x in B, f x ∂μ = (μ.real B)⁻¹ * (∫⁻ x in B, ENNReal.ofReal (f x) ∂μ).toReal := by
    rw [setAverage_eq, smul_eq_mul, integral_eq_lintegral_of_nonneg_ae hf hm]
  have hzero {f : α → ℝ} (hm : ¬AEStronglyMeasurable f (μ.restrict B)) : ⨍ x in B, f x ∂μ = 0 := by
    rw [setAverage_eq, integral_non_aestronglyMeasurable hm, smul_zero]
  by_cases hm₁ : AEStronglyMeasurable f₁ (μ.restrict B)
  swap
  · rw [hzero hm₁, zero_mul]
    exact C.coe_nonneg
  by_cases hm₂ : AEStronglyMeasurable f₂ (μ.restrict B)
  swap
  · rw [hzero hm₂, mul_zero]
    exact C.coe_nonneg
  by_cases hB : μ B = 0 ∨ μ B = ⊤
  · have hB0 : μ.real B = 0 := by
      rcases hB with hB | hB <;> simp [measureReal_def, hB]
    rw [havg h₁ hm₁, havg h₂ hm₂, hB0]
    simp
  have hB0 : μ B ≠ 0 := fun h0 => hB (Or.inl h0)
  have hBt : μ B ≠ ⊤ := fun ht => hB (Or.inr ht)
  have hBpos : 0 < μ.real B := ENNReal.toReal_pos hB0 hBt
  rw [havg h₁ hm₁, havg h₂ hm₂]
  calc (μ.real B)⁻¹ * (∫⁻ x in B, ENNReal.ofReal (f₁ x) ∂μ).toReal *
        ((μ.real B)⁻¹ * (∫⁻ x in B, ENNReal.ofReal (f₂ x) ∂μ).toReal)
      = (μ.real B)⁻¹ ^ 2 * ((∫⁻ x in B, ENNReal.ofReal (f₁ x) ∂μ) *
          ∫⁻ x in B, ENNReal.ofReal (f₂ x) ∂μ).toReal := by
        rw [ENNReal.toReal_mul]
        ring
    _ ≤ (μ.real B)⁻¹ ^ 2 * ((C : ℝ≥0∞) * μ B ^ 2).toReal := by
        gcongr
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top hBt)
    _ = C := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, ← measureReal_def]
        field_simp

end Product

section Approximation

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {u : X → F}

/-- The deviation of `u` from its mean over `T` on `A ⊆ U` is at most that of an approximation
`v`, plus `(1 + μ(U) / μ(T))` times the `L¹(U)` distance from `v` to `u`, for `u` and `v`
integrable on `U`. -/
theorem setLIntegral_enorm_sub_setAverage_le_add_of_integrableOn {U T A : Set X}
    (huU : IntegrableOn u U μ) {v : X → F} (hvU : IntegrableOn v U μ) (hT : T ⊆ U) (hA : A ⊆ U) :
    ∫⁻ x in A, ‖u x - ⨍ y in T, u y ∂μ‖ₑ ∂μ ≤
      (∫⁻ x in U, ‖v x - u x‖ₑ ∂μ) +
        μ U / μ T * ∫⁻ x in U, ‖v x - u x‖ₑ ∂μ +
        ∫⁻ x in A, ‖v x - ⨍ y in T, v y ∂μ‖ₑ ∂μ := by
  set e := ∫⁻ x in U, ‖v x - u x‖ₑ ∂μ
  -- The means over `T` differ by at most `e / μ(T)`.
  have hab : ‖(⨍ y in T, v y ∂μ) - ⨍ y in T, u y ∂μ‖ₑ ≤ e / μ T := by
    rw [← setAverage_fun_sub (hvU.mono_set hT) (huU.mono_set hT)]
    refine (enorm_setAverage_le_setLAverage μ _ T).trans ?_
    rw [setLAverage_eq]
    gcongr
    exact lintegral_mono_set hT
  -- The triangle inequality through `v` and its mean.
  have hdist : AEMeasurable (fun x => ‖v x - u x‖ₑ) (μ.restrict A) :=
    ((hvU.aestronglyMeasurable.sub huU.aestronglyMeasurable).eNorm.mono_measure
      (Measure.restrict_mono hA le_rfl))
  calc ∫⁻ x in A, ‖u x - ⨍ y in T, u y ∂μ‖ₑ ∂μ
      ≤ ∫⁻ x in A, (‖v x - u x‖ₑ + ‖v x - ⨍ y in T, v y ∂μ‖ₑ +
          ‖(⨍ y in T, v y ∂μ) - ⨍ y in T, u y ∂μ‖ₑ) ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [← eNorm_neg (v x - u x)]
        refine le_of_eq_of_le ?_
          ((eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _))
        congr 1
        abel
    _ = ∫⁻ x in A, ‖v x - u x‖ₑ ∂μ + ∫⁻ x in A, ‖v x - ⨍ y in T, v y ∂μ‖ₑ ∂μ +
          ‖(⨍ y in T, v y ∂μ) - ⨍ y in T, u y ∂μ‖ₑ * μ A := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left' hdist,
          setLIntegral_const]
    _ ≤ e + ∫⁻ x in A, ‖v x - ⨍ y in T, v y ∂μ‖ₑ ∂μ + e / μ T * μ U := by
        gcongr
        exact lintegral_mono_set hA
    _ = e + μ U / μ T * e + ∫⁻ x in A, ‖v x - ⨍ y in T, v y ∂μ‖ₑ ∂μ := by
        simp only [div_eq_mul_inv]
        ring

end Approximation

section Subsingleton

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {u : X → F} {S : Set X}

/-- On a subsingleton domain a function is constant, so its deviation from its mean over any set
`S` of finite positive measure vanishes. -/
theorem enorm_sub_setAverage_eq_zero_of_subsingleton [Subsingleton X] (x : X)
    (hS₀ : μ S ≠ 0) (hS_top : μ S ≠ ∞) : ‖u x - ⨍ y in S, u y ∂μ‖ₑ = 0 := by
  have hu : u = fun _ => u x := funext fun y => congrArg u (Subsingleton.elim y x)
  rw [hu, setAverage_const hS₀ hS_top, sub_self, eNorm_zero]

end Subsingleton

end TauCeti

namespace ConvexOn

open MeasureTheory Set Filter Topology

/-- **Jensen's inequality for a monotone function convex on a half-line.** For a finite nonzero
measure `μ`, an almost everywhere `a ≤ g`, and a function `Φ` that is convex and monotone
on `[a, ∞)`, if `g` and `Φ ∘ g` are integrable then `Φ` of the average of `g` is at most the
average of `Φ ∘ g`. -/
theorem map_average_le_of_monotoneOn_Ici {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {a : ℝ} {g : α → ℝ} {Φ : ℝ → ℝ}
    (hΦ : ConvexOn ℝ (Ici a) Φ) (hΦm : MonotoneOn Φ (Ici a)) (hg : ∀ᵐ x ∂μ, a ≤ g x)
    (hgi : Integrable g μ) (hΦi : Integrable (fun x ↦ Φ (g x)) μ) :
    Φ (⨍ x, g x ∂μ) ≤ ⨍ x, Φ (g x) ∂μ :=
  hΦ.map_average_le (hΦ.continuousOn_Ici_of_monotoneOn hΦm) isClosed_Ici hg hgi hΦi

end ConvexOn
