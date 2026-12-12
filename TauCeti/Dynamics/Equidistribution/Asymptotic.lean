/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.Order.SuccPred.Nat

/-!
# Asymptotic equidistribution of sequences

Equidistribution means weak convergence of the existing empirical probabilities.
The measure at index n averages terms zero through n inclusive. Shifting the origin
or changing a finite prefix does not affect the limit.

A continuity set has the expected limiting frequency even when only its interior
and closure are known to be measurable. For open sets of positive mass, the
frequency is eventually bounded away from zero.

Total equidistribution tests every infinite arithmetic progression. For integer
indices the two halves must converge separately to the same law, omitting zero.

## References

* T. Tao, *Higher Order Fourier Analysis*, §1.1.1.
* Tau Ceti roadmap, *Probabilistic and Metric Number Theory*, §§2.1–2.2.
-/

public section

open Set Filter MeasureTheory TauCeti.Probability
open scoped Topology ENNReal

namespace TauCeti

section

/-- A fixed shift of a bounded real sequence preserves its Cesàro limit. -/
private theorem mean_shift_iff {f : ℕ → ℝ} {M L : ℝ} (hf : ∀ i, |f i| ≤ M) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (i + m))
      atTop (𝓝 L) ↔
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f i)
      atTop (𝓝 L) := by
  have hb : Bornology.IsBounded (range f) := (isCompact_Icc (a := -M) (b := M)).isBounded.subset (by
    rintro _ ⟨i, rfl⟩
    exact (abs_le.mp (hf i) : -M ≤ f i ∧ f i ≤ M))
  let A (j n : ℕ) := birkhoffAverage ℝ Nat.succ f (n + 1) j
  have step (j : ℕ) : Tendsto (fun n ↦ A (j + 1) n - A j n) atTop (𝓝 0) :=
    (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hb Nat.succ j).comp
      (tendsto_add_atTop_nat 1)
  have shifts (j : ℕ) : Tendsto (A j) atTop (𝓝 L) ↔ Tendsto (A 0) atTop (𝓝 L) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ih
      · simpa only [sub_sub_cancel, sub_zero] using h.sub (step j)
      · simpa only [sub_add_cancel, zero_add] using (step j).add h
  simpa [A, birkhoffAverage, birkhoffSum, Nat.succ_iterate, smul_eq_mul, Nat.add_comm]
    using shifts m

end

section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {x y : ℕ → X} {μ ν : ProbabilityMeasure X}

/-- Weak convergence of empirical measures to a given probability. -/
def AsympEquidistributed (x : ℕ → X) (μ : ProbabilityMeasure X) : Prop :=
  Tendsto (empiricalMeasure x) atTop (𝓝 μ)

/-- The real bounded continuous test for asymptotic equidistribution. -/
theorem asympEquidistributed_iff_integral_tendsto :
    AsympEquidistributed x μ ↔ ∀ f : BoundedContinuousFunction X ℝ,
      Tendsto (fun n : ℕ ↦ ((↑(n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i))) atTop
        (𝓝 (∫ y, f y ∂(μ : Measure X))) := by
  rw [AsympEquidistributed, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  exact forall_congr' fun f ↦ by
    simp_rw [integral_empiricalMeasure f.continuous.stronglyMeasurable, smul_eq_mul]

/-- The complex bounded continuous test for asymptotic equidistribution. -/
theorem asympEquidistributed_iff_integral_tendsto_complex :
    AsympEquidistributed x μ ↔ ∀ f : BoundedContinuousFunction X ℂ,
      Tendsto (fun n : ℕ ↦ ((↑(n + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i))) atTop
        (𝓝 (∫ y, f y ∂(μ : Measure X))) := by
  rw [AsympEquidistributed, ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  exact forall_congr' fun f ↦ by
    simp_rw [integral_empiricalMeasure f.continuous.stronglyMeasurable, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Dropping a fixed finite prefix preserves and reflects equidistribution. -/
theorem asympEquidistributed_comp_add_iff (m : ℕ) :
    AsympEquidistributed (fun i ↦ x (i + m)) μ ↔ AsympEquidistributed x μ := by
  rw [asympEquidistributed_iff_integral_tendsto, asympEquidistributed_iff_integral_tendsto]
  exact forall_congr' fun f ↦ mean_shift_iff (f := fun i ↦ f (x i)) (M := ‖f‖)
    (fun i ↦ by simpa using f.norm_coe_le_norm (x i)) m

/-- A finite change of the sequence preserves equidistribution. -/
theorem AsympEquidistributed.congr_of_eventuallyEq (hx : AsympEquidistributed x μ)
    (h : x =ᶠ[atTop] y) : AsympEquidistributed y μ := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  have he : (fun i ↦ x (i + m)) = fun i ↦ y (i + m) :=
    funext fun i ↦ hm _ (Nat.le_add_left _ _)
  rw [← asympEquidistributed_comp_add_iff m] at hx ⊢
  rwa [← he]

/-- A constant sequence converges in empirical law to the corresponding point mass. -/
theorem asympEquidistributed_const (p : X) :
    AsympEquidistributed (fun _ ↦ p) (diracProba p) := by
  rw [asympEquidistributed_iff_integral_tendsto]
  intro f
  change Tendsto _ _ (𝓝 (∫ y, f y ∂Measure.dirac p))
  rw [integral_dirac' f p f.continuous.stronglyMeasurable]
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

end

section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] {x : ℕ → X} {μ : ProbabilityMeasure X}

omit [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] in
private theorem frequency_eq_real (x : ℕ → X) {S : Set X} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) (n : ℕ) :
    (((Finset.range (n + 1)).filter fun i ↦ x i ∈ S).card : ℝ) / (n + 1) =
      ((Probability.empiricalMeasure x n : Measure X) S).toReal := by
  rw [Probability.empiricalMeasure_apply_toReal hS]
  simp [Set.indicator_apply, div_eq_inv_mul]

/-- Weak convergence gives convergence of visit frequencies on every continuity set,
including sets which are measurable only after completing the limiting measure. -/
theorem AsympEquidistributed.tendsto_frequency
    (hx : AsympEquidistributed x μ) {E : Set X}
    [DecidablePred (· ∈ E)] (hE : (μ : Measure X) (frontier E) = 0) :
    Tendsto (fun n : ℕ ↦ (((Finset.range (n + 1)).filter fun i ↦ x i ∈ E).card : ℝ) / (n + 1))
      atTop (𝓝 ((μ : Measure X).real E)) := by
  classical
  let F (S : Set X) [DecidablePred (· ∈ S)] (n : ℕ) :=
    (((Finset.range (n + 1)).filter fun i ↦ x i ∈ S).card : ℝ) / (n + 1)
  have hlim (S : Set X) (hm : MeasurableSet S) (hf : (μ : Measure X) (frontier S) = 0)
      (he : (μ : Measure X) S = (μ : Measure X) E) :
      Tendsto (F S) atTop (𝓝 ((μ : Measure X).real E)) := by
    have H := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure X) S)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hx hf)
    change Tendsto (fun n ↦ ((Probability.empiricalMeasure x n : Measure X) S).toReal)
      atTop (𝓝 (((μ : Measure X) S).toReal)) at H
    rw [he] at H
    exact H.congr fun n ↦ (frequency_eq_real x hm n).symm
  have hmono {S T : Set X} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)]
      (hs : S ⊆ T) (n : ℕ) : F S n ≤ F T n := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (show
      (Finset.range (n + 1)).filter (fun i ↦ x i ∈ S) ⊆
        (Finset.range (n + 1)).filter (fun i ↦ x i ∈ T) from fun i hi ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hs (Finset.mem_filter.mp hi).2⟩)
  change Tendsto (F E) _ _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hlim (interior E) isOpen_interior.measurableSet
      (measure_mono_null frontier_interior_subset hE) (measure_interior_of_null_frontier hE))
    (hlim (closure E) isClosed_closure.measurableSet
      (measure_mono_null frontier_closure_subset hE) (measure_closure_of_null_frontier hE))
    (hmono (S := interior E) (T := E) interior_subset)
    (hmono (S := E) (T := closure E) subset_closure)

/-- The frequency in an open set eventually exceeds any nonnegative real threshold
strictly below its limiting mass. -/
theorem AsympEquidistributed.eventually_lt_frequency
    (hx : AsympEquidistributed x μ) {U : Set X}
    [DecidablePred (· ∈ U)] (hU : IsOpen U) {c : ℝ} (hc : 0 ≤ c)
    (hlt : c < (μ : Measure X).real U) :
    ∀ᶠ n : ℕ in atTop, c <
      (((Finset.range (n + 1)).filter fun i ↦ x i ∈ U).card : ℝ) / (n + 1) := by
  have hlow := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hx hU
  have hc' := (ENNReal.ofReal_lt_iff_lt_toReal hc (measure_ne_top (μ : Measure X) U)).mpr hlt
  filter_upwards [eventually_lt_of_lt_liminf (hc'.trans_le hlow)] with n hn
  rw [frequency_eq_real x hU.measurableSet n]
  exact (ENNReal.ofReal_lt_iff_lt_toReal hc (measure_ne_top _ _)).mp hn

end

section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {x y : ℕ → X} {μ ν : ProbabilityMeasure X}

section
variable [HasOuterApproxClosed X]

/-- A sequence has at most one limiting empirical probability. -/
theorem AsympEquidistributed.unique [BorelSpace X]
    (hx : AsympEquidistributed x μ) (hy : AsympEquidistributed x ν) : μ = ν :=
  tendsto_nhds_unique hx hy

/-- The empirical limit of a constant sequence is exactly the corresponding point mass. -/
theorem asympEquidistributed_const_iff [BorelSpace X] {p : X} :
    AsympEquidistributed (fun _ ↦ p) μ ↔ μ = diracProba p :=
  ⟨fun h ↦ h.unique (asympEquidistributed_const p), fun h ↦ h.symm ▸ asympEquidistributed_const p⟩

/-- A limiting law charging every nonempty open set implies density. -/
theorem AsympEquidistributed.denseRange (hx : AsympEquidistributed x μ)
    [(μ : Measure X).IsOpenPosMeasure] : DenseRange x :=
  denseRange_of_tendsto_empiricalMeasure hx

/-- An open set of positive limiting mass has eventually positive lower frequency. -/
theorem AsympEquidistributed.eventually_frequency_ge (hx : AsympEquidistributed x μ)
    {U : Set X} [DecidablePred (· ∈ U)] (hU : IsOpen U) (hp : 0 < (μ : Measure X) U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤
      (((Finset.range (n + 1)).filter fun i ↦ x i ∈ U).card : ℝ) / (n + 1) := by
  have hr := ENNReal.toReal_pos hp.ne' (measure_ne_top (μ : Measure X) U)
  exact ⟨_, half_pos hr, (hx.eventually_lt_frequency hU
    (half_pos hr).le (half_lt_self hr)).mono fun _ h ↦ h.le⟩

end

end

section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {x y : ℕ → X} {μ ν : ProbabilityMeasure X}

/-- Equidistribution along every arithmetic progression of positive step. -/
def TotallyAsympEquidistributed (x : ℕ → X) (μ : ProbabilityMeasure X) : Prop :=
  ∀ q r : ℕ, 0 < q → AsympEquidistributed (fun i ↦ x (q * i + r)) μ

/-- Total equidistribution implies ordinary equidistribution. -/
theorem TotallyAsympEquidistributed.asympEquidistributed
    (hx : TotallyAsympEquidistributed x μ) : AsympEquidistributed x μ := by
  simpa using hx 1 0 one_pos

/-- Restriction to an arithmetic progression preserves total equidistribution. -/
theorem TotallyAsympEquidistributed.comp_affine (hx : TotallyAsympEquidistributed x μ)
    {q : ℕ} (hq : 0 < q) (r : ℕ) :
    TotallyAsympEquidistributed (fun i ↦ x (q * i + r)) μ := by
  intro a b ha
  simpa only [mul_add, mul_assoc, add_assoc] using hx (q * a) (q * b + r) (mul_pos hq ha)

/-- Equidistribution of both halves of an integer sequence, omitting zero. -/
def AsympEquidistributedInt (z : ℤ → X) (μ : ProbabilityMeasure X) : Prop :=
  AsympEquidistributed (fun n : ℕ ↦ z (n + 1)) μ ∧
  AsympEquidistributed (fun n : ℕ ↦ z (-(n + 1:ℤ))) μ

/-- Two-sided equidistribution on every translated progression of positive step. -/
def TotallyAsympEquidistributedInt (z : ℤ → X) (μ : ProbabilityMeasure X) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ r : ℤ, AsympEquidistributedInt (fun i ↦ z (q * i + r)) μ

variable {z : ℤ → X}

/-- An update at zero does not change either half. -/
theorem asympEquidistributedInt_update_zero (p : X) :
    AsympEquidistributedInt (Function.update z 0 p) μ ↔ AsympEquidistributedInt z μ := by
  have hp (i : ℕ) : (i + 1:ℤ) ≠ 0 := by omega
  simp only [AsympEquidistributedInt, Function.update_of_ne (hp _),
    Function.update_of_ne (neg_ne_zero.mpr (hp _))]

/-- The nonnegative subsequence has the same limiting empirical law. -/
theorem AsympEquidistributedInt.natCast (hz : AsympEquidistributedInt z μ) :
    AsympEquidistributed (fun n : ℕ ↦ z n) μ := by
  rw [← asympEquidistributed_comp_add_iff 1]
  simpa using hz.1

/-- Step one and shift zero recover both halves of the original sequence. -/
theorem TotallyAsympEquidistributedInt.asympEquidistributedInt
    (hz : TotallyAsympEquidistributedInt z μ) : AsympEquidistributedInt z μ := by
  simpa using hz 1 one_pos 0

/-- The restriction to natural indices preserves total equidistribution. -/
theorem TotallyAsympEquidistributedInt.totallyAsympEquidistributed_natCast
    (hz : TotallyAsympEquidistributedInt z μ) :
    TotallyAsympEquidistributed (fun n : ℕ ↦ z n) μ := by
  intro q r hq
  simpa using (hz q hq r).natCast

end

end TauCeti
