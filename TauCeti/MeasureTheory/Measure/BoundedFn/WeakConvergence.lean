/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.OuterIntegral.WeakConvergence
public import TauCeti.MeasureTheory.Measure.BoundedFn.Basic

import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Weak convergence in `ℓ^∞(T)` via marginals and equicontinuity

Weak convergence of arbitrary (not necessarily measurable) maps `X i : Ω i → ℓ^∞(T)` to a tight
Borel probability measure is characterized by convergence of all finite-dimensional marginals
together with asymptotic uniform equicontinuity with respect to a totally bounded semimetric `ρ` on
`T` (van der Vaart, Theorem 18.14; van der Vaart–Wellner, Theorems 1.5.4 and 1.5.7).

Every tight Borel measure `L` on `ℓ^∞(T)` is concentrated on the closed separable set
`TauCeti.BoundedFn.uniformContinuousSet ρ` of bounded `ρ`-uniformly continuous functions for some
totally bounded semimetric `ρ` on `T`. Conversely, when finite-dimensional marginals converge and
the sequence is asymptotically uniformly `ρ`-equicontinuous for a totally bounded `ρ`, the
finite-dimensional piecewise-constant approximations form a tight sequence of probability measures
on `ℓ^∞(T)` whose cluster point is a tight weak limit concentrated on `UC(T, ρ)`.

## Main definitions

* `TauCeti.IsAsymptoticallyUniformlyEquicontinuous ρ X l μ`: asymptotic uniform equicontinuity in
  outer probability with respect to `ρ : T → T → ℝ`.
* `TauCeti.BoundedFn.uniformContinuousSet ρ`: the set `UC(T, ρ)` of elements of `ℓ^∞(T)` that are
  uniformly continuous with respect to `ρ`.

## Main results

* `TauCeti.BoundedFn.isClosed_uniformContinuousSet` and
  `TauCeti.BoundedFn.isSeparable_uniformContinuousSet`: `UC(T, ρ)` is closed in `ℓ^∞(T)`, and
  separable whenever `(T, ρ)` is totally bounded.
* `TauCeti.BoundedFn.exists_finset_forall_abs_sub_lt_of_isCompact`: on any compact subset of
  `ℓ^∞(T)`, finitely many coordinates approximate every coordinate simultaneously.
* `TauCeti.BoundedFn.tendsto_measure_closure_modulus_zero`: for a finite measure concentrated on
  `UC(T, ρ)`, the closures of the modulus events `{∃ s t, ρ s t < (k + 1)⁻¹ ∧ ε < |z s - z t|}`
  have measure tending to `0`.
* `TauCeti.tendstoInOuterDistribution_of_marginal_of_equicontinuous`: weak convergence of all
  finite-dimensional marginals together with asymptotic uniform `ρ`-equicontinuity for a totally
  bounded `ρ` yields weak convergence in `ℓ^∞(T)` to a tight Borel probability measure concentrated
  on `UC(T, ρ)`.
* `TauCeti.BoundedFn.exists_semimetric_of_isTightMeasureSet`: every tight Borel measure on
  `ℓ^∞(T)` is concentrated on `UC(T, ρ)` for some totally bounded semimetric `ρ` on `T`.
* `TauCeti.TendstoInOuterDistribution.isAsymptoticallyUniformlyEquicontinuous`: weak convergence to
  a finite measure concentrated on `UC(T, ρ)` implies asymptotic uniform `ρ`-equicontinuity.
* `TauCeti.TendstoInOuterDistribution.exists_semimetric_isAsymptoticallyUniformlyEquicontinuous`:
  converse to the convergence theorem for weak convergence to a tight limit.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §18.2,
  Theorem 18.14, p. 261.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, §1.5, Theorems 1.5.4 and 1.5.7, pp. 34–36.
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

variable {ι T : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- Asymptotic uniform equicontinuity in outer probability with respect to `ρ : T → T → ℝ`: for
every `ε > 0` and `η > 0`, there exists `δ > 0` such that eventually along `l` the outer
probability that `|X i ω s - X i ω t| > ε` for some `s, t` with `ρ s t < δ` is at most `η`. -/
def IsAsymptoticallyUniformlyEquicontinuous (ρ : T → T → ℝ)
    (X : ∀ i, Ω i → BoundedFn T) (l : Filter ι) (μ : ∀ i, Measure (Ω i)) : Prop :=
  ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ᶠ i in l,
    (μ i).real {ω | ∃ s t, ρ s t < δ ∧ ε < |X i ω s - X i ω t|} ≤ η

/-- Unfolding lemma for `TauCeti.IsAsymptoticallyUniformlyEquicontinuous`. -/
theorem isAsymptoticallyUniformlyEquicontinuous_iff {ρ : T → T → ℝ}
    {X : ∀ i, Ω i → BoundedFn T} {l : Filter ι} {μ : ∀ i, Measure (Ω i)} :
    IsAsymptoticallyUniformlyEquicontinuous ρ X l μ ↔
      ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ᶠ i in l,
        (μ i).real {ω | ∃ s t, ρ s t < δ ∧ ε < |X i ω s - X i ω t|} ≤ η :=
  Iff.rfl

/-- Asymptotic uniform equicontinuity transfers to any larger function `ρ₂ ≥ ρ₁`. -/
theorem IsAsymptoticallyUniformlyEquicontinuous.mono {ρ₁ ρ₂ : T → T → ℝ}
    {X : ∀ i, Ω i → BoundedFn T} {l : Filter ι} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsFiniteMeasure (μ i)] (h : IsAsymptoticallyUniformlyEquicontinuous ρ₁ X l μ)
    (hρ : ∀ s t, ρ₁ s t ≤ ρ₂ s t) :
    IsAsymptoticallyUniformlyEquicontinuous ρ₂ X l μ := by
  intro ε hε η hη
  obtain ⟨δ, hδ, hμ⟩ := h ε hε η hη
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hμ] with i hi
  refine (measureReal_mono ?_).trans hi
  rintro ω ⟨s, t, hst, hgt⟩
  exact ⟨s, t, (hρ s t).trans_lt hst, hgt⟩

namespace BoundedFn

/-- The set `UC(T, ρ)` of bounded real functions on `T` that are uniformly continuous with respect
to `ρ : T → T → ℝ`. -/
def uniformContinuousSet (ρ : T → T → ℝ) : Set (BoundedFn T) :=
  {z | ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| < ε}

/-- Membership in `TauCeti.BoundedFn.uniformContinuousSet`. -/
theorem mem_uniformContinuousSet_iff {ρ : T → T → ℝ} {z : BoundedFn T} :
    z ∈ uniformContinuousSet ρ ↔ ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| < ε :=
  Iff.rfl

/-- Equivalent characterization of `TauCeti.BoundedFn.uniformContinuousSet` with non-strict
inequality `|z s - z t| ≤ ε`. -/
theorem mem_uniformContinuousSet_iff_le {ρ : T → T → ℝ} {z : BoundedFn T} :
    z ∈ uniformContinuousSet ρ ↔ ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε := by
  refine ⟨fun h ε hε ↦ (h ε hε).imp fun _ ⟨hδ, hst⟩ ↦ ⟨hδ, fun s t h ↦ (hst s t h).le⟩,
    fun h ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hst⟩ := h (ε / 2) (half_pos hε)
  exact ⟨δ, hδ, fun s t h ↦ (hst s t h).trans_lt (half_lt_self hε)⟩

/-- `0` belongs to `UC(T, ρ)` for every `ρ`. -/
@[simp]
theorem zero_mem_uniformContinuousSet (ρ : T → T → ℝ) :
    (0 : BoundedFn T) ∈ uniformContinuousSet ρ :=
  fun ε hε ↦ ⟨1, one_pos, fun _ _ _ ↦ by simpa using hε⟩

/-- `UC(T, ρ)` is monotone in `ρ`. -/
theorem uniformContinuousSet_mono {ρ₁ ρ₂ : T → T → ℝ} (hρ : ∀ s t, ρ₁ s t ≤ ρ₂ s t) :
    uniformContinuousSet ρ₁ ⊆ uniformContinuousSet ρ₂ := fun _ hz ε hε ↦
  let ⟨δ, hδ, h⟩ := hz ε hε
  ⟨δ, hδ, fun s t hst ↦ h s t ((hρ s t).trans_lt hst)⟩

/-- On a pseudometric space, `UC(T, dist)` consists of the uniformly continuous bounded
functions. -/
theorem mem_uniformContinuousSet_dist_iff [PseudoMetricSpace T] {z : BoundedFn T} :
    z ∈ uniformContinuousSet (dist : T → T → ℝ) ↔ UniformContinuous (z : T → ℝ) := by
  simp only [mem_uniformContinuousSet_iff, Metric.uniformContinuous_iff, Real.dist_eq]

/-- `UC(T, ρ)` is closed in `ℓ^∞(T)` for every `ρ : T → T → ℝ`. -/
theorem isClosed_uniformContinuousSet (ρ : T → T → ℝ) : IsClosed (uniformContinuousSet ρ) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz ε hε
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 hz (ε / 3) (by positivity)
  rw [dist_eq_norm] at hzw
  obtain ⟨δ, hδ, hst⟩ := hw (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun s t hρ ↦ ?_⟩
  have h1 : |z s - w s| < ε / 3 := (lp.infty_abs_apply_sub_le_norm z w s).trans_lt hzw
  have h2 : |w t - z t| < ε / 3 := by
    rw [abs_sub_comm]
    exact (lp.infty_abs_apply_sub_le_norm z w t).trans_lt hzw
  linarith [abs_sub_le (z s) (w s) (z t), abs_sub_le (w s) (w t) (z t), hst s t hρ]

/-- For a finite Borel measure `L` on `ℓ^∞(T)` concentrated on `UC(T, ρ)` and any `ε > 0`, the
closures of the modulus events `{z | ∃ s t, ρ s t < (k + 1)⁻¹ ∧ ε < |z s - z t|}` have
`L`-measure tending to `0`. -/
theorem tendsto_measure_closure_modulus_zero {L : Measure (BoundedFn T)} [IsFiniteMeasure L]
    {ρ : T → T → ℝ} (hUC : L (uniformContinuousSet ρ)ᶜ = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ L (closure
      {z : BoundedFn T | ∃ s t, ρ s t < ((k : ℝ) + 1)⁻¹ ∧ ε < |z s - z t|})) atTop (𝓝 0) := by
  let F : ℕ → Set (BoundedFn T) := fun k ↦
    closure {z : BoundedFn T | ∃ s t, ρ s t < ((k : ℝ) + 1)⁻¹ ∧ ε < |z s - z t|}
  have hFanti : Antitone F := fun k₁ k₂ hk ↦ closure_mono fun z ⟨s, t, hst, hgt⟩ ↦
    ⟨s, t, hst.trans_le (inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1)), hgt⟩
  have hFinter : (⋂ k, F k) ⊆ (uniformContinuousSet ρ)ᶜ := by
    intro z hz hUCz
    obtain ⟨δ, hδ, hst⟩ := (mem_uniformContinuousSet_iff.1 hUCz) (ε / 2) (half_pos hε)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    rw [one_div] at hk
    obtain ⟨w, ⟨s, t, hρst, hgt⟩, hzw⟩ :=
      Metric.mem_closure_iff.1 (mem_iInter.1 hz k) (ε / 4) (by positivity)
    rw [dist_eq_norm] at hzw
    have h1 : |w s - z s| < ε / 4 := by
      rw [abs_sub_comm]
      exact (lp.infty_abs_apply_sub_le_norm z w s).trans_lt hzw
    have h2 : |z t - w t| < ε / 4 := (lp.infty_abs_apply_sub_le_norm z w t).trans_lt hzw
    linarith [abs_sub_le (w s) (z s) (w t), abs_sub_le (z s) (z t) (w t), hst s t (hρst.trans hk)]
  rw [← measure_mono_null hFinter hUC]
  exact tendsto_measure_iInter_atTop (fun _ ↦ isClosed_closure.measurableSet.nullMeasurableSet)
    hFanti ⟨0, measure_ne_top L _⟩

/-! ### Finite-dimensional piecewise-constant approximations -/

/-- The continuous linear map `EuclideanSpace ℝ (Fin S.card) →L[ℝ] ℓ^∞(T)` sending a vector of
values on `S` to the piecewise-constant function `t ↦ v (S.equivFin (π t))`. -/
private noncomputable def piecewiseCLM (S : Finset T) (π : T → S) :
    EuclideanSpace ℝ (Fin S.card) →L[ℝ] BoundedFn T :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun t ↦ v (S.equivFin (π t)), memℓp_infty ⟨‖v‖, by
        rintro _ ⟨t, rfl⟩
        exact PiLp.norm_apply_le v _⟩⟩
      map_add' := fun _ _ ↦ by ext t; simp
      map_smul' := fun _ _ ↦ by ext t; simp }
    1 fun v ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_le (norm_nonneg v) fun t ↦ ?_
      exact PiLp.norm_apply_le v (S.equivFin (π t))

private theorem piecewiseCLM_apply (S : Finset T) (π : T → S) (v : EuclideanSpace ℝ (Fin S.card))
    (t : T) : piecewiseCLM S π v t = v (S.equivFin (π t)) :=
  (rfl)

/-- The enumeration `Fin S.card → T` associated with a finite set `S : Finset T`. -/
private noncomputable def finsetEnum (S : Finset T) : Fin S.card → T :=
  fun j ↦ (S.equivFin.symm j).val

private theorem piecewiseCLM_marginal_apply (S : Finset T) (π : T → S) (z : BoundedFn T) (t : T) :
    piecewiseCLM S π (marginal (finsetEnum S) z) t = z (π t).val := by
  simp [piecewiseCLM_apply, finsetEnum]

/-- If `z` and its piecewise-constant approximation `t ↦ z (π t)` differ in norm by more than
`ε ≥ 0`, then some coordinate `t` has `|z (π t) - z t| > ε`. -/
private theorem exists_abs_sub_gt_of_lt_norm_sub_piecewise {S : Finset T} {π : T → S}
    {z : BoundedFn T} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ε < ‖z - piecewiseCLM S π (marginal (finsetEnum S) z)‖) :
    ∃ t : T, ε < |z (π t).val - z t| := by
  by_contra! hall
  refine h.not_ge (lp.norm_le_of_forall_le hε fun t ↦ ?_)
  rw [FunLike.coe_sub, Pi.sub_apply, piecewiseCLM_marginal_apply, Real.norm_eq_abs, abs_sub_comm]
  exact hall t

/-- When `(T, ρ)` is totally bounded, `UC(T, ρ)` is separable in `ℓ^∞(T)`. -/
theorem isSeparable_uniformContinuousSet {ρ : T → T → ℝ}
    (htb : ∀ δ > 0, ∃ S : Finset T, ∀ t, ∃ s ∈ S, ρ s t < δ) :
    IsSeparable (uniformContinuousSet ρ) := by
  choose S hS using fun k : ℕ ↦ htb ((k : ℝ) + 1)⁻¹ (by positivity)
  choose π hπS hπρ using fun k t ↦ hS k t
  let π' : ∀ k, T → S k := fun k t ↦ ⟨π k t, hπS k t⟩
  have hsep_union : IsSeparable (⋃ k : ℕ, range (piecewiseCLM (S k) (π' k))) :=
    isSeparable_iUnion.2 fun k ↦ isSeparable_range (piecewiseCLM (S k) (π' k)).continuous
  refine hsep_union.closure.mono fun z hz ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hst⟩ := hz (ε / 2) (half_pos hε)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  rw [one_div] at hk
  refine ⟨piecewiseCLM (S k) (π' k) (marginal (finsetEnum (S k)) z),
    mem_iUnion.2 ⟨k, mem_range_self _⟩, ?_⟩
  rw [dist_eq_norm]
  refine (lp.norm_le_of_forall_le (half_pos hε).le fun t ↦ ?_).trans_lt (half_lt_self hε)
  rw [FunLike.coe_sub, Pi.sub_apply, piecewiseCLM_marginal_apply, Real.norm_eq_abs, abs_sub_comm]
  exact (hst (π k t) t ((hπρ k t).trans hk)).le

end BoundedFn

/-! ### Convergence from marginals and asymptotic uniform equicontinuity -/

/-- If `X i` converges weakly to `L` and is asymptotically uniformly `ρ`-equicontinuous, then `L`
is concentrated on `UC(T, ρ)`. -/
theorem TendstoInOuterDistribution.measure_uniformContinuousSet_compl_eq_zero
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} [l.NeBot]
    {X : ∀ i, Ω i → BoundedFn T} {L : Measure (BoundedFn T)} [IsProbabilityMeasure L]
    {ρ : T → T → ℝ} (h : TendstoInOuterDistribution X l L μ)
    (heq : IsAsymptoticallyUniformlyEquicontinuous ρ X l μ) :
    L (BoundedFn.uniformContinuousSet ρ)ᶜ = 0 := by
  let G : ℕ → ℕ → Set (BoundedFn T) := fun m k ↦
    {z | ∃ s t, ρ s t < ((k : ℝ) + 1)⁻¹ ∧ ((m : ℝ) + 1)⁻¹ < |z s - z t|}
  have hGopen (m k : ℕ) : IsOpen (G m k) := by
    have : G m k = ⋃ (p : {p : T × T // ρ p.1 p.2 < ((k : ℝ) + 1)⁻¹}),
        {z : BoundedFn T | ((m : ℝ) + 1)⁻¹ < |z p.val.1 - z p.val.2|} := by
      ext z; simp [G, Prod.exists]
    rw [this]
    refine isOpen_iUnion fun p ↦ isOpen_lt continuous_const ?_
    exact (((continuous_apply p.val.1).comp lp.uniformContinuous_coe.continuous).sub
      ((continuous_apply p.val.2).comp lp.uniformContinuous_coe.continuous)).abs
  have hGm (m : ℕ) : L (⋂ k, G m k) = 0 := by
    refine nonpos_iff_eq_zero.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    obtain ⟨η, hηpos, hηle⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | htop
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
    obtain ⟨δ, hδ, hμ⟩ := heq ((m : ℝ) + 1)⁻¹ (by positivity) η hηpos
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    rw [one_div] at hk
    refine (measure_mono (iInter_subset _ k)).trans ?_
    refine ((tendstoInOuterDistribution_iff_le_liminf.1 h (G m k) (hGopen m k)).trans ?_).trans
      hηle
    refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨i, hi1, hi2⟩ := (hb.and hμ).exists
    have hinner : 1 - μ i (X i ⁻¹' (G m k)ᶜ) ≤ μ i (X i ⁻¹' G m k) := by
      simpa only [preimage_compl] using (μ i).one_sub_measure_compl_le (X i ⁻¹' G m k)
    calc b ≤ μ i (X i ⁻¹' G m k) := hi1.trans hinner
      _ ≤ μ i {ω | ∃ s t, ρ s t < δ ∧ ((m : ℝ) + 1)⁻¹ < |X i ω s - X i ω t|} :=
        measure_mono fun ω ⟨s, t, hst, hgt⟩ ↦ ⟨s, t, hst.trans hk, hgt⟩
      _ ≤ ENNReal.ofReal η := by rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hi2
  refine measure_mono_null (fun z hz ↦ ?_) (measure_iUnion_null hGm)
  rw [mem_compl_iff, BoundedFn.mem_uniformContinuousSet_iff_le] at hz
  push Not at hz
  obtain ⟨ε, hε, hbad⟩ := hz
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  rw [one_div] at hm
  refine mem_iUnion.2 ⟨m, mem_iInter.2 fun k ↦ ?_⟩
  obtain ⟨s, t, hst, hgt⟩ := hbad ((k : ℝ) + 1)⁻¹ (by positivity)
  exact ⟨s, t, hst, hm.trans hgt⟩

/-- Given two finite nets `(S₁, π₁)` and `(S₂, π₂)` and weak limits `L₁`, `L₂` of their
piecewise-constant approximations of `X`, the marginal hypothesis produces a joint coupling on
`EuclideanSpace ℝ (Fin (S₁ ∪ S₂).card)` whose discrepancy event `{r < ‖g₁ v - g₂ v‖}` is controlled
by the outer probability that `A₁(X i)` and `A₂(X i)` are `r`-apart. -/
private theorem exists_coupling_piecewise_dist_le
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} [l.NeBot]
    {X : ∀ i, Ω i → BoundedFn T}
    (hmarg : ∀ (m : ℕ) (t : Fin m → T), ∃ Lm : Measure (EuclideanSpace ℝ (Fin m)),
      TendstoInOuterDistribution (fun i ω ↦ BoundedFn.marginal t (X i ω)) l Lm μ)
    {S₁ S₂ : Finset T} {π₁ : T → S₁} {π₂ : T → S₂}
    {L₁ L₂ : Measure (BoundedFn T)} [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂]
    (hL₁ : TendstoInOuterDistribution
      (fun i ω ↦ BoundedFn.piecewiseCLM S₁ π₁
        (BoundedFn.marginal (BoundedFn.finsetEnum S₁) (X i ω))) l L₁ μ)
    (hL₂ : TendstoInOuterDistribution
      (fun i ω ↦ BoundedFn.piecewiseCLM S₂ π₂
        (BoundedFn.marginal (BoundedFn.finsetEnum S₂) (X i ω))) l L₂ μ)
    {r c : ℝ}
    (hdist : ∀ᶠ i in l, (μ i).real {ω | r <
      ‖BoundedFn.piecewiseCLM S₁ π₁ (BoundedFn.marginal (BoundedFn.finsetEnum S₁) (X i ω)) -
        BoundedFn.piecewiseCLM S₂ π₂ (BoundedFn.marginal (BoundedFn.finsetEnum S₂) (X i ω))‖} ≤ c) :
    ∃ (m : ℕ) (M : Measure (EuclideanSpace ℝ (Fin m)))
      (g₁ g₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] BoundedFn T),
      IsProbabilityMeasure M ∧ M.map g₁ = L₁ ∧ M.map g₂ = L₂ ∧
      M {v | r < ‖g₁ v - g₂ v‖} ≤ ENNReal.ofReal c := by
  classical
  let S₁₂ : Finset T := S₁ ∪ S₂
  let g₁ := BoundedFn.piecewiseCLM S₁₂ fun t ↦
    ⟨(π₁ t).val, Finset.mem_union_left S₂ (π₁ t).property⟩
  let g₂ := BoundedFn.piecewiseCLM S₁₂ fun t ↦
    ⟨(π₂ t).val, Finset.mem_union_right S₁ (π₂ t).property⟩
  obtain ⟨M, hM⟩ := hmarg S₁₂.card (BoundedFn.finsetEnum S₁₂)
  have hMprob : IsProbabilityMeasure M := hM.isProbabilityMeasure
  have hg₁_eq : (fun i ω ↦ g₁ (BoundedFn.marginal (BoundedFn.finsetEnum S₁₂) (X i ω))) =
      fun i ω ↦ BoundedFn.piecewiseCLM S₁ π₁
        (BoundedFn.marginal (BoundedFn.finsetEnum S₁) (X i ω)) := by
    funext i ω; ext t; dsimp only [g₁]
    rw [BoundedFn.piecewiseCLM_marginal_apply, BoundedFn.piecewiseCLM_marginal_apply]
  have hg₂_eq : (fun i ω ↦ g₂ (BoundedFn.marginal (BoundedFn.finsetEnum S₁₂) (X i ω))) =
      fun i ω ↦ BoundedFn.piecewiseCLM S₂ π₂
        (BoundedFn.marginal (BoundedFn.finsetEnum S₂) (X i ω)) := by
    funext i ω; ext t; dsimp only [g₂]
    rw [BoundedFn.piecewiseCLM_marginal_apply, BoundedFn.piecewiseCLM_marginal_apply]
  refine ⟨S₁₂.card, M, g₁, g₂, hMprob,
    tendstoInOuterDistribution_unique (hg₁_eq ▸ hM.comp g₁.continuous) hL₁,
    tendstoInOuterDistribution_unique (hg₂_eq ▸ hM.comp g₂.continuous) hL₂, ?_⟩
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin S₁₂.card) | r < ‖g₁ v - g₂ v‖} :=
    isOpen_lt continuous_const (g₁.continuous.sub g₂.continuous).norm
  refine (tendstoInOuterDistribution_iff_le_liminf.1 hM _ hopen).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
  obtain ⟨i, hi1, hi2⟩ := (hb.and hdist).exists
  have hinner : 1 - μ i ((fun ω ↦ BoundedFn.marginal (BoundedFn.finsetEnum S₁₂) (X i ω)) ⁻¹'
      {v | r < ‖g₁ v - g₂ v‖}ᶜ) ≤
      μ i ((fun ω ↦ BoundedFn.marginal (BoundedFn.finsetEnum S₁₂) (X i ω)) ⁻¹'
        {v | r < ‖g₁ v - g₂ v‖}) := by
    simpa only [preimage_compl] using (μ i).one_sub_measure_compl_le
      ((fun ω ↦ BoundedFn.marginal (BoundedFn.finsetEnum S₁₂) (X i ω)) ⁻¹'
        {v | r < ‖g₁ v - g₂ v‖})
  refine (hi1.trans hinner).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hi2)
  congr 1; ext ω
  simp only [mem_preimage, mem_ofPred_eq]
  rw [congr_fun (congr_fun hg₁_eq i) ω, congr_fun (congr_fun hg₂_eq i) ω]

/-- Two piecewise-constant approximations whose meshes lie below `δ` are within `r / 2` off the
`(δ, r / 4)` equicontinuity modulus event. -/
private theorem measureReal_piecewise_sub_le {μ : Measure (Ω i)} [IsProbabilityMeasure μ]
    {X : Ω i → BoundedFn T} {ρ : T → T → ℝ} {S₁ S₂ : Finset T} {π₁ : T → S₁} {π₂ : T → S₂}
    {δ r : ℝ} (hr : 0 < r) (h₁ : ∀ t, ρ (π₁ t).val t < δ) (h₂ : ∀ t, ρ (π₂ t).val t < δ) :
    μ.real {ω | r / 2 <
      ‖BoundedFn.piecewiseCLM S₁ π₁ (BoundedFn.marginal (BoundedFn.finsetEnum S₁) (X ω)) -
        BoundedFn.piecewiseCLM S₂ π₂ (BoundedFn.marginal (BoundedFn.finsetEnum S₂) (X ω))‖} ≤
      μ.real {ω | ∃ s t, ρ s t < δ ∧ r / 4 < |X ω s - X ω t|} := by
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [mem_ofPred_eq] at hω ⊢
  have htri : ‖BoundedFn.piecewiseCLM S₁ π₁ (BoundedFn.marginal (BoundedFn.finsetEnum S₁) (X ω)) -
        BoundedFn.piecewiseCLM S₂ π₂ (BoundedFn.marginal (BoundedFn.finsetEnum S₂) (X ω))‖ ≤
      ‖X ω - BoundedFn.piecewiseCLM S₁ π₁
          (BoundedFn.marginal (BoundedFn.finsetEnum S₁) (X ω))‖ +
      ‖X ω - BoundedFn.piecewiseCLM S₂ π₂
          (BoundedFn.marginal (BoundedFn.finsetEnum S₂) (X ω))‖ := by
    rw [norm_sub_rev (X ω)]
    exact norm_sub_le_norm_sub_add_norm_sub _ (X ω) _
  rcases lt_or_ge (r / 4)
      ‖X ω - BoundedFn.piecewiseCLM S₁ π₁ (BoundedFn.marginal (BoundedFn.finsetEnum S₁) (X ω))‖ with
    h | h
  · obtain ⟨t, ht⟩ := BoundedFn.exists_abs_sub_gt_of_lt_norm_sub_piecewise (by positivity) h
    exact ⟨(π₁ t).val, t, h₁ t, ht⟩
  · obtain ⟨t, ht⟩ := BoundedFn.exists_abs_sub_gt_of_lt_norm_sub_piecewise (by positivity)
      (show r / 4 < ‖X ω - BoundedFn.piecewiseCLM S₂ π₂
        (BoundedFn.marginal (BoundedFn.finsetEnum S₂) (X ω))‖ by linarith)
    exact ⟨(π₂ t).val, t, h₂ t, ht⟩

/-- Transferring a finite ball cover from `L₂` to `L₁` across a coupling `M` with discrepancy
event `{r / 2 < ‖g₁ v - g₂ v‖}`. -/
private theorem measure_compl_biUnion_closedBall_le_of_coupling {m : ℕ}
    {M : Measure (EuclideanSpace ℝ (Fin m))}
    {g₁ g₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] BoundedFn T}
    {L₁ L₂ : Measure (BoundedFn T)} (hMg₁ : M.map g₁ = L₁) (hMg₂ : M.map g₂ = L₂)
    {K₀ : Set (BoundedFn T)} (hK₀ : IsCompact K₀) {F₀ : Finset (BoundedFn T)} {r : ℝ}
    (hF₀ : K₀ ⊆ ⋃ x ∈ F₀, Metric.ball x (r / 2)) :
    L₁ (⋃ x ∈ F₀, Metric.closedBall x r)ᶜ ≤ L₂ K₀ᶜ + M {v | r / 2 < ‖g₁ v - g₂ v‖} := by
  have hmeas1 : MeasurableSet (⋃ x ∈ F₀, Metric.closedBall x r)ᶜ :=
    (F₀.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall).measurableSet.compl
  calc L₁ (⋃ x ∈ F₀, Metric.closedBall x r)ᶜ
      = M (g₁ ⁻¹' (⋃ x ∈ F₀, Metric.closedBall x r)ᶜ) := by
          rw [← hMg₁, Measure.map_apply g₁.continuous.measurable hmeas1]
    _ ≤ M (g₂ ⁻¹' K₀ᶜ ∪ {v | r / 2 < ‖g₁ v - g₂ v‖}) := measure_mono fun v hv ↦ by
          by_cases hv2 : g₂ v ∈ K₀
          · right
            obtain ⟨x, hxF, hvx⟩ := mem_iUnion₂.1 (hF₀ hv2)
            have hvx1 : r < dist (g₁ v) x := by
              by_contra! hle
              exact hv (mem_iUnion₂.2 ⟨x, hxF, hle⟩)
            rw [Metric.mem_ball] at hvx
            have hdt := dist_triangle (g₁ v) (g₂ v) x
            rw [dist_eq_norm (g₁ v) (g₂ v)] at hdt
            simp only [mem_ofPred_eq]
            linarith
          · exact Or.inl hv2
    _ ≤ M (g₂ ⁻¹' K₀ᶜ) + M {v | r / 2 < ‖g₁ v - g₂ v‖} := measure_union_le _ _
    _ = L₂ K₀ᶜ + M {v | r / 2 < ‖g₁ v - g₂ v‖} := by
          rw [← hMg₂, Measure.map_apply g₂.continuous.measurable hK₀.isClosed.measurableSet.compl]

/-- For a sequence of piecewise-constant approximations of an asymptotically uniformly
equicontinuous family, for every radius `r > 0` and tolerance `ε > 0` there is a finite set `F`
whose `r`-balls carry mass at least `1 - ε` under every approximation law `L k`. -/
private theorem exists_finset_compl_closedBall_le
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} [l.NeBot]
    {X : ∀ i, Ω i → BoundedFn T} {ρ : T → T → ℝ}
    (hmarg : ∀ (m : ℕ) (t : Fin m → T), ∃ Lm : Measure (EuclideanSpace ℝ (Fin m)),
      TendstoInOuterDistribution (fun i ω ↦ BoundedFn.marginal t (X i ω)) l Lm μ)
    (heq : IsAsymptoticallyUniformlyEquicontinuous ρ X l μ)
    {S : ℕ → Finset T} {π : ∀ k, T → S k}
    (hπρ : ∀ k t, ρ (π k t).val t < ((k : ℝ) + 1)⁻¹)
    {L : ℕ → Measure (BoundedFn T)} [∀ k, IsProbabilityMeasure (L k)]
    (hLtight : ∀ k, IsTightMeasureSet {L k})
    (hL : ∀ k, TendstoInOuterDistribution
      (fun i ω ↦ BoundedFn.piecewiseCLM (S k) (π k)
        (BoundedFn.marginal (BoundedFn.finsetEnum (S k)) (X i ω))) l (L k) μ)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ F : Finset (BoundedFn T), ∀ k,
      L k (⋃ x ∈ F, Metric.closedBall x r)ᶜ ≤ ENNReal.ofReal ε := by
  classical
  have hfin_tight : ∀ n : ℕ, IsTightMeasureSet ((fun k ↦ L k) '' (Finset.range n : Set ℕ)) := by
    intro n
    induction n with
    | zero => exact (hLtight 0).subset (by simp)
    | succ n ih =>
      rw [Finset.range_add_one, Finset.coe_insert, Set.image_insert_eq]
      exact (hLtight n).union ih
  obtain ⟨δ, hδ, hμ⟩ := heq (r / 4) (by positivity) (ε / 2) (half_pos hε)
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hδ
  rw [one_div] at hk₀
  obtain ⟨K₀, hK₀, hLK₀⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (hLtight k₀)
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε))
  obtain ⟨F₀, -, hF₀⟩ := hK₀.elim_nhds_subcover (fun x ↦ Metric.ball x (r / 2))
    (fun x _ ↦ Metric.ball_mem_nhds x (half_pos hr))
  obtain ⟨K₁, hK₁, hLK₁⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (hfin_tight k₀) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  obtain ⟨F₁, -, hF₁⟩ := hK₁.elim_nhds_subcover (fun x ↦ Metric.closedBall x r)
    (fun x _ ↦ Metric.closedBall_mem_nhds x hr)
  refine ⟨F₀ ∪ F₁, fun k ↦ ?_⟩
  by_cases hk : k < k₀
  · refine (measure_mono (compl_subset_compl.2 ?_)).trans (hLK₁ (L k) ⟨k, by simpa using hk, rfl⟩)
    exact hF₁.trans (biUnion_subset_biUnion_left fun x hx ↦ Finset.mem_union_right F₀ hx)
  · push Not at hk
    have hinv_k : ((k : ℝ) + 1)⁻¹ < δ :=
      (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hk₀
    have hdist : ∀ᶠ i in l, (μ i).real {ω | r / 2 <
        ‖BoundedFn.piecewiseCLM (S k) (π k)
            (BoundedFn.marginal (BoundedFn.finsetEnum (S k)) (X i ω)) -
          BoundedFn.piecewiseCLM (S k₀) (π k₀)
            (BoundedFn.marginal (BoundedFn.finsetEnum (S k₀)) (X i ω))‖} ≤ ε / 2 := by
      filter_upwards [hμ] with i hi
      exact (measureReal_piecewise_sub_le hr (fun t ↦ (hπρ k t).trans hinv_k)
        (fun t ↦ (hπρ k₀ t).trans hk₀)).trans hi
    obtain ⟨_, _, _, _, _, hMg₁, hMg₂, hMdist⟩ :=
      exists_coupling_piecewise_dist_le hmarg (hL k) (hL k₀) hdist
    calc L k (⋃ x ∈ F₀ ∪ F₁, Metric.closedBall x r)ᶜ
        ≤ L k (⋃ x ∈ F₀, Metric.closedBall x r)ᶜ :=
          measure_mono (compl_subset_compl.2 (biUnion_subset_biUnion_left fun x hx ↦
            Finset.mem_union_left F₁ hx))
      _ ≤ L k₀ K₀ᶜ + _ := measure_compl_biUnion_closedBall_le_of_coupling hMg₁ hMg₂ hK₀ hF₀
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add (hLK₀ _ rfl) hMdist
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- The sequence of piecewise-constant approximation laws is tight in `ℓ^∞(T)`. -/
private theorem isTightMeasureSet_range_piecewise
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} [l.NeBot]
    {X : ∀ i, Ω i → BoundedFn T} {ρ : T → T → ℝ}
    (hmarg : ∀ (m : ℕ) (t : Fin m → T), ∃ Lm : Measure (EuclideanSpace ℝ (Fin m)),
      TendstoInOuterDistribution (fun i ω ↦ BoundedFn.marginal t (X i ω)) l Lm μ)
    (heq : IsAsymptoticallyUniformlyEquicontinuous ρ X l μ)
    {S : ℕ → Finset T} {π : ∀ k, T → S k}
    (hπρ : ∀ k t, ρ (π k t).val t < ((k : ℝ) + 1)⁻¹)
    {L : ℕ → Measure (BoundedFn T)} [∀ k, IsProbabilityMeasure (L k)]
    (hLtight : ∀ k, IsTightMeasureSet {L k})
    (hL : ∀ k, TendstoInOuterDistribution
      (fun i ω ↦ BoundedFn.piecewiseCLM (S k) (π k)
        (BoundedFn.marginal (BoundedFn.finsetEnum (S k)) (X i ω))) l (L k) μ) :
    IsTightMeasureSet (range L) := by
  refine isTightMeasureSet_of_forall_exists_isCompact_closure (ι := ℕ) fun ε hε ↦ ?_
  have hε' (m : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε m := by
    rcases eq_or_ne (ε m) ⊤ with hm | hm
    · exact ⟨1, one_pos, hm ▸ le_top⟩
    · exact ⟨(ε m).toReal, ENNReal.toReal_pos (hε m).ne' hm, (ENNReal.ofReal_toReal hm).le⟩
  choose δ hδpos hδle using hε'
  choose F hF using fun m : ℕ ↦
    exists_finset_compl_closedBall_le hmarg heq hπρ hLtight hL
      (r := ((m : ℝ) + 1)⁻¹) (by positivity) (hδpos m)
  refine ⟨fun m ↦ (⋃ x ∈ F m, Metric.closedBall x ((m : ℝ) + 1)⁻¹)ᶜ, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩ m
    exact (hF m k).trans (hδle m)
  · have hclosed : IsClosed (⋂ m : ℕ, ⋃ x ∈ F m, Metric.closedBall x ((m : ℝ) + 1)⁻¹) :=
      isClosed_iInter fun m ↦
        (F m).finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
    have hcomp : IsCompact (⋂ m : ℕ, ⋃ x ∈ F m, Metric.closedBall x ((m : ℝ) + 1)⁻¹) := by
      refine isCompact_iff_totallyBounded_isComplete.2 ⟨Metric.totallyBounded_iff.2 fun r hr ↦ ?_,
        hclosed.isComplete⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
      rw [one_div] at hm
      exact ⟨(F m : Set (BoundedFn T)), (F m).finite_toSet,
        (iInter_subset _ m).trans (iUnion₂_mono fun _ _ ↦ Metric.closedBall_subset_ball hm)⟩
    have heqset : (⋃ m : ℕ, (⋃ x ∈ F m, Metric.closedBall x ((m : ℝ) + 1)⁻¹)ᶜ)ᶜ =
        ⋂ m : ℕ, ⋃ x ∈ F m, Metric.closedBall x ((m : ℝ) + 1)⁻¹ := by
      simp [compl_iUnion]
    rw [heqset, hclosed.closure_eq]
    exact hcomp

/-- A cluster point of the piecewise-constant approximation laws is a weak limit of `X i`. -/
private theorem tendstoInOuterDistribution_of_mapClusterPt_piecewise
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
    {X : ∀ i, Ω i → BoundedFn T} {ρ : T → T → ℝ}
    (heq : IsAsymptoticallyUniformlyEquicontinuous ρ X l μ)
    {S : ℕ → Finset T} {π : ∀ k, T → S k}
    (hπρ : ∀ k t, ρ (π k t).val t < ((k : ℝ) + 1)⁻¹)
    {Lp : ℕ → ProbabilityMeasure (BoundedFn T)}
    (hL : ∀ k, TendstoInOuterDistribution
      (fun i ω ↦ BoundedFn.piecewiseCLM (S k) (π k)
        (BoundedFn.marginal (BoundedFn.finsetEnum (S k)) (X i ω))) l (Lp k : Measure _) μ)
    {P : ProbabilityMeasure (BoundedFn T)} (hPcl : MapClusterPt P atTop Lp) :
    TendstoInOuterDistribution X l (P : Measure (BoundedFn T)) μ := by
  refine tendstoInOuterDistribution_iff_forall_lipschitz.2 fun f ⟨Kf, hKf⟩ ↦
    Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set η : ℝ := ε / (6 * (Kf + 2 * ‖f‖ + 1)) with hη_def
  have hη : 0 < η := by positivity
  have hKη : ((Kf : ℝ) + 2 * ‖f‖) * η < ε / 3 := by
    rw [hη_def, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Kf.coe_nonneg, norm_nonneg f]
  obtain ⟨δ, hδ, hμ⟩ := heq (η / 2) (half_pos hη) η hη
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hδ
  rw [one_div] at hk₀
  obtain ⟨k, hk_int, hk_ge⟩ :=
    ((mapClusterPt_iff_frequently.1 hPcl _
      ((ProbabilityMeasure.continuous_integral f).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ (show 0 < ε / 3 by positivity)))).and_eventually
      (eventually_ge_atTop k₀)).exists
  have hinv_k : ((k : ℝ) + 1)⁻¹ < δ :=
    (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk_ge 1)).trans_lt hk₀
  let A (i : ι) (ω : Ω i) : BoundedFn T :=
    BoundedFn.piecewiseCLM (S k) (π k) (BoundedFn.marginal (BoundedFn.finsetEnum (S k)) (X i ω))
  filter_upwards [hμ, (tendstoInOuterDistribution_iff.1 (hL k) f).eventually
    (Metric.ball_mem_nhds _ (show 0 < ε / 3 by positivity))] with i hi hLi
  have hsub : {ω | η ≤ dist (X i ω) (A i ω)} ⊆
      {ω | ∃ s t, ρ s t < δ ∧ η / 2 < |X i ω s - X i ω t|} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, dist_eq_norm] at hω ⊢
    obtain ⟨t, ht⟩ := BoundedFn.exists_abs_sub_gt_of_lt_norm_sub_piecewise (half_pos hη).le
      ((half_lt_self hη).trans_le hω)
    exact ⟨(π k t).val, t, (hπρ k t).trans hinv_k, ht⟩
  have hstep1 : |outerIntegral (μ i) (fun ω ↦ f (X i ω)) -
      outerIntegral (μ i) (fun ω ↦ f (A i ω))| < ε / 3 := by
    refine (abs_outerIntegral_sub_outerIntegral_le_of_lipschitzWith f hKf
      (A i) (X i) hη.le).trans_lt ?_
    have hprob := (measureReal_mono hsub (measure_ne_top (μ i) _)).trans hi
    nlinarith [norm_nonneg f]
  rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hk_int
  rw [Real.dist_eq] at hLi ⊢
  linarith [abs_sub_le (outerIntegral (μ i) (fun ω ↦ f (X i ω)))
      (outerIntegral (μ i) (fun ω ↦ f (A i ω))) (∫ z, f z ∂(P : Measure (BoundedFn T))),
    abs_sub_le (outerIntegral (μ i) (fun ω ↦ f (A i ω)))
      (∫ z, f z ∂(Lp k : Measure _)) (∫ z, f z ∂(P : Measure (BoundedFn T)))]

/-- **Weak convergence in `ℓ^∞(T)` from marginals and asymptotic equicontinuity** (van der Vaart,
Theorem 18.14; van der Vaart–Wellner, Theorem 1.5.4). If `(T, ρ)` is totally bounded, every
finite-dimensional marginal of `X i` converges weakly, and `X i` is asymptotically uniformly
`ρ`-equicontinuous, then `X i` converges weakly in `ℓ^∞(T)` to a tight Borel probability measure
concentrated on `UC(T, ρ)`. -/
theorem tendstoInOuterDistribution_of_marginal_of_equicontinuous
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
    {X : ∀ i, Ω i → BoundedFn T} {ρ : T → T → ℝ}
    (htb : ∀ δ > 0, ∃ S : Finset T, ∀ t, ∃ s ∈ S, ρ s t < δ)
    (hmarg : ∀ (m : ℕ) (t : Fin m → T), ∃ Lm : Measure (EuclideanSpace ℝ (Fin m)),
      TendstoInOuterDistribution (fun i ω ↦ BoundedFn.marginal t (X i ω)) l Lm μ)
    (heq : IsAsymptoticallyUniformlyEquicontinuous ρ X l μ) :
    ∃ L : Measure (BoundedFn T), IsProbabilityMeasure L ∧ IsTightMeasureSet {L} ∧
      L (BoundedFn.uniformContinuousSet ρ)ᶜ = 0 ∧
      TendstoInOuterDistribution X l L μ := by
  rcases l.eq_or_neBot with rfl | hl
  · refine ⟨Measure.dirac 0, inferInstance, ?_, ?_,
      tendstoInOuterDistribution_iff.2 fun _ ↦ tendsto_bot⟩
    · exact isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun _ _ ↦
        ⟨{0}, isCompact_singleton, by rintro _ rfl; simp⟩
    · simp [Measure.dirac_apply' _ (BoundedFn.isClosed_uniformContinuousSet ρ).measurableSet.compl]
  choose S hS using fun k : ℕ ↦ htb ((k : ℝ) + 1)⁻¹ (by positivity)
  choose π₀ hπS hπρ using fun k t ↦ hS k t
  let π : ∀ k, T → S k := fun k t ↦ ⟨π₀ k t, hπS k t⟩
  choose M hM using fun k ↦ hmarg (S k).card (BoundedFn.finsetEnum (S k))
  have hMprob (k : ℕ) : IsProbabilityMeasure (M k) := (hM k).isProbabilityMeasure
  let L : ℕ → Measure (BoundedFn T) := fun k ↦ (M k).map (BoundedFn.piecewiseCLM (S k) (π k))
  have hLprob (k : ℕ) : IsProbabilityMeasure (L k) :=
    ⟨by rw [Measure.map_apply (BoundedFn.piecewiseCLM (S k) (π k)).continuous.measurable
      MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hL (k : ℕ) : TendstoInOuterDistribution
      (fun i ω ↦ BoundedFn.piecewiseCLM (S k) (π k)
        (BoundedFn.marginal (BoundedFn.finsetEnum (S k)) (X i ω))) l (L k) μ :=
    (hM k).comp (BoundedFn.piecewiseCLM (S k) (π k)).continuous
  have hLtight (k : ℕ) : IsTightMeasureSet {L k} := by
    simpa [L] using (isTightMeasureSet_singleton (μ := M k)).map
      (BoundedFn.piecewiseCLM (S k) (π k)).continuous
  have htight := isTightMeasureSet_range_piecewise hmarg heq hπρ hLtight hL
  obtain ⟨K, hKc, hKle, -⟩ := htight.exists_seq_isCompact_measure_compl_le
  let u : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹
  have hu : Tendsto u atTop (𝓝 0) := NNReal.tendsto_coe.1 <| by
    simpa [u, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let C : Set (ProbabilityMeasure (BoundedFn T)) := {P | ∀ n, P (K (n + 1))ᶜ ≤ u n}
  have hC : IsCompact C := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    hu (fun n ↦ hKc (n + 1)) (Or.inl inferInstance)
  let Lp : ℕ → ProbabilityMeasure (BoundedFn T) := fun k ↦ ⟨L k, hLprob k⟩
  obtain ⟨P, hPC, hPcl⟩ := hC.exists_mapClusterPt (f := atTop) (u := Lp) (Filter.tendsto_principal.2
    (.of_forall fun k n ↦ by
      rw [← ENNReal.coe_le_coe]
      simpa [Lp, u, ProbabilityMeasure.coeFn_def] using hKle (n + 1) (L k) (mem_range_self k)))
  have hPt : IsTightMeasureSet {(P : Measure (BoundedFn T))} :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε ↦ by
      obtain ⟨n, hn⟩ := ((ENNReal.tendsto_coe.2 hu).eventually (gt_mem_nhds hε)).exists
      refine ⟨K (n + 1), hKc (n + 1), ?_⟩
      rintro _ rfl
      simpa [ProbabilityMeasure.coeFn_def] using (ENNReal.coe_le_coe.2 (hPC n)).trans hn.le
  have hconv := tendstoInOuterDistribution_of_mapClusterPt_piecewise heq hπρ (Lp := Lp) hL hPcl
  exact ⟨(P : Measure (BoundedFn T)), inferInstance, hPt,
    hconv.measure_uniformContinuousSet_compl_eq_zero heq, hconv⟩

/-! ### Tight laws on `ℓ^∞(T)` and the converse -/

namespace BoundedFn

/-- On a compact subset `K` of `ℓ^∞(T)`, the supremum `sup_{z ∈ K} |z s - z t|` is bounded by a
constant independent of `s, t`. -/
private theorem bddAbove_abs_sub_of_isCompact {K : Set (BoundedFn T)} (hK : IsCompact K) (s t : T) :
    BddAbove (range fun z : K ↦ |z.val s - z.val t|) := by
  obtain ⟨C, hC⟩ := hK.isBounded.bddAbove_norm
  refine ⟨2 * C, ?_⟩
  rintro _ ⟨z, rfl⟩
  have hz : ‖z.val‖ ≤ C := hC (mem_image_of_mem _ z.property)
  linarith [abs_sub (z.val s) (z.val t), lp.infty_abs_apply_le_norm z.val s,
    lp.infty_abs_apply_le_norm z.val t]

/-- The truncated supremum oscillation `min 1 (⨆ z : K, |z s - z t|)` on a compact set `K`
satisfies the triangle inequality in `s, t`. -/
private theorem min_one_iSup_abs_sub_triangle {K : Set (BoundedFn T)} (hK : IsCompact K)
    (r s t : T) :
    min 1 (⨆ z : K, |z.val r - z.val t|) ≤
      min 1 (⨆ z : K, |z.val r - z.val s|) + min 1 (⨆ z : K, |z.val s - z.val t|) := by
  have hnonneg (a b : T) : 0 ≤ ⨆ z : K, |z.val a - z.val b| :=
    Real.iSup_nonneg fun _ ↦ abs_nonneg _
  by_cases h1 : 1 ≤ ⨆ z : K, |z.val r - z.val s|
  · exact (min_le_left _ _).trans (by linarith [le_min zero_le_one (hnonneg s t), min_eq_left h1])
  by_cases h2 : 1 ≤ ⨆ z : K, |z.val s - z.val t|
  · exact (min_le_left _ _).trans (by linarith [le_min zero_le_one (hnonneg r s), min_eq_left h2])
  push Not at h1 h2
  rw [min_eq_right h1.le, min_eq_right h2.le]
  refine (min_le_right _ _).trans <|
    Real.iSup_le (fun z ↦ ?_) (add_nonneg (hnonneg r s) (hnonneg s t))
  exact (abs_sub_le (z.val r) (z.val s) (z.val t)).trans <| add_le_add
    (le_ciSup (bddAbove_abs_sub_of_isCompact hK r s) z)
    (le_ciSup (bddAbove_abs_sub_of_isCompact hK s t) z)

/-- A finite set of bounded functions on `T` induces a totally bounded set of evaluation vectors,
so for every `δ > 0` finitely many points of `T` approximate every point simultaneously on all
members of `F`. -/
private theorem exists_finset_forall_abs_sub_lt (F : Finset (BoundedFn T)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset T, ∀ t : T, ∃ s ∈ S, ∀ w ∈ F, |w s - w t| < δ := by
  classical
  let Φ : T → (F → ℝ) := fun t w ↦ w.val t
  have hbdd : TotallyBounded (range Φ) := by
    refine (isCompact_univ_pi fun w : F ↦
      isCompact_Icc (a := -‖w.val‖) (b := ‖w.val‖)).totallyBounded.subset ?_
    rintro _ ⟨t, rfl⟩ w _
    exact abs_le.1 (lp.infty_abs_apply_le_norm w.val t)
  obtain ⟨u, hu, hufin, hcov⟩ := Metric.finite_approx_of_totallyBounded hbdd (δ / 2) (half_pos hδ)
  choose g hg using fun y : u ↦ hu y.property
  have := hufin.fintype
  refine ⟨Finset.univ.image g, fun t ↦ ?_⟩
  obtain ⟨y, hyu, hty⟩ := mem_iUnion₂.1 (hcov ⟨t, rfl⟩)
  refine ⟨g ⟨y, hyu⟩, Finset.mem_image_of_mem g (Finset.mem_univ _), fun w hw ↦ ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hδ)] at hty
  have htyw := hty ⟨w, hw⟩
  have hy : Φ (g ⟨y, hyu⟩) = y := hg ⟨y, hyu⟩
  rw [← hy, Real.dist_eq, abs_sub_comm] at htyw
  exact htyw.trans (half_lt_self hδ)

/-- A compact subset `K` of `ℓ^∞(T)` induces a totally bounded oscillation structure on `T`: for
every `δ > 0`, finitely many points `S : Finset T` approximate every `t : T` within `δ`
uniformly over all `z ∈ K`. -/
theorem exists_finset_forall_abs_sub_lt_of_isCompact {K : Set (BoundedFn T)} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset T, ∀ t : T, ∃ s ∈ S, ∀ z ∈ K, |z s - z t| < δ := by
  obtain ⟨F, -, hF⟩ := hK.elim_nhds_subcover (fun x ↦ Metric.ball x (δ / 4))
    (fun x _ ↦ Metric.ball_mem_nhds x (by positivity))
  obtain ⟨S, hS⟩ := exists_finset_forall_abs_sub_lt F (δ := δ / 2) (half_pos hδ)
  refine ⟨S, fun t ↦ ?_⟩
  obtain ⟨s, hsS, hst⟩ := hS t
  refine ⟨s, hsS, fun z hzK ↦ ?_⟩
  obtain ⟨w, hwF, hzw⟩ := mem_iUnion₂.1 (hF hzK)
  rw [Metric.mem_ball, dist_eq_norm] at hzw
  have h1 : |z s - w s| < δ / 4 := (lp.infty_abs_apply_sub_le_norm z w s).trans_lt hzw
  have h2 : |w t - z t| < δ / 4 := by
    rw [abs_sub_comm]
    exact (lp.infty_abs_apply_sub_le_norm z w t).trans_lt hzw
  linarith [abs_sub_le (z s) (w s) (z t), abs_sub_le (w s) (w t) (z t), hst w hwF]

/-- Total boundedness of the semimetric
`ρ s t = ∑' n, 2⁻¹^(n + 1) * min 1 (sup_{z ∈ K n} |z s - z t|)` constructed from a sequence of
compact sets `K n ⊆ ℓ^∞(T)`. -/
private theorem totallyBounded_tsum_compact_semimetric {K : ℕ → Set (BoundedFn T)}
    (hKc : ∀ n, IsCompact (K n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset T, ∀ t, ∃ s ∈ S,
      (∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * min 1 (⨆ z : K n, |z.val s - z.val t|)) < δ := by
  let d : ℕ → T → T → ℝ := fun n s t ↦ min 1 (⨆ z : K n, |z.val s - z.val t|)
  have hd0 (n : ℕ) (s t : T) : 0 ≤ d n s t :=
    le_min zero_le_one (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
  have hd1 (n : ℕ) (s t : T) : d n s t ≤ 1 := min_le_left _ _
  have hsum_geom : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) :=
    (summable_geometric_two.comp_injective Nat.succ_injective).congr fun n ↦ by simp [one_div]
  have htsum_one : ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) = 1 := by
    simp_rw [pow_succ', ← one_div]
    rw [tsum_mul_left, tsum_geometric_two]
    norm_num
  have hsum (s t : T) : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * d n s t :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (hd0 n s t))
      (fun n ↦ mul_le_of_le_one_right (by positivity) (hd1 n s t)) hsum_geom
  obtain ⟨N, hN⟩ := (hsum_geom.hasSum.tendsto_sum_nat.eventually
    (lt_mem_nhds (by linarith [htsum_one] : 1 - δ / 2 < ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1)))).exists
  have hKN : IsCompact (⋃ n < N, K n) := (finite_lt_nat N).isCompact_biUnion fun n _ ↦ hKc n
  obtain ⟨S, hS⟩ := exists_finset_forall_abs_sub_lt_of_isCompact hKN (half_pos hδ)
  refine ⟨S, fun t ↦ ?_⟩
  obtain ⟨s, hsS, hst⟩ := hS t
  refine ⟨s, hsS, ?_⟩
  have hhead : ∑ n ∈ Finset.range N, (2⁻¹ : ℝ) ^ (n + 1) * d n s t ≤ δ / 2 := by
    have hdle (n : ℕ) (hn : n < N) : d n s t ≤ δ / 2 :=
      (min_le_right _ _).trans <| Real.iSup_le (fun z ↦
        (hst z.val (mem_iUnion₂.2 ⟨n, hn, z.property⟩)).le) (half_pos hδ).le
    calc ∑ n ∈ Finset.range N, (2⁻¹ : ℝ) ^ (n + 1) * d n s t
        ≤ ∑ n ∈ Finset.range N, (2⁻¹ : ℝ) ^ (n + 1) * (δ / 2) :=
          Finset.sum_le_sum fun n hn ↦
            mul_le_mul_of_nonneg_left (hdle n (Finset.mem_range.1 hn)) (by positivity)
      _ = (∑ n ∈ Finset.range N, (2⁻¹ : ℝ) ^ (n + 1)) * (δ / 2) := (Finset.sum_mul ..).symm
      _ ≤ 1 * (δ / 2) := by
          gcongr
          exact htsum_one ▸ hsum_geom.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
      _ = δ / 2 := one_mul _
  have htail : ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + N + 1) * d (n + N) s t < δ / 2 := by
    have hgeom_tail : ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + N + 1) < δ / 2 := by
      linarith [hsum_geom.sum_add_tsum_nat_add N, htsum_one, hN]
    refine lt_of_le_of_lt ?_ hgeom_tail
    refine ((hsum s t).comp_injective (add_left_injective N)).tsum_le_tsum (fun n ↦ ?_)
      (hsum_geom.comp_injective (add_left_injective N))
    exact mul_le_of_le_one_right (by positivity) (hd1 (n + N) s t)
  rw [← (hsum s t).sum_add_tsum_nat_add N]
  linarith

/-- **Every tight Borel measure on `ℓ^∞(T)` is concentrated on `UC(T, ρ)` for a totally bounded
semimetric `ρ`.** -/
theorem exists_semimetric_of_isTightMeasureSet {L : Measure (BoundedFn T)}
    (hL : IsTightMeasureSet {L}) :
    ∃ ρ : T → T → ℝ, (∀ t, ρ t t = 0) ∧ (∀ s t, ρ s t = ρ t s) ∧
      (∀ r s t, ρ r t ≤ ρ r s + ρ s t) ∧
      (∀ δ > 0, ∃ S : Finset T, ∀ t, ∃ s ∈ S, ρ s t < δ) ∧
      L (uniformContinuousSet ρ)ᶜ = 0 := by
  obtain ⟨K, hKc, -, hKcar⟩ := hL.exists_seq_isCompact_measure_compl_le
  let d : ℕ → T → T → ℝ := fun n s t ↦ min 1 (⨆ z : K n, |z.val s - z.val t|)
  have hd0 (n : ℕ) (s t : T) : 0 ≤ d n s t :=
    le_min zero_le_one (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
  have hd1 (n : ℕ) (s t : T) : d n s t ≤ 1 := min_le_left _ _
  have hsum_geom : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) :=
    (summable_geometric_two.comp_injective Nat.succ_injective).congr fun n ↦ by simp [one_div]
  have hsum (s t : T) : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * d n s t :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (hd0 n s t))
      (fun n ↦ mul_le_of_le_one_right (by positivity) (hd1 n s t)) hsum_geom
  let ρ : T → T → ℝ := fun s t ↦ ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * d n s t
  refine ⟨ρ, fun t ↦ by simp [ρ, d], fun s t ↦ by simp [ρ, d, abs_sub_comm], fun r s t ↦ ?_,
    fun δ hδ ↦ totallyBounded_tsum_compact_semimetric hKc hδ, ?_⟩
  · calc ρ r t ≤ ∑' n, ((2⁻¹ : ℝ) ^ (n + 1) * d n r s + (2⁻¹ : ℝ) ^ (n + 1) * d n s t) :=
          (hsum r t).tsum_le_tsum (fun n ↦ by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (min_one_iSup_abs_sub_triangle (hKc n) r s t)
              (by positivity)) ((hsum r s).add (hsum s t))
      _ = ρ r s + ρ s t := (hsum r s).tsum_add (hsum s t)
  · refine measure_mono_null (compl_subset_compl.2 ?_) (hKcar L rfl)
    rintro z hz ε hε
    obtain ⟨n, hzn⟩ := mem_iUnion.1 hz
    refine ⟨(2⁻¹ : ℝ) ^ (n + 1) * min (1 / 2) ε, by positivity, fun s t hst ↦ ?_⟩
    have hterm : (2⁻¹ : ℝ) ^ (n + 1) * d n s t ≤ ρ s t :=
      (hsum s t).le_tsum n (fun m _ ↦ mul_nonneg (by positivity) (hd0 m s t))
    have hdlt : d n s t < min (1 / 2) ε :=
      lt_of_mul_lt_mul_left (hterm.trans_lt hst) (by positivity)
    have hlt1 : (⨆ w : K n, |w.val s - w.val t|) < min (1 / 2) ε := by
      by_contra! hge
      exact hdlt.not_ge (le_min ((min_le_left _ _).trans (by norm_num)) hge)
    exact (le_ciSup (bddAbove_abs_sub_of_isCompact (hKc n) s t) ⟨z, hzn⟩).trans_lt
      (hlt1.trans_le (min_le_right _ _))

end BoundedFn

/-- **Weak convergence to a law on `UC(T, ρ)` implies asymptotic uniform equicontinuity.** -/
theorem TendstoInOuterDistribution.isAsymptoticallyUniformlyEquicontinuous
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)] {l : Filter ι}
    {X : ∀ i, Ω i → BoundedFn T} {L : Measure (BoundedFn T)} [IsFiniteMeasure L]
    {ρ : T → T → ℝ} (h : TendstoInOuterDistribution X l L μ)
    (hUC : L (BoundedFn.uniformContinuousSet ρ)ᶜ = 0) :
    IsAsymptoticallyUniformlyEquicontinuous ρ X l μ := by
  intro ε hε η hη
  obtain ⟨k, hk⟩ := ((BoundedFn.tendsto_measure_closure_modulus_zero hUC hε).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  refine ⟨((k : ℝ) + 1)⁻¹, by positivity, ?_⟩
  have hlt : limsup (fun i ↦ μ i (X i ⁻¹' closure
      {z : BoundedFn T | ∃ s t, ρ s t < ((k : ℝ) + 1)⁻¹ ∧ ε < |z s - z t|})) l <
      ENNReal.ofReal η :=
    (h.limsup_measure_preimage_le isClosed_closure).trans_lt hk
  filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
  exact ENNReal.toReal_le_of_le_ofReal hη.le
    ((measure_mono (preimage_mono subset_closure)).trans hi.le)

/-- **Converse to the weak convergence theorem in `ℓ^∞(T)`** (van der Vaart, Theorem 18.14): if
`X i` converges weakly to a tight finite Borel measure `L`, then there is a totally bounded
semimetric `ρ` on `T` such that `L` is concentrated on `UC(T, ρ)` and `X i` is asymptotically
uniformly `ρ`-equicontinuous. -/
theorem TendstoInOuterDistribution.exists_semimetric_isAsymptoticallyUniformlyEquicontinuous
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)] {l : Filter ι}
    {X : ∀ i, Ω i → BoundedFn T} {L : Measure (BoundedFn T)} [IsFiniteMeasure L]
    (h : TendstoInOuterDistribution X l L μ) (hL : IsTightMeasureSet {L}) :
    ∃ ρ : T → T → ℝ, (∀ t, ρ t t = 0) ∧ (∀ s t, ρ s t = ρ t s) ∧
      (∀ r s t, ρ r t ≤ ρ r s + ρ s t) ∧
      (∀ δ > 0, ∃ S : Finset T, ∀ t, ∃ s ∈ S, ρ s t < δ) ∧
      L (BoundedFn.uniformContinuousSet ρ)ᶜ = 0 ∧
      IsAsymptoticallyUniformlyEquicontinuous ρ X l μ := by
  obtain ⟨ρ, h0, hsymm, htri, htb, hUC⟩ := BoundedFn.exists_semimetric_of_isTightMeasureSet hL
  exact ⟨ρ, h0, hsymm, htri, htb, hUC, h.isAsymptoticallyUniformlyEquicontinuous hUC⟩

end TauCeti
