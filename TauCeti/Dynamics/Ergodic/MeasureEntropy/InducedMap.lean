/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InducedMap.Kac
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Congr
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
import TauCeti.Dynamics.Ergodic.MeasureEntropy.ShannonMcMillanBreiman.ENNReal
import TauCeti.InformationTheory.ConditionalLabelEntropy.Countable
import TauCeti.InformationTheory.PartitionEntropy.Code
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
# Abramov's formula for induced maps

Let `T` preserve a probability measure `μ`, and let `A` be a measurable set of positive measure
whose forward saturation `⋃ n, T^[n] ⁻¹' A` has full measure. The induced map
`TauCeti.inducedMap T A` preserves the normalized restriction `(μ A)⁻¹ • μ.restrict A`, and its
Kolmogorov–Sinai entropy for that measure is `h_μ(T) / μ A`
(`TauCeti.measureEntropy_inducedMap`). Neither ergodicity nor invertibility is assumed, and both
sides may be infinite. For ergodic `T` the covering hypothesis is automatic
(`Ergodic.measureEntropy_inducedMap`).

The covering hypothesis cannot be dropped: see
`TauCeti.Examples.AbramovCovering.measureEntropy_inducedMap_ne_div`.

## Proof

The proof compares names of orbits under `T` with names of orbits under `U = inducedMap T A`. Let
`S_n x` be the time of the `n`-th return of `x` to `A`. By Birkhoff's theorem for `U`, `S_n / n`
converges almost everywhere on `A` to the conditional mean return time, and by the nonergodic
Shannon–McMillan–Breiman theorem the information of the `T`-name of length `S_n x`, divided by
`n`, converges to the information rate times that mean. By Kac's formula with an invariant density
(`TauCeti.lintegral_mul_positiveReturnTime_of_invariant`) the limit has integral
`partitionEntropyRate μ T P / μ A` over `A`.

* For a finite label `α`, the `T`-name of length `S_n x` for the label `z ↦ (z ∈ A, α z)`
  determines the `α`-name of length `n` under `U`. Hence `h(U, α) ≤ h_μ(T) / μ A`.
* For a finite label `ξ`, the first `n` excursion labels of `x`, each recording a return time and
  the `ξ`-name of the orbit up to that time, determine the `ξ`-name of length `S_n x` under `T`.
  By Fatou's lemma `h_μ(T, ξ) / μ A` is at most the entropy rate under `U` of the excursion label,
  a countable label of finite entropy because the return time has finite mean.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), Theorem 4.6,
  p. 116.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

namespace TauCeti

variable {X ι : Type*} {T : X → X} {A : Set X}

/-! ### Names of induced orbits -/

/-- The time of the `n`-th return of `x` to `A`. -/
private noncomputable def returnSum (T : X → X) (A : Set X) (n : ℕ) (x : X) : ℕ :=
  birkhoffSum (inducedMap T A) (fun y ↦ (positiveReturnTime T A y).toNat) n x

private theorem returnSum_succ (n : ℕ) (x : X) : returnSum T A (n + 1) x =
    (positiveReturnTime T A x).toNat + returnSum T A n (inducedMap T A x) :=
  birkhoffSum_succ_apply' _ _ _ _

/-- The label recording the return time of `x` and the `ξ`-name of its orbit up to that time. -/
private noncomputable def excursionLabel (T : X → X) (A : Set X) (ξ : X → ι) (x : X) :
    Σ n, Fin n → ι :=
  ⟨(positiveReturnTime T A x).toNat, iteratedPartitionLabel T ξ (positiveReturnTime T A x).toNat x⟩

private theorem excursionLabel_eq {ξ : X → ι} {x y : X}
    (h : excursionLabel T A ξ y = excursionLabel T A ξ x) :
    (positiveReturnTime T A y).toNat = (positiveReturnTime T A x).toNat ∧
      ∀ k < (positiveReturnTime T A x).toNat, ξ (T^[k] y) = ξ (T^[k] x) := by
  have h' (p q : Σ n, Fin n → ι) (hpq : p = q) :
      p.1 = q.1 ∧ ∀ k (hp : k < p.1) (hq : k < q.1), p.2 ⟨k, hp⟩ = q.2 ⟨k, hq⟩ := by
    subst hpq
    exact ⟨rfl, fun _ _ _ ↦ rfl⟩
  obtain ⟨h₁, h₂⟩ := h' _ _ h
  refine ⟨h₁, fun k hk ↦ ?_⟩
  simpa only [excursionLabel, iteratedPartitionLabel_apply] using h₂ k (h₁.symm ▸ hk) hk

/-- The excursion labels along `n` returns determine the `ξ`-name of the orbit up to the `n`-th
return. -/
private theorem preimage_excursionLabel_subset (ξ : X → ι) (n : ℕ) (x : X) :
    iteratedPartitionLabel (inducedMap T A) (excursionLabel T A ξ) n ⁻¹'
        {iteratedPartitionLabel (inducedMap T A) (excursionLabel T A ξ) n x} ⊆
      iteratedPartitionLabel T ξ (returnSum T A n x) ⁻¹'
        {iteratedPartitionLabel T ξ (returnSum T A n x) x} := by
  intro y hy
  suffices ∀ k < returnSum T A n x, ξ (T^[k] y) = ξ (T^[k] x) from
    funext fun k ↦ by simpa only [iteratedPartitionLabel_apply] using this k k.isLt
  induction n generalizing x y with
  | zero => exact fun k hk ↦ absurd hk (by simp [returnSum])
  | succ n ih =>
    rw [iteratedPartitionLabel_succ_preimage_singleton] at hy
    obtain ⟨h₁, h₂⟩ := excursionLabel_eq hy.1
    intro k hk
    by_cases hkx : k < (positiveReturnTime T A x).toNat
    · exact h₂ k hkx
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hkx)
      rw [returnSum_succ, Nat.add_lt_add_iff_left] at hk
      have := ih (inducedMap T A x) (y := inducedMap T A y) hy.2 j hk
      rwa [inducedMap_def, inducedMap_def, h₁, ← iterate_add_apply, ← iterate_add_apply,
        add_comm j] at this

/-- If every return of `x ∈ A` to `A` happens in finite time, the name of the orbit of `x` up to
the `n`-th return, for a label recording membership in `A` and the values of `α`, determines the
values of `α` along the first `n` points of the induced orbit. -/
private theorem preimage_iteratedPartitionLabel_subset (α : X → ι) (n : ℕ) (x : X) (hx : x ∈ A)
    (hfin : ∀ j, positiveReturnTime T A ((inducedMap T A)^[j] x) ≠ ⊤) :
    iteratedPartitionLabel T (fun z ↦ (z ∈ A, α z)) (returnSum T A n x) ⁻¹'
        {iteratedPartitionLabel T (fun z ↦ (z ∈ A, α z)) (returnSum T A n x) x} ⊆
      iteratedPartitionLabel (inducedMap T A) α n ⁻¹'
        {iteratedPartitionLabel (inducedMap T A) α n x} := by
  intro y hy
  replace hy (k : ℕ) (hk : k < returnSum T A n x) :
      (T^[k] y ∈ A ↔ T^[k] x ∈ A) ∧ α (T^[k] y) = α (T^[k] x) := by
    have := congrFun hy ⟨k, hk⟩
    simpa only [iteratedPartitionLabel_apply, Prod.mk.injEq, eq_iff_iff] using this
  have hpos (z : X) (hz : positiveReturnTime T A z ≠ ⊤) : 0 < (positiveReturnTime T A z).toNat :=
    Nat.pos_of_ne_zero fun h ↦ (ENat.toNat_eq_zero.1 h).elim (positiveReturnTime_ne_zero T A z) hz
  suffices ∀ j < n, α ((inducedMap T A)^[j] y) = α ((inducedMap T A)^[j] x) from
    funext fun j ↦ by simpa only [iteratedPartitionLabel_apply] using this j j.isLt
  induction n generalizing x y with
  | zero => exact fun j hj ↦ absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    have hx0 := hfin 0
    set m := (positiveReturnTime T A x).toNat with hm
    have hm0 : 0 < m := hpos x hx0
    have hxm : positiveReturnTime T A x = m := (ENat.natCast_toNat hx0).symm
    rw [returnSum_succ] at hy
    rintro (_ | j) hj
    · exact (hy 0 (by omega)).2
    have hn : 0 < n := by omega
    -- The next return time of `x` is within the observed window, so `y` returns at the same time.
    have hSn : 0 < returnSum T A n (inducedMap T A x) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
      rw [returnSum_succ]
      exact Nat.add_pos_left (hpos _ (hfin 1)) _
    have hym : positiveReturnTime T A y = m := by
      rw [positiveReturnTime_eq_coe_iff hm0] at hxm ⊢
      exact ⟨(hy m (by omega)).1.2 hxm.1,
        fun i hi him ↦ mt (hy i (by omega)).1.1 (hxm.2 i hi him)⟩
    have hUx := inducedMap_eq_iterate_of_positiveReturnTime_eq hxm
    have hUy := inducedMap_eq_iterate_of_positiveReturnTime_eq hym
    rw [iterate_succ_apply, iterate_succ_apply]
    refine ih (inducedMap T A x) (inducedMap_mem hx0) (fun j ↦ by
      rw [← iterate_succ_apply]; exact hfin (j + 1)) (y := inducedMap T A y) (fun k hk ↦ ?_) j
      (by omega)
    rw [hUx, hUy, ← iterate_add_apply, ← iterate_add_apply]
    exact hy (k + m) (by omega)

/-! ### The frequency of returns -/

/-- In an integral against a function measurable for a sub-σ-algebra, a nonnegative integrable
function may be replaced by its conditional expectation. -/
private theorem lintegral_mul_ofReal_condExp {m m0 : MeasurableSpace X} {ν : @Measure X m0}
    [IsFiniteMeasure ν] (hm : m ≤ m0) {f : X → ℝ≥0∞} (hf : Measurable[m] f) {g : X → ℝ}
    (hg0 : 0 ≤ g) (hg : Integrable g ν) :
    ∫⁻ x, f x * ENNReal.ofReal (ν[g | m] x) ∂ν = ∫⁻ x, f x * ENNReal.ofReal (g x) ∂ν := by
  have hf' : Measurable f := hf.mono hm le_rfl
  have key {r : X → ℝ} (hr : Integrable r ν) :
      ∫⁻ x, f x * ENNReal.ofReal (r x) ∂ν =
        ∫⁻ x, f x ∂((ν.withDensity fun x ↦ ENNReal.ofReal (r x)).trim hm) := by
    rw [lintegral_trim hm hf, lintegral_withDensity_eq_lintegral_mul₀
      hr.aestronglyMeasurable.aemeasurable.ennreal_ofReal hf'.aemeasurable]
    exact lintegral_congr fun x ↦ mul_comm _ _
  rw [key integrable_condExp, key hg]
  congr 1
  refine @Measure.ext _ m _ _ fun E hE ↦ ?_
  rw [trim_measurableSet_eq hm hE, trim_measurableSet_eq hm hE, withDensity_apply _ (hm _ hE),
    withDensity_apply _ (hm _ hE),
    ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae (condExp_nonneg (.of_forall hg0))),
    setIntegral_condExp hm hg hE,
    ofReal_integral_eq_lintegral_ofReal hg.integrableOn (.of_forall hg0)]

variable [MeasurableSpace X] [MeasurableSpace ι] {μ : Measure X}

/-- The information of an event decreases as its probability increases. -/
private theorem atomInformation_anti {p q : ℝ≥0∞} (hpq : p ≤ q) (hq : q ≤ 1) :
    atomInformation q ≤ atomInformation p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hq0 : q ≠ 0 := (pos_of_ne_zero hp |>.trans_le hpq).ne'
  have hqt : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  rw [atomInformation_of_ne_zero hp, atomInformation_of_ne_zero hq0]
  exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log
    (ENNReal.toReal_pos hp (ne_top_of_le_ne_top hqt hpq)) (ENNReal.toReal_mono hqt hpq)))

/-- A set of positive measure whose forward saturation has full measure, in a
probability-preserving system: the hypotheses of Abramov's formula. -/
private structure Setup (μ : Measure X) (T : X → X) (A : Set X) : Prop where
  prob : IsProbabilityMeasure μ
  hT : MeasurePreserving T μ μ
  hA : MeasurableSet A
  hμA : μ A ≠ 0
  hsat : μ (⋃ n, T^[n] ⁻¹' A) = 1

namespace Setup

/-- Local notation for the normalised restriction. -/
local notation "κ[" μ ", " A "]" => (μ A)⁻¹ • Measure.restrict μ A

private theorem hsat' (h : Setup μ T A) : μ (⋃ n, T^[n] ⁻¹' A) = μ univ := by
  have := h.prob
  rw [h.hsat, measure_univ]

private theorem prob_cond (h : Setup μ T A) : IsProbabilityMeasure κ[μ, A] := by
  have := h.prob
  exact ⟨by simp [ENNReal.inv_mul_cancel h.hμA (measure_ne_top _ _)]⟩

private theorem mp (h : Setup μ T A) : MeasurePreserving (inducedMap T A) κ[μ, A] κ[μ, A] :=
  have := h.prob
  measurePreserving_inducedMap_smul h.hT h.hA

private theorem ac (_h : Setup μ T A) : κ[μ, A] ≪ μ :=
  Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict

private theorem ae_mem (h : Setup μ T A) : ∀ᵐ x ∂κ[μ, A], x ∈ A :=
  Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem h.hA)

/-- Almost every point of `A` returns to `A` infinitely often, each time after a finite time. -/
private theorem ae_forall_ne_top (h : Setup μ T A) :
    ∀ᵐ x ∂κ[μ, A], ∀ j, positiveReturnTime T A ((inducedMap T A)^[j] x) ≠ ⊤ := by
  have := h.prob
  have h1 : ∀ᵐ x ∂κ[μ, A], positiveReturnTime T A x ≠ ⊤ := by
    filter_upwards [h.ae_mem, h.ac.ae_le
      (h.hT.conservative.ae_mem_imp_positiveReturnTime_ne_top h.hA.nullMeasurableSet)]
      with x hx hx' using hx' hx
  exact ae_all_iff.2 fun j ↦ (h.mp.iterate j).quasiMeasurePreserving.ae h1

private theorem measurable_toNat (h : Setup μ T A) :
    Measurable fun x ↦ (positiveReturnTime T A x).toNat :=
  (measurable_from_top (f := ENat.toNat)).comp (measurable_positiveReturnTime h.hT.measurable h.hA)

/-- The asymptotic mean return time: the conditional expectation of the return time given the
sets invariant under the induced map. -/
private noncomputable def meanReturn (μ : Measure X) (T : X → X) (A : Set X) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal ((κ[μ, A])[fun y ↦ ((positiveReturnTime T A y).toNat : ℝ) |
    MeasurableSpace.invariants (inducedMap T A)] x)

/-- An integral against the return time is unchanged when the return time is replaced by its
truncation to a natural number. -/
private theorem lintegral_mul_toNat (h : Setup μ T A) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hfT : f ∘ T = f) :
    ∫⁻ x, f x * ((positiveReturnTime T A x).toNat : ℝ≥0∞) ∂κ[μ, A] = (∫⁻ x, f x ∂μ) / μ A := by
  have := h.prob
  have h1 : ∫⁻ x, f x * ((positiveReturnTime T A x).toNat : ℝ≥0∞) ∂κ[μ, A] =
      ∫⁻ x, f x * (positiveReturnTime T A x : ℝ≥0∞) ∂κ[μ, A] := by
    refine lintegral_congr_ae ?_
    filter_upwards [h.ae_forall_ne_top] with x hx
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hx 0)
    simp only [iterate_zero, id_eq] at hn
    simp [← hn]
  rw [h1, lintegral_smul_measure,
    lintegral_mul_positiveReturnTime_of_invariant h.hT h.hA h.hsat' hf hfT, smul_eq_mul,
    ENNReal.div_eq_inv_mul]

private theorem integrable_toNat (h : Setup μ T A) :
    Integrable (fun x ↦ ((positiveReturnTime T A x).toNat : ℝ)) κ[μ, A] := by
  have := h.prob
  refine ⟨(measurable_from_top.comp h.measurable_toNat).aestronglyMeasurable, ?_⟩
  have h1 := h.lintegral_mul_toNat (f := fun _ ↦ 1) measurable_const rfl
  simp only [one_mul, lintegral_const, measure_univ] at h1
  rw [hasFiniteIntegral_iff_eNorm]
  simp only [Real.eNorm_natCast, h1]
  exact ENNReal.div_lt_top ENNReal.one_ne_top h.hμA

/-- The `n`-th return time divided by `n` converges to the asymptotic mean return time. -/
private theorem ae_tendsto_returnSum_div (h : Setup μ T A) :
    ∀ᵐ x ∂κ[μ, A], Tendsto (fun n ↦ (returnSum T A n x : ℝ≥0∞) / n) atTop
      (𝓝 (meanReturn μ T A x)) := by
  have := h.prob_cond
  filter_upwards [h.mp.ae_tendsto_birkhoffAverage_condExp h.integrable_toNat] with x hx
  refine ((ENNReal.continuous_ofReal.tendsto _).comp hx).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : birkhoffAverage ℝ (inducedMap T A)
      (fun y ↦ ((positiveReturnTime T A y).toNat : ℝ)) n x = (returnSum T A n x : ℝ) / n := by
    rw [birkhoffAverage, returnSum, birkhoffSum, birkhoffSum, Nat.cast_sum, smul_eq_mul,
      div_eq_inv_mul]
  rw [comp_apply, hs, ENNReal.ofReal_div_of_pos hn', ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- The asymptotic mean return time may be replaced by the return time in integrals against
functions invariant under the induced map. -/
private theorem lintegral_mul_meanReturn (h : Setup μ T A) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hfU : f ∘ inducedMap T A = f) :
    ∫⁻ x, f x * meanReturn μ T A x ∂κ[μ, A] =
      ∫⁻ x, f x * ((positiveReturnTime T A x).toNat : ℝ≥0∞) ∂κ[μ, A] := by
  have := h.prob_cond
  refine (lintegral_mul_ofReal_condExp (MeasurableSpace.invariants_le _)
    (MeasurableSpace.measurable_invariants_dom.2 ⟨hf, fun s _ ↦ by rw [hfU]⟩)
    (fun _ ↦ Nat.cast_nonneg _) h.integrable_toNat).trans ?_
  simp only [ENNReal.ofReal_natCast]

/-! ### Information along the returns -/

variable {P : X → ι} [Finite ι] [MeasurableSingletonClass ι]

/-- Along the return times, the information of the `P`-name of a point, divided by the number of
returns, converges to the information rate times the asymptotic mean return time. -/
private theorem ae_tendsto_atomInformation_returnSum (h : Setup μ T A) (hP : Measurable P) :
    ∀ᵐ x ∂κ[μ, A], Tendsto (fun n ↦ atomInformation (μ (iteratedPartitionLabel T P
        (returnSum T A n x) ⁻¹' {iteratedPartitionLabel T P (returnSum T A n x) x})) / n) atTop
      (𝓝 (ENNReal.ofReal (informationRate μ T P x) * meanReturn μ T A x)) := by
  have := h.prob
  filter_upwards [h.ac.ae_le (ae_tendsto_atomInformation_div_informationRate h.hT hP),
    h.ae_tendsto_returnSum_div, h.ae_forall_ne_top] with x hx hR hfin
  have hge (n : ℕ) : n ≤ returnSum T A n x := by
    rw [returnSum, birkhoffSum]
    refine le_of_eq_of_le (by simp) (Finset.card_nsmul_le_sum (Finset.range n) _ 1 fun j _ ↦ ?_)
    exact Nat.one_le_iff_ne_zero.2 fun h0 ↦
      (ENat.toNat_eq_zero.1 h0).elim (positiveReturnTime_ne_zero T A _) (hfin j)
  refine (ENNReal.Tendsto.mul (hx.comp (tendsto_atTop_mono hge tendsto_id))
    (.inr ENNReal.ofReal_ne_top) hR (.inr ENNReal.ofReal_ne_top)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0 : (returnSum T A n x : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (hn.trans_le (hge n)).ne'
  rw [comp_apply, ← mul_div_assoc, ENNReal.div_mul_cancel h0 (ENNReal.natCast_ne_top _)]

/-- The limit in `ae_tendsto_atomInformation_returnSum` integrates to the entropy rate divided by
the measure of `A`. -/
private theorem lintegral_informationRate_mul (h : Setup μ T A) (hP : Measurable P) :
    ∫⁻ x, ENNReal.ofReal (informationRate μ T P x) * meanReturn μ T A x ∂κ[μ, A] =
      partitionEntropyRate μ T P / μ A := by
  have := h.prob
  have hg : Measurable fun x ↦ ENNReal.ofReal (informationRate μ T P x) :=
    (stronglyMeasurable_informationRate.mono
      (MeasurableSpace.invariants_le T)).measurable.ennreal_ofReal
  have hgT : (fun x ↦ ENNReal.ofReal (informationRate μ T P x)) ∘ T =
      fun x ↦ ENNReal.ofReal (informationRate μ T P x) := by
    ext x
    simp
  have hiter (k : ℕ) (x : X) : informationRate μ T P (T^[k] x) = informationRate μ T P x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply, ih, informationRate_comp_apply]
  rw [h.lintegral_mul_meanReturn hg
      (funext fun x ↦ by simp only [comp_apply, inducedMap_def, hiter]),
    h.lintegral_mul_toNat hg hgT,
    ← ofReal_integral_eq_lintegral_ofReal integrable_informationRate informationRate_nonneg,
    integral_informationRate h.hT hP,
    ENNReal.ofReal_toReal (partitionEntropyRate_ne_top_of_finite P)]

/-- The entropy rate of a finite label under the induced map is at most the entropy of `T` divided
by the measure of `A`. -/
private theorem partitionEntropyRate_inducedMap_le (h : Setup μ T A) {α : X → ι}
    (hα : Measurable α) :
    partitionEntropyRate κ[μ, A] (inducedMap T A) α ≤ measureEntropy μ T / μ A := by
  have := h.prob
  have := h.prob_cond
  have hP : Measurable fun z ↦ (z ∈ A, α z) := h.hA.mem.prodMk hα
  calc partitionEntropyRate κ[μ, A] (inducedMap T A) α
      = ∫⁻ x, ENNReal.ofReal (informationRate κ[μ, A] (inducedMap T A) α x) ∂κ[μ, A] := by
        rw [← ofReal_integral_eq_lintegral_ofReal integrable_informationRate informationRate_nonneg,
          integral_informationRate h.mp hα,
          ENNReal.ofReal_toReal (partitionEntropyRate_ne_top_of_finite α)]
    _ ≤ ∫⁻ x, ENNReal.ofReal (informationRate μ T (fun z ↦ (z ∈ A, α z)) x) *
          meanReturn μ T A x ∂κ[μ, A] := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_tendsto_atomInformation_div_informationRate h.mp hα,
          h.ae_tendsto_atomInformation_returnSum hP, h.ae_mem, h.ae_forall_ne_top]
          with x h₁ h₂ hx hfin
        refine le_of_tendsto_of_tendsto h₁ h₂ ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        gcongr
        refine atomInformation_anti ?_ prob_le_one
        have hSn : 0 < returnSum T A n x := by
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
          rw [returnSum_succ]
          exact Nat.add_pos_left (Nat.pos_of_ne_zero fun h0 ↦
            (ENat.toNat_eq_zero.1 h0).elim (positiveReturnTime_ne_zero T A x) (hfin 0)) _
        -- The atom of `x` lies in `A`, because its label at time `0` records membership in `A`.
        have hsub : iteratedPartitionLabel T (fun z ↦ (z ∈ A, α z)) (returnSum T A n x) ⁻¹'
            {iteratedPartitionLabel T (fun z ↦ (z ∈ A, α z)) (returnSum T A n x) x} ⊆ A := by
          intro y hy
          have h0 := congrArg Prod.fst (congrFun hy ⟨0, hSn⟩)
          simp only [iteratedPartitionLabel_apply, iterate_zero, id_eq, eq_iff_iff] at h0
          exact h0.2 hx
        rw [smul_apply, Measure.restrict_apply₀' h.hA.nullMeasurableSet, smul_eq_mul]
        exact (measure_mono (subset_inter
          (preimage_iteratedPartitionLabel_subset α n x hx hfin) hsub)).trans
          (le_mul_of_one_le_left' (ENNReal.one_le_inv.2 prob_le_one))
    _ = partitionEntropyRate μ T (fun z ↦ (z ∈ A, α z)) / μ A := h.lintegral_informationRate_mul hP
    _ ≤ measureEntropy μ T / μ A := by
        gcongr
        exact partitionEntropyRate_le_measureEntropy_of_finite T hP

/-- Every set of excursion labels with values in a finite type is measurable. -/
private theorem discreteMeasurableSpace_sigma : DiscreteMeasurableSpace (Σ n, Fin n → ι) :=
  ⟨fun s ↦ MeasurableSpace.measurableSet_iInf.2 fun n ↦ MeasurableSpace.map_def.2
    (Set.toFinite ((fun w : Fin n → ι ↦ (⟨n, w⟩ : Σ n, Fin n → ι)) ⁻¹' s)).measurableSet⟩

private theorem measurable_excursionLabel (h : Setup μ T A) {ξ : X → ι} (hξ : Measurable ξ) :
    Measurable (excursionLabel T A ξ) := by
  refine measurable_to_countable' fun ⟨n, w⟩ ↦ ?_
  have hset : excursionLabel T A ξ ⁻¹' {⟨n, w⟩} =
      (fun x ↦ (positiveReturnTime T A x).toNat) ⁻¹' {n} ∩
        iteratedPartitionLabel T ξ n ⁻¹' {w} := by
    ext x
    simp only [excursionLabel, mem_preimage, mem_singleton_iff, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 hx
      exact ⟨rfl, eq_of_heq hx⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [hset]
  exact (h.measurable_toNat (measurableSet_singleton n)).inter
    (measurable_iteratedPartitionLabel h.hT.measurable hξ n (measurableSet_singleton w))

/-- The excursion label has finite entropy, because the return time has finite mean. -/
private theorem countablePartitionEntropy_excursionLabel_ne_top (h : Setup μ T A) {ξ : X → ι}
    (hξ : Measurable ξ) : countablePartitionEntropy κ[μ, A] (excursionLabel T A ξ) ≠ ∞ := by
  have := h.prob
  have := h.prob_cond
  have := Fintype.ofFinite ι
  have := discreteMeasurableSpace_sigma (ι := ι)
  refine countablePartitionEntropy_ne_top_of_depth (d := Fintype.card ι + 1) (fun n ↦ ?_)
    (h.measurable_excursionLabel hξ) ?_
  · rw [Fintype.card_fun, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) n).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ n))
  · have h1 := h.lintegral_mul_toNat (f := fun _ ↦ 1) measurable_const rfl
    simp only [one_mul, lintegral_const, measure_univ] at h1
    simp only [excursionLabel, h1]
    exact ENNReal.div_ne_top ENNReal.one_ne_top h.hμA

/-- The entropy rate of a finite label under `T`, divided by the measure of `A`, is at most the
entropy of the induced map. -/
private theorem partitionEntropyRate_div_le (h : Setup μ T A) {ξ : X → ι} (hξ : Measurable ξ) :
    partitionEntropyRate μ T ξ / μ A ≤ measureEntropy κ[μ, A] (inducedMap T A) := by
  have := h.prob
  have := h.prob_cond
  have := discreteMeasurableSpace_sigma (ι := ι)
  have hex := h.measurable_excursionLabel hξ
  have hcA : atomInformation (μ A) ≠ ∞ := by simpa using h.hμA
  -- The information functions of the excursion itineraries.
  set I : ℕ → X → ℝ≥0∞ := fun n x ↦ atomInformation (κ[μ, A]
    (iteratedPartitionLabel (inducedMap T A) (excursionLabel T A ξ) n ⁻¹'
      {iteratedPartitionLabel (inducedMap T A) (excursionLabel T A ξ) n x})) with hI
  have hlabel (n : ℕ) := measurable_iteratedPartitionLabel h.mp.measurable hex n
  have hImeas (n : ℕ) : Measurable (I n) := (measurable_of_countable fun z ↦ atomInformation
    (κ[μ, A] (iteratedPartitionLabel (inducedMap T A) (excursionLabel T A ξ) n ⁻¹' {z}))).comp
      (hlabel n)
  have hbound (n : ℕ) (x : X) : atomInformation (μ (iteratedPartitionLabel T ξ
      (returnSum T A n x) ⁻¹' {iteratedPartitionLabel T ξ (returnSum T A n x) x})) ≤
        I n x + atomInformation (μ A) := by
    rw [hI, ← atomInformation_mul prob_le_one prob_le_one]
    refine atomInformation_anti ?_ prob_le_one
    rw [smul_apply, Measure.restrict_apply₀' h.hA.nullMeasurableSet, smul_eq_mul,
      mul_right_comm, ENNReal.inv_mul_cancel h.hμA (measure_ne_top _ _), one_mul]
    exact measure_mono (inter_subset_left.trans (preimage_excursionLabel_subset ξ n x))
  have hlim : Tendsto (fun n : ℕ ↦ ∫⁻ x, (I n x + atomInformation (μ A)) / n ∂κ[μ, A]) atTop
      (𝓝 (partitionEntropyRate κ[μ, A] (inducedMap T A) (excursionLabel T A ξ))) := by
    have h2 : Tendsto (fun n : ℕ ↦ atomInformation (μ A) / n) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (.inr hcA)
    have h3 := (tendsto_partitionEntropyRate h.mp hex).add h2
    rw [add_zero] at h3
    refine h3.congr fun n ↦ ?_
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ ((hImeas n).add_const _), lintegral_add_left (hImeas n),
      lintegral_const, measure_univ, mul_one, add_mul,
      lintegral_atomInformation_eq_countablePartitionEntropy (hlabel n)]
  calc partitionEntropyRate μ T ξ / μ A
      = ∫⁻ x, ENNReal.ofReal (informationRate μ T ξ x) * meanReturn μ T A x ∂κ[μ, A] :=
        (h.lintegral_informationRate_mul hξ).symm
    _ ≤ ∫⁻ x, liminf (fun n : ℕ ↦ (I n x + atomInformation (μ A)) / n) atTop ∂κ[μ, A] := by
        refine lintegral_mono_ae ?_
        filter_upwards [h.ae_tendsto_atomInformation_returnSum hξ] with x hx
        rw [← hx.liminf_eq]
        exact liminf_le_liminf (.of_forall fun n ↦ ENNReal.div_le_div_right (hbound n x) _)
    _ ≤ liminf (fun n : ℕ ↦ ∫⁻ x, (I n x + atomInformation (μ A)) / n ∂κ[μ, A]) atTop :=
        lintegral_liminf_le fun n ↦ ((hImeas n).add_const _).div_const _
    _ = partitionEntropyRate κ[μ, A] (inducedMap T A) (excursionLabel T A ξ) := hlim.liminf_eq
    _ ≤ measureEntropy κ[μ, A] (inducedMap T A) :=
        partitionEntropyRate_le_measureEntropy_of_countable _ hex
          (h.countablePartitionEntropy_excursionLabel_ne_top hξ)

end Setup

/-- **Abramov's formula for induced maps.** Let `T` preserve a probability measure `μ` and let `A`
be a measurable set of positive measure whose forward saturation `⋃ n, T^[n] ⁻¹' A` has full
measure. The entropy of the induced map on `A`, for the normalized restriction of `μ` to `A`, is
the entropy of `T` divided by `μ A`. Neither ergodicity nor invertibility of `T` is assumed, and
the entropies may be infinite. -/
theorem measureEntropy_inducedMap [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = 1) :
    measureEntropy ((μ A)⁻¹ • μ.restrict A) (inducedMap T A) = measureEntropy μ T / μ A := by
  have h : Setup μ T A := ⟨‹_›, hT, hA, hμA, hsat⟩
  have := h.prob_cond
  refine le_antisymm ?_ ?_
  · rw [measureEntropy_eq_iSup_fin h.mp]
    exact iSup₂_le fun n α ↦ iSup_le fun hα ↦ h.partitionEntropyRate_inducedMap_le hα
  · rw [measureEntropy_eq_iSup_fin hT]
    simp only [ENNReal.iSup_div]
    exact iSup₂_le fun n ξ ↦ iSup_le fun hξ ↦ h.partitionEntropyRate_div_le hξ

/-- **Abramov's formula for ergodic systems.** For an ergodic probability-preserving map and a
measurable set `A` of positive measure, the entropy of the induced map on `A`, for the normalized
restriction, is the entropy of the map divided by `μ A`. -/
theorem _root_.Ergodic.measureEntropy_inducedMap [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    measureEntropy ((μ A)⁻¹ • μ.restrict A) (inducedMap T A) = measureEntropy μ T / μ A :=
  TauCeti.measureEntropy_inducedMap hT.toMeasurePreserving hA hμA
    ((hT.measure_iUnion_preimage_iterate_eq_measure_univ hA hμA).trans
      measure_univ)

end TauCeti
