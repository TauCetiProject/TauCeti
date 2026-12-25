/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.WhiteNoise.Walsh.Elementary
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The Walsh integral: definition, uniqueness and linearity

Let `W` be a space-time white noise on `ℝ × E`, time first, relative to a filtration `ℱ`. The Walsh
integral `∫_(0,T] ∫_E g(s, y) W(ds, dy)` of a predictable random field `g` is defined here through
approximation: it is the limit in probability of the integrals of elementary integrands that
converge to `g` in energy, in probability. For a σ-finite spatial measure `ν`, this covers all
predictable integrands whose energy `∫_(0,T] ∫_E g(s, y)² ν(dy) ds` is almost surely finite, without
any moment condition: see `TauCeti.exists_isWalshIntegral` in
`TauCeti.Probability.WhiteNoise.Walsh.Existence`.

The integral is a relation between the integrand and a random variable, which is determined up to a
null event. Times are counted from the initial time `t₀` of the noise.

## Main definitions

* `TauCeti.IsWalshIntegral ℱ t₀ W P T g I`: the variable `I` is the Walsh integral of `g` up to `T`.

## Main results

* `TauCeti.IsWalshIntegral.ae_fieldEnergy_lt_top`: the integrand has almost surely finite energy.
* `TauCeti.IsWalshIntegral.ae_eq`: the integral is unique up to a null event.
* `TauCeti.IsWalshIntegral.add`, `TauCeti.IsWalshIntegral.const_smul`: linearity.
* `TauCeti.IsWalshIntegral.of_tendsto` and `TauCeti.IsWalshIntegral.tendstoInMeasure`: the integral
  is closed, and it is continuous in the integrand.
* `TauCeti.IsWalshIntegral.indicator_mul`: restriction to a time interval `(u, v]`, with a factor
  known at the time `u`.
* `TauCeti.IsWalshIntegral.mul_of_forall_eq_zero`: a factor known at the time `r` may be taken out
  of the integral of a field that vanishes up to `r`.

## References

* J. B. Walsh, *An introduction to stochastic partial differential equations*, École d'Été de
  Probabilités de Saint-Flour XIV, Lecture Notes in Mathematics 1180, Springer, 1986, Chapter 2.
* R. C. Dalang, L. Quer-Sardanyons, *Stochastic integrals for spde's: a comparison*,
  Expositiones Mathematicae 29 (2011), 67–109, §2.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991,
  §3.2, for the passage from square integrable to almost surely square integrable integrands.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

open WhiteNoise

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ν : Measure E} {ℱ : Filtration ℝ≥0 mΩ} {t₀ : ℝ}
  {W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ} {T : ℝ≥0}
  {g h : ℝ≥0 → E → Ω → ℝ} {I J : Ω → ℝ}

/-- `IsWalshIntegral ℱ t₀ W P T g I` says that the random variable `I` is **the Walsh integral**
`∫_(0,T] ∫_E g(s, y) W(ds, dy)`, with times counted from `t₀`: the field `g` is predictable, and
there are elementary integrands that converge to `g` on `(0, T] × E` in energy, in probability, and
whose integrals up to `T` converge to `I` in probability. -/
def IsWalshIntegral (ℱ : Filtration ℝ≥0 mΩ) (t₀ : ℝ)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (P : Measure Ω) (T : ℝ≥0)
    (g : ℝ≥0 → E → Ω → ℝ) (I : Ω → ℝ) : Prop :=
  IsPredictableField ℱ g ∧ ∃ p : ℕ → (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ),
    (∀ n, p n ∈ elementaryWalsh ℱ t₀ W) ∧
      TendstoInFieldEnergy P ν T (fun n ↦ (p n).1) atTop g ∧
      TendstoInMeasure P (fun n ↦ (p n).2 T) atTop I

/-- The defining property of the Walsh integral. -/
theorem isWalshIntegral_iff : IsWalshIntegral ℱ t₀ W P T g I ↔
    IsPredictableField ℱ g ∧ ∃ p : ℕ → (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ),
      (∀ n, p n ∈ elementaryWalsh ℱ t₀ W) ∧
        TendstoInFieldEnergy P ν T (fun n ↦ (p n).1) atTop g ∧
        TendstoInMeasure P (fun n ↦ (p n).2 T) atTop I :=
  Iff.rfl

/-- The elementary integral of an elementary integrand is its Walsh integral. -/
theorem isWalshIntegral_of_mem {p : (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ)}
    (hp : p ∈ elementaryWalsh ℱ t₀ W) (T : ℝ≥0) :
    IsWalshIntegral ℱ t₀ W P T p.1 (p.2 T) :=
  ⟨elementaryWalsh.isPredictableField hp, fun _ ↦ p, fun _ ↦ hp,
    tendstoInFieldEnergy_const _, tendstoInMeasure_const _⟩

/-- The Walsh integral of `1_{(r, r']}(s) a(ω) 1_A(y)` up to `T` is
`a (M_{r' ∧ T}(A) - M_{r ∧ T}(A))`, where `M` is the martingale measure of the noise. -/
theorem isWalshIntegral_step {r r' : ℝ≥0} (h : r ≤ r') {a : Ω → ℝ} (hC : ∃ C, ∀ ω, |a ω| ≤ C)
    (ha : Measurable[ℱ r] a) {A : Set E} (hA : MeasurableSet A) (hνA : ν A ≠ ∞) (T : ℝ≥0) :
    IsWalshIntegral ℱ t₀ W P T (fun s y ω ↦ (Ioc r r').indicator 1 s * a ω * A.indicator 1 y)
      (fun ω ↦ a ω * (martingaleMeasure W t₀ (min r' T) hA hνA ω -
        martingaleMeasure W t₀ (min r T) hA hνA ω)) :=
  isWalshIntegral_of_mem (elementaryWalsh.step_mem h hC ha hA hνA) T

namespace IsWalshIntegral

/-- The integrand of a Walsh integral is predictable. -/
theorem isPredictableField (hI : IsWalshIntegral ℱ t₀ W P T g I) : IsPredictableField ℱ g :=
  hI.1

/-- The integrand of a Walsh integral up to `T` has almost surely finite energy up to `T`. -/
theorem ae_fieldEnergy_lt_top [SFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I) :
    ∀ᵐ ω ∂P, fieldEnergy ν g T ω < ∞ := by
  obtain ⟨-, p, hp, hpg, -⟩ := hI
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' (tendstoInFieldEnergy_iff.1 hpg 1 one_pos) fun n ↦
    measure_mono fun ω hω ↦ ?_) zero_le
  rw [mem_ofPred_eq]
  by_contra h
  refine hω ?_
  have hle := fieldEnergy_sub_le_two_mul (ν := ν) (h := (p n).1 - g) (T := T)
    ((elementaryWalsh.isPredictableField (hp n)).measurable_section ω)
  rw [sub_sub_cancel] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2
    ⟨elementaryWalsh.fieldEnergy_lt_top (hp n) T ω, (not_le.1 h).trans ENNReal.one_lt_top⟩))

/-- A Walsh integral is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable (hI : IsWalshIntegral ℱ t₀ W P T g I) (hW : IsIsonormal W P) :
    AEStronglyMeasurable I P := by
  obtain ⟨-, p, hp, -, h⟩ := hI
  exact h.aestronglyMeasurable fun n ↦ (elementaryWalsh.measurable hW (hp n) T).aestronglyMeasurable

/-- The integrals of all elementary approximants converge to the Walsh integral. -/
theorem tendstoInMeasure_of_mem [SFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    {p : ℕ → (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ)} (hp : ∀ n, p n ∈ elementaryWalsh ℱ t₀ W)
    (h : TendstoInFieldEnergy P ν T (fun n ↦ (p n).1) atTop g) :
    TendstoInMeasure P (fun n ↦ (p n).2 T) atTop I := by
  obtain ⟨hg, q, hq, hqg, hqI⟩ := hI
  have hpq : TendstoInFieldEnergy P ν T (fun n ↦ (p n - q n).1) atTop 0 := by
    simpa using h.sub (fun n ↦ ((elementaryWalsh.isPredictableField (hp n)).sub hg).measurable) hqg
  simpa using (elementaryWalsh.tendstoInMeasure_integral_zero hW
    (fun n ↦ sub_mem (hp n) (hq n)) hpq).add hqI

/-- **Uniqueness.** Two Walsh integrals of the same integrand agree almost surely. -/
theorem ae_eq [SFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hJ : IsWalshIntegral ℱ t₀ W P T g J) (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) : I =ᵐ[P] J := by
  obtain ⟨-, p, hp, hpg, hpI⟩ := hI
  exact tendstoInMeasure_ae_unique hpI (hJ.tendstoInMeasure_of_mem hW hp hpg)

/-- The integrand of a Walsh integral may be changed on a null set of times and points, for almost
every sample point, and the integral on a null event. -/
theorem congr (hI : IsWalshIntegral ℱ t₀ W P T g I) (hh : IsPredictableField ℱ h)
    (hgh : ∀ᵐ ω ∂P, ∀ᵐ z ∂(Probability.timeMeasure T).prod ν, g z.1 z.2 ω = h z.1 z.2 ω)
    (hIJ : I =ᵐ[P] J) : IsWalshIntegral ℱ t₀ W P T h J := by
  obtain ⟨-, p, hp, hpg, hpI⟩ := hI
  refine ⟨hh, p, hp, tendstoInFieldEnergy_iff.2 fun ε hε ↦
    (tendstoInFieldEnergy_iff.1 hpg ε hε).congr fun n ↦ measure_congr ?_, hpI.congr_right hIJ⟩
  filter_upwards [hgh] with ω hω
  have h : fieldEnergy ν ((p n).1 - g) T ω = fieldEnergy ν ((p n).1 - h) T ω :=
    fieldEnergy_congr (hω.mono fun z hz ↦ by simp only [Pi.sub_apply, hz])
  simp only [h]

/-- The Walsh integral of zero is zero. -/
protected theorem zero : IsWalshIntegral ℱ t₀ W P T 0 0 :=
  isWalshIntegral_of_mem (zero_mem (elementaryWalsh ℱ t₀ W)) T

/-- The Walsh integral is additive in the integrand. -/
protected theorem add (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hJ : IsWalshIntegral ℱ t₀ W P T h J) : IsWalshIntegral ℱ t₀ W P T (g + h) (I + J) := by
  obtain ⟨hg, p, hp, hpg, hpI⟩ := hI
  obtain ⟨hh, q, hq, hqh, hqJ⟩ := hJ
  exact ⟨hg.add hh, fun n ↦ p n + q n, fun n ↦ add_mem (hp n) (hq n),
    hpg.add (fun n ↦ ((elementaryWalsh.isPredictableField (hp n)).sub hg).measurable) hqh,
    hpI.add hqJ⟩

/-- The Walsh integral is homogeneous in the integrand. -/
protected theorem const_smul (hI : IsWalshIntegral ℱ t₀ W P T g I) (c : ℝ) :
    IsWalshIntegral ℱ t₀ W P T (c • g) (c • I) := by
  obtain ⟨hg, p, hp, hpg, hpI⟩ := hI
  exact ⟨hg.const_smul c, fun n ↦ c • p n, fun n ↦ Submodule.smul_mem _ c (hp n),
    hpg.const_smul c, hpI.const_smul c⟩

/-- The Walsh integral of `-g` is the negative of the integral of `g`. -/
protected theorem neg (hI : IsWalshIntegral ℱ t₀ W P T g I) :
    IsWalshIntegral ℱ t₀ W P T (-g) (-I) := by
  simpa using hI.const_smul (-1)

/-- The Walsh integral of a difference is the difference of the integrals. -/
protected theorem sub (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hJ : IsWalshIntegral ℱ t₀ W P T h J) : IsWalshIntegral ℱ t₀ W P T (g - h) (I - J) := by
  simpa only [sub_eq_add_neg] using hI.add hJ.neg

/-! ### Limits of integrals -/

variable {G : ℕ → ℝ≥0 → E → Ω → ℝ} {K : ℕ → Ω → ℝ}

/-- Along a sequence of Walsh integrals `K n` whose integrands converge to `g`, there are elementary
integrands converging to `g` whose integrals differ from `K n` by a quantity tending to zero in
probability. -/
private theorem exists_elementary_seq (hK : ∀ n, IsWalshIntegral ℱ t₀ W P T (G n) (K n))
    (hG : TendstoInFieldEnergy P ν T G atTop g) :
    ∃ q : ℕ → (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ), (∀ n, q n ∈ elementaryWalsh ℱ t₀ W) ∧
      TendstoInFieldEnergy P ν T (fun n ↦ (q n).1) atTop g ∧
      TendstoInMeasure P (fun n ↦ (q n).2 T - K n) atTop 0 := by
  have hr (n : ℕ) : 0 < ((n : ℝ≥0∞) + 1)⁻¹ := by simp
  have hr₀ : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hex (n : ℕ) : ∃ q ∈ elementaryWalsh ℱ t₀ W,
      P {ω | ((n : ℝ≥0∞) + 1)⁻¹ ≤ fieldEnergy ν (q.1 - G n) T ω} ≤ ((n : ℝ≥0∞) + 1)⁻¹ ∧
      P {ω | ((n : ℝ≥0∞) + 1)⁻¹ ≤ edist (q.2 T ω) (K n ω)} ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    obtain ⟨-, p, hp, hpG, hpK⟩ := hK n
    obtain ⟨m, hm₁, hm₂⟩ := (((tendstoInFieldEnergy_iff.1 hpG _ (hr n)).eventually_le_const
      (hr n)).and
      ((hpK _ (hr n)).eventually_le_const (hr n))).exists
    exact ⟨p m, hp m, hm₁, hm₂⟩
  choose q hq hqG hqK using hex
  refine ⟨q, hq, ?_, fun ε hε ↦ ?_⟩
  · have h₀ : TendstoInFieldEnergy P ν T (fun n ↦ (q n).1 - G n) atTop 0 := by
      refine tendstoInFieldEnergy_iff.2 fun ε hε ↦ ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr₀
        (.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [hr₀.eventually_le_const hε] with n hn
      simp only [sub_zero]
      exact (measure_mono fun ω hω ↦ hn.trans hω).trans (hqG n)
    simpa using h₀.add (fun n ↦ (((elementaryWalsh.isPredictableField (hq n)).sub
      (hK n).1).sub .zero).measurable) hG
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr₀
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hr₀.eventually_le_const hε] with n hn
    refine (measure_mono fun ω hω ↦ hn.trans ?_).trans (hqK n)
    simpa [eDist_eq_eNorm_sub] using hω

/-- **Closedness.** If the integrands converge in energy and their Walsh integrals converge, both in
probability, then the limit of the integrals is the integral of the limit. -/
theorem of_tendsto (hK : ∀ n, IsWalshIntegral ℱ t₀ W P T (G n) (K n))
    (hg : IsPredictableField ℱ g) (hG : TendstoInFieldEnergy P ν T G atTop g)
    (hKI : TendstoInMeasure P K atTop I) : IsWalshIntegral ℱ t₀ W P T g I := by
  obtain ⟨q, hq, hqg, hqK⟩ := exists_elementary_seq hK hG
  exact ⟨hg, q, hq, hqg, by simpa using hqK.add hKI⟩

/-- **Continuity.** If the integrands converge in energy, in probability, to an integrand that has a
Walsh integral, then the integrals converge to it in probability. -/
theorem tendstoInMeasure [SFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hK : ∀ n, IsWalshIntegral ℱ t₀ W P T (G n) (K n))
    (hG : TendstoInFieldEnergy P ν T G atTop g) : TendstoInMeasure P K atTop I := by
  obtain ⟨q, hq, hqg, hqK⟩ := exists_elementary_seq hK hG
  simpa using (hI.tendstoInMeasure_of_mem hW hq hqg).sub hqK

/-! ### Restriction to a time interval -/

/-- The case of a bounded factor `F` of `indicator_mul`. -/
private theorem indicator_mul_of_bdd [SFinite ν] {u v : ℝ≥0}
    (hI : IsWalshIntegral ℱ t₀ W P v g I) (hJ : IsWalshIntegral ℱ t₀ W P u g J)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (huv : u ≤ v) (hv : v ≤ T) {F : Ω → ℝ}
    (hF : Measurable[ℱ u] F) {C : ℝ} (hC : ∀ ω, |F ω| ≤ C) :
    IsWalshIntegral ℱ t₀ W P T (fun s y ω ↦ (Ioc u v).indicator 1 s * F ω * g s y ω)
      (F * (I - J)) := by
  obtain ⟨hg, p, hp, hpg, hpI⟩ := hI
  have hpJ := hJ.tendstoInMeasure_of_mem hW hp (hpg.mono_horizon huv)
  refine ⟨.mul (.of_isStronglyPredictable
    (isStronglyPredictable_indicator_Ioc_mul hF.stronglyMeasurable v)) hg, _,
    fun n ↦ elementaryWalsh.indicator_mul_mem (hp n) huv hF ⟨C, hC⟩, ?_, ?_⟩
  · refine (hpg.bdd_mul (H := fun s _ ω ↦ (Ioc u v).indicator 1 s * F ω) (C := C)
      fun s _ ω ↦ ?_).of_forall_eq_zero hv
      (fun n s y ω hs ↦ by simp [hs.not_ge]) fun s y ω hs ↦ by simp [hs.not_ge]
    by_cases hs : s ∈ Ioc u v
    · simpa [hs] using hC ω
    · simpa [hs] using (abs_nonneg _).trans (hC ω)
  · have hlim := (hpI.sub hpJ).bdd_smul (c := F) hC
    simp only [smul_eq_mul] at hlim
    simp only [min_eq_left hv, min_eq_left (huv.trans hv)]
    exact hlim

/-- **Restriction to a time interval.** If `I` and `J` are the Walsh integrals of `g` up to the
times `v` and `u ≤ v`, and `F` is known at the time `u`, then `F (I - J)` is the Walsh integral of
`1_{(u, v]} F g` up to every later time. The factor `F` need not be bounded or integrable. -/
theorem indicator_mul [SFinite ν] {u v : ℝ≥0}
    (hI : IsWalshIntegral ℱ t₀ W P v g I) (hJ : IsWalshIntegral ℱ t₀ W P u g J)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (huv : u ≤ v) (hv : v ≤ T) {F : Ω → ℝ}
    (hF : Measurable[ℱ u] F) :
    IsWalshIntegral ℱ t₀ W P T (fun s y ω ↦ (Ioc u v).indicator 1 s * F ω * g s y ω)
      (F * (I - J)) := by
  have := hW.isProbabilityMeasure
  let F' (n : ℕ) : Ω → ℝ := {ω | |F ω| ≤ n}.indicator F
  have hF' (n : ℕ) : Measurable[ℱ u] (F' n) :=
    Measurable.indicator hF (hF (measurableSet_le continuous_abs.measurable measurable_const))
  have hcut (n : ℕ) := hI.indicator_mul_of_bdd hJ hW huv hv (hF' n) (C := n) fun ω ↦ by
    by_cases h : |F ω| ≤ n <;> simp [F', h]
  have hev (ω : Ω) : ∀ᶠ n : ℕ in atTop, F' n ω = F ω := by
    filter_upwards [eventually_ge_atTop ⌈|F ω|⌉₊] with n hn
    exact indicator_of_mem (Nat.ceil_le.1 hn) F
  have hg := (IsPredictableField.of_isStronglyPredictable
    (isStronglyPredictable_indicator_Ioc_mul hF.stronglyMeasurable v)).mul hI.isPredictableField
  refine of_tendsto hcut hg (tendstoInFieldEnergy_of_ae_tendsto (fun n ↦ ?_)
    (.of_forall fun ω ↦ tendsto_nhds_of_eventually_eq ((hev ω).mono fun n hn ↦ ?_)))
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hcut n).aestronglyMeasurable hW.toIsIsonormal)
      (.of_forall fun ω ↦ tendsto_const_nhds.congr' ((hev ω).mono fun n hn ↦ by simp [hn])))
  · exact (((hcut n).isPredictableField.sub hg).measurable_fieldEnergy T).mono (ℱ.le T) le_rfl
  · simp [fieldEnergy_def, hn]

/-- **Factors known at a time.** If `F` is known at the time `r` and `g` vanishes up to `r`, then
`F` may be taken out of the Walsh integral of `F g`. -/
theorem mul_of_forall_eq_zero [SFinite ν] {r : ℝ≥0} (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {F : Ω → ℝ} (hF : Measurable[ℱ r] F)
    (hg : ∀ s y ω, s ≤ r → g s y ω = 0) :
    IsWalshIntegral ℱ t₀ W P T (fun s y ω ↦ F ω * g s y ω) (F * I) := by
  have hpred : IsPredictableField ℱ fun s y ω ↦ F ω * g s y ω := by
    convert (IsPredictableField.of_isStronglyPredictable
      ((isStronglyPredictable_const ℱ (1 : ℝ)).indicator_Ioi_mul hF.stronglyMeasurable)).mul
      hI.isPredictableField using 4 with s y ω
    by_cases hs : s ≤ r <;> simp [hs, hg, not_le.1]
  have h₀ (S : ℝ≥0) (hS : S ≤ r) : IsWalshIntegral ℱ t₀ W P S g 0 :=
    IsWalshIntegral.zero.congr hI.isPredictableField (.of_forall fun ω ↦
      (Probability.ae_mem_Ioc_timeMeasure_prod ν S).mono fun z hz ↦
        (hg _ _ _ (hz.2.trans hS)).symm) .rfl
  rcases le_total r T with hr | hr
  · refine (hI.indicator_mul (h₀ r le_rfl) hW hr le_rfl hF).congr hpred (.of_forall fun ω ↦ ?_)
      (by simp)
    filter_upwards [Probability.ae_mem_Ioc_timeMeasure_prod ν T] with z hz
    by_cases hs : z.1 ≤ r
    · simp [hg _ _ _ hs]
    · simp [not_le.1 hs, hz.2]
  · refine IsWalshIntegral.zero.congr hpred (.of_forall fun ω ↦ ?_) ?_
    · filter_upwards [Probability.ae_mem_Ioc_timeMeasure_prod ν T] with z hz
      simp [hg _ _ _ (hz.2.trans hr)]
    · filter_upwards [hI.ae_eq (h₀ T hr) hW] with ω hω
      simp [hω]

end IsWalshIntegral

end TauCeti
