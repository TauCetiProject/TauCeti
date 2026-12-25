/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.WhiteNoise.Walsh.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Local
import TauCeti.MeasureTheory.Function.Lp.DenseSpan.Approximation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Probability.Process.Predictable.Measure

/-!
# The Walsh integral: existence and isometry

Every predictable random field `g` with `∫_(0,T] ∫_E g(s, y)² ν(dy) ds < ∞` almost surely has a
Walsh integral against a space-time white noise. If the mean of this energy is finite, the integral
has mean zero and its second moment is the mean energy, which is the isometry of Walsh.

The elementary integrands are dense among the predictable fields of finite mean energy, because the
rectangles `(r, r'] × B × A`, with `B ∈ ℱ r` and `A` of finite measure, generate the predictable
σ-algebra on `(0, T] × Ω × E`. A field whose energy is only almost surely finite is first switched
off when its energy exceeds `n`.

## Main results

* `TauCeti.exists_mem_lintegral_fieldEnergy_sub_lt`: density of the elementary integrands.
* `TauCeti.exists_isWalshIntegral`: existence of the integral.
* `TauCeti.IsWalshIntegral.tendsto_eLpNorm_sub_of_mem`: convergence of approximants in `L²`.
* `TauCeti.IsWalshIntegral.integral_eq_zero`: the mean is zero.
* `TauCeti.IsWalshIntegral.lintegral_enorm_sq` and `TauCeti.IsWalshIntegral.integral_mul`: the
  isometry, also in polarized form.

## References

* J. B. Walsh, *An introduction to stochastic partial differential equations*, École d'Été de
  Probabilités de Saint-Flour XIV, Lecture Notes in Mathematics 1180, Springer, 1986, Chapter 2.
* R. C. Dalang, L. Quer-Sardanyons, *Stochastic integrals for spde's: a comparison*,
  Expositiones Mathematicae 29 (2011), 67–109, §2.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991,
  §3.2.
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

/-- Polarization for the product of two square integrable functions. -/
private theorem integral_mul_eq_polarization {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ∫ x, u x * v x ∂μ = (∫ x, (u x + v x) ^ 2 ∂μ - ∫ x, u x ^ 2 ∂μ - ∫ x, v x ^ 2 ∂μ) / 2 := by
  have huv : Integrable (fun x ↦ (u x + v x) ^ 2) μ := (hu.add hv).integrable_sq
  have h (x : α) : u x * v x = ((u x + v x) ^ 2 - u x ^ 2 - v x ^ 2) / 2 := by ring
  simp only [h]
  rw [integral_div, integral_sub (f := fun x ↦ (u x + v x) ^ 2 - u x ^ 2)
      (huv.sub hu.integrable_sq) hv.integrable_sq,
    integral_sub huv hu.integrable_sq]

/-- Measurable sets of finite measure generate the σ-algebra of a σ-finite measure space, and
countably many of them cover it. -/
private theorem isCountablySpanning_and_generateFrom_finite (ν : Measure E) [SigmaFinite ν] :
    IsCountablySpanning {A | MeasurableSet A ∧ ν A < ∞} ∧
      ‹MeasurableSpace E› = MeasurableSpace.generateFrom {A | MeasurableSet A ∧ ν A < ∞} := by
  refine ⟨⟨spanningSets ν,
    fun n ↦ ⟨measurableSet_spanningSets ν n, measure_spanningSets_lt_top ν n⟩,
    iUnion_spanningSets ν⟩, le_antisymm (fun A hA ↦ ?_)
    (MeasurableSpace.generateFrom_le fun A hA ↦ hA.1)⟩
  rw [← inter_univ A, ← iUnion_spanningSets ν, inter_iUnion]
  exact .iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom
    ⟨hA.inter (measurableSet_spanningSets ν n),
      (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)⟩

/-- The indicator of `R × A`, for `R` an elementary predictable set and `A` a set of finite measure,
is an elementary integrand up to a null set. -/
private theorem exists_mem_ae_eq_rectangle
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (t₀ : ℝ) (T : ℝ≥0)
    {R : Set (ℝ≥0 × Ω)} (hR : R ∈ ℱ.elementarySets) {A : Set E} (hA : MeasurableSet A)
    (hνA : ν A < ∞) :
    ∃ p ∈ elementaryWalsh ℱ t₀ W, (fun z : (ℝ≥0 × Ω) × E ↦ p.1 z.1.1 z.2 z.1.2)
      =ᵐ[((Probability.timeMeasure T).prod P).prod ν] (R ×ˢ A).indicator 1 := by
  rcases ℱ.mem_elementarySets_iff.1 hR with ⟨B, -, rfl⟩ | ⟨s, t, B, hB, rfl⟩
  · refine ⟨0, zero_mem _, ?_⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Probability.ae_mem_Ioc_timeMeasure_prod P T)] with z hz
    simp [hz.1.ne']
  · rcases le_total s t with hst | hts
    · refine ⟨_, elementaryWalsh.step_mem hst (a := B.indicator 1)
        ⟨1, fun ω ↦ by by_cases h : ω ∈ B <;> simp [h]⟩
        ((@measurable_one ℝ Ω _ (ℱ s) _).indicator hB) hA hνA.ne, .of_forall fun z ↦ ?_⟩
      by_cases h₁ : z.1.1 ∈ Ioc s t <;> by_cases h₂ : z.1.2 ∈ B <;> by_cases h₃ : z.2 ∈ A <;>
        simp [h₁, h₂, h₃, -mem_Ioc]
    · refine ⟨0, zero_mem _, .of_forall fun z ↦ ?_⟩
      simp [Ioc_eq_empty hts.not_gt]

/-- The rectangles `R × A`, with `R` an elementary predictable set and `A` of finite measure. -/
private noncomputable def predictableRectangles (ℱ : Filtration ℝ≥0 mΩ) (ν : Measure E) :
    Set (Set ((ℝ≥0 × Ω) × E)) :=
  image2 (· ×ˢ ·) ℱ.elementarySets {A | MeasurableSet A ∧ ν A < ∞}

/-- The rectangles generate the σ-algebra of the predictable fields. -/
private theorem generateFrom_predictableRectangles (ℱ : Filtration ℝ≥0 mΩ) (ν : Measure E)
    [SigmaFinite ν] :
    ℱ.predictable.prod ‹MeasurableSpace E› =
      MeasurableSpace.generateFrom (predictableRectangles ℱ ν) := by
  obtain ⟨hν, hE⟩ := isCountablySpanning_and_generateFrom_finite ν
  have h := generateFrom_prod_eq ℱ.isCountablySpanning_elementarySets hν
  rwa [← ℱ.predictable_eq_generateFrom_elementarySets, ← hE] at h

/-- The rectangles form a π-system. -/
private theorem isPiSystem_predictableRectangles (ℱ : Filtration ℝ≥0 mΩ) (ν : Measure E) :
    IsPiSystem (predictableRectangles ℱ ν) :=
  ℱ.isPiSystem_elementarySets.prod
    fun _ hA _ hB _ ↦ ⟨hA.1.inter hB.1, (measure_mono inter_subset_left).trans_lt hA.2⟩

/-- **Density of the elementary integrands.** A predictable field of finite mean energy is
approximated in mean energy by elementary integrands. -/
theorem exists_mem_lintegral_fieldEnergy_sub_lt [IsFiniteMeasure P] [SigmaFinite ν]
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (t₀ : ℝ)
    (hg : IsPredictableField ℱ g) (hfin : ∫⁻ ω, fieldEnergy ν g T ω ∂P ≠ ∞) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ p ∈ elementaryWalsh ℱ t₀ W, ∫⁻ ω, fieldEnergy ν (p.1 - g) T ω ∂P < ε := by
  set μ := ((Probability.timeMeasure T).prod P).prod ν
  let m : MeasurableSpace ((ℝ≥0 × Ω) × E) := ℱ.predictable.prod inferInstance
  have hm : m ≤ Prod.instMeasurableSpace :=
    sup_le_sup_right (MeasurableSpace.comap_mono ℱ.predictable_le_prod) _
  -- the elementary fields, as functions of `((s, ω), y)`
  let V : Submodule ℝ ((ℝ≥0 × Ω) × E → ℝ) := (elementaryWalsh ℱ t₀ W).map
    ({ toFun := fun p z ↦ p.1 z.1.1 z.2 z.1.2
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : _ →ₗ[ℝ] ((ℝ≥0 × Ω) × E → ℝ))
  have hgen : m = _ := generateFrom_predictableRectangles ℱ ν
  have hS : ∀ s ∈ predictableRectangles ℱ ν, MeasurableSet[m] s := fun s hs ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hs
  have hV : ∀ s ∈ predictableRectangles ℱ ν, ∀ c ∈ ({1} : Set ℝ),
      ∃ f ∈ V, f =ᵐ[μ.trim hm] s.indicator fun _ ↦ c := by
    rintro s hs _ rfl
    have hsm := hS s hs
    obtain ⟨R, hR, A, hA, rfl⟩ := hs
    obtain ⟨p, hp, hpe⟩ := exists_mem_ae_eq_rectangle (P := P) W t₀ T hR hA.1 hA.2
    exact ⟨_, Submodule.mem_map_of_mem hp, StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm
      (isPredictableField_iff.1 (elementaryWalsh.isPredictableField hp)).stronglyMeasurable
      ((@measurable_one ℝ _ _ m _).indicator hsm).stronglyMeasurable hpe⟩
  have hgL : MemLp (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2) 2 (μ.trim hm) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_trim hm (isPredictableField_iff.1 hg).stronglyMeasurable]
    exact ((hg.memLp_two_iff P T).2 hfin).eLpNorm_lt_top
  obtain ⟨v, hv, hvu⟩ := ℱ.isCountablySpanning_elementarySets.prod
    (isCountablySpanning_and_generateFrom_finite ν).1
  have hvfin (n : ℕ) : μ.trim hm (v n) < ∞ := by
    rw [trim_measurableSet_eq hm (hS _ (hv n))]
    obtain ⟨R, -, A, hA, h⟩ := hv n
    rw [← h, Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) hA.2
  obtain ⟨_, ⟨p, hp, rfl⟩, hpg⟩ := hgL.exists_mem_eLpNorm_sub_lt_of_isPiSystem
    (isPiSystem_predictableRectangles ℱ ν) hgen ⟨v, hv, hvfin, hvu⟩ ENNReal.ofNat_ne_top
    (by simp) hV (lt_min hε one_pos)
  have hpg' := (elementaryWalsh.isPredictableField hp).sub hg
  replace hpg := (eLpNorm_trim hm
    (isPredictableField_iff.1 hpg').stronglyMeasurable).symm.trans_lt hpg
  refine ⟨p, hp, ?_⟩
  rw [← hpg'.eLpNorm_two_sq P T]
  calc _ < min ε 1 ^ 2 := ENNReal.pow_lt_pow_left two_ne_zero hpg
    _ ≤ min ε 1 := pow_le_of_le_one zero_le (min_le_right _ _) two_ne_zero
    _ ≤ ε := min_le_left _ _

/-- A predictable field of finite mean energy has a sequence of elementary approximants in mean
energy. -/
theorem exists_seq_tendsto_lintegral_fieldEnergy_sub [IsFiniteMeasure P] [SigmaFinite ν]
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (t₀ : ℝ)
    (hg : IsPredictableField ℱ g) (hfin : ∫⁻ ω, fieldEnergy ν g T ω ∂P ≠ ∞) :
    ∃ p : ℕ → (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ), (∀ n, p n ∈ elementaryWalsh ℱ t₀ W) ∧
      Tendsto (fun n ↦ ∫⁻ ω, fieldEnergy ν ((p n).1 - g) T ω ∂P) atTop (𝓝 0) := by
  have hr (n : ℕ) : 0 < ((n : ℝ≥0∞))⁻¹ := by simp
  choose p hp hpg using fun n ↦ exists_mem_lintegral_fieldEnergy_sub_lt W t₀ hg hfin (hr n)
  exact ⟨p, hp, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) fun n ↦ (hpg n).le⟩

/-- **Existence.** A predictable field whose energy up to `T` is almost surely finite has a Walsh
integral up to `T`. -/
theorem exists_isWalshIntegral [SigmaFinite ν] (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hg : IsPredictableField ℱ g) (hfin : ∀ᵐ ω ∂P, fieldEnergy ν g T ω < ∞) :
    ∃ I : Ω → ℝ, StronglyMeasurable I ∧ IsWalshIntegral ℱ t₀ W P T g I := by
  have := hW.isProbabilityMeasure
  have hr (n : ℕ) : 0 < ((n : ℝ≥0∞))⁻¹ := by simp
  have hcut (n : ℕ) : ∫⁻ ω, fieldEnergy ν (fieldEnergyCutoff ν n g) T ω ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) ((lintegral_mono fun ω ↦
      fieldEnergy_fieldEnergyCutoff_le hg n T ω).trans (by simp))
  choose p hp hpg using fun n : ℕ ↦
    exists_mem_lintegral_fieldEnergy_sub_lt W t₀ (hg.fieldEnergyCutoff n) (hcut n) (hr n)
  have hpm (n : ℕ) := elementaryWalsh.isPredictableField (hp n)
  -- the approximants converge to `g`, since almost surely the cutoffs are eventually inactive
  have h₁ : TendstoInFieldEnergy P ν T (fun n ↦ (p n).1 - fieldEnergyCutoff ν n g) atTop 0 :=
    tendstoInFieldEnergy_of_tendsto_lintegral (fun n ↦ (hpm n).sub (hg.fieldEnergyCutoff n)) .zero
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) fun n ↦ by simpa using (hpg n).le)
  have h₂ : TendstoInFieldEnergy P ν T (fun n : ℕ ↦ fieldEnergyCutoff ν n g) atTop g := by
    refine tendstoInFieldEnergy_iff.2 fun ε hε ↦ ?_
    refine tendsto_measure_ge_of_ae_eventually_le (F := 0) (fun n ↦ ?_)
      (fun _ ↦ measurable_const) (by simp [hε.not_ge]) ?_
    · exact (((hg.fieldEnergyCutoff n).sub hg).measurable_fieldEnergy T).mono (ℱ.le T) le_rfl
    · filter_upwards [hfin] with ω hω
      filter_upwards [ENNReal.tendsto_nat_nhds_top.eventually (eventually_ge_nhds hω)] with n hn
      refine (lintegral_congr_ae ?_).trans_le (lintegral_zero (μ := _)).le
      filter_upwards [Probability.ae_mem_Ioc_timeMeasure_prod ν T] with z hz
      simp [fieldEnergyCutoff_of_le hz.2 hn]
  have hpg' : TendstoInFieldEnergy P ν T (fun n ↦ (p n).1) atTop g := by
    simpa using h₁.add (fun n ↦ (hpm n).sub (hg.fieldEnergyCutoff n)) .zero h₂
  -- the integrals are Cauchy in probability
  obtain ⟨I, hI, hlim⟩ := exists_tendstoInMeasure_restrict_of_cauchy (μ := P)
    (u := fun n ↦ (p n).2 T)
    (fun n ↦ (elementaryWalsh.measurable hW.toIsIsonormal (hp n) T).aestronglyMeasurable)
    fun A _ _ ε hε ↦ by
      have hdiff := (hpg'.comp tendsto_fst).add (fun n ↦ hpm n.1) hg
        ((hpg'.comp tendsto_snd).const_smul (-1))
      have h := tendstoInMeasure_iff_dist.1 (elementaryWalsh.tendstoInMeasure_integral_zero hW
        (p := fun n : ℕ × ℕ ↦ p n.1 - p n.2) (T := T) (fun n ↦ sub_mem (hp n.1) (hp n.2))
        (by simpa [← sub_eq_add_neg, prod_atTop_atTop_eq] using hdiff)) ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun _ ↦ zero_le) fun n ↦ ?_
      simpa [dist_eq_norm] using Measure.restrict_apply_le A _
  exact ⟨I, hI, isWalshIntegral_iff.2 ⟨hg, p, hp, hpg', by
    simpa using hlim univ .univ (measure_lt_top P _)⟩⟩

namespace IsWalshIntegral

/-- Convergence of the mean energies of the differences to zero is convergence in `L²`. -/
private theorem tendsto_eLpNorm_field_sub [SFinite P] [SFinite ν] (hg : IsPredictableField ℱ g)
    {p : ℕ → (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ)} (hp : ∀ n, p n ∈ elementaryWalsh ℱ t₀ W)
    (h : Tendsto (fun n ↦ ∫⁻ ω, fieldEnergy ν ((p n).1 - g) T ω ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun z : (ℝ≥0 × Ω) × E ↦ ((p n).1 - g) z.1.1 z.2 z.1.2) 2
      (((Probability.timeMeasure T).prod P).prod ν)) atTop (𝓝 0) := by
  have h' := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0).comp h
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h'
  refine h'.congr fun m ↦ ?_
  rw [Function.comp_apply,
    ← ((elementaryWalsh.isPredictableField (hp m)).sub hg).eLpNorm_two_sq P T,
    ENNReal.pow_rpow_inv_natCast two_ne_zero]

/-- If elementary integrands converge to `g` in mean energy, their integrals converge to the Walsh
integral of `g` in `L²(P)`. -/
theorem tendsto_eLpNorm_sub_of_mem [SFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {p : ℕ → (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ)}
    (hp : ∀ n, p n ∈ elementaryWalsh ℱ t₀ W)
    (h : Tendsto (fun n ↦ ∫⁻ ω, fieldEnergy ν ((p n).1 - g) T ω ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((p n).2 T - I) 2 P) atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  have hpm (n : ℕ) := elementaryWalsh.isPredictableField (hp n)
  have hg := hI.isPredictableField
  set N := fun f : ℝ≥0 → E → Ω → ℝ ↦ eLpNorm (fun z : (ℝ≥0 × Ω) × E ↦ f z.1.1 z.2 z.1.2) 2
    (((Probability.timeMeasure T).prod P).prod ν)
  have hN := tendsto_eLpNorm_field_sub hg hp h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hN
    (fun _ ↦ zero_le) fun n ↦ ?_
  have hlim : TendstoInMeasure P (fun m ↦ (p n).2 T - (p m).2 T) atTop ((p n).2 T - I) :=
    (tendstoInMeasure_const _).sub (hI.tendstoInMeasure_of_mem hW hp
      (tendstoInFieldEnergy_of_tendsto_lintegral hpm hg h))
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  refine hlim.eLpNorm_le (.of_forall fun m ↦
    ((elementaryWalsh.measurable hW.toIsIsonormal (hp n) T).sub
      (elementaryWalsh.measurable hW.toIsIsonormal (hp m) T)).aestronglyMeasurable) ?_
  filter_upwards [hN.eventually_le_const (ENNReal.coe_pos.2 hδ)] with m hm
  calc eLpNorm ((p n).2 T - (p m).2 T) 2 P = N ((p n).1 - (p m).1) :=
        elementaryWalsh.eLpNorm_integral hW (sub_mem (hp n) (hp m)) T
    _ ≤ N ((p n).1 - g) + N ((p m).1 - g) := by
        refine (congrArg N (sub_sub_sub_cancel_right _ _ g).symm).trans_le ?_
        exact MeasureTheory.eLpNorm_sub_le one_le_two
    _ ≤ N ((p n).1 - g) + δ := by gcongr

/-- **The Walsh isometry**, as an equality of `L²` norms. -/
theorem eLpNorm_two [SigmaFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hfin : ∫⁻ ω, fieldEnergy ν g T ω ∂P ≠ ∞) :
    eLpNorm I 2 P = eLpNorm (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2) 2
      (((Probability.timeMeasure T).prod P).prod ν) := by
  have := hW.isProbabilityMeasure
  obtain ⟨p, hp, hpg⟩ :=
    exists_seq_tendsto_lintegral_fieldEnergy_sub W t₀ hI.isPredictableField hfin
  set N := fun f : ℝ≥0 → E → Ω → ℝ ↦ eLpNorm (fun z : (ℝ≥0 × Ω) × E ↦ f z.1.1 z.2 z.1.2) 2
    (((Probability.timeMeasure T).prod P).prod ν)
  have hd := hI.tendsto_eLpNorm_sub_of_mem hW hp hpg
  have hN := tendsto_eLpNorm_field_sub hI.isPredictableField hp hpg
  have h₁ : Tendsto (fun n ↦ eLpNorm ((p n).2 T) 2 P) atTop (𝓝 (eLpNorm I 2 P)) := by
    simpa using tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := 0)
      (hd.congr fun n ↦ eLpNorm_sub_comm _ _ _ _)
  have h₂ : Tendsto (fun n ↦ N (p n).1) atTop (𝓝 (N g)) := by
    simpa [N] using tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := 0)
      (U := fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2)
      (X := fun n (z : (ℝ≥0 × Ω) × E) ↦ (p n).1 z.1.1 z.2 z.1.2)
      (hN.congr fun n ↦ eLpNorm_sub_comm _ _ _ _)
  exact tendsto_nhds_unique h₁ (h₂.congr fun n ↦
    (elementaryWalsh.eLpNorm_integral hW (hp n) T).symm)

/-- **The Walsh isometry.** If the mean energy of `g` is finite, it is the second moment of the
Walsh integral of `g`. -/
theorem lintegral_enorm_sq [SigmaFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hfin : ∫⁻ ω, fieldEnergy ν g T ω ∂P ≠ ∞) :
    ∫⁻ ω, ‖I ω‖ₑ ^ 2 ∂P = ∫⁻ ω, fieldEnergy ν g T ω ∂P := by
  have := hW.isProbabilityMeasure
  rw [← hI.isPredictableField.eLpNorm_two_sq, ← hI.eLpNorm_two hW hfin,
    eLpNorm_two_sq_eq_lintegral (hI.aestronglyMeasurable hW.toIsIsonormal)]

/-- The Walsh integral of a field of finite mean energy is square integrable. -/
theorem memLp_two [SigmaFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hfin : ∫⁻ ω, fieldEnergy ν g T ω ∂P ≠ ∞) :
    MemLp I 2 P := by
  have := hW.isProbabilityMeasure
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, hI.eLpNorm_two hW hfin]
  exact ((hI.isPredictableField.memLp_two_iff P T).2 hfin).eLpNorm_lt_top

/-- The Walsh integral of a field of finite mean energy has mean zero. -/
theorem integral_eq_zero [SigmaFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hfin : ∫⁻ ω, fieldEnergy ν g T ω ∂P ≠ ∞) :
    ∫ ω, I ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  obtain ⟨p, hp, hpg⟩ :=
    exists_seq_tendsto_lintegral_fieldEnergy_sub W t₀ hI.isPredictableField hfin
  have h := tendsto_integral_of_L1' I
    (.of_forall fun n ↦ (elementaryWalsh.memLp_two_integral hW (hp n) T).integrable one_le_two)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hI.tendsto_eLpNorm_sub_of_mem hW hp hpg) (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  exact tendsto_nhds_unique h (by simp [elementaryWalsh.integral_eq_zero hW (hp _) T])

/-- The second moments of a Walsh integral and of its integrand agree. -/
private theorem integral_sq [SigmaFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hfin : ∫⁻ ω, fieldEnergy ν g T ω ∂P ≠ ∞) :
    ∫ ω, I ω ^ 2 ∂P = ∫ z, g z.1.1 z.2 z.1.2 ^ 2
      ∂((Probability.timeMeasure T).prod P).prod ν := by
  have h₁ := integral_norm_sq_eq_toReal_eLpNorm_sq (hI.aestronglyMeasurable hW.toIsIsonormal)
  have h₂ := integral_norm_sq_eq_toReal_eLpNorm_sq
    (m := ((Probability.timeMeasure T).prod P).prod ν)
    hI.isPredictableField.measurable.aestronglyMeasurable
  simp only [Real.norm_eq_abs, sq_abs] at h₁ h₂
  rw [h₁, h₂, hI.eLpNorm_two hW hfin]

/-- **The isometry in polarized form.** The covariance of the Walsh integrals of two fields of
finite mean energy is the scalar product of the fields in `L²((0, T] × Ω × E)`. -/
theorem integral_mul [SigmaFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hJ : IsWalshIntegral ℱ t₀ W P T h J) (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hg : ∫⁻ ω, fieldEnergy ν g T ω ∂P ≠ ∞) (hh : ∫⁻ ω, fieldEnergy ν h T ω ∂P ≠ ∞) :
    ∫ ω, I ω * J ω ∂P = ∫ z, g z.1.1 z.2 z.1.2 * h z.1.1 z.2 z.1.2
      ∂((Probability.timeMeasure T).prod P).prod ν := by
  have := hW.isProbabilityMeasure
  have hgL := (hI.isPredictableField.memLp_two_iff P T).2 hg
  have hhL := (hJ.isPredictableField.memLp_two_iff P T).2 hh
  have hgh := ((hI.isPredictableField.add hJ.isPredictableField).memLp_two_iff P T).1 (hgL.add hhL)
  rw [integral_mul_eq_polarization (hI.memLp_two hW hg) (hJ.memLp_two hW hh),
    integral_mul_eq_polarization hgL hhL, hI.integral_sq hW hg, hJ.integral_sq hW hh]
  exact congrArg (fun x ↦ (x - _ - _) / 2) ((hI.add hJ).integral_sq hW hgh)

end IsWalshIntegral

end TauCeti
