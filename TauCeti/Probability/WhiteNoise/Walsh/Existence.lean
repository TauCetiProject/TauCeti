/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.WhiteNoise.Walsh.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Local
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# The Walsh integral: existence and isometry

Let the spatial measure `ν` be σ-finite. Every predictable random field `g` with
`∫_(0,T] ∫_E g(s, y)² ν(dy) ds < ∞` almost surely has a Walsh integral against a space-time white
noise. If the mean of this energy is finite, the integral has mean zero and its second moment is the
mean energy, which is the isometry of Walsh.

The elementary integrands are dense among the predictable fields of finite mean energy, because the
rectangles `(r, r'] × B × A`, with `B ∈ ℱ r` and `A` of finite measure, generate the predictable
σ-algebra on `(0, T] × Ω × E`. A field whose energy is only almost surely finite is first switched
off when its energy exceeds `n`.

The two steps are those of the Itô integral against Brownian motion, in
`TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry` for finite mean energy and in
`TauCeti.Probability.BrownianMotion.Integral.Ito.Local` for almost surely finite energy. The density
of the elementary integrands corresponds to `TauCeti.SimpleProcess.exists_eLpNorm_sub_lt`.

## Main results

* `TauCeti.WhiteNoise.elementaryWalsh.exists_mem_lintegral_fieldEnergy_sub_lt`: density of the
  elementary integrands.
* `TauCeti.IsWalshIntegral.exists_of_tendsto`: a predictable field that is the limit in energy, in
  probability, of fields that have Walsh integrals has one.
* `TauCeti.exists_isWalshIntegral`: existence of the integral, and
  `TauCeti.exists_isWalshIntegral_iff`: the exact domain of the integral.
* `TauCeti.IsWalshIntegral.tendsto_eLpNorm_sub`: if the integrands converge in mean energy, the
  integrals converge in `L²`.
* `TauCeti.IsWalshIntegral.integral_eq_zero`: the mean is zero if the mean energy is finite.
* `TauCeti.IsWalshIntegral.lintegral_enorm_sq`, `TauCeti.IsWalshIntegral.integral_sq` and
  `TauCeti.IsWalshIntegral.integral_mul`: the isometry for finite mean energy, also in
  polarized form.

## References

* J. B. Walsh, *An introduction to stochastic partial differential equations*, École d'Été de
  Probabilités de Saint-Flour XIV, Lecture Notes in Mathematics 1180, Springer, 1986, Chapter 2.
* R. C. Dalang, L. Quer-Sardanyons, *Stochastic integrals for spde's: a comparison*,
  Expositiones Mathematicae 29 (2011), 67–109, §2.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991,
  §3.2, for the same two steps in the case of Brownian motion.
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
    · refine ⟨_, elementaryWalsh.step_mem hst (a := B.indicator fun _ ↦ 1)
        ⟨1, fun ω ↦ by by_cases h : ω ∈ B <;> simp [h]⟩
        ((measurable_const : Measurable[ℱ s] fun _ ↦ (1 : ℝ)).indicator hB) hA hνA.ne,
        .of_forall fun z ↦ ?_⟩
      by_cases h₁ : z.1.1 ∈ Ioc s t <;> by_cases h₂ : z.1.2 ∈ B <;> by_cases h₃ : z.2 ∈ A <;>
        simp [h₁, h₂, h₃, -mem_Ioc]
    · refine ⟨0, zero_mem _, .of_forall fun z ↦ ?_⟩
      simp [Ioc_eq_empty hts.not_gt]

/-- The integrand of a pair of an integrand and an integral process, as a function of `((s, ω), y)`.
This is linear in the pair. -/
private def uncurryIntegrand :
    (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ) →ₗ[ℝ] ((ℝ≥0 × Ω) × E → ℝ) where
  toFun p z := p.1 z.1.1 z.2 z.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [MeasurableSpace E] in
private theorem uncurryIntegrand_apply (p : (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ)) :
    uncurryIntegrand p = fun z ↦ p.1 z.1.1 z.2 z.1.2 :=
  rfl

namespace WhiteNoise.elementaryWalsh

/-- **Density of the elementary integrands.** A predictable field of finite mean energy is
approximated in mean energy by elementary integrands. -/
theorem exists_mem_lintegral_fieldEnergy_sub_lt [IsFiniteMeasure P] [SigmaFinite ν]
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (t₀ : ℝ)
    (hg : IsPredictableField ℱ g) (hfin : ∫⁻ ω, ν.fieldEnergy g T ω ∂P ≠ ∞) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ p ∈ elementaryWalsh ℱ t₀ W, ∫⁻ ω, ν.fieldEnergy (p.1 - g) T ω ∂P < ε := by
  set μ := ((Probability.timeMeasure T).prod P).prod ν
  let m : MeasurableSpace ((ℝ≥0 × Ω) × E) := ℱ.predictable.prod inferInstance
  have hm : m ≤ Prod.instMeasurableSpace :=
    MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl
  let 𝒞 : Set (Set ((ℝ≥0 × Ω) × E)) :=
    image2 (· ×ˢ ·) ℱ.elementarySets {A | MeasurableSet A ∧ ν A < ∞}
  have hgen : m = _ := ℱ.predictable_prod_eq_generateFrom ν
  have hS : ∀ s ∈ 𝒞, MeasurableSet[m] s := fun s hs ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hs
  have hV : ∀ s ∈ 𝒞, μ.trim hm s ≠ ∞ → ∀ c ∈ ({1} : Set ℝ),
      ∃ f ∈ (elementaryWalsh ℱ t₀ W).map uncurryIntegrand,
        f =ᵐ[μ.trim hm] s.indicator fun _ ↦ c := by
    rintro s hs - _ rfl
    have hsm := hS s hs
    obtain ⟨R, hR, A, hA, rfl⟩ := hs
    obtain ⟨p, hp, hpe⟩ := exists_mem_ae_eq_rectangle (P := P) W t₀ T hR hA.1 hA.2
    refine ⟨uncurryIntegrand p, Submodule.mem_map_of_mem hp, ?_⟩
    rw [uncurryIntegrand_apply]
    exact StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm
      (isPredictableField_iff.1 (elementaryWalsh.isPredictableField hp)).stronglyMeasurable
      ((measurable_const : Measurable[m] fun _ ↦ (1 : ℝ)).indicator hsm).stronglyMeasurable hpe
  have hgL : MemLp (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2) 2 (μ.trim hm) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_trim hm (isPredictableField_iff.1 hg).stronglyMeasurable]
    exact ((memLp_two_iff_lintegral_fieldEnergy_ne_top
      hg.measurable.aemeasurable).2 hfin).eLpNorm_lt_top
  obtain ⟨v, hv, hvu⟩ := ℱ.isCountablySpanning_elementarySets.prod
    ν.isCountablySpanning_measurableSet_measure_lt_top
  have hvfin (n : ℕ) : μ.trim hm (v n) < ∞ := by
    rw [trim_measurableSet_eq hm (hS _ (hv n))]
    obtain ⟨R, -, A, hA, h⟩ := hv n
    rw [← h, Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) hA.2
  obtain ⟨_, ⟨p, hp, rfl⟩, hpg⟩ := hgL.exists_mem_eLpNorm_sub_lt_of_isPiSystem
    (ℱ.isPiSystem_image2_prod_elementarySets ν) hgen ⟨v, hv, hvfin, hvu⟩ ENNReal.ofNat_ne_top
    (by simp) hV (lt_min hε one_pos)
  have hpg' := (elementaryWalsh.isPredictableField hp).sub hg
  have hsub : (uncurryIntegrand p - fun z ↦ g z.1.1 z.2 z.1.2) =
      fun z ↦ (p.1 - g) z.1.1 z.2 z.1.2 := by
    ext z
    simp only [uncurryIntegrand_apply, Pi.sub_apply]
  rw [hsub, eLpNorm_trim hm (isPredictableField_iff.1 hpg').stronglyMeasurable] at hpg
  refine ⟨p, hp, ?_⟩
  rw [← eLpNorm_two_sq_eq_lintegral_fieldEnergy hpg'.measurable.aemeasurable]
  exact (ENNReal.pow_lt_pow_left two_ne_zero hpg).trans_le
    ((pow_le_of_le_one zero_le (min_le_right _ _) two_ne_zero).trans (min_le_left _ _))

/-- A predictable field of finite mean energy has a sequence of elementary approximants in mean
energy. -/
theorem exists_seq_tendsto_lintegral_fieldEnergy_sub [IsFiniteMeasure P] [SigmaFinite ν]
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (t₀ : ℝ)
    (hg : IsPredictableField ℱ g) (hfin : ∫⁻ ω, ν.fieldEnergy g T ω ∂P ≠ ∞) :
    ∃ p : ℕ → (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ), (∀ n, p n ∈ elementaryWalsh ℱ t₀ W) ∧
      Tendsto (fun n ↦ ∫⁻ ω, ν.fieldEnergy ((p n).1 - g) T ω ∂P) atTop (𝓝 0) := by
  have hr (n : ℕ) : 0 < ((n : ℝ≥0∞))⁻¹ := by simp
  choose p hp hpg using fun n ↦ exists_mem_lintegral_fieldEnergy_sub_lt W t₀ hg hfin (hr n)
  exact ⟨p, hp, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) fun n ↦ (hpg n).le⟩

end WhiteNoise.elementaryWalsh

/-- **Completeness.** If fields that have Walsh integrals converge to a predictable field `g` in
energy, in probability, then `g` has a Walsh integral, and it is known at the time `T`. -/
theorem IsWalshIntegral.exists_of_tendsto [SFinite ν] {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {G : ι → ℝ≥0 → E → Ω → ℝ} {K : ι → Ω → ℝ}
    (hK : ∀ i, IsWalshIntegral ℱ t₀ W P T (G i) (K i)) (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hg : IsPredictableField ℱ g) (hG : TendstoInFieldEnergy P ν T G l g) :
    ∃ I : Ω → ℝ, StronglyMeasurable[ℱ T] I ∧ IsWalshIntegral ℱ t₀ W P T g I := by
  have := hW.isProbabilityMeasure
  obtain ⟨x, hx⟩ := l.exists_seq_tendsto
  have hGx := hG.comp hx
  -- the integrals are Cauchy in probability
  obtain ⟨I, -, hlim⟩ := exists_tendstoInMeasure_restrict_of_cauchy (μ := P)
    (u := fun n ↦ K (x n)) (fun n ↦ (hK (x n)).aestronglyMeasurable hW.toIsIsonormal)
    fun A _ _ ε hε ↦ by
      have hdiff := (hGx.comp tendsto_fst).sub
        (.of_forall fun n ω ↦
          (((hK (x n.1)).isPredictableField.sub hg).measurable_section ω).aemeasurable)
        (hGx.comp tendsto_snd)
      have h := tendstoInMeasure_iff_dist.1 (IsWalshIntegral.zero.tendstoInMeasure hW
        (fun n : ℕ × ℕ ↦ (hK (x n.1)).sub (hK (x n.2)))
        (by simpa [prod_atTop_atTop_eq] using hdiff)) ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun _ ↦ zero_le) fun n ↦ ?_
      simpa [dist_eq_norm] using Measure.restrict_apply_le A _
  have hI : IsWalshIntegral ℱ t₀ W P T g I := .of_tendsto (fun n ↦ hK (x n)) hg hGx (by
    simpa using hlim univ .univ (measure_lt_top P _))
  obtain ⟨J, hJ, hIJ⟩ := hI.aestronglyMeasurable_filtration hW
  exact ⟨J, hJ, hI.congr hg (.of_forall fun _ ↦ .of_forall fun _ ↦ rfl) hIJ⟩

/-- **Existence.** A predictable field whose energy up to `T` is almost surely finite has a Walsh
integral up to `T` that is known at the time `T`. -/
theorem exists_isWalshIntegral [SigmaFinite ν] (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hg : IsPredictableField ℱ g) (hfin : ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞) :
    ∃ I : Ω → ℝ, StronglyMeasurable[ℱ T] I ∧ IsWalshIntegral ℱ t₀ W P T g I := by
  have := hW.isProbabilityMeasure
  have hcut (n : ℕ) : ∫⁻ ω, ν.fieldEnergy (ν.fieldEnergyCutoff n g) T ω ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) ((lintegral_mono fun ω ↦
      Measure.fieldEnergy_fieldEnergyCutoff_le
        (hg.measurable_section ω).aemeasurable n).trans (by simp))
  -- the cutoffs have finite mean energy, so they are limits of elementary integrands
  have hK (n : ℕ) : ∃ K, IsWalshIntegral ℱ t₀ W P T (ν.fieldEnergyCutoff n g) K := by
    have hgn := hg.fieldEnergyCutoff (ν := ν) n
    obtain ⟨p, hp, hpg⟩ :=
      elementaryWalsh.exists_seq_tendsto_lintegral_fieldEnergy_sub W t₀ hgn (hcut n)
    obtain ⟨K, -, hK⟩ := IsWalshIntegral.exists_of_tendsto
      (fun m ↦ isWalshIntegral_of_mem (hp m) T) hW hgn
      (tendstoInFieldEnergy_of_tendsto_lintegral (.of_forall fun m ↦
        ((((elementaryWalsh.isPredictableField (hp m)).sub hgn).measurable_fieldEnergy T).mono
          (ℱ.le T) le_rfl).aemeasurable) hpg)
    exact ⟨K, hK⟩
  choose K hK using hK
  exact IsWalshIntegral.exists_of_tendsto hK hW hg (hg.tendstoInFieldEnergy_fieldEnergyCutoff hfin)

/-- A field has a Walsh integral up to `T` exactly when it is predictable and its energy up to `T`
is almost surely finite. -/
theorem exists_isWalshIntegral_iff [SigmaFinite ν] (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) :
    (∃ I, IsWalshIntegral ℱ t₀ W P T g I) ↔
      IsPredictableField ℱ g ∧ ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞ :=
  ⟨fun ⟨_, hI⟩ ↦ ⟨hI.isPredictableField, hI.ae_fieldEnergy_lt_top⟩, fun ⟨hg, hfin⟩ ↦
    (exists_isWalshIntegral hW hg hfin).imp fun _ h ↦ h.2⟩

namespace IsWalshIntegral

/-- A field with a Walsh integral up to `T` has one up to every earlier time `S`, which is known at
the time `S`. -/
theorem exists_of_le [SFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {S : ℝ≥0} (hS : S ≤ T) :
    ∃ J : Ω → ℝ, StronglyMeasurable[ℱ S] J ∧ IsWalshIntegral ℱ t₀ W P S g J := by
  obtain ⟨hg, p, hp, hpg, -⟩ := isWalshIntegral_iff.1 hI
  exact exists_of_tendsto (fun n ↦ isWalshIntegral_of_mem (hp n) S) hW hg (hpg.mono_horizon hS)

/-- The elementary case of `tendsto_eLpNorm_sub`, from which the isometry is deduced. -/
private theorem tendsto_eLpNorm_sub_of_mem [SFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {p : ℕ → (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ)}
    (hp : ∀ n, p n ∈ elementaryWalsh ℱ t₀ W)
    (h : Tendsto (fun n ↦ ∫⁻ ω, ν.fieldEnergy ((p n).1 - g) T ω ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((p n).2 T - I) 2 P) atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  have hpm (n : ℕ) := elementaryWalsh.isPredictableField (hp n)
  have hg := hI.isPredictableField
  set N := fun f : ℝ≥0 → E → Ω → ℝ ↦ eLpNorm (fun z : (ℝ≥0 × Ω) × E ↦ f z.1.1 z.2 z.1.2) 2
    (((Probability.timeMeasure T).prod P).prod ν)
  have hN := tendsto_eLpNorm_sub_of_tendsto_lintegral_fieldEnergy
    (.of_forall fun n ↦ ((hpm n).sub hg).measurable.aemeasurable) h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hN
    (fun _ ↦ zero_le) fun n ↦ ?_
  have hlim : TendstoInMeasure P (fun m ↦ (p n).2 T - (p m).2 T) atTop ((p n).2 T - I) :=
    (tendstoInMeasure_const _).sub (hI.tendstoInMeasure hW
      (fun m ↦ isWalshIntegral_of_mem (hp m) T)
      (tendstoInFieldEnergy_of_tendsto_lintegral (.of_forall fun m ↦ ((((hpm m).sub
        hg).measurable_fieldEnergy T).mono (ℱ.le T) le_rfl).aemeasurable) h))
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  refine hlim.eLpNorm_le (.of_forall fun m ↦
    ((elementaryWalsh.measurable_snd_apply hW.toIsIsonormal (hp n) T).sub
      (elementaryWalsh.measurable_snd_apply hW.toIsIsonormal (hp m) T)).aestronglyMeasurable) ?_
  filter_upwards [hN.eventually_le_const (ENNReal.coe_pos.2 hδ)] with m hm
  calc eLpNorm ((p n).2 T - (p m).2 T) 2 P = N ((p n).1 - (p m).1) :=
        elementaryWalsh.eLpNorm_snd_apply hW (sub_mem (hp n) (hp m)) T
    _ ≤ N ((p n).1 - g) + N ((p m).1 - g) := by
        refine (congrArg N (sub_sub_sub_cancel_right _ _ g).symm).trans_le ?_
        exact MeasureTheory.eLpNorm_sub_le one_le_two
    _ ≤ N ((p n).1 - g) + δ := by gcongr

/-- **The Walsh isometry**, as an equality of `L²` norms: if the mean energy of `g` is finite, the
norm of its Walsh integral in `L²(P)` is the norm of `g` in `L²((0, T] × Ω × E)`. -/
theorem eLpNorm_eq [SigmaFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hfin : ∫⁻ ω, ν.fieldEnergy g T ω ∂P ≠ ∞) :
    eLpNorm I 2 P = eLpNorm (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2) 2
      (((Probability.timeMeasure T).prod P).prod ν) := by
  have := hW.isProbabilityMeasure
  obtain ⟨p, hp, hpg⟩ :=
    elementaryWalsh.exists_seq_tendsto_lintegral_fieldEnergy_sub W t₀ hI.isPredictableField hfin
  set N := fun f : ℝ≥0 → E → Ω → ℝ ↦ eLpNorm (fun z : (ℝ≥0 × Ω) × E ↦ f z.1.1 z.2 z.1.2) 2
    (((Probability.timeMeasure T).prod P).prod ν)
  have hd := hI.tendsto_eLpNorm_sub_of_mem hW hp hpg
  have hN := tendsto_eLpNorm_sub_of_tendsto_lintegral_fieldEnergy (.of_forall fun n ↦
    ((elementaryWalsh.isPredictableField (hp n)).sub
      hI.isPredictableField).measurable.aemeasurable) hpg
  have h₁ : Tendsto (fun n ↦ eLpNorm ((p n).2 T) 2 P) atTop (𝓝 (eLpNorm I 2 P)) := by
    simpa using tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := 0)
      (hd.congr fun n ↦ eLpNorm_sub_comm _ _ _ _)
  have h₂ : Tendsto (fun n ↦ N (p n).1) atTop (𝓝 (N g)) := by
    simpa [N] using tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := 0)
      (U := fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2)
      (X := fun n (z : (ℝ≥0 × Ω) × E) ↦ (p n).1 z.1.1 z.2 z.1.2)
      (hN.congr fun n ↦ eLpNorm_sub_comm _ _ _ _)
  exact tendsto_nhds_unique h₁ (h₂.congr fun n ↦
    (elementaryWalsh.eLpNorm_snd_apply hW (hp n) T).symm)

/-- **Continuity in `L²`.** If the integrands of Walsh integrals converge in mean energy to an
integrand that has a Walsh integral, then the integrals converge to it in `L²(P)`. -/
theorem tendsto_eLpNorm_sub [SigmaFinite ν] {ι : Type*} {l : Filter ι}
    {G : ι → ℝ≥0 → E → Ω → ℝ} {K : ι → Ω → ℝ} (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hK : ∀ i, IsWalshIntegral ℱ t₀ W P T (G i) (K i))
    (h : Tendsto (fun i ↦ ∫⁻ ω, ν.fieldEnergy (G i - g) T ω ∂P) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (K i - I) 2 P) l (𝓝 0) := by
  have := hW.isProbabilityMeasure
  refine (tendsto_eLpNorm_sub_of_tendsto_lintegral_fieldEnergy (.of_forall fun i ↦
    ((hK i).isPredictableField.sub hI.isPredictableField).measurable.aemeasurable) h).congr' ?_
  filter_upwards [h.eventually_ne ENNReal.zero_ne_top] with i hi
  exact (((hK i).sub hI).eLpNorm_eq hW hi).symm

/-- **The Walsh isometry.** If the mean energy of `g` is finite, it is the second moment of the
Walsh integral of `g`. -/
theorem lintegral_enorm_sq [SigmaFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hfin : ∫⁻ ω, ν.fieldEnergy g T ω ∂P ≠ ∞) :
    ∫⁻ ω, ‖I ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ν.fieldEnergy g T ω ∂P := by
  have := hW.isProbabilityMeasure
  rw [← eLpNorm_two_sq_eq_lintegral_fieldEnergy hI.isPredictableField.measurable.aemeasurable,
    ← hI.eLpNorm_eq hW hfin,
    eLpNorm_two_sq_eq_lintegral (hI.aestronglyMeasurable hW.toIsIsonormal)]

/-- The Walsh integral of a field of finite mean energy is square integrable. -/
theorem memLp_two [SigmaFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hfin : ∫⁻ ω, ν.fieldEnergy g T ω ∂P ≠ ∞) :
    MemLp I 2 P := by
  have := hW.isProbabilityMeasure
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, hI.eLpNorm_eq hW hfin]
  exact ((memLp_two_iff_lintegral_fieldEnergy_ne_top
    hI.isPredictableField.measurable.aemeasurable).2 hfin).eLpNorm_lt_top

/-- The Walsh integral of a field of finite mean energy has mean zero. -/
theorem integral_eq_zero [SigmaFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hfin : ∫⁻ ω, ν.fieldEnergy g T ω ∂P ≠ ∞) :
    ∫ ω, I ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  obtain ⟨p, hp, hpg⟩ :=
    elementaryWalsh.exists_seq_tendsto_lintegral_fieldEnergy_sub W t₀ hI.isPredictableField hfin
  have h := tendsto_integral_of_L1' I
    (.of_forall fun n ↦ (elementaryWalsh.memLp_two_snd_apply hW (hp n) T).integrable one_le_two)
    (MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm one_le_two
      (hI.tendsto_eLpNorm_sub_of_mem hW hp hpg))
  exact tendsto_nhds_unique h (by simp [elementaryWalsh.integral_snd_apply_eq_zero hW (hp _) T])

/-- **The Walsh isometry**, for Bochner integrals: the second moment of the Walsh integral of a
field of finite mean energy is the integral of the squared field over `(0, T] × Ω × E`. -/
theorem integral_sq [SigmaFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hfin : ∫⁻ ω, ν.fieldEnergy g T ω ∂P ≠ ∞) :
    ∫ ω, I ω ^ 2 ∂P = ∫ z, g z.1.1 z.2 z.1.2 ^ 2
      ∂((Probability.timeMeasure T).prod P).prod ν := by
  have := hW.isProbabilityMeasure
  rw [integral_sq_eq_toReal_lintegral_enorm (hI.aestronglyMeasurable hW.toIsIsonormal),
    integral_sq_eq_toReal_lintegral_enorm hI.isPredictableField.measurable.aestronglyMeasurable,
    hI.lintegral_enorm_sq hW hfin,
    lintegral_fieldEnergy hI.isPredictableField.measurable.aemeasurable]

/-- **The isometry in polarized form.** The covariance of the Walsh integrals of two fields of
finite mean energy is the scalar product of the fields in `L²((0, T] × Ω × E)`. -/
theorem integral_mul [SigmaFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hJ : IsWalshIntegral ℱ t₀ W P T h J) (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hg : ∫⁻ ω, ν.fieldEnergy g T ω ∂P ≠ ∞) (hh : ∫⁻ ω, ν.fieldEnergy h T ω ∂P ≠ ∞) :
    ∫ ω, I ω * J ω ∂P = ∫ z, g z.1.1 z.2 z.1.2 * h z.1.1 z.2 z.1.2
      ∂((Probability.timeMeasure T).prod P).prod ν := by
  have := hW.isProbabilityMeasure
  have hgm := hI.isPredictableField
  have hhm := hJ.isPredictableField
  have hgL := (memLp_two_iff_lintegral_fieldEnergy_ne_top hgm.measurable.aemeasurable).2 hg
  have hhL := (memLp_two_iff_lintegral_fieldEnergy_ne_top hhm.measurable.aemeasurable).2 hh
  have hadd := (hI.add hJ).integral_sq hW
    ((memLp_two_iff_lintegral_fieldEnergy_ne_top
      (hgm.add hhm).measurable.aemeasurable).1 (hgL.add hhL))
  have hsub := (hI.sub hJ).integral_sq hW
    ((memLp_two_iff_lintegral_fieldEnergy_ne_top
      (hgm.sub hhm).measurable.aemeasurable).1 (hgL.sub hhL))
  simp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [(hI.memLp_two hW hg).integral_mul_eq_integral_sq_sub_integral_sq_div_four
      (hJ.memLp_two hW hh),
    hgL.integral_mul_eq_integral_sq_sub_integral_sq_div_four hhL, hadd, hsub]

end IsWalshIntegral

end TauCeti
