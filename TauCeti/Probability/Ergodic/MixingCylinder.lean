/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Dynamics.Ergodic.Factor
public import TauCeti.Dynamics.Ergodic.IsomorphicModNull
public import TauCeti.Dynamics.Ergodic.MixingOfOrder

import TauCeti.MeasureTheory.Function.ConditionalExpectation.Partition
import TauCeti.MeasureTheory.MeasurableSpace.Iterate
import TauCeti.Probability.Martingale.Convergence

/-!
# Rokhlin exactness and cylinder-filtration distortion criteria

A measure-preserving endomorphism `T` on `(Ω, μ)` is *exact* in the sense of Rokhlin
(`TauCeti.IsExact T μ`) if every set in its pullback tail σ-algebra `⨅ n : ℕ, mΩ.comap (T^[n])`
is `μ`-null or `μ`-conull. Exactness is strictly noninvertible
(`TauCeti.not_isExact_of_leftInverse`, `TauCeti.not_isExact_of_measurableEquiv`), passes to
positive iterates (`TauCeti.IsExact.iterate`) and almost-everywhere factors
(`TauCeti.IsFactorMap.isExact`), is invariant under isomorphism mod 0
(`TauCeti.IsIsomorphicModNull.isExact_iff`), implies ergodicity without finiteness assumptions on
`μ` (`TauCeti.IsExact.ergodic`), and implies mixing of every order on zero or probability spaces
(`TauCeti.IsExact.isMixingOfOrder`), in particular strong mixing (`k = 1`).

For generating cylinder filtrations, Lévy's upward theorem recovers indicators from their
conditional expectations (`TauCeti.tendsto_ae_condExp_indicator_of_measurableSet_inter_conull`), so
uniform positive cellwise density forces a set to be conull
(`TauCeti.measure_compl_eq_zero_of_forall_cell_lower_bound`). Combining this with bounded cylinder
distortion yields the Rényi–Rokhlin exactness criteria (`TauCeti.isExact_of_cylinder_distortion`,
`TauCeti.isExact_of_cylinder_distortion_of_measure_equiv`).

## References

* O. Sarig, *Introduction to the transfer operator method*, lecture notes, Appendix A.2.
* V. A. Rokhlin, *Exact endomorphisms of a Lebesgue space*, Izv. Akad. Nauk SSSR Ser. Mat. 25
  (1961), 499–530.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

/-! ### Pullback tail σ-algebras and Rokhlin exactness -/

section Exactness

variable {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {T : Ω → Ω}

/-- Every set measurable for the pullback tail σ-algebra `⨅ n, mΩ.comap (T^[n])` has a
measurable `n`-step preimage representative for every `n : ℕ`. -/
theorem exists_preimage_eq_of_measurableSet_iInf_comap {B : Set Ω}
    (hB : MeasurableSet[⨅ n : ℕ, mΩ.comap (T^[n])] B) (n : ℕ) :
    ∃ Bₙ : Set Ω, MeasurableSet Bₙ ∧ B = T^[n] ⁻¹' Bₙ :=
  let ⟨Bₙ, hBₙ, heq⟩ :=
    MeasurableSpace.measurableSet_comap.mp ((iInf_le (fun k : ℕ ↦ mΩ.comap (T^[k])) n) B hB)
  ⟨Bₙ, hBₙ, heq.symm⟩

/-- The invariant σ-algebra of any map is contained in its pullback tail σ-algebra. -/
theorem invariants_le_iInf_comap_iterate (T : Ω → Ω) :
    MeasurableSpace.invariants T ≤ ⨅ n : ℕ, mΩ.comap (T^[n]) :=
  le_iInf fun n A ⟨hAm, hAinv⟩ ↦ MeasurableSpace.measurableSet_comap.mpr
    ⟨A, hAm, Function.IsFixedPt.preimage_iterate hAinv n⟩

/-- A measure-preserving map `T` on `(Ω, μ)` is *exact* (in the sense of Rokhlin) if every set
measurable for the pullback tail σ-algebra `⨅ n : ℕ, mΩ.comap (T^[n])` is `μ`-null or `μ`-conull. -/
structure IsExact (T : Ω → Ω) (μ : Measure Ω) : Prop extends MeasurePreserving T μ μ where
  /-- Every set in the pullback tail σ-algebra is null or conull. -/
  tail_zero_one : ∀ ⦃A : Set Ω⦄, MeasurableSet[⨅ n : ℕ, mΩ.comap (T^[n])] A →
    μ A = 0 ∨ μ Aᶜ = 0

private theorem iInf_comap_iterate_le (T : Ω → Ω) : (⨅ n : ℕ, mΩ.comap (T^[n])) ≤ mΩ :=
  (iInf_le (fun n : ℕ ↦ mΩ.comap (T^[n])) 0).trans (by
    rw [Function.iterate_zero, MeasurableSpace.comap_id])

/-- Every measurable map is exact for the zero measure. -/
theorem IsExact.zero_measure (hT : Measurable T) : IsExact T (0 : Measure Ω) where
  measurable := hT
  map_eq := Measure.map_zero T
  tail_zero_one _ _ := Or.inl rfl

/-- For a zero or probability measure, every tail-measurable set of an exact map has measure `0`
or `1`. -/
theorem IsExact.tail_measure_zero_or_one [IsZeroOrProbabilityMeasure μ] (h : IsExact T μ)
    {A : Set Ω} (hA : MeasurableSet[⨅ n : ℕ, mΩ.comap (T^[n])] A) : μ A = 0 ∨ μ A = 1 :=
  (eq_zero_or_isProbabilityMeasure μ).elim (fun h0 ↦ Or.inl (by simp [h0])) fun _ ↦
    (h.tail_zero_one hA).imp_right (prob_compl_eq_zero_iff (iInf_comap_iterate_le T A hA)).mp

/-- Every exact measure-preserving map is ergodic (requiring no finiteness assumption on `μ`). -/
theorem IsExact.ergodic (h : IsExact T μ) : Ergodic T μ :=
  Ergodic.of_preimage_eq h.toMeasurePreserving fun A hA hinv ↦ by
    rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
    exact h.tail_zero_one (invariants_le_iInf_comap_iterate T A ⟨hA, hinv⟩)

/-- Every positive iterate of an exact map is exact. -/
theorem IsExact.iterate (h : IsExact T μ) {k : ℕ} (hk : k ≠ 0) : IsExact (T^[k]) μ :=
  ⟨h.toMeasurePreserving.iterate k, fun A hA ↦ h.tail_zero_one <| (le_iInf fun m ↦
    (iInf_le _ m).trans (by
      rw [← Function.iterate_mul]
      exact MeasurableSpace.antitone_comap_iterate h.measurable.comap_le
        (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hk))) :
      (⨅ n : ℕ, mΩ.comap ((T^[k])^[n])) ≤ ⨅ m : ℕ, mΩ.comap (T^[m])) A hA⟩

/-- **Exactness passes to factors.** A factor `S` of an exact system is exact, provided `S` is
measurable. -/
theorem IsFactorMap.isExact {S : Ω' → Ω'} {π : Ω → Ω'} (hf : IsFactorMap π T S μ ν)
    (hT : IsExact T μ) (hS : Measurable S) : IsExact S ν := by
  refine ⟨hf.measurePreserving_target hT.toMeasurePreserving hS, fun B hB ↦ ?_⟩
  have hBm : MeasurableSet B := iInf_comap_iterate_le S B hB
  choose Bₙ hBₙ hBeq using exists_preimage_eq_of_measurableSet_iInf_comap hB
  let A : Set Ω := limsup (fun n : ℕ ↦ T^[n] ⁻¹' (π ⁻¹' Bₙ n)) atTop
  have hAm : MeasurableSet[⨅ n : ℕ, mΩ.comap (T^[n])] A := by
    refine MeasurableSpace.measurableSet_iInf.mpr fun N ↦ ?_
    rw [show A = limsup (fun k : ℕ ↦ T^[k + N] ⁻¹' (π ⁻¹' Bₙ (k + N))) atTop from
      (limsup_nat_add _ N).symm]
    refine @MeasurableSet.measurableSet_limsup Ω (mΩ.comap (T^[N])) _ fun k ↦ ?_
    refine MeasurableSpace.measurableSet_comap.mpr
      ⟨T^[k] ⁻¹' (π ⁻¹' Bₙ (k + N)),
        ((hBₙ _).preimage hf.measurePreserving.measurable).preimage (hT.measurable.iterate k), ?_⟩
    ext ω
    simp only [mem_preimage, Function.iterate_add_apply]
  have hAeq : A =ᵐ[μ] π ⁻¹' B := by
    filter_upwards [ae_all_iff.mpr fun n ↦
      hf.comp_iterate_ae_eq hT.toMeasurePreserving.quasiMeasurePreserving n] with ω hω
    have hmem (n : ℕ) : ω ∈ T^[n] ⁻¹' (π ⁻¹' Bₙ n) ↔ ω ∈ π ⁻¹' B := by
      have hωn : π (T^[n] ω) = S^[n] (π ω) := hω n
      simp only [mem_preimage, hωn]
      rw [hBeq n, mem_preimage]
    simp [A, mem_limsup_iff_frequently_mem, hmem]
  exact (hT.tail_zero_one hAm).imp
    (fun h0 ↦ by rw [← hf.measurePreserving.measure_preimage hBm.nullMeasurableSet,
      ← measure_congr hAeq, h0])
    (fun h1 ↦ by rw [← hf.measurePreserving.measure_preimage hBm.compl.nullMeasurableSet,
      preimage_compl, ← measure_congr hAeq.compl, h1])

/-- **Exactness is invariant under isomorphism mod 0** of measurable systems. -/
theorem IsIsomorphicModNull.isExact_iff {S : Ω' → Ω'} (h : IsIsomorphicModNull T μ S ν)
    (hTm : Measurable T) (hSm : Measurable S) : IsExact T μ ↔ IsExact S ν := by
  obtain ⟨e⟩ := isIsomorphicModNull_iff_nonempty.mp h
  exact ⟨fun hT ↦ e.isFactorMap.isExact hT hSm, fun hS ↦ e.isFactorMap_invFun.isExact hS hTm⟩

/-- **Exactness is strictly noninvertible.** No map admitting a measurable left inverse is exact on
a space having a measurable set that is neither null nor conull. -/
theorem not_isExact_of_leftInverse {g : Ω → Ω} (hg : Measurable g) (hinv : LeftInverse g T)
    {A : Set Ω} (hA : MeasurableSet A) (h0 : μ A ≠ 0) (h1 : μ Aᶜ ≠ 0) : ¬ IsExact T μ :=
  fun hex ↦ (hex.tail_zero_one (MeasurableSpace.measurableSet_iInf.mpr fun n ↦
    MeasurableSpace.measurableSet_comap.mpr
      ⟨(g^[n]) ⁻¹' A, hA.preimage (hg.iterate n), by
        ext ω
        simp only [mem_preimage]
        rw [(hinv.iterate n) ω]⟩)).elim h0 h1

/-- No measurable equivalence is exact on a space having a measurable set that is neither null nor
conull. -/
theorem not_isExact_of_measurableEquiv (e : Ω ≃ᵐ Ω) {A : Set Ω} (hA : MeasurableSet A)
    (h0 : μ A ≠ 0) (h1 : μ Aᶜ ≠ 0) : ¬ IsExact e μ :=
  not_isExact_of_leftInverse e.symm.measurable e.symm_apply_apply hA h0 h1

/-- Any measurable map fixing `x` is exact for the Dirac probability measure at `x`. -/
theorem isExact_dirac (hT : Measurable T) {x : Ω} (hx : T x = x) :
    IsExact T (Measure.dirac x) := by
  refine ⟨⟨hT, by rw [Measure.map_dirac' hT x, hx]⟩, fun A hA ↦ ?_⟩
  have hAm : MeasurableSet A := iInf_comap_iterate_le T A hA
  by_cases hmem : x ∈ A
  · exact Or.inr (by simp [Measure.dirac_apply' _ hAm.compl, hmem])
  · exact Or.inl (by simp [Measure.dirac_apply' _ hAm, hmem])

/-- The identity on any Dirac probability measure is exact. -/
theorem isExact_id_dirac (x : Ω) : IsExact id (Measure.dirac x) :=
  isExact_dirac measurable_id rfl

private theorem IsExact.tendsto_measureReal_iInter [IsZeroOrProbabilityMeasure μ]
    (h : IsExact T μ) : ∀ (k : ℕ) ⦃A : Fin (k + 1) → Set Ω⦄, (∀ i, MeasurableSet (A i)) →
      Tendsto (fun g : Fin k → ℕ ↦ μ.real (⋂ i, T^[Fin.partialSum g i] ⁻¹' A i))
        (Filter.pi fun _ ↦ atTop) (𝓝 (∏ i, μ.real (A i)))
  | 0, A, hA =>
    (isMixingOfOrder_zero_iff.mpr h.toMeasurePreserving).tendsto_measureReal_iInter hA
  | k + 1, A, hA => by
    set D : (Fin k → ℕ) → Set Ω :=
      fun g ↦ ⋂ j : Fin (k + 1), T^[Fin.partialSum g j] ⁻¹' A j.succ with hD
    have hsplit (g : Fin (k + 1) → ℕ) :
        ⋂ i, T^[Fin.partialSum g i] ⁻¹' A i = A 0 ∩ T^[g 0] ⁻¹' D (Fin.tail g) := by
      ext x
      simp only [mem_iInter, mem_preimage, mem_inter_iff, hD, Fin.forall_fin_succ,
        Fin.partialSum_zero, Function.iterate_zero_apply, Fin.partialSum_succ']
      simp only [add_comm (g 0), Function.iterate_add_apply, Function.iterate_zero_apply]
    have hDm (g : Fin k → ℕ) : MeasurableSet (D g) :=
      MeasurableSet.iInter fun j ↦ (hA j.succ).preimage (h.measurable.iterate _)
    have hIH : Tendsto (fun g : Fin (k + 1) → ℕ ↦ μ.real (D (Fin.tail g)))
        (Filter.pi fun _ ↦ atTop) (𝓝 (∏ j : Fin (k + 1), μ.real (A j.succ))) :=
      (h.tendsto_measureReal_iInter k fun j ↦ hA j.succ).comp
        (tendsto_pi.mpr fun j ↦ tendsto_eval_pi _ j.succ)
    have hdec : Tendsto (fun g : Fin (k + 1) → ℕ ↦
        μ.real (A 0 ∩ T^[g 0] ⁻¹' D (Fin.tail g)) - μ.real (A 0) * μ.real (D (Fin.tail g)))
        (Filter.pi fun _ ↦ atTop) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_forall_abs_measureReal_inter_sub_mul_le_of_forall_zero_or_one_iInf
        (MeasurableSpace.antitone_comap_iterate h.measurable.comap_le)
        (by rw [Function.iterate_zero, MeasurableSpace.comap_id])
        (fun _ hS ↦ h.tail_measure_zero_or_one hS) (hA 0) (half_pos hε)
      filter_upwards [(tendsto_eval_pi (fun _ ↦ (atTop : Filter ℕ)) 0).eventually
        (eventually_ge_atTop N)] with g hg
      have hB : MeasurableSet[mΩ.comap (T^[N])] (T^[g 0] ⁻¹' D (Fin.tail g)) :=
        MeasurableSpace.antitone_comap_iterate h.measurable.comap_le hg _
          ⟨D (Fin.tail g), hDm _, rfl⟩
      have hmass : μ.real (T^[g 0] ⁻¹' D (Fin.tail g)) = μ.real (D (Fin.tail g)) :=
        (h.toMeasurePreserving.iterate (g 0)).measureReal_preimage (hDm _).nullMeasurableSet
      rw [Real.dist_eq, sub_zero, ← hmass]
      exact (hN _ hB).trans_lt (half_lt_self hε)
    have hlim := hdec.add (hIH.const_mul (μ.real (A 0)))
    rw [zero_add, ← Fin.prod_univ_succ (fun i ↦ μ.real (A i))] at hlim
    refine hlim.congr fun g ↦ ?_
    rw [hsplit]
    ring

/-- **Exactness implies mixing of all orders.** Every exact map on a zero or probability measure
space is mixing of every order `k` (in particular, taking `k = 1` gives strong mixing). -/
theorem IsExact.isMixingOfOrder [IsZeroOrProbabilityMeasure μ] (h : IsExact T μ) (k : ℕ) :
    IsMixingOfOrder T μ k :=
  ⟨h.toMeasurePreserving, h.tendsto_measureReal_iInter k⟩

end Exactness

/-! ### Cylinder filtrations and Rényi–Rokhlin distortion criteria for exactness -/

section CylinderExactness

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ m : Measure Ω} {T : Ω → Ω}

/-- **Cylinder conditional expectations recover indicators.** Along a σ-finite filtration `ℱ`, if
`B ∩ D` is measurable for `⨆ n, ℱ n` on a conull domain `D` and `μ B ≠ ∞`, then
`μ[1_B | ℱ n] → 1_B` almost everywhere. -/
theorem tendsto_ae_condExp_indicator_of_measurableSet_inter_conull (ℱ : Filtration ℕ mΩ)
    [SigmaFiniteFiltration μ ℱ] {D B : Set Ω} (hD : μ Dᶜ = 0)
    (hBD : MeasurableSet[⨆ n, ℱ n] (B ∩ D)) (hBfin : μ B ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ μ[B.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] x) atTop
      (𝓝 (B.indicator (fun _ ↦ (1 : ℝ)) x)) := by
  have hae : B.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ] (B ∩ D).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [mem_ae_iff.mpr hD] with x hx
    by_cases hxB : x ∈ B <;> simp [hx, hxB]
  have hBDfin : μ (B ∩ D) ≠ ∞ := ne_top_of_le_ne_top hBfin (measure_mono inter_subset_left)
  have hint : Integrable ((B ∩ D).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrableOn_const hBDfin).integrable_indicator (iSup_le ℱ.le _ hBD)
  have : SigmaFinite (μ.trim (iSup_le ℱ.le)) := sigmaFiniteTrim_mono (iSup_le ℱ.le) (le_iSup ℱ 0)
  have hsup : μ[B.indicator (fun _ ↦ (1 : ℝ)) | ⨆ n, ℱ n] =ᵐ[μ]
      B.indicator (fun _ ↦ (1 : ℝ)) :=
    (condExp_congr_ae hae).trans
      ((EventuallyEq.of_eq (condExp_of_stronglyMeasurable (iSup_le ℱ.le)
        (stronglyMeasurable_const.indicator hBD) hint)).trans hae.symm)
  filter_upwards [MeasureTheory.tendsto_ae_condExp_iSup (μ := μ) (ℱ := ℱ)
    (B.indicator (fun _ ↦ (1 : ℝ))), hsup] with x hx hxeq
  rwa [hxeq] at hx

/-- A positive uniform lower bound on conditional expectations along a filtration generating
`B ∩ D` on a conull set `D` forces `B` to be conull. No finiteness or σ-finiteness assumption on
`μ` is needed: whenever a level fails σ-finiteness or `1_B` is not integrable, the conditional
expectation vanishes and forces `μ = 0`. -/
theorem measure_compl_eq_zero_of_ae_le_condExp_indicator (ℱ : Filtration ℕ mΩ)
    {D B : Set Ω} (hD : μ Dᶜ = 0)
    (hBD : MeasurableSet[⨆ n, ℱ n] (B ∩ D)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ n, ∀ᵐ x ∂μ, c ≤ μ[B.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] x) : μ Bᶜ = 0 := by
  have hzero (n : ℕ) (h0 : μ[B.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] = 0) : μ Bᶜ = 0 := by
    have hbot : ∀ᵐ _ ∂μ, False := by
      filter_upwards [hle n] with _ hx
      rw [h0, Pi.zero_apply] at hx
      linarith
    exact measure_mono_null (subset_univ _) (by simpa using ae_iff.mp hbot)
  by_cases hsf : ∀ n, SigmaFinite (μ.trim (ℱ.le n))
  · have : SigmaFiniteFiltration μ ℱ := ⟨hsf⟩
    by_cases hBfin : μ B = ∞
    · refine hzero 0 (condExp_of_not_integrable fun hint ↦ ?_)
      have hae : B.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ] (B ∩ D).indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [mem_ae_iff.mpr hD] with x hx
        by_cases hxB : x ∈ B <;> simp [hx, hxB]
      have hfin : μ (B ∩ D) < ∞ :=
        ((integrableOn_const_iff (C := (1 : ℝ))).mp
          ((integrable_indicator_iff (iSup_le ℱ.le _ hBD)).mp (hint.congr hae))).resolve_left
          (by simp)
      exact hfin.ne (by rwa [measure_inter_conull hD])
    · rw [← mem_ae_iff]
      filter_upwards [tendsto_ae_condExp_indicator_of_measurableSet_inter_conull ℱ hD hBD hBfin,
        ae_all_iff.mpr hle] with x hx hcn
      have hlim : c ≤ B.indicator (fun _ ↦ (1 : ℝ)) x := ge_of_tendsto' hx hcn
      by_contra hxB
      rw [indicator_of_notMem hxB] at hlim
      linarith
  · push Not at hsf
    obtain ⟨n, hn⟩ := hsf
    exact hzero n (condExp_of_not_sigmaFinite (ℱ.le n) hn)

section PartitionFiltration

variable [IsFiniteMeasure m] (ℱ : Filtration ℕ mΩ) {ι : ℕ → Type*} [∀ n, Countable (ι n)]
  {C : (n : ℕ) → ι n → Set Ω} {D : Set Ω} (hD : m Dᶜ = 0)
  (hCm : ∀ n i, MeasurableSet[ℱ n] (C n i)) (hdisj : ∀ n, Pairwise (Disjoint on C n))
  (hae : ∀ n A, MeasurableSet[ℱ n] A → ∃ I : Set (ι n), A =ᵐ[m] ⋃ i ∈ I, C n i)

include hD hCm hdisj hae in
/-- **Partition-filtration density criterion.** Uniform positive density across countable cells
generating `ℱ n` modulo null sets forces `m Bᶜ = 0`. -/
theorem measure_compl_eq_zero_of_forall_cell_lower_bound {B : Set Ω} (hB : MeasurableSet B)
    (hBD : MeasurableSet[⨆ n, ℱ n] (B ∩ D)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ n i, c * m.real (C n i) ≤ m.real (B ∩ C n i)) : m Bᶜ = 0 :=
  measure_compl_eq_zero_of_ae_le_condExp_indicator ℱ hD hBD hc fun n ↦
    ae_le_condExp_indicator_of_forall_cell (ℱ.le n) (hCm n) (hdisj n)
      (fun _ ↦ measure_ne_top m _) (hae n) hB (measure_ne_top m B) (hle n)

include hD hCm hdisj hae in
/-- **Rényi–Rokhlin cylinder-distortion criterion for exactness.** Bounded cylinder distortion
`δ * m.real (C n i) * m.real E ≤ m.real (C n i ∩ T^[n] ⁻¹' E)` and tail-preimage comparison
`α * m.real (T^[n] ⁻¹' E) ≤ m.real E` (`δ, α > 0`) on a generating cylinder filtration imply
`IsExact T μ`. -/
theorem isExact_of_cylinder_distortion (hT : MeasurePreserving T μ μ) (hμm : μ ≪ m)
    (hgen : ∀ B, MeasurableSet B → MeasurableSet[⨆ n, ℱ n] (B ∩ D))
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hdist : ∀ n i E, MeasurableSet E →
      δ * m.real (C n i) * m.real E ≤ m.real (C n i ∩ T^[n] ⁻¹' E))
    (hpre : ∀ n E, MeasurableSet E → α * m.real (T^[n] ⁻¹' E) ≤ m.real E) : IsExact T μ := by
  refine ⟨hT, fun B hB ↦ ?_⟩
  have hBm : MeasurableSet B := iInf_comap_iterate_le T B hB
  rcases eq_or_ne (m B) 0 with h0 | hpos
  · exact Or.inl (hμm h0)
  · refine Or.inr (hμm (measure_compl_eq_zero_of_forall_cell_lower_bound ℱ hD hCm hdisj hae
      hBm (hgen B hBm) (mul_pos (mul_pos hδ hα) (ENNReal.toReal_pos hpos (measure_ne_top m B)))
      fun n i ↦ ?_))
    obtain ⟨Bₙ, hBₙ, hBeq⟩ := exists_preimage_eq_of_measurableSet_iInf_comap hB n
    calc δ * α * m.real B * m.real (C n i)
        = δ * m.real (C n i) * (α * m.real B) := by ring
      _ ≤ δ * m.real (C n i) * m.real Bₙ := by gcongr; rw [hBeq]; exact hpre n Bₙ hBₙ
      _ ≤ m.real (C n i ∩ T^[n] ⁻¹' Bₙ) := hdist n i Bₙ hBₙ
      _ = m.real (B ∩ C n i) := by rw [← hBeq, inter_comm]

include hD hCm hdisj hae in
/-- **Cylinder-distortion criterion under bounded density equivalence.** When an invariant finite
measure `μ` satisfies `c₁ * m.real E ≤ μ.real E ≤ c₂ * m.real E` (`c₁, c₂ > 0`), both `μ ≪ m` and
the tail-preimage comparison with `α = c₁ / c₂` follow automatically, yielding `IsExact T μ`. -/
theorem isExact_of_cylinder_distortion_of_measure_equiv [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ)
    (hgen : ∀ B, MeasurableSet B → MeasurableSet[⨆ n, ℱ n] (B ∩ D))
    {δ c₁ c₂ : ℝ} (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlow : ∀ E, MeasurableSet E → c₁ * m.real E ≤ μ.real E)
    (hhigh : ∀ E, MeasurableSet E → μ.real E ≤ c₂ * m.real E)
    (hdist : ∀ n i E, MeasurableSet E →
      δ * m.real (C n i) * m.real E ≤ m.real (C n i ∩ T^[n] ⁻¹' E)) : IsExact T μ := by
  have hμm : μ ≪ m := Measure.AbsolutelyContinuous.mk fun s hs hm0 ↦
    (measureReal_eq_zero_iff (measure_ne_top μ s)).mp
      (le_antisymm ((hhigh s hs).trans (by simp [measureReal_def, hm0])) measureReal_nonneg)
  refine isExact_of_cylinder_distortion ℱ hD hCm hdisj hae hT hμm hgen hδ (div_pos hc₁ hc₂)
    hdist fun n E hE ↦ ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hc₂]
  linarith [hlow _ (hE.preimage (hT.measurable.iterate n)),
    (hT.iterate n).measureReal_preimage hE.nullMeasurableSet, hhigh E hE]

end PartitionFiltration

end CylinderExactness

end TauCeti
