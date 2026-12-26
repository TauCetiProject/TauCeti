/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Dynamics.Ergodic.Action.Mixing

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Strong mixing, exactness, and cylinder filtration criteria

This file develops strong mixing (`TauCeti.Probability.IsStrongMixing`), Rokhlin exactness
(`TauCeti.Probability.IsExact`) for noninvertible measure-preserving endomorphisms,
countable-partition conditional expectations, and cylinder-filtration distortion criteria.

A measure-preserving map `T` on `(Ω, μ)` is *strongly mixing* if
`μ.real (A ∩ T^[n] ⁻¹' B) → μ.real A * μ.real B` for all measurable `A, B`, and *exact* if every
set in the pullback tail σ-algebra `⨅ n : ℕ, mΩ.comap (T^[n])` is `μ`-null or `μ`-conull. We prove
that exactness is strictly noninvertible, implies strong mixing on zero or probability spaces via
`L²` convergence of `condExpL2`, and implies ergodicity. For countable partitions we characterize
`MeasurableSpace.generateFrom (Set.range C)`, compute `μ[f | a]` on atoms for integrable
Banach-valued `f`, recover indicators along generating filtrations via Lévy's upward theorem, and
establish the Rényi–Rokhlin cylinder-distortion criteria for exactness.

## References

* O. Sarig, *Introduction to the transfer operator method*, lecture notes, Appendix A.2.
* V. A. Rokhlin, *Exact endomorphisms of a Lebesgue space*, Izv. Akad. Nauk SSSR Ser. Mat. 25
  (1961), 499–530.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti.Probability

/-! ### Strong mixing -/

section StrongMixing

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

/-- A measure-preserving map `T` on `(Ω, μ)` is *strongly mixing* if for all measurable sets `A`
and `B`, `μ.real (A ∩ T^[n] ⁻¹' B)` tends to `μ.real A * μ.real B`. -/
structure IsStrongMixing (T : Ω → Ω) (μ : Measure Ω) : Prop where
  /-- `T` preserves the measure `μ`. -/
  measurePreserving : MeasurePreserving T μ μ
  /-- Correlations of measurable sets converge to the product of their measures. -/
  correlation : ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B →
    Tendsto (fun n : ℕ ↦ μ.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B))

/-- Strong mixing is equivalent to measure preservation together with `TauCeti.MixingAlong` for
the iterate action along `atTop`. -/
theorem isStrongMixing_iff_mixingAlong :
    IsStrongMixing T μ ↔ MeasurePreserving T μ μ ∧
      TauCeti.MixingAlong (IterateMulAct T) Ω μ (Filter.map IterateMulAct.mk atTop) := by
  rw [TauCeti.mixingAlong_iterateMulAct_iff]
  exact ⟨fun h ↦ ⟨h.measurePreserving, h.correlation⟩, fun ⟨hT, hC⟩ ↦ ⟨hT, hC⟩⟩

private theorem measure_univ_eq_zero_or_one_of_tendsto [IsFiniteMeasure μ]
    (hlim : Tendsto (fun _ : ℕ ↦ μ.real Set.univ) atTop (𝓝 (μ.real Set.univ * μ.real Set.univ))) :
    μ Set.univ = 0 ∨ μ Set.univ = 1 :=
  (eq_zero_or_one_of_sq_eq_self
    (pow_two (μ.real Set.univ) ▸ tendsto_nhds_unique hlim tendsto_const_nhds)).imp
    (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    fun h1 ↦ (ENNReal.toReal_eq_one_iff _).mp (measureReal_def (μ := μ) _ ▸ h1)

/-- On a finite measure space, any strongly mixing measure has total mass `0` or `1`. -/
theorem IsStrongMixing.measure_univ_eq_zero_or_one [IsFiniteMeasure μ] (h : IsStrongMixing T μ) :
    μ Set.univ = 0 ∨ μ Set.univ = 1 :=
  measure_univ_eq_zero_or_one_of_tendsto <| by
    simpa only [Set.preimage_univ, Set.inter_self] using
      h.correlation MeasurableSet.univ MeasurableSet.univ

/-- **Strong mixing implies ergodicity.** Every strongly mixing endomorphism of a finite measure
space is ergodic. -/
theorem IsStrongMixing.ergodic [IsFiniteMeasure μ] (h : IsStrongMixing T μ) : Ergodic T μ := by
  refine Ergodic.of_preimage_eq h.measurePreserving fun A hA hinv ↦ ?_
  have hiter (n : ℕ) : T^[n] ⁻¹' A = A := by
    induction n with | zero => rfl | succ n ih =>
      rw [Function.iterate_succ', Set.preimage_comp, hinv, ih]
  have hlim := h.correlation hA hA; simp only [hiter, Set.inter_self] at hlim
  have hsq : (μ.real A) ^ 2 = μ.real A :=
    pow_two (μ.real A) ▸ tendsto_nhds_unique hlim tendsto_const_nhds
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  rcases h.measure_univ_eq_zero_or_one with huniv | huniv
  · exact Or.inl (measure_mono_null (Set.subset_univ A) huniv)
  · have : IsProbabilityMeasure μ := ⟨huniv⟩
    exact (eq_zero_or_one_of_sq_eq_self hsq).imp (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
      fun h1 ↦ (prob_compl_eq_zero_iff hA).mpr
        ((ENNReal.toReal_eq_one_iff _).mp (measureReal_def (μ := μ) _ ▸ h1))

/-- **The π-system test for strong mixing.** On a zero or probability measure space, a
measure-preserving map is strongly mixing if correlations converge on a π-system generating the
ambient σ-algebra. -/
theorem IsStrongMixing.of_isPiSystem [IsZeroOrProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    {p : Set (Set Ω)} (hgen : mΩ = MeasurableSpace.generateFrom p) (hp : IsPiSystem p)
    (h : ∀ A ∈ p, ∀ B ∈ p,
      Tendsto (fun n : ℕ ↦ μ.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B))) :
    IsStrongMixing T μ := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · exact ⟨hT, fun _ _ _ _ ↦ by simp⟩
  · have : MeasurableConstSMul (IterateMulAct T) Ω := ⟨fun | ⟨n⟩ => hT.measurable.iterate n⟩
    have : SMulInvariantMeasure (IterateMulAct T) Ω μ :=
      ⟨fun | ⟨n⟩, _, hs => (hT.iterate n).measure_preimage hs.nullMeasurableSet⟩
    rw [isStrongMixing_iff_mixingAlong]
    refine ⟨hT, TauCeti.MixingAlong.of_isPiSystem hgen hp fun A hA B hB ↦ ?_⟩
    simpa only [tendsto_map'_iff, Function.comp_def, IterateMulAct.mk_smul] using h A hA B hB

/-- **Filtration criterion for strong mixing.** On a finite measure space, if correlations converge
on every level of a filtration `ℱ` generating the ambient σ-algebra, then `T` is strongly mixing. -/
theorem IsStrongMixing.of_filtration [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (ℱ : Filtration ℕ mΩ) (hgen : ⨆ n, ℱ n = mΩ)
    (h : ∀ k A B, MeasurableSet[ℱ k] A → MeasurableSet[ℱ k] B →
      Tendsto (fun n : ℕ ↦ μ.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B))) :
    IsStrongMixing T μ := by
  have : IsZeroOrProbabilityMeasure μ :=
    (measure_univ_eq_zero_or_one_of_tendsto <| by
      simpa only [Set.preimage_univ, Set.inter_self] using
        h 0 Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ).elim
      (fun h0 ↦ by rw [Measure.measure_univ_eq_zero.mp h0]; infer_instance) fun h1 ↦
        have : IsProbabilityMeasure μ := ⟨h1⟩; inferInstance
  exact .of_isPiSystem hT (hgen.symm.trans (MeasurableSpace.measurableSpace_iSup_eq ℱ))
    (fun _ ⟨k, hA⟩ _ ⟨l, hB⟩ _ ↦
      ⟨max k l, (ℱ.mono (le_max_left k l) _ hA).inter (ℱ.mono (le_max_right k l) _ hB)⟩)
    fun A ⟨k, hA⟩ B ⟨l, hB⟩ ↦
      h (max k l) A B (ℱ.mono (le_max_left k l) _ hA) (ℱ.mono (le_max_right k l) _ hB)

/-- Every positive iterate of a strongly mixing map is strongly mixing. -/
theorem IsStrongMixing.iterate (h : IsStrongMixing T μ) {k : ℕ} (hk : 0 < k) :
    IsStrongMixing (T^[k]) μ :=
  ⟨h.measurePreserving.iterate k, fun _ _ hA hB ↦ by
    simpa only [Function.comp_def, Function.iterate_mul] using (h.correlation hA hB).comp
      (tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun n hn ↦ by nlinarith⟩ :
        Tendsto (fun n : ℕ ↦ k * n) atTop atTop)⟩

end StrongMixing

/-! ### Pullback tail σ-algebras and exactness -/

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
  le_iInf fun n A ⟨hAm, hAinv⟩ ↦ MeasurableSpace.measurableSet_comap.mpr ⟨A, hAm, by
    induction n with | zero => rfl | succ n ih =>
      rw [Function.iterate_succ', Set.preimage_comp, hAinv, ih]⟩

/-- A measure-preserving map `T` on `(Ω, μ)` is *exact* (in the sense of Rokhlin) if every set
measurable for the pullback tail σ-algebra `⨅ n : ℕ, mΩ.comap (T^[n])` is `μ`-null or `μ`-conull. -/
structure IsExact (T : Ω → Ω) (μ : Measure Ω) : Prop where
  /-- `T` preserves the measure `μ`. -/
  measurePreserving : MeasurePreserving T μ μ
  /-- Every set in the pullback tail σ-algebra is null or conull. -/
  tail_zero_one : ∀ ⦃A : Set Ω⦄, MeasurableSet[⨅ n : ℕ, mΩ.comap (T^[n])] A →
    μ A = 0 ∨ μ Aᶜ = 0

private theorem iInf_comap_iterate_le (T : Ω → Ω) : (⨅ n : ℕ, mΩ.comap (T^[n])) ≤ mΩ :=
  (iInf_le (fun n : ℕ ↦ mΩ.comap (T^[n])) 0).trans (by
    rw [Function.iterate_zero, MeasurableSpace.comap_id])

/-- For a zero or probability measure, every tail-measurable set of an exact map has measure `0`
or `1`. -/
theorem IsExact.tail_measure_zero_or_one [IsZeroOrProbabilityMeasure μ] (h : IsExact T μ)
    {A : Set Ω} (hA : MeasurableSet[⨅ n : ℕ, mΩ.comap (T^[n])] A) : μ A = 0 ∨ μ A = 1 :=
  (eq_zero_or_isProbabilityMeasure μ).elim (fun h0 ↦ Or.inl (by simp [h0])) fun _ ↦
    (h.tail_zero_one hA).imp_right (prob_compl_eq_zero_iff (iInf_comap_iterate_le T A hA)).mp

/-- Every exact measure-preserving map is ergodic (requiring no finiteness assumption on `μ`). -/
theorem IsExact.ergodic (h : IsExact T μ) : Ergodic T μ :=
  Ergodic.of_preimage_eq h.measurePreserving fun A hA hinv ↦ by
    rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
    exact h.tail_zero_one (invariants_le_iInf_comap_iterate T A ⟨hA, hinv⟩)

private theorem antitone_comap_iterate_self {T : Ω → Ω} (hT : Measurable T) :
    Antitone fun n : ℕ ↦ mΩ.comap (T^[n]) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hT.comap_le

/-- Every positive iterate of an exact map is exact. -/
theorem IsExact.iterate (h : IsExact T μ) {k : ℕ} (hk : 0 < k) : IsExact (T^[k]) μ :=
  ⟨h.measurePreserving.iterate k, fun A hA ↦ h.tail_zero_one <| (le_iInf fun m ↦
    (iInf_le _ m).trans (by rw [← Function.iterate_mul]
                            exact antitone_comap_iterate_self h.measurePreserving.measurable
                              (Nat.le_mul_of_pos_left m hk)) :
      (⨅ n : ℕ, mΩ.comap ((T^[k])^[n])) ≤ ⨅ m : ℕ, mΩ.comap (T^[m])) A hA⟩

/-- Exactness passes to measure-preserving factors. -/
theorem IsExact.of_factor {S : Ω' → Ω'} {π : Ω → Ω'} (h : IsExact T μ)
    (hπ : MeasurePreserving π μ ν) (hS : MeasurePreserving S ν ν)
    (hcomm : ∀ ω, π (T ω) = S (π ω)) : IsExact S ν := by
  have hiter (n : ℕ) (ω : Ω) : π (T^[n] ω) = S^[n] (π ω) := by
    induction n generalizing ω with | zero => rfl | succ n ih =>
      simp only [Function.iterate_succ_apply, ih, hcomm]
  refine ⟨hS, fun B hB ↦
    have hBm := iInf_comap_iterate_le S B hB
    (h.tail_zero_one <| MeasurableSpace.measurableSet_iInf.mpr fun n ↦ ?_).imp
      (fun h0 ↦ by rwa [← hπ.measure_preimage hBm.nullMeasurableSet])
      (fun h1 ↦ by rwa [← hπ.measure_preimage hBm.compl.nullMeasurableSet, Set.preimage_compl])⟩
  obtain ⟨Bₙ, hBₙ, rfl⟩ := exists_preimage_eq_of_measurableSet_iInf_comap hB n
  exact MeasurableSpace.measurableSet_comap.mpr
    ⟨π ⁻¹' Bₙ, hBₙ.preimage hπ.measurable, by ext ω; simp only [Set.mem_preimage, hiter n ω]⟩

/-- **Exactness is strictly noninvertible.** No measurable equivalence is exact on a space having
a measurable set that is neither null nor conull. -/
theorem not_isExact_of_measurableEquiv (e : Ω ≃ᵐ Ω) {A : Set Ω} (hA : MeasurableSet A)
    (h0 : μ A ≠ 0) (h1 : μ Aᶜ ≠ 0) : ¬ IsExact e μ := fun hex ↦
  (hex.tail_zero_one (MeasurableSpace.measurableSet_iInf.mpr fun n ↦
    MeasurableSpace.measurableSet_comap.mpr
      ⟨(e.symm^[n]) ⁻¹' A, hA.preimage (e.symm.measurable.iterate n), by
        ext ω; simp only [Set.mem_preimage]
        rw [(Function.LeftInverse.iterate e.symm_apply_apply n) ω]⟩)).elim h0 h1

/-- The identity on any Dirac probability measure is exact. -/
theorem isExact_id_dirac (x : Ω) : IsExact id (Measure.dirac x) :=
  ⟨MeasurePreserving.id _, fun A hA ↦ by
    have hAm : MeasurableSet A := iInf_comap_iterate_le id A hA
    by_cases hx : x ∈ A <;>
      [exact Or.inr (by simp [Measure.dirac_apply' _ hAm.compl, hx]);
       exact Or.inl (by simp [Measure.dirac_apply' _ hAm, hx])]⟩

end Exactness

/-! ### Reverse `L²` conditional expectation and exactness implies strong mixing -/

section ReverseCondExp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

private theorem cauchySeq_starProjection_of_antitone
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {V : ℕ → Submodule ℝ H} (hanti : Antitone V) [∀ n, (V n).HasOrthogonalProjection] (x : H) :
    CauchySeq (fun n ↦ (V n).starProjection x) := by
  have hpyth {m n : ℕ} (hmn : m ≤ n) : ‖(V m).starProjection x‖ ^ 2 =
      ‖(V n).starProjection x‖ ^ 2 + ‖(V m).starProjection x - (V n).starProjection x‖ ^ 2 := by
    have hcomp : (V n).starProjection ((V m).starProjection x) = (V n).starProjection x := by
      simpa only [ContinuousLinearMap.comp_apply] using congrArg (fun f : H →L[ℝ] H ↦ f x)
        (Submodule.starProjection_comp_starProjection_of_le (hanti hmn))
    have hsq := Submodule.norm_sq_eq_add_norm_sq_starProjection ((V m).starProjection x) (V n)
    rwa [Submodule.starProjection_orthogonal_val, hcomp] at hsq
  have hcauchy_norm : CauchySeq (fun n ↦ ‖(V n).starProjection x‖ ^ 2) :=
    (tendsto_atTop_ciInf (fun m n hmn ↦ by
      linarith [hpyth hmn, sq_nonneg ‖(V m).starProjection x - (V n).starProjection x‖])
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ sq_nonneg _⟩).cauchySeq
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_norm (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
  have hdiff : dist ((V m).starProjection x) ((V n).starProjection x) ^ 2 < ε ^ 2 := by
    rw [dist_eq_norm, show ‖(V m).starProjection x - (V n).starProjection x‖ ^ 2 =
      ‖(V m).starProjection x‖ ^ 2 - ‖(V n).starProjection x‖ ^ 2 by linarith [hpyth hmn]]
    exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq] using hN m hm n hn)
  nlinarith [dist_nonneg (x := (V m).starProjection x) (y := (V n).starProjection x)]

private theorem tendsto_starProjection_iInf_of_antitone
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {V : ℕ → Submodule ℝ H} (hanti : Antitone V) [∀ n, (V n).HasOrthogonalProjection]
    [(⨅ n, V n : Submodule ℝ H).HasOrthogonalProjection] (x : H) :
    Tendsto (fun n ↦ (V n).starProjection x) atTop (𝓝 ((⨅ n, V n).starProjection x)) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_starProjection_of_antitone hanti x)
  have hclosed (k : ℕ) : IsClosed (V k : Set H) := by
    rw [show (V k : Set H) = {z | (V k).starProjection z = z} from
      Set.ext fun _ ↦ Submodule.starProjection_eq_self_iff.symm]
    exact isClosed_eq (V k).starProjection.continuous continuous_id
  have hy_mem : y ∈ ⨅ k, V k := by
    rw [Submodule.mem_iInf]; exact fun k ↦ (hclosed k).mem_of_tendsto hy
      (eventually_atTop.mpr ⟨k, fun n hn ↦ hanti hn (Submodule.starProjection_apply_mem (V n) x)⟩)
  have hy_orth : ∀ w ∈ ⨅ k, V k, ⟪x - y, w⟫_ℝ = 0 := fun w hw ↦ by
    rw [Submodule.mem_iInf] at hw
    have hlim := ((tendsto_const_nhds (x := x)).sub hy).inner (𝕜 := ℝ) (tendsto_const_nhds (x := w))
    simp only [Submodule.starProjection_inner_eq_zero x w (hw _)] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  rwa [← Submodule.eq_starProjection_of_mem_of_inner_eq_zero hy_mem hy_orth] at hy

private theorem aestronglyMeasurable_iInf_of_forall_antitone {𝔽 : ℕ → MeasurableSpace Ω}
    (hanti : Antitone 𝔽) {f : Ω → ℝ} (hf : ∀ n, AEStronglyMeasurable[𝔽 n] f μ) :
    AEStronglyMeasurable[⨅ n, 𝔽 n] f μ := by
  let g : ℕ → Ω → ℝ := fun n ↦ (hf n).mk f
  let h : Ω → ℝ := fun ω ↦ (limsup (fun n : ℕ ↦ (g n ω : EReal)) atTop).toReal
  have hh_level (N : ℕ) : Measurable[𝔽 N] h := by
    rw [show h = fun ω ↦ (limsup (fun k : ℕ ↦ (g (k + N) ω : EReal)) atTop).toReal from
      funext fun ω ↦ congrArg EReal.toReal (limsup_nat_add (fun n ↦ (g n ω : EReal)) N).symm]
    exact measurable_ereal_toReal.comp (Measurable.limsup fun k ↦ measurable_coe_real_ereal.comp
      ((hf (k + N)).stronglyMeasurable_mk.measurable.mono (hanti (Nat.le_add_left N k)) le_rfl))
  refine (measurable_iff_comap_le.mpr (le_iInf fun N ↦ (hh_level N).comap_le) :
      Measurable[⨅ n, 𝔽 n] h).stronglyMeasurable.aestronglyMeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr fun n ↦ (hf n).ae_eq_mk] with ω hω
  simp only [h, show (fun n : ℕ ↦ (g n ω : EReal)) = fun _ ↦ (f ω : EReal) from
    funext fun n ↦ congrArg (fun x : ℝ ↦ (x : EReal)) (hω n).symm, limsup_const, EReal.toReal_coe]

private theorem tendsto_eLpNorm_two_condExp_iInf_of_antitone [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} (hanti : Antitone 𝔽) (h𝔽0 : 𝔽 0 ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun n ↦ eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ k, 𝔽 k]) 2 μ) atTop (𝓝 0) := by
  have h𝔽 (n : ℕ) : 𝔽 n ≤ mΩ := (hanti (Nat.zero_le n)).trans h𝔽0
  have hinf : (⨅ k, 𝔽 k) ≤ mΩ := (iInf_le 𝔽 0).trans h𝔽0
  have hVanti : Antitone (fun n ↦ lpMeas ℝ ℝ (𝔽 n) 2 μ) := fun _ _ hmn _ hx ↦
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((mem_lpMeas_iff_aestronglyMeasurable.mp hx).mono (hanti hmn))
  have : ∀ n, (lpMeas ℝ ℝ (𝔽 n) 2 μ).HasOrthogonalProjection := fun n ↦
    have : Fact (𝔽 n ≤ mΩ) := ⟨h𝔽 n⟩; inferInstance
  have hinf_eq : (⨅ n, lpMeas ℝ ℝ (𝔽 n) 2 μ) = lpMeas ℝ ℝ (⨅ k, 𝔽 k) 2 μ := by
    ext x; simp only [Submodule.mem_iInf, mem_lpMeas_iff_aestronglyMeasurable]
    exact ⟨aestronglyMeasurable_iInf_of_forall_antitone hanti, fun hx n ↦ hx.mono (iInf_le 𝔽 n)⟩
  have : (⨅ n, lpMeas ℝ ℝ (𝔽 n) 2 μ).HasOrthogonalProjection := by
    rw [hinf_eq]; have : Fact ((⨅ k, 𝔽 k) ≤ mΩ) := ⟨hinf⟩; exact inferInstance
  have hlim := tendsto_starProjection_iInf_of_antitone hVanti (hf.toLp f)
  have hcoe_n (n : ℕ) : ((lpMeas ℝ ℝ (𝔽 n) 2 μ).starProjection (hf.toLp f) : Lp ℝ 2 μ) =
      condExpL2 ℝ ℝ (h𝔽 n) (hf.toLp f) :=
    have : Fact (𝔽 n ≤ mΩ) := ⟨h𝔽 n⟩; (Submodule.coe_orthogonalProjectionOnto_apply _ _).symm
  have hcoe_inf : ((⨅ n, lpMeas ℝ ℝ (𝔽 n) 2 μ).starProjection (hf.toLp f) : Lp ℝ 2 μ) =
      condExpL2 ℝ ℝ hinf (hf.toLp f) := by
    have : Fact ((⨅ k, 𝔽 k) ≤ mΩ) := ⟨hinf⟩
    rw [show (⨅ n, lpMeas ℝ ℝ (𝔽 n) 2 μ).starProjection (hf.toLp f) =
      (lpMeas ℝ ℝ (⨅ k, 𝔽 k) 2 μ).starProjection (hf.toLp f) by congr!]
    exact (Submodule.coe_orthogonalProjectionOnto_apply _ _).symm
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hlim
  refine hlim.congr fun n ↦ eLpNorm_congr_ae ?_
  rw [hcoe_n n, hcoe_inf]
  exact (hf.condExpL2_ae_eq_condExp (h𝔽 n)).sub (hf.condExpL2_ae_eq_condExp hinf)

private theorem tendsto_integral_abs_condExp_iInf_of_memLp_two [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} (hanti : Antitone 𝔽) (h𝔽0 : 𝔽 0 ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun n ↦ ∫ x, |μ[f | 𝔽 n] x - μ[f | ⨅ k, 𝔽 k] x| ∂μ) atTop (𝓝 0) := by
  have hL2 := tendsto_eLpNorm_two_condExp_iInf_of_antitone hanti h𝔽0 hf
  have hL1 : Tendsto (fun n ↦ eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ k, 𝔽 k]) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using ENNReal.Tendsto.mul_const hL2 (Or.inr
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ))))
      (fun _ ↦ bot_le) fun n ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
        (integrable_condExp.sub integrable_condExp).aestronglyMeasurable
  have htoReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hL1
  simp only [Function.comp_def, ENNReal.toReal_zero] at htoReal
  refine htoReal.congr fun n ↦ ?_
  have hg : Integrable (μ[f | 𝔽 n] - μ[f | ⨅ k, 𝔽 k]) μ := integrable_condExp.sub integrable_condExp
  rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

private theorem condExp_ae_eq_integral_of_trivial [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (htriv : ∀ ⦃A : Set Ω⦄, MeasurableSet[m] A → μ A = 0 ∨ μ Aᶜ = 0)
    {f : Ω → ℝ} (hf : Integrable f μ) : μ[f | m] =ᵐ[μ] fun _ ↦ ∫ x, f x ∂μ :=
  (ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun _ _ _ ↦ integrableOn_const) (fun s hs _ ↦ by
    rcases htriv hs with h0 | h1
    · rw [setIntegral_measure_zero _ h0, setIntegral_measure_zero _ h0]
    · rw [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr h1), integral_const, probReal_univ,
        one_smul]) stronglyMeasurable_const.aestronglyMeasurable).symm

/-- **Correlation bound via pullback conditional expectation.** For any measure-preserving map `T`
on a finite measure space, `|μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|` is bounded uniformly
in `B` by `∫ x, |μ[1_A | mΩ.comap (T^[n])] x - μ.real A| ∂μ`. -/
theorem abs_measureReal_inter_preimage_iterate_sub_mul_le_integral_condExp [IsFiniteMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (n : ℕ) :
    |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B| ≤
      ∫ x, |μ[A.indicator (fun _ ↦ (1 : ℝ)) | mΩ.comap (T^[n])] x - μ.real A| ∂μ := by
  let fA : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have h1 : ∫ x in T^[n] ⁻¹' B, μ[fA | mΩ.comap (T^[n])] x ∂μ = μ.real (A ∩ T^[n] ⁻¹' B) := by
    rw [setIntegral_condExp (hT.measurable.iterate n).comap_le
      ((integrable_const (1 : ℝ)).indicator hA)
      (MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, rfl⟩),
      setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  have h2 : ∫ _ in T^[n] ⁻¹' B, μ.real A ∂μ = μ.real A * μ.real B := by
    rw [setIntegral_const, smul_eq_mul, (hT.iterate n).measureReal_preimage hB.nullMeasurableSet,
      mul_comm]
  calc |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|
    _ = ‖∫ x in T^[n] ⁻¹' B, (μ[fA | mΩ.comap (T^[n])] x - μ.real A) ∂μ‖ := by
      rw [Real.norm_eq_abs, integral_sub integrable_condExp.integrableOn integrableOn_const, h1, h2]
    _ ≤ ∫ x in T^[n] ⁻¹' B, |μ[fA | mΩ.comap (T^[n])] x - μ.real A| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x ↦ μ[fA | mΩ.comap (T^[n])] x - μ.real A)
    _ ≤ ∫ x, |μ[fA | mΩ.comap (T^[n])] x - μ.real A| ∂μ :=
      setIntegral_le_integral (integrable_condExp.sub (integrable_const _)).abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)

/-- For an exact zero or probability system, the conditional expectations of `1_A` given the
pullback σ-algebras `mΩ.comap (T^[n])` converge in `L¹` to the constant `μ.real A`. -/
theorem IsExact.tendsto_integral_abs_condExp_indicator [IsZeroOrProbabilityMeasure μ] {T : Ω → Ω}
    (h : IsExact T μ) {A : Set Ω} (hA : MeasurableSet A) :
    Tendsto (fun n : ℕ ↦
        ∫ x, |μ[A.indicator (fun _ ↦ (1 : ℝ)) | mΩ.comap (T^[n])] x - μ.real A| ∂μ)
      atTop (𝓝 0) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  · let fA : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
    have htail : μ[fA | ⨅ k : ℕ, mΩ.comap (T^[k])] =ᵐ[μ] fun _ ↦ μ.real A :=
      (condExp_ae_eq_integral_of_trivial (iInf_comap_iterate_le T) h.tail_zero_one
        ((integrable_const (1 : ℝ)).indicator hA)).trans
        (EventuallyEq.of_eq (funext fun _ ↦ integral_indicator_one hA))
    refine (tendsto_integral_abs_condExp_iInf_of_memLp_two
      (antitone_comap_iterate_self h.measurePreserving.measurable)
      (by rw [Function.iterate_zero, MeasurableSpace.comap_id])
      ((memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet)).congr fun n ↦ integral_congr_ae ?_
    filter_upwards [htail] with x hx; rw [hx]

/-- **Exactness implies strong mixing.** Every exact map on a zero or probability measure space
is strongly mixing. -/
theorem IsExact.strongMixing [IsZeroOrProbabilityMeasure μ] {T : Ω → Ω} (h : IsExact T μ) :
    IsStrongMixing T μ :=
  ⟨h.measurePreserving, fun _ _ hA hB ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      simpa only [Real.norm_eq_abs] using
        abs_measureReal_inter_preimage_iterate_sub_mul_le_integral_condExp
          h.measurePreserving hA hB n) (h.tendsto_integral_abs_condExp_indicator hA)⟩

end ReverseCondExp

/-! ### Countable-partition σ-algebras and conditional expectations on cylinder atoms -/

section CountablePartition

variable {Ω ι : Type*}

private theorem compl_biUnion_iUnion_compl {C : ι → Set Ω} (hdisj : Pairwise (Disjoint on C))
    (I : Set ι) (b : Prop) :
    ((⋃ i ∈ I, C i) ∪ ⋃ (_ : b), (⋃ i, C i)ᶜ)ᶜ =
      (⋃ i ∈ Iᶜ, C i) ∪ ⋃ (_ : ¬ b), (⋃ i, C i)ᶜ := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, exists_prop, not_or, not_exists]
  by_cases hD : ∃ i, x ∈ C i
  · obtain ⟨i, hi⟩ := hD
    refine ⟨fun ⟨hI, _⟩ ↦ Or.inl ⟨i, fun hiI ↦ hI i ⟨hiI, hi⟩, hi⟩,
      fun | Or.inl ⟨j, hjI, hxj⟩ => ⟨fun k ⟨hkI, hxk⟩ ↦ hjI
              (by rwa [show j = k from by_contra fun hne ↦ (hdisj hne).le_bot ⟨hxj, hxk⟩]),
            fun ⟨_, hbad⟩ ↦ hbad i hi⟩
          | Or.inr ⟨_, hbad⟩ => absurd hi (hbad i)⟩
  · push Not at hD
    exact ⟨fun ⟨_, hb⟩ ↦ Or.inr ⟨fun h ↦ hb ⟨h, hD⟩, hD⟩,
      fun h ↦ ⟨fun j ⟨_, hxj⟩ ↦ hD j hxj, fun ⟨hb, _⟩ ↦ h.elim (fun ⟨j, _, hx⟩ ↦ hD j hx)
        (fun ⟨hnb, _⟩ ↦ hnb hb)⟩⟩

/-- **Characterization of the σ-algebra generated by a countable pairwise-disjoint family.**
Every measurable set is either a union of cells or a union of cells together with the complement
of the covered domain. -/
theorem measurableSet_generateFrom_range_iff_of_pairwise_disjoint [Countable ι]
    {C : ι → Set Ω} (hdisj : Pairwise (Disjoint on C)) {A : Set Ω} :
    MeasurableSet[MeasurableSpace.generateFrom (Set.range C)] A ↔
      ∃ I : Set ι, A = (⋃ i ∈ I, C i) ∨ A = (⋃ i ∈ I, C i) ∪ (⋃ i, C i)ᶜ := by
  let mS : MeasurableSpace Ω :=
    { MeasurableSet' := fun A ↦
        ∃ (I : Set ι) (b : Prop), A = (⋃ i ∈ I, C i) ∪ ⋃ (_ : b), (⋃ i, C i)ᶜ
      measurableSet_empty := ⟨∅, False, by simp⟩
      measurableSet_compl := fun _ ⟨I, b, hA⟩ ↦
        ⟨Iᶜ, ¬ b, hA ▸ compl_biUnion_iUnion_compl hdisj I b⟩
      measurableSet_iUnion := fun f hf ↦ by
        choose I b hIb using hf; refine ⟨⋃ n, I n, ∃ n, b n, Set.ext fun x ↦ ?_⟩
        simp only [Set.mem_iUnion, Set.mem_union, hIb, exists_prop]
        exact ⟨fun ⟨n, h⟩ ↦ h.elim (fun ⟨i, hi, hx⟩ ↦ Or.inl ⟨i, ⟨n, hi⟩, hx⟩)
          (fun ⟨hb, hx⟩ ↦ Or.inr ⟨⟨n, hb⟩, hx⟩), fun h ↦ h.elim
          (fun ⟨i, ⟨n, hi⟩, hx⟩ ↦ ⟨n, Or.inl ⟨i, hi, hx⟩⟩)
          (fun ⟨⟨n, hb⟩, hx⟩ ↦ ⟨n, Or.inr ⟨hb, hx⟩⟩)⟩ }
  refine ⟨fun hA ↦ ?_, fun ⟨I, hI⟩ ↦ ?_⟩
  · have hle : MeasurableSpace.generateFrom (Set.range C) ≤ mS :=
      MeasurableSpace.generateFrom_le fun _ ⟨i, hi⟩ ↦ ⟨{i}, False, by simp [← hi]⟩
    obtain ⟨I, b, rfl⟩ := hle A hA
    by_cases hb : b <;> [exact ⟨I, Or.inr (by simp [hb])⟩; exact ⟨I, Or.inl (by simp [hb])⟩]
  · have hbi (J : Set ι) : MeasurableSet[MeasurableSpace.generateFrom (Set.range C)]
        (⋃ i ∈ J, C i) := MeasurableSet.biUnion J.to_countable fun i _ ↦
      MeasurableSpace.measurableSet_generateFrom (Set.mem_range_self i)
    rcases hI with rfl | rfl
    · exact hbi I
    · exact (hbi I).union (by simpa using (hbi Set.univ).compl)

/-- Adjoining the union of a countable family does not change the σ-algebra it generates. -/
theorem generateFrom_insert_iUnion_range_eq [Countable ι] (C : ι → Set Ω) :
    MeasurableSpace.generateFrom (insert (⋃ i, C i) (Set.range C)) =
      MeasurableSpace.generateFrom (Set.range C) :=
  le_antisymm (MeasurableSpace.generateFrom_le fun _ h ↦ h.elim
    (fun h ↦ h ▸ MeasurableSet.iUnion fun i ↦
      MeasurableSpace.measurableSet_generateFrom (Set.mem_range_self i))
    (fun ⟨i, hi⟩ ↦ hi ▸ MeasurableSpace.measurableSet_generateFrom (Set.mem_range_self i)))
    (MeasurableSpace.generateFrom_mono (Set.subset_insert _ _))

/-- Every cell `C i` is an atom of `MeasurableSpace.generateFrom (Set.range C)`. -/
theorem disjoint_or_subset_of_measurableSet_generateFrom_range [Countable ι]
    {C : ι → Set Ω} (hdisj : Pairwise (Disjoint on C)) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.generateFrom (Set.range C)] A) (i : ι) :
    Disjoint A (C i) ∨ C i ⊆ A := by
  have hbi (I : Set ι) (hi : i ∉ I) : Disjoint (⋃ j ∈ I, C j) (C i) :=
    Set.disjoint_left.mpr fun _ hx hxi ↦ let ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
      hi ((by_contra fun hne ↦ (hdisj hne).le_bot ⟨hxj, hxi⟩ : j = i) ▸ hj)
  obtain ⟨I, rfl | rfl⟩ := (measurableSet_generateFrom_range_iff_of_pairwise_disjoint hdisj).mp hA
  · by_cases hi : i ∈ I <;> [exact Or.inr (Set.subset_biUnion_of_mem hi); exact Or.inl (hbi I hi)]
  · by_cases hi : i ∈ I
    · exact Or.inr ((Set.subset_biUnion_of_mem hi).trans Set.subset_union_left)
    · exact Or.inl ((hbi I hi).union_left
        (Set.disjoint_left.mpr fun _ hx hxi ↦ hx (Set.mem_iUnion.mpr ⟨i, hxi⟩)))

/-- When a countable pairwise-disjoint family `C` covers a conull domain, every set measurable for
`generateFrom (Set.range C)` agrees almost everywhere with a union of cells. -/
theorem ae_eq_biUnion_of_measurableSet_generateFrom_range [Countable ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {C : ι → Set Ω} (hdisj : Pairwise (Disjoint on C))
    (hcov : μ (⋃ i, C i)ᶜ = 0) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.generateFrom (Set.range C)] A) :
    ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, C i := by
  obtain ⟨I, rfl | rfl⟩ := (measurableSet_generateFrom_range_iff_of_pairwise_disjoint hdisj).mp hA
  · exact ⟨I, .rfl⟩
  · exact ⟨I, by filter_upwards [mem_ae_iff.mpr hcov] with x hx
                 exact ⟨fun h ↦ h.resolve_right fun h' ↦ h' hx, Or.inl⟩⟩

section CellCondExp

variable {a mΩ : MeasurableSpace Ω} {μ : Measure Ω} {C : ι → Set Ω}

private def cellAverageFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (C : ι → Set Ω) (f : Ω → E) (ω : Ω) : E := by
  classical exact if h : ∃ i, ω ∈ C i then ⨍ x in C h.choose, f x ∂μ else 0

private theorem cellAverageFun_apply_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdisj : Pairwise (Disjoint on C)) (f : Ω → E) {i : ι} {ω : Ω} (hω : ω ∈ C i) :
    cellAverageFun μ C f ω = ⨍ x in C i, f x ∂μ := by
  classical
  have hex : ∃ j, ω ∈ C j := ⟨i, hω⟩
  simp only [cellAverageFun, hex, ↓reduceDIte]
  rw [show hex.choose = i from by_contra fun hne ↦ (hdisj hne).le_bot ⟨hex.choose_spec, hω⟩]

private theorem stronglyMeasurable_cellAverageFun [Countable ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hC : ∀ i, MeasurableSet[a] (C i))
    (hdisj : Pairwise (Disjoint on C)) (f : Ω → E) :
    StronglyMeasurable[a] (cellAverageFun μ C f) := by
  let _ := Encodable.ofCountable ι
  let term : ℕ → Ω → E := fun k ω ↦ match Encodable.decode₂ ι k with
    | none => 0
    | some i => (C i).indicator (fun _ ↦ ⨍ x in C i, f x ∂μ) ω
  have hsm (n : ℕ) : StronglyMeasurable[a] (fun ω ↦ ∑ k ∈ Finset.range n, term k ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ by
      dsimp only [term]; cases Encodable.decode₂ ι k with
      | none => exact stronglyMeasurable_zero
      | some i => exact stronglyMeasurable_const.indicator (hC i)
  refine stronglyMeasurable_of_tendsto atTop hsm (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  rcases em (∃ i, ω ∈ C i) with ⟨i, hi⟩ | hω
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨Encodable.encode i + 1, fun n hn ↦ ?_⟩)
    rw [cellAverageFun_apply_of_mem hdisj f hi]; dsimp only; symm
    refine (Finset.sum_eq_single (Encodable.encode i) (fun k _ hki ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)).trans
      (by simp [term, Encodable.decode₂_encode, hi])
    dsimp only [term]; cases hdec : Encodable.decode₂ ι k with
    | none => rfl
    | some j => exact Set.indicator_of_notMem (fun hxj ↦ hki <| by
        rw [← show j = i from by_contra fun hne ↦ (hdisj hne).le_bot ⟨hxj, hi⟩,
          ← Encodable.decode₂_eq_some.mp hdec]) _
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ ?_)
    rw [show cellAverageFun μ C f ω = 0 by classical simp [cellAverageFun, hω]]; dsimp only; symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp only [term]; cases Encodable.decode₂ ι k with
    | none => rfl
    | some j => exact Set.indicator_of_notMem (fun hxj ↦ hω ⟨j, hxj⟩) _

private theorem lintegral_enorm_cellAverageFun_le_on_cell [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdisj : Pairwise (Disjoint on C)) {f : Ω → E} (hf : Integrable f μ)
    {i : ι} (hCi : MeasurableSet (C i)) :
    ∫⁻ ω in C i, ‖cellAverageFun μ C f ω‖ₑ ∂μ ≤ ∫⁻ ω in C i, ‖f ω‖ₑ ∂μ := by
  rw [setLIntegral_congr_fun hCi (fun _ hω ↦ by rw [cellAverageFun_apply_of_mem hdisj f hω]),
    setLIntegral_const]
  rcases eq_or_ne (μ (C i)) 0 with h0 | hpos
  · simp [h0]
  · have hreal : 0 < μ.real (C i) := ENNReal.toReal_pos hpos (measure_ne_top μ (C i))
    have hnorm : ‖⨍ x in C i, f x ∂μ‖ * μ.real (C i) ≤ ∫ x in C i, ‖f x‖ ∂μ := by
      rw [setAverage_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hreal.le),
        show (μ.real (C i))⁻¹ * ‖∫ x in C i, f x ∂μ‖ * μ.real (C i) =
          ‖∫ x in C i, f x ∂μ‖ by field_simp [hreal.ne']]
      exact norm_integral_le_integral_norm _
    rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
      ← ofReal_integral_norm_eq_lintegral_eNorm hf.integrableOn,
      ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hnorm

private theorem integrable_cellAverageFun [Countable ι] [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ha : a ≤ mΩ) (hC : ∀ i, MeasurableSet[a] (C i)) (hdisj : Pairwise (Disjoint on C))
    {f : Ω → E} (hf : Integrable f μ) : Integrable (cellAverageFun μ C f) μ := by
  refine ⟨((stronglyMeasurable_cellAverageFun hC hdisj f).mono ha).aestronglyMeasurable, ?_⟩
  have hD : MeasurableSet[mΩ] (⋃ i, C i) := MeasurableSet.iUnion fun i ↦ ha _ (hC i)
  have h0 : ∫⁻ ω in (⋃ i, C i)ᶜ, ‖cellAverageFun μ C f ω‖ₑ ∂μ = 0 :=
    setLIntegral_eq_zero hD.compl fun ω hω ↦ by
      classical simp [cellAverageFun, show ¬ ∃ i, ω ∈ C i from fun ⟨i, hi⟩ ↦ hω ⟨_, ⟨i, rfl⟩, hi⟩]
  have hle : ∫⁻ ω, ‖cellAverageFun μ C f ω‖ₑ ∂μ ≤ ∫⁻ ω, ‖f ω‖ₑ ∂μ := calc
    ∫⁻ ω, ‖cellAverageFun μ C f ω‖ₑ ∂μ
      = ∑' i, ∫⁻ ω in C i, ‖cellAverageFun μ C f ω‖ₑ ∂μ := by
        rw [← lintegral_add_compl _ hD, h0, add_zero, lintegral_iUnion (fun i ↦ ha _ (hC i)) hdisj]
    _ ≤ ∑' i, ∫⁻ ω in C i, ‖f ω‖ₑ ∂μ :=
        tsum_le_tsum fun i ↦ lintegral_enorm_cellAverageFun_le_on_cell hdisj hf (ha _ (hC i))
    _ ≤ ∫⁻ ω, ‖f ω‖ₑ ∂μ := by
        rw [← lintegral_iUnion (fun i ↦ ha _ (hC i)) hdisj]; exact setLIntegral_le_lintegral _ _
  exact hle.trans_lt hf.hasFiniteIntegral

variable [Countable ι] [IsFiniteMeasure μ] (ha : a ≤ mΩ) (hC : ∀ i, MeasurableSet[a] (C i))
  (hdisj : Pairwise (Disjoint on C))
  (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, C i)

include ha hC hdisj hae in
/-- **Conditional expectation for a countable partition generating a sub-σ-algebra modulo null
sets.** On a finite measure space, `μ[f | a]` agrees almost everywhere with `⨍ x in C i, f x ∂μ`
on every cell `C i`. -/
theorem condExp_ae_eq_setAverage_on_cell
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Ω → E} (hf : Integrable f μ) (i : ι) :
    ∀ᵐ ω ∂μ.restrict (C i), μ[f | a] ω = ⨍ x in C i, f x ∂μ := by
  have hcond : cellAverageFun μ C f =ᵐ[μ] μ[f | a] := by
    have hg_int : Integrable (cellAverageFun μ C f) μ := integrable_cellAverageFun ha hC hdisj hf
    refine ae_eq_condExp_of_forall_setIntegral_eq ha hf (fun _ _ _ ↦ hg_int.integrableOn)
      (fun s hs _ ↦ ?_) (stronglyMeasurable_cellAverageFun hC hdisj f).aestronglyMeasurable
    obtain ⟨I, hI⟩ := hae s hs
    have hsplit (u : Ω → E) (hu : Integrable u μ) :
        ∫ x in s, u x ∂μ = ∑' j : I, ∫ x in C j, u x ∂μ := by
      rw [setIntegral_congr_set hI, Set.biUnion_eq_iUnion, integral_iUnion (fun j : I ↦ ha _ (hC j))
        (fun _ _ hjk ↦ hdisj (Subtype.coe_ne_coe.mpr hjk)) hu.integrableOn]
    rw [hsplit _ hg_int, hsplit f hf]
    exact tsum_congr fun j ↦ by
      rw [setIntegral_congr_fun (ha _ (hC j)) fun _ hω ↦ cellAverageFun_apply_of_mem hdisj f hω,
        setIntegral_setAverage]
  filter_upwards [ae_restrict_of_ae hcond, ae_restrict_mem (ha _ (hC i))] with ω hω hωi
  rw [← hω]; exact cellAverageFun_apply_of_mem hdisj f hωi

include ha hC hdisj hae in
/-- **Conditional expectation of an indicator on a cylinder atom.** Under a countable partition
generating `a` modulo null sets, `μ[1_B | a]` equals `μ.real (B ∩ C i) / μ.real (C i)` almost
everywhere on each cell `C i`. -/
theorem condExp_indicator_ae_eq_div_on_cell {B : Set Ω} (hB : MeasurableSet[mΩ] B) (i : ι) :
    ∀ᵐ ω ∂μ.restrict (C i),
      μ[B.indicator (fun _ ↦ (1 : ℝ)) | a] ω = μ.real (B ∩ C i) / μ.real (C i) := by
  filter_upwards [condExp_ae_eq_setAverage_on_cell ha hC hdisj hae
    ((integrable_const (1 : ℝ)).indicator hB) i] with ω hω
  rw [hω, setAverage_eq, setIntegral_indicator hB, setIntegral_const, smul_eq_mul, smul_eq_mul,
    mul_one, div_eq_inv_mul, Set.inter_comm]

include ha hC hdisj hae in
/-- A uniform lower bound `c * μ.real (C i) ≤ μ.real (B ∩ C i)` across every cell of a countable
partition covering a conull domain yields `c ≤ μ[1_B | a]` almost everywhere. -/
theorem ae_le_condExp_indicator_of_forall_cell (hcov : μ (⋃ i, C i)ᶜ = 0)
    {B : Set Ω} (hB : MeasurableSet[mΩ] B) {c : ℝ}
    (hc : ∀ i, c * μ.real (C i) ≤ μ.real (B ∩ C i)) :
    ∀ᵐ ω ∂μ, c ≤ μ[B.indicator (fun _ ↦ (1 : ℝ)) | a] ω := by
  suffices ∀ᵐ ω ∂μ.restrict (⋃ i, C i), c ≤ μ[B.indicator (fun _ ↦ (1 : ℝ)) | a] ω by
    rwa [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcov)] at this
  refine (ae_restrict_iUnion_iff C _).mpr fun i ↦ ?_
  rcases eq_or_ne (μ (C i)) 0 with h0 | hpos
  · rw [Measure.restrict_eq_zero.mpr h0]; simp
  · filter_upwards [condExp_indicator_ae_eq_div_on_cell ha hC hdisj hae hB i] with ω hω
    rw [hω, le_div_iff₀ (show 0 < μ.real (C i) from ENNReal.toReal_pos hpos (measure_ne_top μ _))]
    exact hc i

end CellCondExp

end CountablePartition

/-! ### Cylinder filtrations, Borel traces, and distortion criteria for exactness -/

section CylinderExactness

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ m : Measure Ω} {T : Ω → Ω}

/-- If every open trace `U ∩ D` and `D` itself are measurable for `⨆ n, ℱ n`, then every Borel
trace `B ∩ D` is measurable for `⨆ n, ℱ n`. -/
theorem measurableSet_iSup_inter_of_forall_isOpen [TopologicalSpace Ω] [BorelSpace Ω]
    (ℱ : Filtration ℕ mΩ) {D : Set Ω} (hD : MeasurableSet[⨆ n, ℱ n] D)
    (hopen : ∀ U : Set Ω, IsOpen U → MeasurableSet[⨆ n, ℱ n] (U ∩ D))
    {B : Set Ω} (hB : MeasurableSet B) : MeasurableSet[⨆ n, ℱ n] (B ∩ D) := by
  let mS : MeasurableSpace Ω :=
    { MeasurableSet' := fun A ↦ MeasurableSet[⨆ n, ℱ n] (A ∩ D), measurableSet_empty := by simp
      measurableSet_compl := fun A hA ↦ by
        rw [show Aᶜ ∩ D = D \ (A ∩ D) by ext x; simp; tauto]; exact hD.diff hA
      measurableSet_iUnion := fun _ hf ↦ by rw [Set.iUnion_inter]; exact MeasurableSet.iUnion hf }
  exact (by rw [@BorelSpace.measurable_eq Ω _ mΩ _]; exact MeasurableSpace.generateFrom_le hopen :
    mΩ ≤ mS) B hB

/-- **Borel-trace generation from shrinking countable cylinders.** If a countable family of
filtration-measurable cells inside `D` forms a neighborhood basis for every point of `D`, then
every Borel set `B` has `(⨆ n, ℱ n)`-measurable trace `B ∩ D`. -/
theorem measurableSet_iSup_inter_of_isOpen_basis_cells [TopologicalSpace Ω] [BorelSpace Ω]
    (ℱ : Filtration ℕ mΩ) {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {C : (n : ℕ) → ι n → Set Ω} {D : Set Ω}
    (hCm : ∀ n i, MeasurableSet[ℱ n] (C n i)) (hCsub : ∀ n i, C n i ⊆ D)
    (hbasis : ∀ U : Set Ω, IsOpen U → ∀ x ∈ U ∩ D, ∃ n i, x ∈ C n i ∧ C n i ⊆ U)
    {B : Set Ω} (hB : MeasurableSet B) : MeasurableSet[⨆ n, ℱ n] (B ∩ D) := by
  have hopen (U : Set Ω) (hU : IsOpen U) : MeasurableSet[⨆ n, ℱ n] (U ∩ D) := by
    rw [show U ∩ D = ⋃ n : ℕ, ⋃ i ∈ {j : ι n | C n j ⊆ U}, C n i by
      ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun hx ↦ let ⟨n, i, hxi, hsub⟩ := hbasis U hU x hx; ⟨n, i, hsub, hxi⟩,
        fun ⟨n, i, hsub, hxi⟩ ↦ ⟨hsub hxi, hCsub n i hxi⟩⟩]
    exact MeasurableSet.iUnion fun n ↦
      MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ le_iSup ℱ n _ (hCm n i)
  exact measurableSet_iSup_inter_of_forall_isOpen ℱ
    (by simpa only [Set.univ_inter] using hopen Set.univ isOpen_univ) hopen hB

/-- **Cylinder conditional expectations recover indicators.** On a finite measure space, if `B ∩ D`
is measurable for `⨆ n, ℱ n` on a conull domain `D`, then `μ[1_B | ℱ n] → 1_B` almost everywhere. -/
theorem tendsto_ae_condExp_indicator_of_measurableSet_inter_conull [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) {D B : Set Ω} (hD : μ Dᶜ = 0)
    (hBD : MeasurableSet[⨆ n, ℱ n] (B ∩ D)) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ μ[B.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] x) atTop
      (𝓝 (B.indicator (fun _ ↦ (1 : ℝ)) x)) := by
  have hae : B.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ] (B ∩ D).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [mem_ae_iff.mpr hD] with x hx; by_cases hxB : x ∈ B <;> simp [hx, hxB]
  filter_upwards [((integrable_const (1 : ℝ)).indicator (iSup_le ℱ.le _ hBD)).tendsto_ae_condExp
    (stronglyMeasurable_const.indicator hBD),
    ae_all_iff.mpr fun n ↦ condExp_congr_ae (m := ℱ n) hae, hae] with x hx hcn hxe
  rw [hxe]; exact hx.congr fun n ↦ (hcn n).symm

/-- A positive uniform lower bound on conditional expectations along a filtration generating `B ∩ D`
on a conull set `D` forces `B` to be conull. -/
theorem measure_compl_eq_zero_of_ae_le_condExp_indicator [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) {D B : Set Ω} (hD : μ Dᶜ = 0)
    (hBD : MeasurableSet[⨆ n, ℱ n] (B ∩ D)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ n, ∀ᵐ x ∂μ, c ≤ μ[B.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] x) : μ Bᶜ = 0 := by
  rw [← mem_ae_iff]
  filter_upwards [tendsto_ae_condExp_indicator_of_measurableSet_inter_conull ℱ hD hBD,
    ae_all_iff.mpr hle] with x hx hcn
  have hlim : c ≤ B.indicator (fun _ ↦ (1 : ℝ)) x := ge_of_tendsto' hx hcn
  by_contra hxB; rw [Set.indicator_of_notMem hxB] at hlim; linarith

section PartitionFiltration

variable [IsFiniteMeasure m] (ℱ : Filtration ℕ mΩ) {ι : ℕ → Type*} [∀ n, Countable (ι n)]
  {C : (n : ℕ) → ι n → Set Ω} {D : Set Ω} (hD : m Dᶜ = 0)
  (hCm : ∀ n i, MeasurableSet[ℱ n] (C n i)) (hdisj : ∀ n, Pairwise (Disjoint on C n))
  (hcov : ∀ n, D = ⋃ i, C n i)
  (hae : ∀ n A, MeasurableSet[ℱ n] A → ∃ I : Set (ι n), A =ᵐ[m] ⋃ i ∈ I, C n i)

include hD hCm hdisj hcov hae in
/-- **Partition-filtration density criterion.** Uniform positive density across countable cells
generating `ℱ n` modulo null sets forces `m Bᶜ = 0`. -/
theorem measure_compl_eq_zero_of_forall_cell_lower_bound {B : Set Ω} (hB : MeasurableSet B)
    (hBD : MeasurableSet[⨆ n, ℱ n] (B ∩ D)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ n i, c * m.real (C n i) ≤ m.real (B ∩ C n i)) : m Bᶜ = 0 :=
  measure_compl_eq_zero_of_ae_le_condExp_indicator ℱ hD hBD hc fun n ↦
    ae_le_condExp_indicator_of_forall_cell (ℱ.le n) (hCm n) (hdisj n) (hae n)
      (by rwa [← hcov n]) hB (hle n)

include hD hCm hdisj hcov hae in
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
  · refine Or.inr (hμm (measure_compl_eq_zero_of_forall_cell_lower_bound ℱ hD hCm hdisj hcov hae
      hBm (hgen B hBm) (mul_pos (mul_pos hδ hα) (ENNReal.toReal_pos hpos (measure_ne_top m B)))
      fun n i ↦ ?_))
    obtain ⟨Bₙ, hBₙ, hBeq⟩ := exists_preimage_eq_of_measurableSet_iInf_comap hB n
    calc δ * α * m.real B * m.real (C n i)
        = δ * m.real (C n i) * (α * m.real B) := by ring
      _ ≤ δ * m.real (C n i) * m.real Bₙ := by gcongr; rw [hBeq]; exact hpre n Bₙ hBₙ
      _ ≤ m.real (C n i ∩ T^[n] ⁻¹' Bₙ) := hdist n i Bₙ hBₙ
      _ = m.real (B ∩ C n i) := by rw [← hBeq, Set.inter_comm]

include hD hCm hdisj hcov hae in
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
  refine isExact_of_cylinder_distortion ℱ hD hCm hdisj hcov hae hT hμm hgen hδ (div_pos hc₁ hc₂)
    hdist fun n E hE ↦ ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hc₂]
  linarith [hlow _ (hE.preimage (hT.measurable.iterate n)),
    (hT.iterate n).measureReal_preimage hE.nullMeasurableSet, hhigh E hE]

end PartitionFiltration

end CylinderExactness

/-! ### Concrete checks and sharpness counterexamples -/

section Examples

private def fairBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true

private theorem fairBoolMeasure_singleton (b : Bool) : fairBoolMeasure {b} = 2⁻¹ := by
  cases b <;> simp [fairBoolMeasure, Measure.dirac_apply']

private theorem not_isExact_fairBool (e : Bool ≃ᵐ Bool) : ¬ IsExact e fairBoolMeasure :=
  not_isExact_of_measurableEquiv e (measurableSet_singleton false)
    (by simp [fairBoolMeasure_singleton]) (by simp [fairBoolMeasure_singleton])

private theorem ergodic_bool_not_fairBoolMeasure : Ergodic Bool.not fairBoolMeasure := by
  refine Ergodic.of_preimage_eq ⟨measurable_of_countable _, Measure.ext fun s _ ↦ ?_⟩ fun s _ h ↦ ?_
  · rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    have hbool (b : Bool) : Measure.dirac b (Bool.not ⁻¹' s) = Measure.dirac (!b) s := by
      by_cases h : (!b) ∈ s <;> simp [Measure.dirac_apply', h]
    simp only [fairBoolMeasure, add_apply, smul_apply, hbool]; exact add_comm _ _
  · rw [eventuallyEmptyOrUniv_iff']; by_cases hf : false ∈ s
    · have ht : true ∈ s := by simpa [hf] using congrArg (true ∈ ·) h
      exact Or.inr (by rw [show s = Set.univ by ext b; cases b <;> simp [hf, ht]])
    · have ht : true ∉ s := by simpa [hf] using congrArg (true ∈ ·) h
      exact Or.inl (by rw [show s = ∅ by ext b; cases b <;> simp [hf, ht]])

/-- Check: the identity on a Dirac probability is exact, strongly mixing, and ergodic. -/
example : IsExact (id : Unit → Unit) (Measure.dirac ()) ∧
    IsStrongMixing id (Measure.dirac ()) ∧ Ergodic id (Measure.dirac ()) :=
  have h := isExact_id_dirac (); ⟨h, h.strongMixing, h.ergodic⟩

/-- Check: the swap `Bool.not` on the fair two-atom space is ergodic, yet neither strongly mixing
nor exact (and `id` on the same space is likewise not exact). -/
example : Ergodic Bool.not fairBoolMeasure ∧ ¬ IsStrongMixing Bool.not fairBoolMeasure ∧
    ¬ IsExact Bool.not fairBoolMeasure ∧ ¬ IsExact (id : Bool → Bool) fairBoolMeasure := by
  refine ⟨ergodic_bool_not_fairBoolMeasure, fun hmix ↦ ?_,
    not_isExact_fairBool ⟨⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩,
      measurable_of_countable _, measurable_of_countable _⟩,
    not_isExact_fairBool (MeasurableEquiv.refl Bool)⟩
  have hiter (k : ℕ) : Bool.not^[2 * k] = id := by
    induction k with | zero => rfl | succ k ih =>
      rw [Nat.mul_succ, Function.iterate_add, ih, Function.id_comp]; funext b; cases b <;> rfl
  have hsub := (hmix.correlation (measurableSet_singleton false)
    (measurableSet_singleton false)).comp
    (tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun _ _ ↦ by omega⟩ : Tendsto (2 * ·) atTop atTop)
  simp only [Function.comp_def, hiter, Set.preimage_id, Set.inter_self, measureReal_def,
    fairBoolMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hsub
  have heq := tendsto_nhds_unique hsub tendsto_const_nhds; norm_num at heq

/-- Sharpness of `[IsZeroOrProbabilityMeasure μ]` in `IsExact.strongMixing`: `id` on
`2 • Measure.dirac ()` is exact, yet not strongly mixing. -/
example : IsExact (id : Unit → Unit) ((2 : ℝ≥0∞) • Measure.dirac ()) ∧
    ¬ IsStrongMixing (id : Unit → Unit) ((2 : ℝ≥0∞) • Measure.dirac ()) := by
  refine ⟨⟨MeasurePreserving.id _, fun A _ ↦ ?_⟩, fun hmix ↦ ?_⟩
  · by_cases h : () ∈ A <;>
      [exact Or.inr (by rw [show A = Set.univ by ext ⟨⟩; simpa using h]; simp);
       exact Or.inl (by rw [show A = ∅ by ext ⟨⟩; simpa using h]; simp)]
  · have hlim := hmix.correlation MeasurableSet.univ MeasurableSet.univ
    simp only [Function.iterate_id, Set.preimage_id, Set.inter_self, measureReal_def, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ ()), smul_eq_mul, mul_one,
      ENNReal.toReal_ofNat] at hlim
    have heq := tendsto_nhds_unique hlim tendsto_const_nhds; norm_num at heq

/-- Sharpness of `[IsFiniteMeasure μ]` in `IsStrongMixing.ergodic`: on
`∞ • δ_false + ∞ • δ_true`, the identity is vacuously strongly mixing yet not ergodic. -/
example :
    let μ : Measure Bool := (⊤ : ℝ≥0∞) • Measure.dirac false + (⊤ : ℝ≥0∞) • Measure.dirac true
    IsStrongMixing (id : Bool → Bool) μ ∧ ¬ Ergodic (id : Bool → Bool) μ := by
  intro μ
  have hreal (s : Set Bool) : μ.real s = 0 := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · have htop : μ s = ⊤ := eq_top_iff.mpr <| by
        cases b <;> [exact le_trans (by simp [hb]) (le_add_right le_rfl);
          exact le_trans (by simp [hb]) (le_add_left le_rfl)]
      simp [measureReal_def, htop]
  refine ⟨⟨MeasurePreserving.id μ, fun _ _ _ _ ↦ by simp [hreal]⟩, fun herg ↦ ?_⟩
  simpa [μ, Measure.dirac_apply'] using herg.measure_self_or_compl_eq_zero
    (measurableSet_singleton false).nullMeasurableSet .rfl

end Examples

end TauCeti.Probability
