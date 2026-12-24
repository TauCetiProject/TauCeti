/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dobrushin.Basic
public import TauCeti.Probability.Gibbs.Existence

/-!
# Dobrushin's uniqueness theorem over a general spin space

Let `γ` be a specification on the full shift of configurations `I → S`, over an arbitrary
measurable spin space `S`. Dobrushin's uniqueness theorem
(`Specification.gibbsSet_subsingleton_of_dobrushin`) says that if `γ` is uniformly quasilocal and
its interdependence coefficients satisfy `sup_i ∑_j c_{ij} < 1`, then `γ` has at most one Gibbs
probability measure. Neither `S` nor `I` needs to be finite or countable. The uniqueness theorem
uses an arbitrary topology on `S` only to form the full shift, with no compatibility requirement
between the topology and the σ-algebra.

The finite-spin theorem `Specification.existsUnique_isGibbs_of_dobrushin` follows by combining
uniqueness with existence for quasilocal specifications.

The proof integrates a bounded measurable quasilocal function `h` against single-site kernels.
This keeps `h` bounded, measurable and quasilocal, and moves its oscillation from the resampled
site `i` to the other sites with weights `c_{ij}` (the estimates of `Specification.lean` and
`TauCeti.Probability.Gibbs.Dobrushin.Basic`). Resampling the sites of a finite set `F` in turn
gives a function with the same integral against every Gibbs probability measure and total
oscillation at most `α ∑_j δ_j(h) + ∑_{j ∉ F} δ_j(h)`, where `α` bounds the row sums `∑_j c_{ij}`
(`Specification.IsUniformlyQuasilocal.exists_sweep_finset`). For a quasilocal `h` the total
oscillation bounds `|∫ h dμ - ∫ h dν|` for any two probability measures, so repeated sweeps give
`|∫ h dμ - ∫ h dν| ≤ αⁿ ∑_j δ_j(h)` for Gibbs measures `μ, ν`, and they agree on cylinder events.

## Main results

* `Specification.IsUniformlyQuasilocal.exists_sweep_finset`: sweeping a finite set of sites
  preserves Gibbs integrals and contracts the total oscillation.
* `Specification.gibbsSet_subsingleton_of_dobrushin`: Dobrushin's uniqueness theorem.
* `Specification.existsUnique_isGibbs_of_dobrushin`: for countably many sites and a finite
  alphabet, a quasilocal specification satisfying Dobrushin's condition has exactly one Gibbs
  probability measure.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Definition (8.6) and Theorem (8.7), p. 142.
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Theorem 6.31.

## Related work

B. Braams, `lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>),
`MSSS/Lattice/Gibbs/Dobrushin.lean`, has Dobrushin's uniqueness theorem for countably many sites
(`gibbsSet_subsingleton_of_dobrushin`); the lemmas adapted from that file are credited in
`Specification.lean` and `Dobrushin/Basic.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace TauCeti

variable {Γ I S : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S]

variable [MeasurableSpace S]

namespace Specification

section FullShift

variable {γ : Specification (⊤ : Subshift Γ I S)}

/-- **One sweep of single-site kernels.** Let `α` bound every row sum `∑_j c_{ij}`. For a uniformly
quasilocal specification on the full shift, a measurable quasilocal `h` bounded by `C`, weights
`a ≤ 1` and a list `l` of sites, there is a measurable quasilocal `h'` bounded by `C` with the same
integral against every Gibbs probability measure and `∑_j δ_j(h') a_j ≤ ∑_j δ_j(h) b_j`, where
`b_j = α` for `j ∈ l` and `b_j = a_j` otherwise. -/
private theorem IsUniformlyQuasilocal.exists_sweep [DecidableEq I] (hγ : γ.IsUniformlyQuasilocal)
    {α : ℝ≥0∞} (hα : ∀ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j ≤ α) (l : List I)
    {C : ℝ}
    {h : (⊤ : Subshift Γ I S) → ℝ} (hm : Measurable h) (hC : ∀ ω, |h ω| ≤ C)
    (hh : IsQuasilocalFun fun ω ↦ h ⟨ω, Subshift.mem_top ω⟩) {a : I → ℝ≥0∞} (ha : a ≤ 1) :
    ∃ h' : (⊤ : Subshift Γ I S) → ℝ, Measurable h' ∧ (∀ ω, |h' ω| ≤ C) ∧
      IsQuasilocalFun (fun ω ↦ h' ⟨ω, Subshift.mem_top ω⟩) ∧
      (∀ μ : Measure (⊤ : Subshift Γ I S), IsProbabilityMeasure μ → γ.IsGibbs μ →
        ∫ ω, h' ω ∂μ = ∫ ω, h ω ∂μ) ∧
      ∑' j, siteOscillation h' j * a j ≤
        ∑' j, siteOscillation h j * (if j ∈ l then α else a j) := by
  rcases le_or_gt α 1 with hα1 | hα1
  swap
  · -- For `α > 1`, the weights only increase, and `h' = h` will do.
    refine ⟨h, hm, hC, hh, fun _ _ _ ↦ rfl, tsum_le_tsum fun j ↦ ?_⟩
    gcongr
    split_ifs
    exacts [(ha j).trans hα1.le, le_rfl]
  -- For `α ≤ 1`, integrate successively against the single-site kernels along `l`.
  induction l generalizing h with
  | nil => exact ⟨h, hm, hC, hh, fun _ _ _ ↦ rfl, by simp⟩
  | cons i l ih =>
    set h₁ : (⊤ : Subshift Γ I S) → ℝ := fun ω ↦ ∫ η, h η ∂(γ.kernel {i} ω)
    have hCn (ω : (⊤ : Subshift Γ I S)) : ‖h ω‖ ≤ C := (Real.norm_eq_abs _).trans_le (hC ω)
    have hC₁ (ω : (⊤ : Subshift Γ I S)) : |h₁ ω| ≤ C := by
      simpa using norm_integral_le_of_norm_le_const (μ := γ.kernel {i} ω) (ae_of_all _ hCn)
    obtain ⟨h', hm', hC', hh', hint, hosc⟩ := ih (γ.measurable_integral_kernel {i} hm) hC₁
      (hγ.isQuasilocalFun_integral_kernel {i} hm hC hh)
    refine ⟨h', hm', hC', hh', fun μ _ hμ ↦ (hint μ ‹_› hμ).trans (hμ.integral_integral_kernel
      {i} (.of_bound hm.aestronglyMeasurable C (ae_of_all _ hCn))), hosc.trans ?_⟩
    set b : I → ℝ≥0∞ := fun j ↦ if j ∈ l then α else a j
    have hb : ∀ j, b j ≤ 1 := fun j ↦ by
      simp only [b]; split_ifs
      exacts [hα1, ha j]
    set c := dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i
    have hcb : ∑' j, c j * b j ≤ α :=
      (tsum_le_tsum fun j ↦ mul_le_of_le_one_right zero_le (hb j)).trans (hα i)
    calc ∑' j, siteOscillation h₁ j * b j
        ≤ ∑' j, ((if j = i then 0 else siteOscillation h j) * b j +
            siteOscillation h i * (c j * b j)) := by
          refine tsum_le_tsum fun j ↦ ?_
          grw [γ.siteOscillation_integral_kernel_singleton_le i j hm fun _ ↦ ⟨C, fun _ ↦ hC _⟩]
          rw [add_mul, mul_comm (c j), mul_assoc]
      _ ≤ ∑' j, (if j = i then 0 else siteOscillation h j * b j) + siteOscillation h i * α := by
          rw [tsum_add, ENNReal.tsum_mul_left]
          gcongr with j
          split_ifs <;> simp
      _ = ∑' j, siteOscillation h j * (if j ∈ i :: l then α else a j) := by
          rw [tsum_eq_add_tsum_ite (α := ℝ≥0∞)
            (f := fun j ↦ siteOscillation h j * (if j ∈ i :: l then α else a j)) i, add_comm]
          congr 1
          · simp
          · congr 1
            funext j
            split_ifs <;> simp_all [b]

/-- **Sweeping a finite set of sites.** Let `γ` be uniformly quasilocal and let `α` bound every
row sum `∑_j c_{ij}` of Dobrushin coefficients. For a measurable quasilocal `h` bounded by `C` and
a finite set `F` of sites, there is a measurable quasilocal `h'` bounded by `C` with the same
integral as `h` against every Gibbs probability measure and
`∑_j δ_j(h') ≤ α ∑_j δ_j(h) + ∑_{j ∉ F} δ_j(h)`. -/
theorem IsUniformlyQuasilocal.exists_sweep_finset (hγ : γ.IsUniformlyQuasilocal)
    {α : ℝ≥0∞} (hα : ∀ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j ≤ α) (F : Finset I)
    {C : ℝ}
    {h : (⊤ : Subshift Γ I S) → ℝ} (hm : Measurable h) (hC : ∀ ω, |h ω| ≤ C)
    (hh : IsQuasilocalFun fun ω ↦ h ⟨ω, Subshift.mem_top ω⟩) :
    ∃ h' : (⊤ : Subshift Γ I S) → ℝ, Measurable h' ∧ (∀ ω, |h' ω| ≤ C) ∧
      IsQuasilocalFun (fun ω ↦ h' ⟨ω, Subshift.mem_top ω⟩) ∧
      (∀ μ : Measure (⊤ : Subshift Γ I S), IsProbabilityMeasure μ → γ.IsGibbs μ →
        ∫ ω, h' ω ∂μ = ∫ ω, h ω ∂μ) ∧
      ∑' j, siteOscillation h' j ≤
        α * ∑' j, siteOscillation h j + ∑' j : {j // j ∉ F}, siteOscillation h j := by
  classical
  obtain ⟨h', hm', hC', hh', hint, hle⟩ :=
    hγ.exists_sweep hα F.toList hm hC hh (a := 1) le_rfl
  simp only [Pi.one_apply, mul_one, Finset.mem_toList] at hle
  refine ⟨h', hm', hC', hh', hint, ?_⟩
  have hsub : ∑' j : {j // j ∉ F}, siteOscillation h j =
      ∑' j, Set.indicator {j | j ∉ F} (siteOscillation h) j :=
    tsum_subtype {j | j ∉ F} (siteOscillation h)
  refine hle.trans ?_
  rw [hsub, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun j ↦ ?_
  by_cases hj : j ∈ F <;> simp [hj, mul_comm]

/-- Under Dobrushin's condition `sup_i ∑_j c_{ij} < 1`, two Gibbs probability measures of a
uniformly quasilocal specification on the full shift give the same integral to every bounded
measurable quasilocal function `h` with `∑_j δ_j(h) < ∞`: sweeping a finite set `F` of sites
shows that `|∫ h dμ - ∫ h dν| ≤ αⁿ ∑_j δ_j(h)` for every `n`. -/
private theorem IsUniformlyQuasilocal.integral_eq_of_dobrushin (hγ : γ.IsUniformlyQuasilocal)
    (hc : (⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j) < 1)
    {μ ν : Measure (⊤ : Subshift Γ I S)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : γ.IsGibbs μ) (hν : γ.IsGibbs ν) {C : ℝ} {h : (⊤ : Subshift Γ I S) → ℝ}
    (hm : Measurable h) (hC : ∀ ω, |h ω| ≤ C)
    (hh : IsQuasilocalFun fun ω ↦ h ⟨ω, Subshift.mem_top ω⟩)
    (hT : ∑' j, siteOscillation h j ≠ ⊤) : ∫ ω, h ω ∂μ = ∫ ω, h ω ∂ν := by
  classical
  set α := ⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j
  have hα : ∀ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j ≤ α := le_iSup (f := _)
  have hα' : α ≠ ⊤ := ne_top_of_lt hc
  have key (n : ℕ) : ∀ h : (⊤ : Subshift Γ I S) → ℝ, Measurable h → (∀ ω, |h ω| ≤ C) →
      IsQuasilocalFun (fun ω ↦ h ⟨ω, Subshift.mem_top ω⟩) → ∑' j, siteOscillation h j ≠ ⊤ →
      ENNReal.ofReal |∫ ω, h ω ∂μ - ∫ ω, h ω ∂ν| ≤ α ^ n * ∑' j, siteOscillation h j := by
    induction n with
    | zero =>
      intro h hm _ hh _
      simpa using hh.ofReal_abs_integral_sub_integral_le_tsum_siteOscillation μ ν
        hm.aestronglyMeasurable hm.aestronglyMeasurable
    | succ n ih =>
      intro h hm hC hh hT
      set T := ∑' j, siteOscillation h j
      -- After a sweep over `F`, the weights on `F` have dropped to `α`.
      have hF (F : Finset I) : ENNReal.ofReal |∫ ω, h ω ∂μ - ∫ ω, h ω ∂ν| ≤
          α ^ n * (α * T + ∑' j : {j // j ∉ F}, siteOscillation h j) := by
        obtain ⟨h', hm', hC', hh', hint, hle'⟩ :=
          hγ.exists_sweep_finset hα F hm hC hh
        have hT' : ∑' j, siteOscillation h' j ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hα' hT,
            ne_top_of_le_ne_top hT (tsum_comp_le_tsum_of_injective Subtype.val_injective _)⟩) hle'
        rw [← hint μ ‹_› hμ, ← hint ν ‹_› hν]
        exact (ih h' hm' hC' hh' hT').trans (by gcongr)
      have hlim : Tendsto (fun F : Finset I ↦ α ^ n * (α * T + ∑' j : {j // j ∉ F},
          siteOscillation h j)) atTop (𝓝 (α ^ n * (α * T + 0))) :=
        ENNReal.Tendsto.const_mul
          (tendsto_const_nhds.add (ENNReal.tendsto_tsum_compl_atTop_zero hT))
          (Or.inr (ENNReal.pow_ne_top hα'))
      rw [add_zero, ← mul_assoc, ← pow_succ] at hlim
      exact ge_of_tendsto' hlim hF
  -- Let `n → ∞`.
  have hlim := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc)
    (Or.inr hT)
  rw [zero_mul] at hlim
  have hzero := le_antisymm (ge_of_tendsto' hlim fun n ↦ key n h hm hC hh hT) zero_le
  rwa [ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero] at hzero

end FullShift

/-- **Dobrushin's uniqueness theorem over a general spin space.** A uniformly quasilocal
specification on the full shift over an arbitrary measurable spin space whose interdependence
coefficients satisfy `sup_i ∑_j c_{ij} < 1` has at most one Gibbs probability measure. -/
theorem gibbsSet_subsingleton_of_dobrushin (γ : Specification (⊤ : Subshift Γ I S))
    (hq : γ.IsUniformlyQuasilocal)
    (hc : (⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j) < 1) :
    γ.gibbsSet.Subsingleton := by
  classical
  intro μ hμ ν hν
  refine ProbabilityMeasure.toMeasure_injective ?_
  -- The two measures agree on cylinder events, by the integrals of their indicators.
  have hcyl : ∀ A ∈ measurableCylinders fun _ : I ↦ S,
      (μ : Measure (⊤ : Subshift Γ I S)) ((↑) ⁻¹' A) =
        (ν : Measure (⊤ : Subshift Γ I S)) ((↑) ⁻¹' A) := by
    intro A hA
    obtain ⟨s, t, ht, rfl⟩ := (mem_measurableCylinders A).1 hA
    set E : Set (⊤ : Subshift Γ I S) := (↑) ⁻¹' cylinder (α := fun _ : I ↦ S) s t
    have hE : MeasurableSet E := measurable_subtypeVal (MeasurableSet.cylinder s ht)
    have hi := hq.integral_eq_of_dobrushin hc (μ := μ) (ν := ν) (mem_gibbsSet_iff.1 hμ)
      (mem_gibbsSet_iff.1 hν) (C := 1) (h := E.indicator 1)
      (measurable_const.indicator hE) (fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω])
      (DependsOn.isQuasilocalFun s.finite_toSet fun ω η hωη ↦ by
        have : s.restrict ω = s.restrict η := funext fun k ↦ hωη k k.property
        simp only [E, indicator, mem_preimage, mem_cylinder, this, Pi.one_apply])
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
        (tsum_siteOscillation_indicator_preimage_cylinder_le s t))
    rw [integral_indicator_one hE, integral_indicator_one hE] at hi
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hi
  have huniv := hcyl univ (univ_mem_measurableCylinders _)
  rw [preimage_univ] at huniv
  refine ext_of_generate_finite _ Subshift.measurableSpace_eq_generateFrom_measurableCylinders
    ((isPiSystem_measurableCylinders).comap _) (fun B hB ↦ ?_) huniv
  obtain ⟨A, hA, rfl⟩ := hB
  exact hcyl A hA

/-- **Dobrushin's uniqueness theorem.** A quasilocal specification on the full shift over a
countable set of sites and a finite alphabet whose interdependence coefficients satisfy
`sup_i ∑_j c_{ij} < 1` has exactly one Gibbs probability measure. -/
theorem existsUnique_isGibbs_of_dobrushin [Countable I] [Finite S] [Nonempty S]
    [DiscreteMeasurableSpace S] [DiscreteTopology S] (γ : Specification (⊤ : Subshift Γ I S))
    (hq : γ.IsQuasilocal) (hc : (⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j) < 1) :
    ∃! μ : Measure (⊤ : Subshift Γ I S), IsProbabilityMeasure μ ∧ γ.IsGibbs μ := by
  classical
  have := Fintype.ofFinite S
  have : Nonempty (⊤ : Subshift Γ I S) :=
    ⟨⟨fun _ ↦ Classical.arbitrary S, Subshift.mem_top _⟩⟩
  obtain ⟨μ, hμ, hμG⟩ := exists_isGibbs_of_isQuasilocal hq
  refine ⟨μ, ⟨hμ, hμG⟩, fun ν ⟨hν, hνG⟩ ↦ ?_⟩
  have hs := γ.gibbsSet_subsingleton_of_dobrushin
    (isUniformlyQuasilocal_iff_isQuasilocal.2 hq) hc
  exact congrArg ProbabilityMeasure.toMeasure
    (hs (x := ⟨ν, hν⟩) (y := ⟨μ, hμ⟩) (mem_gibbsSet_iff.2 hνG) (mem_gibbsSet_iff.2 hμG))

end Specification

end TauCeti
