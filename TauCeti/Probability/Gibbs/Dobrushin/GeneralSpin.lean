/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dobrushin.Basic
public import TauCeti.Probability.Gibbs.Existence
import TauCeti.MeasureTheory.Integral.Bind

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
`TauCeti.Probability.Gibbs.Dobrushin.Basic`). Only an upper bound `v` of the site oscillations is
carried along, since its change does not depend on `h`. Resampling the sites of a finite set `F` in
turn gives a function with the same integral against every probability measure that is invariant
under the single-site kernels in `F`, and with an oscillation bound of total at most
`α ∑_j v_j + ∑_{j ∉ F} v_j`, where `α` bounds the row sums `∑_j c_{ij}`
(`Specification.IsUniformlyQuasilocal.exists_sweep_finset`). For a quasilocal `h` the total
oscillation bounds `|∫ h dμ - ∫ h dν|` for any two probability measures. Repeated sweeps therefore
give, for `ε > 0`, a finite set `F` that depends only on `v` and `ε` such that
`|∫ h dμ - ∫ h dν| ≤ ε` for all probability measures `μ, ν` that are invariant under the single-site
kernels in `F`
(`Specification.IsUniformlyQuasilocal.exists_finset_abs_integral_sub_integral_le`). Two Gibbs
measures satisfy this for every `ε`, so they agree on cylinder events. The same estimate for the
finite-volume kernels gives existence on standard Borel spin spaces, in
`TauCeti.Probability.Gibbs.Dobrushin.Existence`.

## Main results

* `Specification.IsUniformlyQuasilocal.exists_sweep_finset`: sweeping a finite set of sites
  preserves the integrals and contracts the total of an oscillation bound.
* `Specification.IsUniformlyQuasilocal.exists_finset_abs_integral_sub_integral_le`: invariance under
  finitely many single-site kernels determines the integrals of quasilocal functions up to `ε`.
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

/-- The weighted total of the oscillation bound after resampling the site `i`, for row sums at most
`α ≤ 1`, when the sites of `l` have weight `α` and the other sites have weights `a ≤ 1`. -/
private theorem tsum_resample_mul_le [DecidableEq I] {α : ℝ≥0∞} (hα1 : α ≤ 1) {c a : I → ℝ≥0∞}
    (hc : ∑' j, c j ≤ α) (ha : a ≤ 1) (v : I → ℝ≥0∞) (i : I) (l : List I) :
    ∑' j, ((if j = i then 0 else v j) + c j * v i) * (if j ∈ l then α else a j) ≤
      ∑' j, v j * (if j ∈ i :: l then α else a j) := by
  set b : I → ℝ≥0∞ := fun j ↦ if j ∈ l then α else a j
  have hb : ∀ j, b j ≤ 1 := fun j ↦ by
    simp only [b]; split_ifs
    exacts [hα1, ha j]
  have hcb : ∑' j, c j * b j ≤ α :=
    (tsum_le_tsum fun j ↦ mul_le_of_le_one_right zero_le (hb j)).trans hc
  calc ∑' j, ((if j = i then 0 else v j) + c j * v i) * b j
      = ∑' j, (if j = i then 0 else v j * b j) + v i * ∑' j, c j * b j := by
        rw [← ENNReal.tsum_mul_left, ← tsum_add]
        refine tsum_congr fun j ↦ ?_
        rw [add_mul, ite_mul, zero_mul, mul_comm (c j), mul_assoc]
    _ ≤ ∑' j, (if j = i then 0 else v j * b j) + v i * α := by gcongr
    _ = ∑' j, v j * (if j ∈ i :: l then α else a j) := by
        rw [tsum_eq_add_tsum_ite (α := ℝ≥0∞)
          (f := fun j ↦ v j * (if j ∈ i :: l then α else a j)) i, add_comm]
        congr 1
        · simp
        · congr 1
          funext j
          split_ifs <;> simp_all [b]

/-- **One sweep of single-site kernels.** Let `α` bound every row sum `∑_j c_{ij}` and let `l` be a
list of sites. Every family `v` of numbers in `[0, ∞]` has a family `v'` with
`∑_j v'_j a_j ≤ ∑_j v_j b_j`, where `b_j = α` for `j ∈ l` and `b_j = a_j ≤ 1` otherwise, such that
the following holds for every bounded measurable quasilocal `h` with site oscillations at most `v`.
There is a measurable quasilocal `h'` with the same bound, with site oscillations at most `v'` and
with the same integral as `h` against every probability measure that is invariant under the
single-site kernels at the sites of `l`. The family `v'` depends on `h` only through `v`. -/
private theorem IsUniformlyQuasilocal.exists_sweep [DecidableEq I] (hγ : γ.IsUniformlyQuasilocal)
    {α : ℝ≥0∞} (hα : ∀ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j ≤ α) (l : List I)
    (v : I → ℝ≥0∞) {a : I → ℝ≥0∞} (ha : a ≤ 1) :
    ∃ v' : I → ℝ≥0∞, ∑' j, v' j * a j ≤ ∑' j, v j * (if j ∈ l then α else a j) ∧
      ∀ (C : ℝ) (h : (⊤ : Subshift Γ I S) → ℝ), Measurable h → (∀ ω, |h ω| ≤ C) →
        IsQuasilocalFun (fun ω ↦ h ⟨ω, Subshift.mem_top ω⟩) → (∀ j, siteOscillation h j ≤ v j) →
        ∃ h' : (⊤ : Subshift Γ I S) → ℝ, Measurable h' ∧ (∀ ω, |h' ω| ≤ C) ∧
          IsQuasilocalFun (fun ω ↦ h' ⟨ω, Subshift.mem_top ω⟩) ∧
          (∀ j, siteOscillation h' j ≤ v' j) ∧
          ∀ μ : Measure (⊤ : Subshift Γ I S), IsProbabilityMeasure μ →
            (∀ i ∈ l, μ.bind (γ.kernel {i}) = μ) → ∫ ω, h' ω ∂μ = ∫ ω, h ω ∂μ := by
  rcases le_or_gt α 1 with hα1 | hα1
  swap
  · -- For `α > 1`, the weights only increase, and `v' = v`, `h' = h` will do.
    refine ⟨v, tsum_le_tsum fun j ↦ ?_, fun C h hm hC hh hv ↦
      ⟨h, hm, hC, hh, hv, fun _ _ _ ↦ rfl⟩⟩
    gcongr
    split_ifs
    exacts [(ha j).trans hα1.le, le_rfl]
  -- For `α ≤ 1`, integrate successively against the single-site kernels along `l`.
  induction l generalizing v with
  | nil => exact ⟨v, by simp, fun C h hm hC hh hv ↦ ⟨h, hm, hC, hh, hv, fun _ _ _ ↦ rfl⟩⟩
  | cons i l ih =>
    set c := dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i
    obtain ⟨v', hle, H⟩ := ih fun j ↦ (if j = i then 0 else v j) + c j * v i
    refine ⟨v', hle.trans ?_, fun C h hm hC hh hv ↦ ?_⟩
    · exact tsum_resample_mul_le hα1 (hα i) ha v i l
    · have hCn (ω : (⊤ : Subshift Γ I S)) : ‖h ω‖ ≤ C := (Real.norm_eq_abs _).trans_le (hC ω)
      have hC₁ (ω : (⊤ : Subshift Γ I S)) : |∫ η, h η ∂(γ.kernel {i} ω)| ≤ C := by
        simpa using norm_integral_le_of_norm_le_const (μ := γ.kernel {i} ω) (ae_of_all _ hCn)
      obtain ⟨h', hm', hC', hh', hv', hint⟩ := H C (fun ω ↦ ∫ η, h η ∂(γ.kernel {i} ω))
        (γ.measurable_integral_kernel {i} hm) hC₁
        (hγ.isQuasilocalFun_integral_kernel {i} hm hC hh)
        fun j ↦ (γ.siteOscillation_integral_kernel_singleton_le i j hm).trans (by
          gcongr
          · split_ifs
            exacts [le_rfl, hv j]
          · exact hv i)
      refine ⟨h', hm', hC', hh', hv', fun μ _ hμ ↦
        (hint μ ‹_› fun k hk ↦ hμ k (List.mem_cons_of_mem _ hk)).trans ?_⟩
      have hi := hμ i List.mem_cons_self
      have hhi : Integrable h (μ.bind (γ.kernel {i})) := by
        rw [hi]; exact .of_bound hm.aestronglyMeasurable C (ae_of_all _ hCn)
      rw [← Measure.integral_bind (γ.measurable_kernel {i}).aemeasurable hhi, hi]

/-- **Sweeping a finite set of sites.** Let `γ` be uniformly quasilocal, let `α` bound every row
sum `∑_j c_{ij}` of Dobrushin coefficients, and let `F` be a finite set of sites. Every family `v`
of numbers in `[0, ∞]` has a family `v'` with `∑_j v'_j ≤ α ∑_j v_j + ∑_{j ∉ F} v_j` such that for
every measurable quasilocal `h` bounded by `C` with site oscillations at most `v` there is a
measurable quasilocal `h'` bounded by `C`, with site oscillations at most `v'` and with the same
integral as `h` against every probability measure that is invariant under the single-site kernels
at the sites of `F`, for instance every Gibbs probability measure. -/
theorem IsUniformlyQuasilocal.exists_sweep_finset (hγ : γ.IsUniformlyQuasilocal)
    {α : ℝ≥0∞} (hα : ∀ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j ≤ α) (F : Finset I)
    (v : I → ℝ≥0∞) :
    ∃ v' : I → ℝ≥0∞, ∑' j, v' j ≤ α * ∑' j, v j + ∑' j : {j // j ∉ F}, v j ∧
      ∀ (C : ℝ) (h : (⊤ : Subshift Γ I S) → ℝ), Measurable h → (∀ ω, |h ω| ≤ C) →
        IsQuasilocalFun (fun ω ↦ h ⟨ω, Subshift.mem_top ω⟩) → (∀ j, siteOscillation h j ≤ v j) →
        ∃ h' : (⊤ : Subshift Γ I S) → ℝ, Measurable h' ∧ (∀ ω, |h' ω| ≤ C) ∧
          IsQuasilocalFun (fun ω ↦ h' ⟨ω, Subshift.mem_top ω⟩) ∧
          (∀ j, siteOscillation h' j ≤ v' j) ∧
          ∀ μ : Measure (⊤ : Subshift Γ I S), IsProbabilityMeasure μ →
            (∀ i ∈ F, μ.bind (γ.kernel {i}) = μ) → ∫ ω, h' ω ∂μ = ∫ ω, h ω ∂μ := by
  classical
  obtain ⟨v', hle, H⟩ := hγ.exists_sweep hα F.toList v (a := 1) le_rfl
  simp only [Pi.one_apply, mul_one, Finset.mem_toList] at hle H
  refine ⟨v', hle.trans ?_, H⟩
  have hsub : ∑' j : {j // j ∉ F}, v j = ∑' j, Set.indicator {j | j ∉ F} v j :=
    tsum_subtype {j | j ∉ F} v
  rw [hsub, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun j ↦ ?_
  by_cases hj : j ∈ F <;> simp [hj, mul_comm]

/-- The bound after `n` sweeps, up to an arbitrarily small error `ε`: any two probability measures
that are invariant under the single-site kernels at the sites of a finite set `F`, which depends on
`v`, `n` and `ε`, give integrals within `αⁿ ∑_j v_j + ε` of each other to every bounded measurable
quasilocal function whose site oscillations are at most `v`. -/
private theorem IsUniformlyQuasilocal.exists_finset_abs_integral_sub_integral_le_pow
    (hγ : γ.IsUniformlyQuasilocal) {α : ℝ≥0∞}
    (hα : ∀ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j ≤ α) (hα1 : α ≤ 1) (n : ℕ)
    {v : I → ℝ≥0∞} (hv : ∑' j, v j ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ F : Finset I, ∀ (C : ℝ) (h : (⊤ : Subshift Γ I S) → ℝ), Measurable h → (∀ ω, |h ω| ≤ C) →
      IsQuasilocalFun (fun ω ↦ h ⟨ω, Subshift.mem_top ω⟩) → (∀ j, siteOscillation h j ≤ v j) →
      ∀ μ ν : Measure (⊤ : Subshift Γ I S), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        (∀ i ∈ F, μ.bind (γ.kernel {i}) = μ) → (∀ i ∈ F, ν.bind (γ.kernel {i}) = ν) →
        ENNReal.ofReal |∫ ω, h ω ∂μ - ∫ ω, h ω ∂ν| ≤ α ^ n * ∑' j, v j + ε := by
  classical
  induction n generalizing v ε with
  | zero =>
    refine ⟨∅, fun C h hm _ hh hle μ ν _ _ _ _ ↦ ?_⟩
    rw [pow_zero, one_mul]
    exact (hh.ofReal_abs_integral_sub_integral_le_tsum_siteOscillation μ ν
      hm.aestronglyMeasurable hm.aestronglyMeasurable).trans
        ((tsum_le_tsum hle).trans le_self_add)
  | succ n ih =>
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
    obtain ⟨F, hF⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hv).eventually_le_const
      (pos_iff_ne_zero.2 hε2)).exists
    obtain ⟨v', hv', H⟩ := hγ.exists_sweep_finset hα F v
    have hv't : ∑' j, v' j ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hα1) hv,
        ne_top_of_le_ne_top hv (tsum_comp_le_tsum_of_injective Subtype.val_injective _)⟩) hv'
    obtain ⟨F', hF'⟩ := ih hv't hε2
    refine ⟨F ∪ F', fun C h hm hC hh hle μ ν _ _ hμ hν ↦ ?_⟩
    obtain ⟨h', hm', hC', hh', hle', hint⟩ := H C h hm hC hh hle
    rw [← hint μ ‹_› fun i hi ↦ hμ i (Finset.mem_union_left _ hi),
      ← hint ν ‹_› fun i hi ↦ hν i (Finset.mem_union_left _ hi)]
    refine (hF' C h' hm' hC' hh' hle' μ ν ‹_› ‹_›
      (fun i hi ↦ hμ i (Finset.mem_union_right _ hi))
      fun i hi ↦ hν i (Finset.mem_union_right _ hi)).trans ?_
    calc α ^ n * ∑' j, v' j + ε / 2 ≤ α ^ n * (α * ∑' j, v j + ε / 2) + ε / 2 := by
          grw [hv', hF]
      _ ≤ α ^ (n + 1) * ∑' j, v j + (ε / 2 + ε / 2) := by
          rw [mul_add, ← mul_assoc, ← pow_succ, add_assoc]
          gcongr
          exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hα1)
      _ = α ^ (n + 1) * ∑' j, v j + ε := by rw [ENNReal.add_halves]

/-- **Integrals determined by finitely many single-site kernels.** Let `γ` be a uniformly quasilocal
specification on the full shift with `sup_i ∑_j c_{ij} < 1`, let `∑_j v_j < ∞` and let `ε > 0`.
There is a finite set `F` of sites such that any two probability measures that are invariant under
the single-site kernels at the sites of `F` give integrals within `ε` of each other to every bounded
measurable quasilocal function whose site oscillations are at most `v`. -/
theorem IsUniformlyQuasilocal.exists_finset_abs_integral_sub_integral_le
    (hγ : γ.IsUniformlyQuasilocal)
    (hc : (⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j) < 1) {v : I → ℝ≥0∞}
    (hv : ∑' j, v j ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ F : Finset I, ∀ (C : ℝ) (h : (⊤ : Subshift Γ I S) → ℝ), Measurable h → (∀ ω, |h ω| ≤ C) →
      IsQuasilocalFun (fun ω ↦ h ⟨ω, Subshift.mem_top ω⟩) → (∀ j, siteOscillation h j ≤ v j) →
      ∀ μ ν : Measure (⊤ : Subshift Γ I S), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        (∀ i ∈ F, μ.bind (γ.kernel {i}) = μ) → (∀ i ∈ F, ν.bind (γ.kernel {i}) = ν) →
        ENNReal.ofReal |∫ ω, h ω ∂μ - ∫ ω, h ω ∂ν| ≤ ε := by
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  have hlim := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc)
    (Or.inr hv)
  rw [zero_mul] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const (pos_iff_ne_zero.2 hε2)).exists
  obtain ⟨F, hF⟩ :=
    hγ.exists_finset_abs_integral_sub_integral_le_pow (le_iSup (f := _)) hc.le n hv hε2
  refine ⟨F, fun C h hm hC hh hle μ ν _ _ hμ hν ↦
    (hF C h hm hC hh hle μ ν ‹_› ‹_› hμ hν).trans ?_⟩
  grw [hn, ENNReal.add_halves]

/-- Under Dobrushin's condition `sup_i ∑_j c_{ij} < 1`, two Gibbs probability measures of a
uniformly quasilocal specification on the full shift give the same integral to every bounded
measurable quasilocal function `h` with `∑_j δ_j(h) < ∞`. -/
private theorem IsUniformlyQuasilocal.integral_eq_of_dobrushin (hγ : γ.IsUniformlyQuasilocal)
    (hc : (⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j) < 1)
    {μ ν : Measure (⊤ : Subshift Γ I S)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : γ.IsGibbs μ) (hν : γ.IsGibbs ν) {C : ℝ} {h : (⊤ : Subshift Γ I S) → ℝ}
    (hm : Measurable h) (hC : ∀ ω, |h ω| ≤ C)
    (hh : IsQuasilocalFun fun ω ↦ h ⟨ω, Subshift.mem_top ω⟩)
    (hT : ∑' j, siteOscillation h j ≠ ⊤) : ∫ ω, h ω ∂μ = ∫ ω, h ω ∂ν := by
  have hzero : ENNReal.ofReal |∫ ω, h ω ∂μ - ∫ ω, h ω ∂ν| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨F, hF⟩ := hγ.exists_finset_abs_integral_sub_integral_le hc hT hε.ne'
    simpa using hF C h hm hC hh (fun _ ↦ le_rfl) μ ν ‹_› ‹_› (fun i _ ↦ hμ.bind_kernel {i})
      fun i _ ↦ hν.bind_kernel {i}
  rwa [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero] at hzero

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
