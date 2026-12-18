/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dobrushin
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# Dobrushin's uniqueness theorem over a general spin space

Let `γ` be a specification on the full shift of configurations `I → S`, over an arbitrary
measurable spin space `S`. Dobrushin's uniqueness theorem
(`Specification.gibbsSet_subsingleton_of_dobrushin`) says that if `γ` is uniformly quasilocal and
its interdependence coefficients satisfy `sup_i ∑_j c_{ij} < 1`, then `γ` has at most one Gibbs
probability measure. No countability, finiteness or topology of `S` and no countability of `I` is
needed.

The proof is that of the finite-spin theorem `Specification.existsUnique_isGibbs_of_dobrushin`,
with continuous functions replaced by bounded measurable quasilocal ones. Integrating such a
function `h` against the single-site kernel `γ_{{i}}` keeps it bounded, measurable and quasilocal
(`Specification.IsUniformlyQuasilocal.isQuasilocalFun_integral_kernel`), and moves its
oscillation from `i` to the other sites with weights `c_{ij}`
(`Specification.siteOscillation_integral_kernel_singleton_le_of_measurable`). The single-site
kernel only resamples the spin at `i` (`Specification.map_update_kernel_singleton`), so the
second estimate compares the laws of the spin at `i` under two boundary conditions, which are at
total variation distance at most `c_{ij}`. For a quasilocal `h` the total oscillation bounds
`|h ω - h ω'|`, and hence `|∫ h dμ - ∫ h dν|` for any two probability measures. Sweeping finite
sets of sites as in the finite-spin proof gives `|∫ h dμ - ∫ h dν| ≤ αⁿ ∑_j δ_j(h)` for Gibbs
measures `μ, ν`, so that they agree on cylinder events.

## Main results

* `Specification.map_update_kernel_singleton`: the single-site kernel `γ_{{i}}(· | ω)` is the law
  of the configuration `ω` with the spin at `i` resampled.
* `Specification.siteOscillation_integral_kernel_singleton_le_of_measurable`: integrating a
  bounded measurable `h` against `γ_{{i}}` gives oscillations `δ_j ≤ δ_j(h) + c_{ij} δ_i(h)`, and
  `0` at `i`.
* `Specification.IsUniformlyQuasilocal.isQuasilocalFun_integral_kernel`: for a uniformly
  quasilocal specification, integrating a bounded measurable quasilocal function against a kernel
  gives a quasilocal function of the boundary condition.
* `IsQuasilocalFun.ofReal_abs_sub_le_tsum_siteOscillation`: for quasilocal `h`,
  `|h ω - h ω'| ≤ ∑_j δ_j(h)`.
* `Specification.gibbsSet_subsingleton_of_dobrushin`: Dobrushin's uniqueness theorem.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Definition (8.6) and Theorem (8.7), p. 142.
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Theorem 6.31.

## Related work

The resampling of a single site, the transfer of oscillation and the preservation of
quasilocality under the single-site kernels are adapted from B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), `MSSS/Lattice/Gibbs/Dobrushin.lean`
(`map_singleSiteLaw_update`, `siteOscillation_siteMean_le`, `isUniformlyLocal_siteMean`,
`abs_sub_le_tsum_siteOscillation`), rewritten for the specifications and the total variation
API of Tau Ceti.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace TauCeti

variable {Γ I S : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S]

section Oscillation

/-- A function bounded by `C` has oscillation at most `2 C` at every site. -/
theorem siteOscillation_le_ofReal_two_mul {X : Subshift Γ I S} {h : X → ℝ} {C : ℝ}
    (hC : ∀ ω, |h ω| ≤ C) (j : I) : siteOscillation h j ≤ ENNReal.ofReal (2 * C) :=
  siteOscillation_le fun ω ω' _ ↦ ENNReal.ofReal_le_ofReal <|
    (abs_sub _ _).trans (by linarith [hC ω, hC ω'])

/-- **Oscillation bound for quasilocal functions.** For a function `h` on the full shift that is
quasilocal, `|h ω - h ω'| ≤ ∑_j δ_j(h)`: up to `ε`, `h ω'` is the value of `h` at the
configuration equal to `ω'` on a large finite set and to `ω` elsewhere. -/
theorem IsQuasilocalFun.ofReal_abs_sub_le_tsum_siteOscillation
    {h : (⊤ : Subshift Γ I S) → ℝ} (hh : IsQuasilocalFun fun ω ↦ h ⟨ω, Subshift.mem_top ω⟩)
    (ω ω' : (⊤ : Subshift Γ I S)) :
    ENNReal.ofReal |h ω - h ω'| ≤ ∑' j, siteOscillation h j := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨Δ, hΔ⟩ := isQuasilocalFun_iff.1 hh ε hε
  set z : (⊤ : Subshift Γ I S) := ⟨Δ.piecewise ω'.val ω.val, Subshift.mem_top _⟩
  have hz : |h z - h ω'| ≤ ε := hΔ z.val ω'.val fun i hi ↦ Δ.piecewise_eq_of_mem _ _ hi
  calc ENNReal.ofReal |h ω - h ω'|
      ≤ ENNReal.ofReal |h ω - h z| + ENNReal.ofReal |h z - h ω'| := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ ≤ (∑' j, siteOscillation h j) + ε := by
        refine add_le_add ((ofReal_abs_sub_piecewise_le_sum_siteOscillation h ω ω' Δ).trans
          (sum_le_tsum Δ)) ?_
        simpa using ENNReal.ofReal_le_ofReal hz

/-- **Comparison of two laws.** For probability measures `μ, ν` on the full shift and a
measurable quasilocal function `h`, `|∫ h dμ - ∫ h dν| ≤ ∑_j δ_j(h)`. -/
theorem ofReal_abs_integral_sub_integral_le_tsum_siteOscillation_of_isQuasilocalFun
    [MeasurableSpace S] (μ ν : Measure (⊤ : Subshift Γ I S)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {h : (⊤ : Subshift Γ I S) → ℝ} (hm : Measurable h)
    (hh : IsQuasilocalFun fun ω ↦ h ⟨ω, Subshift.mem_top ω⟩) :
    ENNReal.ofReal |∫ ω, h ω ∂μ - ∫ ω, h ω ∂ν| ≤ ∑' j, siteOscillation h j := by
  set T := ∑' j, siteOscillation h j
  rcases eq_or_ne T ⊤ with hT | hT
  · simp [hT]
  have hle (ω ω' : (⊤ : Subshift Γ I S)) : h ω - h ω' ≤ T.toReal :=
    (le_abs_self _).trans <| (ENNReal.ofReal_le_iff_le_toReal hT).1 <|
      hh.ofReal_abs_sub_le_tsum_siteOscillation ω ω'
  -- The values of `h` lie in `[a, a + T]`, with `a` their infimum.
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have : Nonempty (⊤ : Subshift Γ I S) := ⟨ω₀⟩
  have hbdd : BddBelow (range h) :=
    ⟨h ω₀ - T.toReal, by rintro _ ⟨ω, rfl⟩; linarith [hle ω₀ ω]⟩
  have hmem (ω : (⊤ : Subshift Γ I S)) : h ω ∈ Icc (⨅ ω, h ω) ((⨅ ω, h ω) + T.toReal) :=
    ⟨ciInf_le hbdd ω, by linarith [le_ciInf fun ω' ↦ (by linarith [hle ω ω'] :
      h ω - T.toReal ≤ h ω')]⟩
  have hb := abs_integral_sub_integral_le_mul_tvDist_div_two (μ := μ) (ν := ν) (by simp)
    hm.aestronglyMeasurable hm.aestronglyMeasurable (ae_of_all _ hmem) (ae_of_all _ hmem)
  rw [add_sub_cancel_left] at hb
  refine (ENNReal.ofReal_le_iff_le_toReal hT).2 (hb.trans ?_)
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg tvDist_div_two_le_one

end Oscillation

variable [MeasurableSpace S]

namespace Specification

/-- **Single-site laws and Dobrushin's coefficient.** If the boundary conditions `ω, ω'` differ
only at `j` and the values of a measurable function `g` of the spins differ by at most `D`, then
the means of `g` of the spin at `i` under `γ_{{i}}(· | ω)` and `γ_{{i}}(· | ω')` differ by at most
`c_{ij} D`. -/
theorem ofReal_abs_integral_sub_integral_le_dobrushinCoeff_mul {X : Subshift Γ I S}
    (γ : Specification X) {i j : I} {ω ω' : X} (hω : ∀ k, k ≠ j → ω.val k = ω'.val k)
    {g : S → ℝ} (hg : Measurable g) {D : ℝ} (hD : ∀ s t, g s - g t ≤ D) :
    ENNReal.ofReal |∫ η, g (η.val i) ∂γ.kernel {i} ω - ∫ η, g (η.val i) ∂γ.kernel {i} ω'| ≤
      dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j * ENNReal.ofReal D := by
  set c := dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j
  have hc : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (dobrushinCoeff_le_one (fun Λ ω ↦ inferInstance) i j)
  have hev : Measurable fun η : X ↦ η.val i := (measurable_pi_apply i).comp measurable_subtypeVal
  -- The laws `p, q` of the spin at `i` are at distance at most `c`.
  set p := (γ.kernel {i} ω).map fun η ↦ η.val i
  set q := (γ.kernel {i} ω').map fun η ↦ η.val i
  have hpq : tvDist p q / 2 ≤ c.toReal := by
    suffices tvDist p q ≤ 2 * c.toReal by linarith
    refine (tvDist_le_two_mul_iff (by simp [p, q, Measure.map_apply hev .univ])).2 fun A hA ↦ ?_
    have h := (ENNReal.ofReal_le_iff_le_toReal hc).1
      (ofReal_abs_sub_le_dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) (i := i) hω hA)
    simp only [p, q, measureReal_def, Measure.map_apply hev hA]
    -- the preimage of `A` under the spin at `i` is the event `{x | x.val i ∈ A}`
    change (γ.kernel {i} ω {x | x.val i ∈ A}).toReal ≤
      (γ.kernel {i} ω' {x | x.val i ∈ A}).toReal + c.toReal
    linarith [le_abs_self ((γ.kernel {i} ω {x | x.val i ∈ A}).toReal -
      (γ.kernel {i} ω' {x | x.val i ∈ A}).toReal)]
  -- The values of `g` lie in `[a, a + D]`, with `a` their infimum.
  have hD0 : 0 ≤ D := by simpa using hD (ω.val i) (ω.val i)
  have : Nonempty S := ⟨ω.val i⟩
  have hbdd : BddBelow (range g) :=
    ⟨g (ω.val i) - D, by rintro _ ⟨s, rfl⟩; linarith [hD (ω.val i) s]⟩
  have hmem (s : S) : g s ∈ Icc (⨅ t, g t) ((⨅ t, g t) + D) :=
    ⟨ciInf_le hbdd s, by linarith [le_ciInf fun t ↦ (by linarith [hD s t] : g s - D ≤ g t)]⟩
  have hb := abs_integral_sub_integral_le_mul_tvDist_div_two (μ := p) (ν := q)
    (by simp [p, q, Measure.map_apply hev .univ]) hg.aestronglyMeasurable
    hg.aestronglyMeasurable (ae_of_all _ hmem) (ae_of_all _ hmem)
  rw [add_sub_cancel_left, integral_map hev.aemeasurable hg.aestronglyMeasurable,
    integral_map hev.aemeasurable hg.aestronglyMeasurable] at hb
  calc ENNReal.ofReal |∫ η, g (η.val i) ∂γ.kernel {i} ω - ∫ η, g (η.val i) ∂γ.kernel {i} ω'|
      ≤ ENNReal.ofReal (D * c.toReal) :=
        ENNReal.ofReal_le_ofReal (hb.trans (mul_le_mul_of_nonneg_left hpq hD0))
    _ = c * ENNReal.ofReal D := by
        rw [ENNReal.ofReal_mul hD0, ENNReal.ofReal_toReal hc, mul_comm]

/-- Integrating a measurable function against a kernel of a specification gives a measurable
function of the boundary condition. -/
theorem measurable_integral_kernel {X : Subshift Γ I S} (γ : Specification X) (Λ : Finset I)
    {h : X → ℝ} (hm : Measurable h) : Measurable fun ω ↦ ∫ η, h η ∂γ.kernel Λ ω :=
  (hm.stronglyMeasurable.integral_kernel
    (κ := (γ.kernel Λ).comap id (measurable_id'' (X.exterior_le Λ)))).measurable

section FullShift

variable (γ : Specification (⊤ : Subshift Γ I S))

/-- **The single-site kernel resamples one spin.** The kernel `γ_{{i}}(· | ω)` on the full shift
is the law of the configuration equal to `ω` off `i` whose spin at `i` is drawn from the law of
the spin at `i` under `γ_{{i}}(· | ω)`. -/
theorem map_update_kernel_singleton [DecidableEq I] (i : I) (ω : (⊤ : Subshift Γ I S)) :
    (γ.kernel {i} ω).map (fun η ↦ (⟨Function.update ω.val i (η.val i), Subshift.mem_top _⟩ :
      (⊤ : Subshift Γ I S))) = γ.kernel {i} ω := by
  set u : (⊤ : Subshift Γ I S) → (⊤ : Subshift Γ I S) :=
    fun η ↦ ⟨Function.update ω.val i (η.val i), Subshift.mem_top _⟩
  have hev (k : I) : Measurable fun η : (⊤ : Subshift Γ I S) ↦ η.val k :=
    (measurable_pi_apply k).comp measurable_subtypeVal
  have hu : Measurable u := ((measurable_update ω.val).comp (hev i)).subtype_mk
  -- The events `{η | η i ∈ A} ∩ B`, with `B` an exterior event of `{i}`, form a π-system `P`
  -- generating the σ-algebra.
  set P : Set (Set (⊤ : Subshift Γ I S)) := {C | ∃ A : Set S, MeasurableSet A ∧ ∃ B,
    MeasurableSet[(⊤ : Subshift Γ I S).exterior (({i} : Finset I) : Set I)] B ∧
      C = {η | η.val i ∈ A} ∩ B}
  have hcoord (k : I) {A : Set S} (hA : MeasurableSet A) : {η | η.val k ∈ A} ∈ P := by
    by_cases hk : k = i
    · exact ⟨A, hA, univ, MeasurableSet.univ, by simp [hk]⟩
    · exact ⟨univ, .univ, _, Subshift.measurable_apply_exterior (by simpa using hk) hA,
        by ext; simp⟩
  have hgen : (Subtype.instMeasurableSpace : MeasurableSpace (⊤ : Subshift Γ I S)) =
      MeasurableSpace.generateFrom P := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine Measurable.comap_le (@measurable_pi_iff _ _ _ (.generateFrom P) _ _ |>.2
        fun k A hA ↦ MeasurableSpace.measurableSet_generateFrom (hcoord k hA))
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      exact (hev i hA).inter (Subshift.exterior_le _ _ hB)
  have hpi : IsPiSystem P := by
    rintro _ ⟨A, hA, B, hB, rfl⟩ _ ⟨A', hA', B', hB', rfl⟩ _
    exact ⟨A ∩ A', hA.inter hA', B ∩ B', hB.inter hB', by ext; simp; tauto⟩
  refine ext_of_generate_finite P hgen hpi ?_ (by simp [Measure.map_apply hu .univ])
  rintro _ ⟨A, hA, B, hB, rfl⟩
  have hAi : MeasurableSet {η : (⊤ : Subshift Γ I S) | η.val i ∈ A} := hev i hA
  -- An exterior event of `{i}` contains `u η` if and only if it contains `ω`.
  have hBu (η : (⊤ : Subshift Γ I S)) : u η ∈ B ↔ ω ∈ B := by
    have h := γ.kernel_apply_of_measurableSet_exterior {i} hB (u η)
    rw [γ.kernel_eq_of_forall_notMem_eq {i} (ω' := ω) fun k hk ↦ by
      simp [u, Function.update_of_ne (by simpa using hk)],
      γ.kernel_apply_of_measurableSet_exterior {i} hB ω] at h
    by_cases h₁ : ω ∈ B <;> by_cases h₂ : u η ∈ B <;> simp_all
  rw [Measure.map_apply hu (hAi.inter (Subshift.exterior_le _ _ hB)),
    γ.kernel_apply_inter {i} hAi hB ω]
  by_cases hω : ω ∈ B
  · have : u ⁻¹' ({η | η.val i ∈ A} ∩ B) = {η | η.val i ∈ A} := by
      ext η; simp [u, hBu, hω]
    simp [this, hω]
  · have : u ⁻¹' ({η | η.val i ∈ A} ∩ B) = ∅ := by
      ext η; simp [hBu, hω]
    simp [this, hω]

/-- Integrals against the single-site kernel `γ_{{i}}(· | ω)` only see the spin at `i`:
`∫ h dγ_{{i}}(· | ω) = ∫ h(ω with spin η_i at i) dγ_{{i}}(η | ω)`. -/
theorem integral_kernel_singleton_eq_integral_update [DecidableEq I] (i : I)
    (ω : (⊤ : Subshift Γ I S)) {h : (⊤ : Subshift Γ I S) → ℝ} (hm : Measurable h) :
    ∫ η, h η ∂γ.kernel {i} ω =
      ∫ η, h ⟨Function.update ω.val i (η.val i), Subshift.mem_top _⟩ ∂γ.kernel {i} ω := by
  have hu : Measurable fun η : (⊤ : Subshift Γ I S) ↦
      (⟨Function.update ω.val i (η.val i), Subshift.mem_top _⟩ : (⊤ : Subshift Γ I S)) :=
    ((measurable_update ω.val).comp ((measurable_pi_apply i).comp measurable_subtypeVal)).subtype_mk
  conv_lhs => rw [← γ.map_update_kernel_singleton i ω]
  exact integral_map hu.aemeasurable hm.aestronglyMeasurable

/-- **Oscillation under a single-site kernel.** Integrating a bounded measurable `h` against the
single-site kernel at `i` gives a function whose oscillation at `j` is at most `δ_j(h)` (or `0`
when `j = i`) plus `c_{ij} δ_i(h)`. -/
theorem siteOscillation_integral_kernel_singleton_le_of_measurable [DecidableEq I] (i j : I)
    {h : (⊤ : Subshift Γ I S) → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ ω, |h ω| ≤ C) :
    siteOscillation (fun ω ↦ ∫ η, h η ∂(γ.kernel {i} ω)) j ≤
      (if j = i then 0 else siteOscillation h j) +
        dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j * siteOscillation h i := by
  refine siteOscillation_le fun ω ω' hω ↦ ?_
  -- `v ω s` is the configuration `ω` with the spin `s` at `i`.
  set v : (⊤ : Subshift Γ I S) → S → (⊤ : Subshift Γ I S) :=
    fun ω s ↦ ⟨Function.update ω.val i s, Subshift.mem_top _⟩
  have hv (ω₁ : (⊤ : Subshift Γ I S)) : Measurable fun η : (⊤ : Subshift Γ I S) ↦
      h (v ω₁ (η.val i)) :=
    hm.comp (((measurable_update ω₁.val).comp
      ((measurable_pi_apply i).comp measurable_subtypeVal)).subtype_mk)
  have hint (ω₁ ω₂ : (⊤ : Subshift Γ I S)) :
      Integrable (fun η ↦ h (v ω₁ (η.val i))) (γ.kernel {i} ω₂) :=
    .of_bound (hv ω₁).aestronglyMeasurable C (ae_of_all _ fun η ↦ hC _)
  rw [γ.integral_kernel_singleton_eq_integral_update i ω hm,
    γ.integral_kernel_singleton_eq_integral_update i ω' hm,
    ← sub_add_sub_cancel _ (∫ η, h (v ω' (η.val i)) ∂γ.kernel {i} ω),
    ← integral_sub (hint ω ω) (hint ω' ω)]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  gcongr
  · -- The configurations `v ω s` and `v ω' s` differ only at `j`, or not at all if `j = i`.
    rw [← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun η ↦ ?_).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one]))
    rw [Real.eNorm_eq_ofReal_abs]
    split_ifs with hji
    · subst hji
      have : v ω (η.val j) = v ω' (η.val j) := Subtype.ext <| funext fun k ↦ by
        by_cases hk : k = j
        · simp [v, hk]
        · simp [v, Function.update_of_ne hk, hω k hk]
      simp [this]
    · refine ofReal_abs_sub_le_siteOscillation h fun k hk ↦ ?_
      by_cases hki : k = i
      · simp [v, hki]
      · simp [v, Function.update_of_ne hki, hω k hk]
  · have hfin : siteOscillation h i ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (siteOscillation_le_ofReal_two_mul hC i)
    refine (γ.ofReal_abs_integral_sub_integral_le_dobrushinCoeff_mul hω
      (g := fun s ↦ h (v ω' s)) (hm.comp (measurable_update ω'.val).subtype_mk)
      (D := (siteOscillation h i).toReal) fun s t ↦ ?_).trans_eq
      (by rw [ENNReal.ofReal_toReal hfin])
    exact (le_abs_self _).trans ((ENNReal.ofReal_le_iff_le_toReal hfin).1
      (ofReal_abs_sub_le_siteOscillation h fun k hk ↦ by simp [v, Function.update_of_ne hk]))

variable {γ}

/-- **Quasilocality is preserved by the kernels.** For a uniformly quasilocal specification on
the full shift, integrating a bounded measurable quasilocal function against `γ_Λ` gives a
quasilocal function of the boundary condition: up to `ε`, the function is a combination of
indicators of cylinder events, whose masses are quasilocal. -/
theorem IsUniformlyQuasilocal.isQuasilocalFun_integral_kernel (hγ : γ.IsUniformlyQuasilocal)
    (Λ : Finset I) {h : (⊤ : Subshift Γ I S) → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ ω, |h ω| ≤ C) (hh : IsQuasilocalFun fun ω ↦ h ⟨ω, Subshift.mem_top ω⟩) :
    IsQuasilocalFun fun ω : I → S ↦ ∫ η, h η ∂γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩ := by
  rcases isEmpty_or_nonempty (I → S) with hI | ⟨⟨ζ⟩⟩
  · exact isQuasilocalFun_iff.2 fun ε _ ↦ ⟨∅, fun ω ↦ isEmptyElim ω⟩
  classical
  have hC' (ω : (⊤ : Subshift Γ I S)) : ‖h ω‖ ≤ C := (Real.norm_eq_abs _).trans_le (hC ω)
  refine IsQuasilocalFun.of_forall_exists_abs_sub_le fun ε hε ↦ ?_
  -- `h` is within `ε / 2` of `G` of the spins in a finite set `Δ`, and `G` of a simple `a`.
  obtain ⟨Δ, hΔ⟩ := hh.exists_abs_sub_updateFinset_le ζ (half_pos hε)
  set G : (Δ → S) → ℝ := fun x ↦ h ⟨Function.updateFinset ζ Δ x, Subshift.mem_top _⟩
  have hG : Measurable G := hm.comp measurable_updateFinset.subtype_mk
  set C' := max C 0
  have h0 : (0 : ℝ) ∈ Icc (-C') C' := ⟨by simp [C'], le_max_right C 0⟩
  have hGC (x : Δ → S) : G x ∈ closure (Icc (-C') C') :=
    subset_closure (abs_le.1 ((hC _).trans (le_max_left C 0)))
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 (SimpleFunc.tendstoUniformly_approxOn hG h0
    isCompact_Icc.totallyBounded hGC) (ε / 2) (half_pos hε)).exists
  set a := SimpleFunc.approxOn G hG (Icc (-C') C') 0 h0 n
  have hr : Measurable fun η : (⊤ : Subshift Γ I S) ↦ Δ.restrict η.val :=
    (Finset.measurable_restrict Δ).comp measurable_subtypeVal
  refine ⟨fun ω ↦ ∑ x ∈ a.range, x * (γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩
      ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) Δ (a ⁻¹' {x}))).toReal,
    isQuasilocalFun_finsetSum _ fun x _ ↦
      (isUniformlyQuasilocal_iff.1 hγ Λ Δ _ (a.measurableSet_fiber x)).const_mul x,
    fun ω ↦ ?_⟩
  -- The combination is the integral of `a` of the spins in `Δ`.
  have hsum : ∫ η, a (Δ.restrict η.val) ∂γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩ =
      ∑ x ∈ a.range, x * (γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩
        ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) Δ (a ⁻¹' {x}))).toReal := by
    rw [← integral_map hr.aemeasurable a.measurable.aestronglyMeasurable,
      ← a.integral_eq_integral (a.integrable_of_isFiniteMeasure), SimpleFunc.integral_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_eq_mul, mul_comm, measureReal_def, Measure.map_apply hr (a.measurableSet_fiber x)]
    rfl
  have hclose (η : (⊤ : Subshift Γ I S)) : ‖h η - a (Δ.restrict η.val)‖ ≤ ε := by
    have h₁ := hΔ η.val
    have h₂ := (hn (Δ.restrict η.val)).le
    rw [Real.dist_eq] at h₂
    rw [Real.norm_eq_abs]
    exact (abs_sub_le _ (G (Δ.restrict η.val)) _).trans (by linarith)
  have ha : Integrable (fun η : (⊤ : Subshift Γ I S) ↦ a (Δ.restrict η.val))
      (γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩) :=
    a.integrable_of_isFiniteMeasure.comp_measurable hr
  beta_reduce
  rw [← hsum, ← integral_sub (.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC')) ha,
    ← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const
    (μ := γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩) (ae_of_all _ hclose)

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
          grw [γ.siteOscillation_integral_kernel_singleton_le_of_measurable i j hm hC]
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
      simpa using ofReal_abs_integral_sub_integral_le_tsum_siteOscillation_of_isQuasilocalFun
        μ ν hm hh
    | succ n ih =>
      intro h hm hC hh hT
      set T := ∑' j, siteOscillation h j
      -- After a sweep over `F`, the weights on `F` have dropped to `α`.
      have hF (F : Finset I) : ENNReal.ofReal |∫ ω, h ω ∂μ - ∫ ω, h ω ∂ν| ≤
          α ^ n * (α * T + ∑' j : {j // j ∉ F}, siteOscillation h j) := by
        obtain ⟨h', hm', hC', hh', hint, hle⟩ :=
          hγ.exists_sweep hα F.toList hm hC hh (a := 1) le_rfl
        simp only [Pi.one_apply, mul_one, Finset.mem_toList] at hle
        have hle' : ∑' j, siteOscillation h' j ≤ α * T + ∑' j : {j // j ∉ F},
            siteOscillation h j := by
          have hsub : ∑' j : {j // j ∉ F}, siteOscillation h j =
              ∑' j, Set.indicator {j | j ∉ F} (siteOscillation h) j :=
            tsum_subtype {j | j ∉ F} (siteOscillation h)
          refine hle.trans ?_
          rw [hsub, ← ENNReal.tsum_mul_left, ← tsum_add]
          refine tsum_le_tsum fun j ↦ ?_
          by_cases hj : j ∈ F <;> simp [hj, mul_comm]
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

end Specification

end TauCeti
