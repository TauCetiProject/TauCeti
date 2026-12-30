/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LiebRobinson.Bound
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Duhamel comparison and finite-volume restriction estimates for quantum spin systems

Building on `TauCeti.Analysis.CStarAlgebra.QuantumSpin.LiebRobinson.Bound` and the general Duhamel
estimate `TauCeti.QuantumSpin.Interaction.norm_timeEvolution_sub_timeEvolution_le_integral` from
`TauCeti.Analysis.CStarAlgebra.QuantumSpin.TimeEvolution`, this file proves:

* **Interaction comparison.** For time-dependent interaction paths `Φ, Ψ : ℝ → Interaction ℂ L S`
  with continuous terms on `Λ` and `N_μ(Ψ r) ≤ a` for all `r` between `s` and `t` (`μ ≥ 0`),
  `‖τ_Φ(s, t)(ι_A O_A) - τ_Ψ(s, t)(ι_A O_A)‖ ≤`
  `2 ‖O_A‖ exp(2a |t - s|) |∫_s^t ∑_{Z ⊆ Λ} ‖Φ r Z - Ψ r Z‖ ∑_{x ∈ A} exp(-μ d(x, Z)) dr|`
  (`norm_timeEvolution_sub_timeEvolution_le`), with the time-independent specialization
  `norm_localDynamics_sub_localDynamics_le`.
* **Finite-volume restriction.** For a time-dependent interaction path `Φ` with continuous terms
  on `Λ₂`, `N_μ(Φ r) ≤ a` for all `r` between `s` and `t` (`μ ≥ 0`), and `A ⊆ Λ₁ ⊆ Λ₂` separated
  from `Λ₂ \ Λ₁` by distance `d`,
  `‖τ_Φ^{Λ₂}(s, t)(ι_A O_A) - ι_{Λ₁}(τ_Φ^{Λ₁}(s, t)(ι_A O_A))‖ ≤`
  `2 |A| |Λ₁| a ‖O_A‖ |t - s| exp(-μ d + 2a |t - s|)`
  (`norm_timeEvolution_inclusion_sub_inclusion_timeEvolution_le`), with the time-independent
  specialization `norm_localDynamics_inclusion_sub_inclusion_localDynamics_le`.

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, arXiv:1001.0344v1, (7.12)–(7.13), p. 37.
* B. Nachtergaele and R. Sims, *Lieb–Robinson bounds and the exponential clustering theorem*, Comm.
  Math. Phys. **265** (2006), 119–130.
-/

public section

noncomputable section

open Matrix Complex NormedSpace intervalIntegral
open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedSpaceReal Matrix.l2OpNormedAlgebraReal

namespace TauCeti.QuantumSpin.Interaction

section Comparison

variable {L S : Type*} [PseudoMetricSpace L] [DecidableEq L] [Fintype S] [DecidableEq S]

private theorem uIcc_subset_uIcc_of_mem {s t r : ℝ} (hr : r ∈ Set.uIcc s t) :
    Set.uIcc r t ⊆ Set.uIcc s t :=
  Set.uIcc_subset_uIcc hr Set.right_mem_uIcc

private theorem norm_comm_timeEvolution_sub_le {Ψ : ℝ → Interaction ℂ L S} {Λ A Z : Finset L}
    (hΨterm : ∀ W ∈ Λ.powerset, Continuous fun r => Ψ r W)
    (hA : A ⊆ Λ) (hZ : Z ⊆ Λ) (O_A : Matrix (A → S) (A → S) ℂ) (Δ : Matrix (Z → S) (Z → S) ℂ)
    {μ a s r t : ℝ} (hμ : 0 ≤ μ) (ha : ∀ u ∈ Set.uIcc r t, (Ψ u).weightedNorm Λ μ ≤ a)
    (htr : |t - r| ≤ |t - s|) :
    ‖timeEvolution Ψ Λ r t (inclusion hA O_A) * inclusion hZ Δ -
      inclusion hZ Δ * timeEvolution Ψ Λ r t (inclusion hA O_A)‖ ≤
    2 * ‖O_A‖ * Real.exp (2 * a * |t - s|) *
      (‖Δ‖ * ∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L))) := by
  have ha0 : 0 ≤ a := ((Ψ t).weightedNorm_nonneg Λ μ).trans (ha t Set.right_mem_uIcc)
  have hexp_le : Real.exp (2 * a * |t - r|) ≤ Real.exp (2 * a * |t - s|) :=
    Real.exp_le_exp.2 (by nlinarith)
  by_cases hd : Disjoint A Z
  · refine (norm_commutator_timeEvolution_le_sum hΨterm hA hZ hd O_A Δ hμ ha).trans ?_
    have : Real.exp (2 * a * |t - r|) - 1 ≤ Real.exp (2 * a * |t - s|) := by linarith
    exact (by gcongr : 2 * ‖O_A‖ * ‖Δ‖ * (∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L))) *
        (Real.exp (2 * a * |t - r|) - 1) ≤ 2 * ‖O_A‖ * ‖Δ‖ *
        (∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L))) *
        Real.exp (2 * a * |t - s|)).trans_eq (by ring)
  · obtain ⟨x₀, hx₀A, hx₀Z⟩ := Finset.not_disjoint_iff.1 hd
    have h1sum : (1 : ℝ) ≤ ∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L)) := by
      have heq : Real.exp (-μ * Metric.infDist x₀ (Z : Set L)) = 1 := by
        rw [Metric.infDist_zero_of_mem (Finset.mem_coe.2 hx₀Z)]; simp
      exact heq ▸ Finset.single_le_sum (f := fun x => Real.exp (-μ * Metric.infDist x (Z : Set L)))
        (fun _ _ => (Real.exp_pos _).le) hx₀A
    have h1exp : 1 ≤ Real.exp (2 * a * |t - s|) := Real.one_le_exp (by positivity)
    have hτ : ‖timeEvolution Ψ Λ r t (inclusion hA O_A)‖ ≤ ‖O_A‖ :=
      (norm_timeEvolution (continuous_localHamiltonian hΨterm) r t _)
        |>.trans_le (NonUnitalStarAlgHom.norm_apply_le _ _)
    have hΔ : ‖inclusion hZ Δ‖ ≤ ‖Δ‖ := NonUnitalStarAlgHom.norm_apply_le _ _
    have hcomm := TauCeti.norm_commutator_le_two_mul
      (timeEvolution Ψ Λ r t (inclusion hA O_A)) (inclusion hZ Δ)
    exact hcomm.trans <| (by gcongr : _ ≤ 2 * ‖O_A‖ * ‖Δ‖).trans <|
      (calc 2 * ‖O_A‖ * ‖Δ‖ = 2 * ‖O_A‖ * 1 * (‖Δ‖ * 1) := by ring
        _ ≤ 2 * ‖O_A‖ * Real.exp (2 * a * |t - s|) * (‖Δ‖ * 1) := by gcongr).trans (by gcongr)

/-- **Comparison of two time-dependent finite-volume evolutions.** Let
`Φ, Ψ : ℝ → Interaction ℂ L S` have continuous terms on `Λ`, and suppose `N_μ(Ψ r) ≤ a` for all `r`
between `s` and `t` with `μ ≥ 0`. For any observable `O_A` supported in `A ⊆ Λ`,
`‖τ_Φ(s, t)(ι_A O_A) - τ_Ψ(s, t)(ι_A O_A)‖ ≤`
`2 ‖O_A‖ exp(2a |t - s|) |∫_s^t ∑_{Z ⊆ Λ} ‖Φ r Z - Ψ r Z‖ ∑_{x ∈ A} exp(-μ d(x, Z)) dr|`. -/
theorem norm_timeEvolution_sub_timeEvolution_le {Φ Ψ : ℝ → Interaction ℂ L S} {Λ A : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z)
    (hΨterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Ψ r Z)
    (hA : A ⊆ Λ) (O_A : Matrix (A → S) (A → S) ℂ)
    {μ a s t : ℝ} (hμ : 0 ≤ μ) (ha : ∀ r ∈ Set.uIcc s t, (Ψ r).weightedNorm Λ μ ≤ a) :
    ‖timeEvolution Φ Λ s t (inclusion hA O_A) - timeEvolution Ψ Λ s t (inclusion hA O_A)‖ ≤
      2 * ‖O_A‖ * Real.exp (2 * a * |t - s|) *
        |∫ r in s..t, ∑ Z ∈ Λ.powerset,
          ‖Φ r Z - Ψ r Z‖ * ∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L))| := by
  have hΨ := continuous_localHamiltonian hΨterm
  have hτc := continuous_timeEvolution_left hΨ t (inclusion hA O_A)
  let f (r : ℝ) := ∑ Z ∈ Λ.powerset.attach,
    ‖timeEvolution Ψ Λ r t (inclusion hA O_A) *
        inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) -
      inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) *
        timeEvolution Ψ Λ r t (inclusion hA O_A)‖
  let g (r : ℝ) := ∑ Z ∈ Λ.powerset,
    ‖Φ r Z - Ψ r Z‖ * ∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L))
  have hf_cont : Continuous f := continuous_finsetSum _ fun Z _ => continuous_norm.comp <| by
    have hΔ := (continuous_inclusion (Finset.mem_powerset.1 Z.property)).comp
      ((hΦterm Z.val Z.property).sub (hΨterm Z.val Z.property))
    exact (hτc.mul hΔ).sub (hΔ.mul hτc)
  have hg_cont : Continuous g := continuous_finsetSum _ fun Z hZ =>
    ((hΦterm Z hZ).sub (hΨterm Z hZ)).norm.mul continuous_const
  have h0 := norm_timeEvolution_sub_timeEvolution_le_integral hΦterm hΨterm s t (inclusion hA O_A)
  refine h0.trans ?_
  have hg_nn (r : ℝ) : 0 ≤ g r := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hfg (r : ℝ) (hr : r ∈ Set.uIcc s t) :
      f r ≤ 2 * ‖O_A‖ * Real.exp (2 * a * |t - s|) * g r :=
    (Finset.sum_le_sum fun Z _ => norm_comm_timeEvolution_sub_le (s := s) hΨterm hA
      (Finset.mem_powerset.1 Z.property) O_A (Φ r Z.val - Ψ r Z.val) hμ
      (fun u hu => ha u (uIcc_subset_uIcc_of_mem hr hu))
      (by simpa [abs_sub_comm s t] using Set.abs_sub_right_of_mem_uIcc hr)).trans_eq <| by
        rw [← Finset.mul_sum]
        exact congrArg (2 * ‖O_A‖ * Real.exp (2 * a * |t - s|) * ·)
          (Finset.sum_attach Λ.powerset fun Z =>
            ‖Φ r Z - Ψ r Z‖ * ∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L)))
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hst fun r _ =>
          Finset.sum_nonneg fun _ _ => norm_nonneg _),
        abs_of_nonneg (intervalIntegral.integral_nonneg hst fun r _ => hg_nn r),
        ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hst (hf_cont.intervalIntegrable _ _)
      ((hg_cont.const_mul _).intervalIntegrable _ _) fun r hr =>
        hfg r (by rwa [Set.uIcc_of_le hst])
  · rw [intervalIntegral.integral_symm t s, intervalIntegral.integral_symm t s, abs_neg, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg hts fun r _ =>
          Finset.sum_nonneg fun _ _ => norm_nonneg _),
        abs_of_nonneg (intervalIntegral.integral_nonneg hts fun r _ => hg_nn r),
        ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hts (hf_cont.intervalIntegrable _ _)
      ((hg_cont.const_mul _).intervalIntegrable _ _) fun r hr =>
        hfg r (by rwa [Set.uIcc_of_ge hts])

/-- **Comparison of two time-independent finite-volume evolutions.** If `Ψ` has weighted norm
`N_μ(Ψ) ≤ a` on `Λ` (`μ ≥ 0`), then for any observable `O_A` supported in `A ⊆ Λ`,
`‖τ_Φ(t)(ι_A O_A) - τ_Ψ(t)(ι_A O_A)‖ ≤`
`2 ‖O_A‖ |t| exp(2a |t|) ∑_{Z ⊆ Λ} ‖Φ Z - Ψ Z‖ ∑_{x ∈ A} exp(-μ d(x, Z))`. -/
theorem norm_localDynamics_sub_localDynamics_le (Φ Ψ : Interaction ℂ L S) {Λ A : Finset L}
    (hA : A ⊆ Λ) (O_A : Matrix (A → S) (A → S) ℂ)
    {μ a : ℝ} (hμ : 0 ≤ μ) (ha : Ψ.weightedNorm Λ μ ≤ a) (t : ℝ) :
    ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hA O_A) -
      Ψ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hA O_A)‖ ≤
      2 * ‖O_A‖ * |t| * Real.exp (2 * a * |t|) *
        ∑ Z ∈ Λ.powerset, ‖Φ Z - Ψ Z‖ * ∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L)) := by
  have h := norm_timeEvolution_sub_timeEvolution_le (Φ := fun _ => Φ) (Ψ := fun _ => Ψ)
    (fun _ _ => continuous_const) (fun _ _ => continuous_const) hA O_A hμ
    (s := 0) (t := t) (fun _ _ => ha)
  rw [timeEvolution_zero_const, timeEvolution_zero_const, sub_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, abs_mul,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))] at h
  exact h.trans_eq (by ring)

omit [DecidableEq L] in
private theorem neg_mul_infDist_le_neg_mul_add_diam {Z : Finset L} {x y : L} {μ d : ℝ}
    (hμ : 0 ≤ μ) (hyZ : y ∈ Z) (hdy : d ≤ dist x y) :
    -μ * Metric.infDist x (Z : Set L) ≤ -μ * d + μ * Metric.diam (Z : Set L) := by
  have h := hdy.trans (Metric.dist_le_infDist_add_diam Z.finite_toSet.isBounded hyZ)
  nlinarith

omit [PseudoMetricSpace L] [Fintype S] [DecidableEq S] in
private theorem continuous_restrict_term {Φ : ℝ → Interaction ℂ L S} {Λ₁ Λ₂ : Finset L}
    (hΦterm : ∀ Z ∈ Λ₂.powerset, Continuous fun r => Φ r Z) :
    ∀ Z ∈ Λ₂.powerset, Continuous fun r => (Φ r).restrict Λ₁ Z := fun Z hZ => by
  simp_rw [restrict_apply]
  split_ifs
  · exact hΦterm Z hZ
  · exact continuous_const

private theorem norm_comm_boundary_term_le {Φ : ℝ → Interaction ℂ L S} {Λ₁ Λ₂ A Z : Finset L}
    (hΦterm : ∀ W ∈ Λ₂.powerset, Continuous fun r => Φ r W)
    (hA : A ⊆ Λ₁) (h₁₂ : Λ₁ ⊆ Λ₂) (hZ : Z ⊆ Λ₂) (O_A : Matrix (A → S) (A → S) ℂ)
    {μ a d s r t : ℝ} (hμ : 0 ≤ μ) (ha : ∀ u ∈ Set.uIcc r t, (Φ u).weightedNorm Λ₂ μ ≤ a)
    (hdist : ∀ x ∈ A, ∀ y ∈ Λ₂ \ Λ₁, d ≤ dist x y) (htr : |t - r| ≤ |t - s|) (hsub : ¬Z ⊆ Λ₁) :
    ‖timeEvolution (fun u => (Φ u).restrict Λ₁) Λ₂ r t (inclusion (hA.trans h₁₂) O_A) *
        inclusion hZ (Φ r Z) -
      inclusion hZ (Φ r Z) *
        timeEvolution (fun u => (Φ u).restrict Λ₁) Λ₂ r t (inclusion (hA.trans h₁₂) O_A)‖ ≤
    2 * ‖O_A‖ * A.card * Real.exp (-μ * d + 2 * a * |t - s|) *
      (‖Φ r Z‖ * Z.card * Real.exp (μ * Metric.diam (Z : Set L))) := by
  have haΨ : ∀ u ∈ Set.uIcc r t, ((Φ u).restrict Λ₁).weightedNorm Λ₂ μ ≤ a := fun u hu =>
    ((Φ u).weightedNorm_restrict_le Λ₁ Λ₂ μ).trans (ha u hu)
  obtain ⟨y, hyZ, hyN⟩ := Finset.not_subset.1 hsub
  have hyDiff : y ∈ Λ₂ \ Λ₁ := Finset.mem_sdiff.2 ⟨hZ hyZ, hyN⟩
  have hZcard : (1 : ℝ) ≤ Z.card := by exact_mod_cast Finset.card_pos.2 ⟨y, hyZ⟩
  have hsum_inf : ∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L)) ≤
      A.card * (Real.exp (-μ * d) * Real.exp (μ * Metric.diam (Z : Set L))) :=
    (Finset.sum_le_sum fun x hx =>
      (Real.exp_le_exp.2 (neg_mul_infDist_le_neg_mul_add_diam hμ hyZ (hdist x hx y hyDiff)))
        |>.trans_eq (Real.exp_add _ _)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  refine (norm_comm_timeEvolution_sub_le (continuous_restrict_term hΦterm) (hA.trans h₁₂) hZ O_A
    (Φ r Z) hμ haΨ htr).trans ?_
  calc
    2 * ‖O_A‖ * Real.exp (2 * a * |t - s|) *
        (‖Φ r Z‖ * ∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L)))
        ≤ 2 * ‖O_A‖ * Real.exp (2 * a * |t - s|) *
            (‖Φ r Z‖ * (A.card * (Real.exp (-μ * d) *
              Real.exp (μ * Metric.diam (Z : Set L))))) := by
          gcongr
    _ = 2 * ‖O_A‖ * A.card * (Real.exp (-μ * d) * Real.exp (2 * a * |t - s|)) *
          (‖Φ r Z‖ * 1 * Real.exp (μ * Metric.diam (Z : Set L))) := by ring
    _ ≤ 2 * ‖O_A‖ * A.card * Real.exp (-μ * d + 2 * a * |t - s|) *
          (‖Φ r Z‖ * Z.card * Real.exp (μ * Metric.diam (Z : Set L))) := by
          rw [Real.exp_add]; gcongr

private theorem sum_boundary_weighted_le (Φ : Interaction ℂ L S) {Λ₁ Λ₂ : Finset L}
    (h₁₂ : Λ₁ ⊆ Λ₂) {μ a : ℝ} (ha : Φ.weightedNorm Λ₂ μ ≤ a) :
    ∑ Z ∈ Λ₂.powerset.filter (fun Z => ¬Z ⊆ Λ₁ ∧ ¬Disjoint Z Λ₁),
      ‖Φ Z‖ * Z.card * Real.exp (μ * Metric.diam (Z : Set L)) ≤ Λ₁.card * a := by
  let g (Z : Finset L) := ‖Φ Z‖ * Z.card * Real.exp (μ * Metric.diam (Z : Set L))
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (fun Z hZ => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hZ).1, (Finset.mem_filter.1 hZ).2.2⟩)
    fun _ _ _ => by positivity).trans ?_
  refine (Finset.sum_powerset_filter_not_disjoint_le Λ₂ Λ₁ g fun _ _ => by positivity).trans ?_
  exact (Finset.sum_le_sum (g := fun _ => a) fun u hu => by
    have h := (Φ.siteWeightedNorm_le_weightedNorm μ (h₁₂ hu)).trans ha
    rwa [siteWeightedNorm_def] at h).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

private theorem sum_comm_boundary_point_le {Φ : ℝ → Interaction ℂ L S} {Λ₁ Λ₂ A : Finset L}
    (hΦterm : ∀ W ∈ Λ₂.powerset, Continuous fun r => Φ r W)
    (hA : A ⊆ Λ₁) (h₁₂ : Λ₁ ⊆ Λ₂) (O_A : Matrix (A → S) (A → S) ℂ)
    {μ a d s r t : ℝ} (hμ : 0 ≤ μ) (ha : ∀ u ∈ Set.uIcc r t, (Φ u).weightedNorm Λ₂ μ ≤ a)
    (hdist : ∀ x ∈ A, ∀ y ∈ Λ₂ \ Λ₁, d ≤ dist x y) (htr : |t - r| ≤ |t - s|) :
    let Ψ u := (Φ u).restrict Λ₁
    ∑ Z ∈ Λ₂.powerset.attach,
      ‖timeEvolution Ψ Λ₂ r t (inclusion (hA.trans h₁₂) O_A) *
          inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) -
        inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) *
          timeEvolution Ψ Λ₂ r t (inclusion (hA.trans h₁₂) O_A)‖ ≤
    2 * A.card * Λ₁.card * a * ‖O_A‖ * Real.exp (-μ * d + 2 * a * |t - s|) := by
  intro Ψ
  have hΦ₁ : Continuous fun u => (Φ u).localHamiltonian Λ₁ :=
    continuous_localHamiltonian fun Z hZ => hΦterm Z (Finset.powerset_mono.2 h₁₂ hZ)
  let g (Z : Finset L) := ‖Φ r Z‖ * Z.card * Real.exp (μ * Metric.diam (Z : Set L))
  calc
    _ ≤ ∑ Z ∈ Λ₂.powerset.attach,
          if ¬Z.val ⊆ Λ₁ ∧ ¬Disjoint Z.val Λ₁ then
            2 * ‖O_A‖ * A.card * Real.exp (-μ * d + 2 * a * |t - s|) * g Z.val else 0 :=
        Finset.sum_le_sum fun Z _ => by
          by_cases hsub : Z.val ⊆ Λ₁
          · simp [Ψ, hsub]
          · by_cases hd : Disjoint Z.val Λ₁
            · have hτ : timeEvolution Ψ Λ₂ r t (inclusion (hA.trans h₁₂) O_A) =
                  inclusion h₁₂ (timeEvolution Φ Λ₁ r t (inclusion hA O_A)) := by
                rw [← inclusion_inclusion hA h₁₂]
                exact timeEvolution_restrict hΦ₁ h₁₂ r t _
              rw [hτ, sub_eq_zero.2 (commute_inclusion_inclusion h₁₂ _ hd.symm _ _).eq, norm_zero]
              simp [hsub, hd]
            · simp only [hsub, hd, not_false_eq_true, and_self, ↓reduceIte, Ψ, restrict_apply,
                sub_zero]
              exact norm_comm_boundary_term_le hΦterm hA h₁₂ (Finset.mem_powerset.1 Z.property) O_A
                hμ ha hdist htr hsub
    _ = 2 * ‖O_A‖ * A.card * Real.exp (-μ * d + 2 * a * |t - s|) *
          ∑ Z ∈ Λ₂.powerset.filter (fun Z => ¬Z ⊆ Λ₁ ∧ ¬Disjoint Z Λ₁), g Z := by
        rw [Finset.sum_attach Λ₂.powerset (fun Z =>
            if ¬Z ⊆ Λ₁ ∧ ¬Disjoint Z Λ₁ then
              2 * ‖O_A‖ * A.card * Real.exp (-μ * d + 2 * a * |t - s|) * g Z else 0),
          ← Finset.sum_filter, ← Finset.mul_sum]
    _ ≤ 2 * ‖O_A‖ * A.card * Real.exp (-μ * d + 2 * a * |t - s|) * (Λ₁.card * a) :=
        mul_le_mul_of_nonneg_left (sum_boundary_weighted_le (Φ r) h₁₂ (ha r Set.left_mem_uIcc))
          (by positivity)
    _ = _ := by ring

/-- **Time-dependent finite-volume restriction estimate.** Let `Φ : ℝ → Interaction ℂ L S` have
continuous terms on `Λ₂` and satisfy `N_μ(Φ r) ≤ a` for all `r` between `s` and `t` with `μ ≥ 0`.
For `A ⊆ Λ₁ ⊆ Λ₂` with `d ≤ dist x y` for all `x ∈ A` and `y ∈ Λ₂ \ Λ₁`,
`‖τ_Φ^{Λ₂}(s, t)(ι_A O_A) - ι_{Λ₁}(τ_Φ^{Λ₁}(s, t)(ι_A O_A))‖ ≤`
`2 |A| |Λ₁| a ‖O_A‖ |t - s| exp(-μ d + 2a |t - s|)`. -/
theorem norm_timeEvolution_inclusion_sub_inclusion_timeEvolution_le
    {Φ : ℝ → Interaction ℂ L S} {Λ₁ Λ₂ A : Finset L}
    (hΦterm : ∀ Z ∈ Λ₂.powerset, Continuous fun r => Φ r Z)
    (hA : A ⊆ Λ₁) (h₁₂ : Λ₁ ⊆ Λ₂) (O_A : Matrix (A → S) (A → S) ℂ)
    {μ a d s t : ℝ} (hμ : 0 ≤ μ) (ha : ∀ r ∈ Set.uIcc s t, (Φ r).weightedNorm Λ₂ μ ≤ a)
    (hdist : ∀ x ∈ A, ∀ y ∈ Λ₂ \ Λ₁, d ≤ dist x y) :
    ‖timeEvolution Φ Λ₂ s t (inclusion (hA.trans h₁₂) O_A) -
      inclusion h₁₂ (timeEvolution Φ Λ₁ s t (inclusion hA O_A))‖ ≤
      2 * A.card * Λ₁.card * a * ‖O_A‖ * |t - s| * Real.exp (-μ * d + 2 * a * |t - s|) := by
  have hΦ₁ : Continuous fun r => (Φ r).localHamiltonian Λ₁ :=
    continuous_localHamiltonian fun Z hZ => hΦterm Z (Finset.powerset_mono.2 h₁₂ hZ)
  let Ψ r := (Φ r).restrict Λ₁
  have hΨeq : inclusion h₁₂ (timeEvolution Φ Λ₁ s t (inclusion hA O_A)) =
      timeEvolution Ψ Λ₂ s t (inclusion (hA.trans h₁₂) O_A) := by
    rw [← timeEvolution_restrict hΦ₁ h₁₂ s t (inclusion hA O_A), inclusion_inclusion]
  rw [hΨeq]
  have h0 := norm_timeEvolution_sub_timeEvolution_le_integral (Ψ := Ψ) hΦterm
    (continuous_restrict_term (Λ₁ := Λ₁) hΦterm) s t (inclusion (hA.trans h₁₂) O_A)
  rw [← Real.norm_eq_abs] at h0
  exact h0.trans ((intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 2 * A.card * Λ₁.card * a * ‖O_A‖ * Real.exp (-μ * d + 2 * a * |t - s|)) fun r hr => by
    have hnn : 0 ≤ ∑ Z ∈ Λ₂.powerset.attach,
        ‖timeEvolution Ψ Λ₂ r t (inclusion (hA.trans h₁₂) O_A) *
            inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) -
          inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) *
            timeEvolution Ψ Λ₂ r t (inclusion (hA.trans h₁₂) O_A)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hrmem := Set.uIoc_subset_uIcc hr
    exact sum_comm_boundary_point_le hΦterm hA h₁₂ O_A hμ
      (fun u hu => ha u (uIcc_subset_uIcc_of_mem hrmem hu)) hdist
      (by simpa [abs_sub_comm] using Set.abs_sub_right_of_mem_uIcc hrmem)).trans_eq (by ring))

/-- **Finite-volume restriction estimate.** For `A ⊆ Λ₁ ⊆ Λ₂` and `Φ.weightedNorm Λ₂ μ ≤ a` with
`μ ≥ 0`, if `d ≤ dist x y` for all `x ∈ A` and `y ∈ Λ₂ \ Λ₁`, then
`‖τ_Φ^{Λ₂}(t)(ι_A O_A) - ι_{Λ₁}(τ_Φ^{Λ₁}(t)(ι_A O_A))‖ ≤`
`2 |A| |Λ₁| a ‖O_A‖ |t| exp(-μ d + 2a |t|)`. -/
theorem norm_localDynamics_inclusion_sub_inclusion_localDynamics_le
    (Φ : Interaction ℂ L S) {Λ₁ Λ₂ A : Finset L}
    (hA : A ⊆ Λ₁) (h₁₂ : Λ₁ ⊆ Λ₂) (O_A : Matrix (A → S) (A → S) ℂ)
    {μ a d : ℝ} (hμ : 0 ≤ μ) (ha : Φ.weightedNorm Λ₂ μ ≤ a)
    (hdist : ∀ x ∈ A, ∀ y ∈ Λ₂ \ Λ₁, d ≤ dist x y) (t : ℝ) :
    ‖Φ.localDynamics Λ₂ (Multiplicative.ofAdd t) (inclusion (hA.trans h₁₂) O_A) -
      inclusion h₁₂ (Φ.localDynamics Λ₁ (Multiplicative.ofAdd t) (inclusion hA O_A))‖ ≤
      2 * A.card * Λ₁.card * a * ‖O_A‖ * |t| * Real.exp (-μ * d + 2 * a * |t|) := by
  simpa [timeEvolution_zero_const] using
    norm_timeEvolution_inclusion_sub_inclusion_timeEvolution_le (Φ := fun _ => Φ)
      (fun _ _ => continuous_const) hA h₁₂ O_A hμ (s := 0) (t := t) (fun _ _ => ha) hdist

end Comparison

end TauCeti.QuantumSpin.Interaction
