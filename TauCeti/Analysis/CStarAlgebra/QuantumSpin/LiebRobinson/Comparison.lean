/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LiebRobinson.Bound
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.CStarAlgebra.Basic

/-!
# Duhamel comparison and finite-volume restriction estimates for quantum spin systems

Building on `TauCeti.Analysis.CStarAlgebra.QuantumSpin.LiebRobinson.Bound`, this file proves:

* **Duhamel comparison.** For continuous interaction paths `Φ, Ψ : ℝ → Interaction ℂ L S` on a
  finite region `Λ`, `‖τ_Φ(s, t)(Y) - τ_Ψ(s, t)(Y)‖` is bounded by the integral of the commutators
  `[τ_Ψ(r, t)(Y), ι_Z(Φ r Z - Ψ r Z)]` (`norm_timeEvolution_sub_timeEvolution_le_integral`),
  yielding the time-independent estimate `norm_localDynamics_sub_localDynamics_le`.
* **Finite-volume restriction.** For `A ⊆ Λ₁ ⊆ Λ₂` separated from `Λ₂ \ Λ₁` by distance `d` and
  `N_μ(Φ) ≤ a` (`μ ≥ 0`),
  `‖τ_Φ^{Λ₂}(t)(ι_A O_A) - ι_{Λ₁}(τ_Φ^{Λ₁}(t)(ι_A O_A))‖ ≤ 2 |A| |Λ₁| a ‖O_A‖ |t| exp(-μ d + 2a |t|)`
  (`norm_localDynamics_inclusion_sub_inclusion_localDynamics_le`).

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

private theorem duhamel_deriv_alg {A : Type*} [Ring A] [Algebra ℂ A]
    (U₁ U₁' H₁ H₂ Y : A) :
    (U₁' * (Complex.I • H₁)) * Y * U₁ +
      U₁' * ((-Complex.I) • H₂ * Y + Y * (Complex.I • H₂)) * U₁ +
      U₁' * Y * ((-Complex.I) • H₁ * U₁) =
    U₁' * (Complex.I • (H₁ - H₂) * Y - Y * (Complex.I • (H₁ - H₂))) * U₁ := by
  have h1 : (U₁' * (Complex.I • H₁)) * Y * U₁ = Complex.I • (U₁' * H₁ * Y * U₁) := by
    simp [mul_assoc]
  have h2 : U₁' * ((-Complex.I) • H₂ * Y + Y * (Complex.I • H₂)) * U₁ =
      -(Complex.I • (U₁' * H₂ * Y * U₁)) + Complex.I • (U₁' * Y * H₂ * U₁) := by
    simp [mul_add, add_mul, mul_assoc]
  have h3 : U₁' * Y * ((-Complex.I) • H₁ * U₁) = -(Complex.I • (U₁' * Y * H₁ * U₁)) := by
    simp [mul_assoc]
  have hr : U₁' * (Complex.I • (H₁ - H₂) * Y - Y * (Complex.I • (H₁ - H₂))) * U₁ =
      (Complex.I • (U₁' * H₁ * Y * U₁) - Complex.I • (U₁' * H₂ * Y * U₁)) -
      (Complex.I • (U₁' * Y * H₁ * U₁) - Complex.I • (U₁' * Y * H₂ * U₁)) := by
    simp [mul_sub, sub_mul, mul_assoc, smul_sub]
  rw [h1, h2, h3, hr]; abel

private theorem abs_sub_le_abs_of_mem_uIcc_zero {r t : ℝ} (hr : r ∈ Set.uIcc 0 t) :
    |t - r| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [Set.uIcc_of_le ht] at hr
    rw [abs_of_nonneg (by linarith [hr.2]), abs_of_nonneg ht]; linarith [hr.1]
  · rw [Set.uIcc_of_ge ht] at hr
    rw [abs_of_nonpos (by linarith [hr.1]), abs_of_nonpos ht]; linarith [hr.2]

omit [PseudoMetricSpace L] in
private theorem timeEvolutionPropagator_conj_timeEvolution {Φ : ℝ → Interaction ℂ L S}
    {Λ : Finset L} (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s r t : ℝ)
    (Y : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolutionPropagator Φ Λ s r * timeEvolution Φ Λ s t Y *
      (timeEvolutionPropagator Φ Λ s r)ᴴ = timeEvolution Φ Λ r t Y := by
  have hmul : timeEvolutionPropagator Φ Λ s r * (timeEvolutionPropagator Φ Λ s r)ᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact (Unitary.mem_iff.1 (timeEvolutionPropagator_mem_unitary hΦ s r)).2
  simp only [timeEvolution_def, ← timeEvolutionPropagator_comp hΦ s r t, conjTranspose_mul]
  simp only [← Matrix.mul_assoc, hmul, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hmul, Matrix.mul_one]

omit [PseudoMetricSpace L] in
private theorem continuous_timeEvolution_right {Ψ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΨ : Continuous fun r => (Ψ r).localHamiltonian Λ) (s t : ℝ)
    (Y : Matrix (Λ → S) (Λ → S) ℂ) : Continuous fun r => timeEvolution Ψ Λ r t Y := by
  have hUΨc := continuous_timeEvolutionPropagator hΨ s
  have hτeq : (fun r => timeEvolution Ψ Λ r t Y) =
      fun r => timeEvolutionPropagator Ψ Λ s r * timeEvolution Ψ Λ s t Y *
        (timeEvolutionPropagator Ψ Λ s r)ᴴ :=
    funext fun r => (timeEvolutionPropagator_conj_timeEvolution hΨ s r t Y).symm
  rw [hτeq]; exact (hUΨc.mul continuous_const).mul hUΨc.star

omit [PseudoMetricSpace L] in
private theorem timeEvolution_sub_timeEvolution_eq_integral {Φ Ψ : ℝ → Interaction ℂ L S}
    {Λ : Finset L} (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ)
    (hΨ : Continuous fun r => (Ψ r).localHamiltonian Λ) (s t : ℝ)
    (Y : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t Y - timeEvolution Ψ Λ s t Y =
      ∫ r in s..t, (timeEvolutionPropagator Φ Λ s r)ᴴ *
        (Complex.I • ((Φ r).localHamiltonian Λ - (Ψ r).localHamiltonian Λ) *
          timeEvolution Ψ Λ r t Y -
        timeEvolution Ψ Λ r t Y *
          (Complex.I • ((Φ r).localHamiltonian Λ - (Ψ r).localHamiltonian Λ))) *
        timeEvolutionPropagator Φ Λ s r := by
  let h (r : ℝ) := (timeEvolutionPropagator Φ Λ s r)ᴴ *
    (timeEvolutionPropagator Ψ Λ s r * timeEvolution Ψ Λ s t Y *
      (timeEvolutionPropagator Ψ Λ s r)ᴴ) * timeEvolutionPropagator Φ Λ s r
  have hderiv (r : ℝ) : HasDerivAt h
      ((timeEvolutionPropagator Φ Λ s r)ᴴ *
        (Complex.I • ((Φ r).localHamiltonian Λ - (Ψ r).localHamiltonian Λ) *
          timeEvolution Ψ Λ r t Y -
        timeEvolution Ψ Λ r t Y *
          (Complex.I • ((Φ r).localHamiltonian Λ - (Ψ r).localHamiltonian Λ))) *
        timeEvolutionPropagator Φ Λ s r) r := by
    have hconj := timeEvolutionPropagator_conj_timeEvolution hΨ s r t Y
    have hmid : HasDerivAt (fun u => timeEvolutionPropagator Ψ Λ s u * timeEvolution Ψ Λ s t Y *
        (timeEvolutionPropagator Ψ Λ s u)ᴴ)
        ((-Complex.I) • (Ψ r).localHamiltonian Λ * timeEvolution Ψ Λ r t Y +
          timeEvolution Ψ Λ r t Y * (Complex.I • (Ψ r).localHamiltonian Λ)) r := by
      refine (((hasDerivAt_timeEvolutionPropagator hΨ s r).mul_const _).mul
        (hasDerivAt_conjTranspose_timeEvolutionPropagator hΨ s r)).congr_deriv ?_
      rw [← hconj]; simp only [Matrix.mul_assoc]
    refine (((hasDerivAt_conjTranspose_timeEvolutionPropagator hΦ s r).mul hmid).mul
      (hasDerivAt_timeEvolutionPropagator hΦ s r)).congr_deriv ?_
    have hmul_assoc := duhamel_deriv_alg (timeEvolutionPropagator Φ Λ s r)
      (timeEvolutionPropagator Φ Λ s r)ᴴ ((Φ r).localHamiltonian Λ)
      ((Ψ r).localHamiltonian Λ) (timeEvolution Ψ Λ r t Y)
    simp only [Pi.mul_apply, hconj]
    simpa only [add_mul, mul_assoc] using! hmul_assoc
  have hUΦc := continuous_timeEvolutionPropagator hΦ s
  have hτc := continuous_timeEvolution_right hΨ s t Y
  have hcont_f : Continuous fun r => (timeEvolutionPropagator Φ Λ s r)ᴴ *
      (Complex.I • ((Φ r).localHamiltonian Λ - (Ψ r).localHamiltonian Λ) *
        timeEvolution Ψ Λ r t Y -
      timeEvolution Ψ Λ r t Y *
        (Complex.I • ((Φ r).localHamiltonian Λ - (Ψ r).localHamiltonian Λ))) *
      timeEvolutionPropagator Φ Λ s r :=
    (hUΦc.star.mul ((((hΦ.sub hΨ).const_smul Complex.I).mul hτc).sub
      (hτc.mul ((hΦ.sub hΨ).const_smul Complex.I)))).mul hUΦc
  have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
    (fun r _ => hderiv r) (hcont_f.intervalIntegrable s t)).symm
  have hht : h t = timeEvolution Φ Λ s t Y := by
    have hconj := timeEvolutionPropagator_conj_timeEvolution hΨ s t t Y
    rw [timeEvolution_self] at hconj
    dsimp only [h]; rw [hconj, timeEvolution_def]
  have hhs : h s = timeEvolution Ψ Λ s t Y := by simp [h]
  rwa [hht, hhs] at hftc

omit [PseudoMetricSpace L] in
/-- **Duhamel comparison of finite-volume evolutions.** For continuous interaction paths `Φ` and
`Ψ` on `Λ` and any observable `Y ∈ A_Λ`, the difference between `τ_Φ(s, t)(Y)` and `τ_Ψ(s, t)(Y)`
is bounded by the integral of the commutators `[τ_Ψ(r, t)(Y), ι_Z(Φ r Z - Ψ r Z)]`. -/
theorem norm_timeEvolution_sub_timeEvolution_le_integral {Φ Ψ : ℝ → Interaction ℂ L S}
    {Λ : Finset L} (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z)
    (hΨterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Ψ r Z)
    (s t : ℝ) (Y : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖timeEvolution Φ Λ s t Y - timeEvolution Ψ Λ s t Y‖ ≤
      |∫ r in s..t, ∑ Z ∈ Λ.powerset.attach,
        ‖timeEvolution Ψ Λ r t Y * inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) -
          inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) *
            timeEvolution Ψ Λ r t Y‖| := by
  have hΦ := continuous_localHamiltonian hΦterm
  have hΨ := continuous_localHamiltonian hΨterm
  have hUΦc := continuous_timeEvolutionPropagator hΦ s
  have hτc := continuous_timeEvolution_right hΨ s t Y
  let f (r : ℝ) := (timeEvolutionPropagator Φ Λ s r)ᴴ *
    (Complex.I • ((Φ r).localHamiltonian Λ - (Ψ r).localHamiltonian Λ) * timeEvolution Ψ Λ r t Y -
      timeEvolution Ψ Λ r t Y *
        (Complex.I • ((Φ r).localHamiltonian Λ - (Ψ r).localHamiltonian Λ))) *
    timeEvolutionPropagator Φ Λ s r
  have hcf : Continuous f := (hUΦc.star.mul ((((hΦ.sub hΨ).const_smul Complex.I).mul hτc).sub
    (hτc.mul ((hΦ.sub hΨ).const_smul Complex.I)))).mul hUΦc
  have hcr : Continuous fun r => ∑ Z ∈ Λ.powerset.attach,
      ‖timeEvolution Ψ Λ r t Y * inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) -
        inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) *
          timeEvolution Ψ Λ r t Y‖ :=
    continuous_finsetSum _ fun Z _ => continuous_norm.comp <| by
      have hΔ : Continuous fun r =>
          inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) :=
        (continuous_inclusion _).comp ((hΦterm Z.val Z.property).sub (hΨterm Z.val Z.property))
      exact (hτc.mul hΔ).sub (hΔ.mul hτc)
  have hpt (r : ℝ) : ‖f r‖ ≤ ∑ Z ∈ Λ.powerset.attach,
      ‖timeEvolution Ψ Λ r t Y * inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) -
        inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) *
          timeEvolution Ψ Λ r t Y‖ := by
    have hconj := CStarRing.norm_unitary_conj
      ⟨star (timeEvolutionPropagator Φ Λ s r),
        Unitary.star_mem (timeEvolutionPropagator_mem_unitary hΦ s r)⟩
    change ‖(timeEvolutionPropagator Φ Λ s r)ᴴ * _ * timeEvolutionPropagator Φ Λ s r‖ ≤ _
    rw [show ‖(timeEvolutionPropagator Φ Λ s r)ᴴ * _ * timeEvolutionPropagator Φ Λ s r‖ = _ by
        simpa [star_eq_conjTranspose] using hconj _,
      ← smul_sub, norm_smul, Complex.norm_I, one_mul,
      norm_sub_rev, ← localHamiltonian_sub, localHamiltonian_def, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    exact norm_sum_le _ _
  rw [timeEvolution_sub_timeEvolution_eq_integral hΦ hΨ s t Y]
  refine intervalIntegral.norm_integral_le_abs_integral_norm.trans ?_
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _),
      abs_of_nonneg (intervalIntegral.integral_nonneg hst fun _ _ =>
        Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact intervalIntegral.integral_mono_on hst (hcf.norm.intervalIntegrable _ _)
      (hcr.intervalIntegrable _ _) fun r _ => hpt r
  · rw [intervalIntegral.integral_symm t s, abs_neg, intervalIntegral.integral_symm t s, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hts fun _ _ => norm_nonneg _),
      abs_of_nonneg (intervalIntegral.integral_nonneg hts fun _ _ =>
        Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact intervalIntegral.integral_mono_on hts (hcf.norm.intervalIntegrable _ _)
      (hcr.intervalIntegrable _ _) fun r _ => hpt r

private theorem norm_comm_localDynamics_sub_le (Ψ : Interaction ℂ L S) {Λ A Z : Finset L}
    (hA : A ⊆ Λ) (hZ : Z ⊆ Λ) (O_A : Matrix (A → S) (A → S) ℂ) (Δ : Matrix (Z → S) (Z → S) ℂ)
    {μ a r t : ℝ} (hμ : 0 ≤ μ) (ha : Ψ.weightedNorm Λ μ ≤ a) (htr : |t - r| ≤ |t|) :
    ‖timeEvolution (fun _ => Ψ) Λ r t (inclusion hA O_A) * inclusion hZ Δ -
      inclusion hZ Δ * timeEvolution (fun _ => Ψ) Λ r t (inclusion hA O_A)‖ ≤
    2 * ‖O_A‖ * Real.exp (2 * a * |t|) *
      (‖Δ‖ * ∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L))) := by
  have ha0 : 0 ≤ a := (Ψ.weightedNorm_nonneg Λ μ).trans ha
  have hexp_le : Real.exp (2 * a * |t - r|) ≤ Real.exp (2 * a * |t|) :=
    Real.exp_le_exp.2 (by nlinarith)
  by_cases hd : Disjoint A Z
  · refine (norm_commutator_timeEvolution_le_sum (Φ := fun _ => Ψ) (fun _ _ => continuous_const)
      hA hZ hd O_A Δ hμ (fun _ _ => ha)).trans ?_
    have : Real.exp (2 * a * |t - r|) - 1 ≤ Real.exp (2 * a * |t|) := by linarith
    exact (by gcongr : 2 * ‖O_A‖ * ‖Δ‖ * (∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L))) *
        (Real.exp (2 * a * |t - r|) - 1) ≤ 2 * ‖O_A‖ * ‖Δ‖ *
        (∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L))) *
        Real.exp (2 * a * |t|)).trans_eq (by ring)
  · obtain ⟨x₀, hx₀A, hx₀Z⟩ := Finset.not_disjoint_iff.1 hd
    have h1sum : (1 : ℝ) ≤ ∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L)) := by
      have heq : Real.exp (-μ * Metric.infDist x₀ (Z : Set L)) = 1 := by
        rw [Metric.infDist_zero_of_mem (Finset.mem_coe.2 hx₀Z)]; simp
      exact heq ▸ Finset.single_le_sum (f := fun x => Real.exp (-μ * Metric.infDist x (Z : Set L)))
        (fun _ _ => (Real.exp_pos _).le) hx₀A
    have h1exp : 1 ≤ Real.exp (2 * a * |t|) := Real.one_le_exp (by positivity)
    have hτ : ‖timeEvolution (fun _ => Ψ) Λ r t (inclusion hA O_A)‖ ≤ ‖O_A‖ :=
      (norm_timeEvolution (continuous_localHamiltonian fun _ _ => continuous_const) r t _)
        |>.trans_le (NonUnitalStarAlgHom.norm_apply_le _ _)
    have hΔ : ‖inclusion hZ Δ‖ ≤ ‖Δ‖ := NonUnitalStarAlgHom.norm_apply_le _ _
    have hcomm : ‖timeEvolution (fun _ => Ψ) Λ r t (inclusion hA O_A) * inclusion hZ Δ -
        inclusion hZ Δ * timeEvolution (fun _ => Ψ) Λ r t (inclusion hA O_A)‖ ≤
        2 * ‖timeEvolution (fun _ => Ψ) Λ r t (inclusion hA O_A)‖ * ‖inclusion hZ Δ‖ := by
      linarith [norm_sub_le (timeEvolution (fun _ => Ψ) Λ r t (inclusion hA O_A) * inclusion hZ Δ)
          (inclusion hZ Δ * timeEvolution (fun _ => Ψ) Λ r t (inclusion hA O_A)),
        norm_mul_le (timeEvolution (fun _ => Ψ) Λ r t (inclusion hA O_A)) (inclusion hZ Δ),
        norm_mul_le (inclusion hZ Δ) (timeEvolution (fun _ => Ψ) Λ r t (inclusion hA O_A))]
    exact hcomm.trans <| (by gcongr : _ ≤ 2 * ‖O_A‖ * ‖Δ‖).trans <|
      (calc 2 * ‖O_A‖ * ‖Δ‖ = 2 * ‖O_A‖ * 1 * (‖Δ‖ * 1) := by ring
        _ ≤ 2 * ‖O_A‖ * Real.exp (2 * a * |t|) * (‖Δ‖ * 1) := by gcongr).trans (by gcongr)

/-- **Comparison of two time-independent finite-volume evolutions.** If `Ψ` has weighted norm
`N_μ(Ψ) ≤ a` on `Λ` (`μ ≥ 0`), then for any observable `O_A` supported in `A ⊆ Λ`,
`‖τ_Φ(t)(ι_A O_A) - τ_Ψ(t)(ι_A O_A)‖ ≤ 2 ‖O_A‖ |t| exp(2a |t|) ∑_{Z ⊆ Λ} ‖Φ Z - Ψ Z‖ ∑_{x ∈ A} exp(-μ d(x, Z))`. -/
theorem norm_localDynamics_sub_localDynamics_le (Φ Ψ : Interaction ℂ L S) {Λ A : Finset L}
    (hA : A ⊆ Λ) (O_A : Matrix (A → S) (A → S) ℂ)
    {μ a : ℝ} (hμ : 0 ≤ μ) (ha : Ψ.weightedNorm Λ μ ≤ a) (t : ℝ) :
    ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hA O_A) -
      Ψ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hA O_A)‖ ≤
      2 * ‖O_A‖ * |t| * Real.exp (2 * a * |t|) *
        ∑ Z ∈ Λ.powerset, ‖Φ Z - Ψ Z‖ * ∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L)) := by
  have h0 := norm_timeEvolution_sub_timeEvolution_le_integral (Φ := fun _ => Φ) (Ψ := fun _ => Ψ)
    (fun _ _ => continuous_const) (fun _ _ => continuous_const) 0 t (inclusion hA O_A)
  simp only [timeEvolution_zero_const] at h0
  set C := 2 * ‖O_A‖ * Real.exp (2 * a * |t|) *
    ∑ Z ∈ Λ.powerset, ‖Φ Z - Ψ Z‖ * ∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L))
  have hpoint (r : ℝ) (hr : r ∈ Set.uIcc 0 t) :
      ∑ Z ∈ Λ.powerset.attach,
        ‖timeEvolution (fun _ => Ψ) Λ r t (inclusion hA O_A) *
            inclusion (Finset.mem_powerset.1 Z.property) (Φ Z.val - Ψ Z.val) -
          inclusion (Finset.mem_powerset.1 Z.property) (Φ Z.val - Ψ Z.val) *
            timeEvolution (fun _ => Ψ) Λ r t (inclusion hA O_A)‖ ≤ C :=
    (Finset.sum_le_sum fun Z _ => norm_comm_localDynamics_sub_le Ψ hA
      (Finset.mem_powerset.1 Z.property) O_A (Φ Z.val - Ψ Z.val) hμ ha
      (abs_sub_le_abs_of_mem_uIcc_zero hr)).trans_eq <| by
        rw [← Finset.mul_sum]
        exact congrArg (2 * ‖O_A‖ * Real.exp (2 * a * |t|) * ·)
          (Finset.sum_attach Λ.powerset fun Z =>
            ‖Φ Z - Ψ Z‖ * ∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L)))
  rw [← Real.norm_eq_abs] at h0
  exact h0.trans ((intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun r hr => by
    have hnn : 0 ≤ ∑ Z ∈ Λ.powerset.attach,
        ‖timeEvolution (fun _ => Ψ) Λ r t (inclusion hA O_A) *
            inclusion (Finset.mem_powerset.1 Z.property) (Φ Z.val - Ψ Z.val) -
          inclusion (Finset.mem_powerset.1 Z.property) (Φ Z.val - Ψ Z.val) *
            timeEvolution (fun _ => Ψ) Λ r t (inclusion hA O_A)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact hpoint r (Set.uIoc_subset_uIcc hr)).trans_eq (by rw [sub_zero]; ring))

omit [DecidableEq L] in
private theorem neg_mul_infDist_le_neg_mul_add_diam {Z : Finset L} {x y : L} {μ d : ℝ}
    (hμ : 0 ≤ μ) (hyZ : y ∈ Z) (hdy : d ≤ dist x y) :
    -μ * Metric.infDist x (Z : Set L) ≤ -μ * d + μ * Metric.diam (Z : Set L) := by
  obtain ⟨z, hz, hzeq⟩ :=
    Z.finite_toSet.isCompact.exists_infDist_eq_dist ⟨y, Finset.mem_coe.2 hyZ⟩ x
  rw [hzeq]
  have htri := dist_triangle x z y
  have hdiam := Metric.dist_le_diam_of_mem Z.finite_toSet.isBounded (Finset.mem_coe.1 hz) hyZ
  nlinarith

private theorem norm_comm_boundary_term_le (Φ : Interaction ℂ L S) {Λ₁ Λ₂ A Z : Finset L}
    (hA : A ⊆ Λ₁) (h₁₂ : Λ₁ ⊆ Λ₂) (hZ : Z ⊆ Λ₂) (O_A : Matrix (A → S) (A → S) ℂ)
    {μ a d r t : ℝ} (hμ : 0 ≤ μ) (ha : Φ.weightedNorm Λ₂ μ ≤ a)
    (hdist : ∀ x ∈ A, ∀ y ∈ Λ₂ \ Λ₁, d ≤ dist x y) (htr : |t - r| ≤ |t|) (hsub : ¬Z ⊆ Λ₁) :
    ‖timeEvolution (fun _ => Φ.restrict Λ₁) Λ₂ r t (inclusion (hA.trans h₁₂) O_A) *
        inclusion hZ (Φ Z) -
      inclusion hZ (Φ Z) *
        timeEvolution (fun _ => Φ.restrict Λ₁) Λ₂ r t (inclusion (hA.trans h₁₂) O_A)‖ ≤
    2 * ‖O_A‖ * A.card * Real.exp (-μ * d + 2 * a * |t|) *
      (‖Φ Z‖ * Z.card * Real.exp (μ * Metric.diam (Z : Set L))) := by
  have haΨ := (Φ.weightedNorm_restrict_le Λ₁ Λ₂ μ).trans ha
  have ha0 : 0 ≤ a := (Φ.weightedNorm_nonneg Λ₂ μ).trans ha
  obtain ⟨y, hyZ, hyN⟩ := Finset.not_subset.1 hsub
  have hyDiff : y ∈ Λ₂ \ Λ₁ := Finset.mem_sdiff.2 ⟨hZ hyZ, hyN⟩
  have hZcard : (1 : ℝ) ≤ Z.card := by exact_mod_cast Finset.card_pos.2 ⟨y, hyZ⟩
  by_cases hdA : Disjoint A Z
  · have hsum_inf : ∑ x ∈ A, Real.exp (-μ * Metric.infDist x (Z : Set L)) ≤
        A.card * Real.exp (-μ * d) * Real.exp (μ * Metric.diam (Z : Set L)) :=
      (Finset.sum_le_sum fun x hx =>
        (Real.exp_le_exp.2 (neg_mul_infDist_le_neg_mul_add_diam hμ hyZ (hdist x hx y hyDiff)))
          |>.trans_eq (Real.exp_add _ _)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc])
    have hexp0 : 0 ≤ Real.exp (2 * a * |t - r|) - 1 := by
      linarith [Real.one_le_exp (show 0 ≤ 2 * a * |t - r| by positivity)]
    have hexp_le : Real.exp (2 * a * |t - r|) - 1 ≤ Real.exp (2 * a * |t|) := by
      linarith [Real.exp_le_exp.2 (show 2 * a * |t - r| ≤ 2 * a * |t| by nlinarith)]
    refine (norm_commutator_timeEvolution_le_sum (Φ := fun _ => Φ.restrict Λ₁)
      (fun _ _ => continuous_const) (hA.trans h₁₂) hZ hdA O_A (Φ Z) hμ
      (fun _ _ => haΨ) (s := r) (t := t)).trans <| (by gcongr : _ ≤ 2 * ‖O_A‖ * ‖Φ Z‖ *
        (A.card * Real.exp (-μ * d) * Real.exp (μ * Metric.diam (Z : Set L))) *
        Real.exp (2 * a * |t|)).trans <|
      (by rw [Real.exp_add]; ring : _ = 2 * ‖O_A‖ * A.card * Real.exp (-μ * d + 2 * a * |t|) *
        (‖Φ Z‖ * 1 * Real.exp (μ * Metric.diam (Z : Set L)))).trans_le (by gcongr)
  · obtain ⟨x₀, hx₀A, hx₀Z⟩ := Finset.not_disjoint_iff.1 hdA
    have hAcard : (1 : ℝ) ≤ A.card := by exact_mod_cast Finset.card_pos.2 ⟨x₀, hx₀A⟩
    have hd_diam : d ≤ Metric.diam (Z : Set L) :=
      (hdist x₀ hx₀A y hyDiff).trans (Metric.dist_le_diam_of_mem Z.finite_toSet.isBounded hx₀Z hyZ)
    have h1 : 1 ≤ Real.exp (-μ * d + 2 * a * |t|) * Real.exp (μ * Metric.diam (Z : Set L)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [show 0 ≤ 2 * a * |t| by positivity])
    have hτ := (norm_timeEvolution (continuous_localHamiltonian (Φ := fun _ => Φ.restrict Λ₁)
      (Λ := Λ₂) fun _ _ => continuous_const) r t (inclusion (hA.trans h₁₂) O_A)).trans_le
      (NonUnitalStarAlgHom.norm_apply_le _ _)
    have hΔ : ‖inclusion hZ (Φ Z)‖ ≤ ‖Φ Z‖ := NonUnitalStarAlgHom.norm_apply_le _ _
    let X := timeEvolution (fun _ => Φ.restrict Λ₁) Λ₂ r t (inclusion (hA.trans h₁₂) O_A)
    have hcomm : ‖X * inclusion hZ (Φ Z) - inclusion hZ (Φ Z) * X‖ ≤
        2 * ‖X‖ * ‖inclusion hZ (Φ Z)‖ := by
      linarith [norm_sub_le (X * inclusion hZ (Φ Z)) (inclusion hZ (Φ Z) * X),
        norm_mul_le X (inclusion hZ (Φ Z)), norm_mul_le (inclusion hZ (Φ Z)) X]
    exact hcomm.trans <| (by gcongr : _ ≤ 2 * ‖O_A‖ * ‖Φ Z‖).trans <|
      (by rw [mul_one] : 2 * ‖O_A‖ * ‖Φ Z‖ = (2 * ‖O_A‖ * ‖Φ Z‖) * 1).trans_le <|
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans <|
      (by ring : _ = 2 * ‖O_A‖ * 1 * (Real.exp (-μ * d + 2 * a * |t|) *
        Real.exp (μ * Metric.diam (Z : Set L))) * (‖Φ Z‖ * 1)).trans_le <|
      (by gcongr : _ ≤ 2 * ‖O_A‖ * A.card * (Real.exp (-μ * d + 2 * a * |t|) *
        Real.exp (μ * Metric.diam (Z : Set L))) * (‖Φ Z‖ * Z.card)).trans_eq (by ring)

private theorem sum_boundary_weighted_le (Φ : Interaction ℂ L S) {Λ₁ Λ₂ : Finset L}
    (h₁₂ : Λ₁ ⊆ Λ₂) {μ a : ℝ} (ha : Φ.weightedNorm Λ₂ μ ≤ a) :
    ∑ Z ∈ Λ₂.powerset.filter (fun Z => ¬Z ⊆ Λ₁ ∧ ¬Disjoint Z Λ₁),
      ‖Φ Z‖ * Z.card * Real.exp (μ * Metric.diam (Z : Set L)) ≤ Λ₁.card * a := by
  let g (Z : Finset L) := ‖Φ Z‖ * Z.card * Real.exp (μ * Metric.diam (Z : Set L))
  have h1 : ∑ Z ∈ Λ₂.powerset.filter (fun Z => ¬Z ⊆ Λ₁ ∧ ¬Disjoint Z Λ₁), g Z ≤
      ∑ u ∈ Λ₁, ∑ Z ∈ Λ₂.powerset.filter (u ∈ ·), g Z := by
    rw [show ∑ u ∈ Λ₁, ∑ Z ∈ Λ₂.powerset.filter (u ∈ ·), g Z =
        ∑ Z ∈ Λ₂.powerset, ∑ u ∈ Λ₁, if u ∈ Z then g Z else 0 by
      simp_rw [Finset.sum_filter]; exact Finset.sum_comm]
    refine (Finset.sum_le_sum fun Z hZ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    obtain ⟨u, huZ, huΛ⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 hZ).2.2
    have hsingle := Finset.single_le_sum (s := Λ₁) (f := fun v => if v ∈ Z then g Z else 0)
      (fun _ _ => by split_ifs <;> positivity) huΛ
    simpa [huZ] using hsingle
  exact h1.trans <| (Finset.sum_le_sum (g := fun _ => a) fun u hu => by
    have h := (Φ.siteWeightedNorm_le_weightedNorm μ (h₁₂ hu)).trans ha
    rwa [siteWeightedNorm_def] at h).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

private theorem sum_comm_boundary_point_le (Φ : Interaction ℂ L S) {Λ₁ Λ₂ A : Finset L}
    (hA : A ⊆ Λ₁) (h₁₂ : Λ₁ ⊆ Λ₂) (O_A : Matrix (A → S) (A → S) ℂ)
    {μ a d r t : ℝ} (hμ : 0 ≤ μ) (ha : Φ.weightedNorm Λ₂ μ ≤ a)
    (hdist : ∀ x ∈ A, ∀ y ∈ Λ₂ \ Λ₁, d ≤ dist x y) (htr : |t - r| ≤ |t|) :
    let Ψ := Φ.restrict Λ₁
    ∑ Z ∈ Λ₂.powerset.attach,
      ‖timeEvolution (fun _ => Ψ) Λ₂ r t (inclusion (hA.trans h₁₂) O_A) *
          inclusion (Finset.mem_powerset.1 Z.property) (Φ Z - Ψ Z) -
        inclusion (Finset.mem_powerset.1 Z.property) (Φ Z - Ψ Z) *
          timeEvolution (fun _ => Ψ) Λ₂ r t (inclusion (hA.trans h₁₂) O_A)‖ ≤
    2 * A.card * Λ₁.card * a * ‖O_A‖ * Real.exp (-μ * d + 2 * a * |t|) := by
  intro Ψ
  let g (Z : Finset L) := ‖Φ Z‖ * Z.card * Real.exp (μ * Metric.diam (Z : Set L))
  calc
    _ ≤ ∑ Z ∈ Λ₂.powerset.attach,
          if ¬Z.val ⊆ Λ₁ ∧ ¬Disjoint Z.val Λ₁ then
            2 * ‖O_A‖ * A.card * Real.exp (-μ * d + 2 * a * |t|) * g Z.val else 0 :=
        Finset.sum_le_sum fun Z _ => by
          by_cases hsub : Z.val ⊆ Λ₁
          · simp [Ψ, hsub]
          · by_cases hd : Disjoint Z.val Λ₁
            · have hτ : timeEvolution (fun _ => Ψ) Λ₂ r t (inclusion (hA.trans h₁₂) O_A) =
                  inclusion h₁₂ (timeEvolution (fun _ => Φ) Λ₁ r t (inclusion hA O_A)) := by
                rw [← inclusion_inclusion hA h₁₂]
                exact timeEvolution_restrict (Φ := fun _ => Φ)
                  (continuous_localHamiltonian fun _ _ => continuous_const) h₁₂ r t _
              rw [hτ, sub_eq_zero.2 (commute_inclusion_inclusion h₁₂ _ hd.symm _ _).eq, norm_zero]
              simp [hsub, hd]
            · simp only [hsub, hd, not_false_eq_true, and_self, ↓reduceIte, Ψ, restrict_apply,
                sub_zero]
              exact norm_comm_boundary_term_le Φ hA h₁₂ (Finset.mem_powerset.1 Z.property) O_A
                hμ ha hdist htr hsub
    _ = 2 * ‖O_A‖ * A.card * Real.exp (-μ * d + 2 * a * |t|) *
          ∑ Z ∈ Λ₂.powerset.filter (fun Z => ¬Z ⊆ Λ₁ ∧ ¬Disjoint Z Λ₁), g Z := by
        rw [Finset.sum_attach Λ₂.powerset (fun Z =>
            if ¬Z ⊆ Λ₁ ∧ ¬Disjoint Z Λ₁ then
              2 * ‖O_A‖ * A.card * Real.exp (-μ * d + 2 * a * |t|) * g Z else 0),
          ← Finset.sum_filter, ← Finset.mul_sum]
    _ ≤ 2 * ‖O_A‖ * A.card * Real.exp (-μ * d + 2 * a * |t|) * (Λ₁.card * a) :=
        mul_le_mul_of_nonneg_left (sum_boundary_weighted_le Φ h₁₂ ha) (by positivity)
    _ = _ := by ring

/-- **Finite-volume restriction estimate.** For `A ⊆ Λ₁ ⊆ Λ₂` and `Φ.weightedNorm Λ₂ μ ≤ a` with
`μ ≥ 0`, if `d ≤ dist x y` for all `x ∈ A` and `y ∈ Λ₂ \ Λ₁`, then
`‖τ_Φ^{Λ₂}(t)(ι_A O_A) - ι_{Λ₁}(τ_Φ^{Λ₁}(t)(ι_A O_A))‖ ≤ 2 |A| |Λ₁| a ‖O_A‖ |t| exp(-μ d + 2a |t|)`. -/
theorem norm_localDynamics_inclusion_sub_inclusion_localDynamics_le
    (Φ : Interaction ℂ L S) {Λ₁ Λ₂ A : Finset L}
    (hA : A ⊆ Λ₁) (h₁₂ : Λ₁ ⊆ Λ₂) (O_A : Matrix (A → S) (A → S) ℂ)
    {μ a d : ℝ} (hμ : 0 ≤ μ) (ha : Φ.weightedNorm Λ₂ μ ≤ a)
    (hdist : ∀ x ∈ A, ∀ y ∈ Λ₂ \ Λ₁, d ≤ dist x y) (t : ℝ) :
    ‖Φ.localDynamics Λ₂ (Multiplicative.ofAdd t) (inclusion (hA.trans h₁₂) O_A) -
      inclusion h₁₂ (Φ.localDynamics Λ₁ (Multiplicative.ofAdd t) (inclusion hA O_A))‖ ≤
      2 * A.card * Λ₁.card * a * ‖O_A‖ * |t| * Real.exp (-μ * d + 2 * a * |t|) := by
  let Ψ := Φ.restrict Λ₁
  have hΨeq : inclusion h₁₂ (Φ.localDynamics Λ₁ (Multiplicative.ofAdd t) (inclusion hA O_A)) =
      Ψ.localDynamics Λ₂ (Multiplicative.ofAdd t) (inclusion (hA.trans h₁₂) O_A) := by
    rw [← timeEvolution_zero_const, ← timeEvolution_zero_const,
      ← timeEvolution_restrict (Φ := fun _ => Φ)
        (continuous_localHamiltonian fun _ _ => continuous_const) h₁₂ 0 t _,
      inclusion_inclusion]
  rw [hΨeq]
  have h0 := norm_timeEvolution_sub_timeEvolution_le_integral (Φ := fun _ => Φ) (Ψ := fun _ => Ψ)
    (fun _ _ => continuous_const) (fun _ _ => continuous_const) 0 t (inclusion (hA.trans h₁₂) O_A)
  simp only [timeEvolution_zero_const] at h0
  rw [← Real.norm_eq_abs] at h0
  exact h0.trans ((intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 2 * A.card * Λ₁.card * a * ‖O_A‖ * Real.exp (-μ * d + 2 * a * |t|)) fun r hr => by
    have hnn : 0 ≤ ∑ Z ∈ Λ₂.powerset.attach,
        ‖timeEvolution (fun _ => Ψ) Λ₂ r t (inclusion (hA.trans h₁₂) O_A) *
            inclusion (Finset.mem_powerset.1 Z.property) (Φ Z - Ψ Z) -
          inclusion (Finset.mem_powerset.1 Z.property) (Φ Z - Ψ Z) *
            timeEvolution (fun _ => Ψ) Λ₂ r t (inclusion (hA.trans h₁₂) O_A)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact sum_comm_boundary_point_le Φ hA h₁₂ O_A hμ ha hdist
      (abs_sub_le_abs_of_mem_uIcc_zero (Set.uIoc_subset_uIcc hr))).trans_eq
    (by rw [sub_zero]; ring))

end Comparison

end TauCeti.QuantumSpin.Interaction
