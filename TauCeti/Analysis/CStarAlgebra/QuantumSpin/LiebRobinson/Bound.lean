/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LiebRobinson.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Complex.Module
import TauCeti.Analysis.CStarAlgebra.Basic

/-!
# Finite-volume Lieb–Robinson bounds, localization, and comparison estimates

Let `Λ` be a finite region of a pseudometric site set `L`, with single-site basis `S` and local
matrix algebras `A_Λ = Matrix (Λ → S) (Λ → S) ℂ` carrying the Euclidean (`ℓ²`) operator norm.
Building on `TauCeti.Analysis.CStarAlgebra.QuantumSpin.LiebRobinson.Basic`, this file proves:

* **Finite-volume Lieb–Robinson bounds.** Whenever `N_μ(Φ(r)) ≤ a` between `s` and `t` (`μ ≥ 0`),
  observables localized in disjoint supports `A, B ⊆ Λ` satisfy
  `‖[τ_{s,t}(ι_A O_A), ι_B O_B]‖ ≤ 2 ‖O_A‖ ‖O_B‖ (∑_{x ∈ A} exp(-μ d(x, B))) (exp(2a |t - s|) - 1)`
  (`norm_commutator_timeEvolution_le_sum`), hence for `d ≤ dist(A, B)` and `μ > 0`,
  `‖[τ_{s,t}(ι_A O_A), ι_B O_B]‖ ≤ 2 |A| ‖O_A‖ ‖O_B‖ exp(-μ (d - (2a / μ) |t - s|))`
  (`norm_commutator_timeEvolution_le`), with explicit constants `C_LR = 2` and `v_LR = 2a / μ`.
  Time-independent specializations are stated for `Φ.localDynamics`.
* **Localization of evolved observables.** Approximating `τ_{s,t}(ι_A O_A)` in a larger region
  `C ⊇ A` by its normalized partial trace `expectation hC` incurs at most the Lieb–Robinson error
  at distance `d` from `A` to `Λ \ C` (`norm_timeEvolution_sub_inclusion_expectation_le`).

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, arXiv:1001.0344v1, (7.12)–(7.13), p. 37.
* M. B. Hastings and T. Koma, *Spectral gap and exponential decay of correlations*, Comm. Math.
  Phys. **265** (2006), 781–804.
* B. Nachtergaele and R. Sims, *Lieb–Robinson bounds and the exponential clustering theorem*, Comm.
  Math. Phys. **265** (2006), 119–130.
-/

public section

noncomputable section

open Matrix Complex NormedSpace intervalIntegral
open scoped Matrix.Norms.L2Operator Kronecker

attribute [local instance] Matrix.l2OpNormedSpaceReal Matrix.l2OpNormedAlgebraReal

namespace TauCeti.QuantumSpin.Interaction

section Helpers

private theorem integrating_factor_deriv_alg {A : Type*} [Ring A] [Algebra ℂ A]
    (W W' K g R : A) :
    (W' * (-Complex.I • K)) * g * W + W' * (Complex.I • (K * g - g * K) + R) * W +
      W' * g * (Complex.I • K * W) = W' * R * W := by
  have h1 : (W' * (-Complex.I • K)) * g * W = -(Complex.I • (W' * K * g * W)) := by
    simp [mul_assoc]
  have h2 : W' * (Complex.I • (K * g - g * K) + R) * W =
      Complex.I • (W' * K * g * W) - Complex.I • (W' * g * K * W) + W' * R * W := by
    simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_sub]
  have h3 : W' * g * (Complex.I • K * W) = Complex.I • (W' * g * K * W) := by
    simp [mul_assoc]
  rw [h1, h2, h3]; abel

private theorem norm_commutator_le_two_mul {A : Type*} [SeminormedRing A] (a b : A) :
    ‖a * b - b * a‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  linarith [norm_sub_le (a * b) (b * a), norm_mul_le a b, norm_mul_le b a]

private theorem sum_powerset_not_disjoint_le {α : Type*} [DecidableEq α] (Λ X : Finset α)
    (g : Finset α → ℝ) (hg : ∀ Z, 0 ≤ g Z) :
    ∑ Z ∈ Λ.powerset.filter (fun Z => ¬Disjoint Z X), g Z ≤
      ∑ x ∈ X, ∑ Z ∈ Λ.powerset.filter (x ∈ ·), g Z := by
  rw [show ∑ x ∈ X, ∑ Z ∈ Λ.powerset.filter (x ∈ ·), g Z =
      ∑ Z ∈ Λ.powerset, ∑ x ∈ X, if x ∈ Z then g Z else 0 by
    simp_rw [Finset.sum_filter]; exact Finset.sum_comm]
  refine (Finset.sum_le_sum fun Z hZ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hg _; exact le_rfl])
  obtain ⟨x, hxZ, hxX⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 hZ).2
  have hsingle := Finset.single_le_sum (s := X) (f := fun y => if y ∈ Z then g Z else 0)
    (fun y _ => by split_ifs <;> [exact hg Z; exact le_rfl]) hxX
  simpa [hxZ] using hsingle

end Helpers

section CommutatorCLM

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]

private def commutatorCLM (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ) (r : ℝ) :
    Matrix (X → S) (X → S) ℂ →L[ℂ] Matrix (Λ → S) (Λ → S) ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.mulRight ℂ (inclusion hB O_B) - LinearMap.mulLeft ℂ (inclusion hB O_B)).comp
      ((timeEvolution Φ Λ 0 r).comp (inclusion (R := ℂ) (S := S) hX).toLinearMap))

private theorem commutatorCLM_apply (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ) (r : ℝ)
    (O_X : Matrix (X → S) (X → S) ℂ) :
    commutatorCLM Φ Λ hB O_B hX r O_X =
      timeEvolution Φ Λ 0 r (inclusion hX O_X) * inclusion hB O_B -
        inclusion hB O_B * timeEvolution Φ Λ 0 r (inclusion hX O_X) :=
  (rfl)

private theorem norm_commutatorCLM_le {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ) (r : ℝ) :
    ‖commutatorCLM Φ Λ hB O_B hX r‖ ≤ 2 * ‖O_B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun O_X => ?_
  rw [commutatorCLM_apply]
  have h1 : ‖timeEvolution Φ Λ 0 r (inclusion hX O_X)‖ ≤ ‖O_X‖ :=
    (norm_timeEvolution hΦ 0 r _).trans_le (NonUnitalStarAlgHom.norm_apply_le _ _)
  have h2 : ‖inclusion hB O_B‖ ≤ ‖O_B‖ := NonUnitalStarAlgHom.norm_apply_le _ _
  calc
    _ ≤ 2 * ‖timeEvolution Φ Λ 0 r (inclusion hX O_X)‖ * ‖inclusion hB O_B‖ :=
      norm_commutator_le_two_mul _ _
    _ ≤ 2 * ‖O_X‖ * ‖O_B‖ := by gcongr
    _ = 2 * ‖O_B‖ * ‖O_X‖ := by ring

private theorem norm_commutatorCLM_zero_eq_zero (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L)
    {B X : Finset L} (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ)
    (hd : Disjoint X B) : ‖commutatorCLM Φ Λ hB O_B hX 0‖ = 0 := by
  have h0 : commutatorCLM Φ Λ hB O_B hX 0 = 0 := by
    ext O_X; simp [commutatorCLM_apply, (commute_inclusion_inclusion hX hB hd O_X O_B).eq]
  simp [h0]

private theorem continuous_norm_commutatorCLM {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ) :
    Continuous fun r => ‖commutatorCLM Φ Λ hB O_B hX r‖ := by
  refine Continuous.norm (continuous_clm_apply.2 fun O_X => ?_)
  have hUc := continuous_timeEvolutionPropagator hΦ 0
  have hτ : Continuous fun r => timeEvolution Φ Λ 0 r (inclusion hX O_X) := by
    simp_rw [timeEvolution_def]; exact (hUc.star.mul continuous_const).mul hUc
  simp_rw [commutatorCLM_apply]
  exact (hτ.mul continuous_const).sub (continuous_const.mul hτ)

private def overlapFilter (Λ X : Finset L) : Finset Λ.powerset :=
  Λ.powerset.attach.filter fun Z : Λ.powerset => ¬Disjoint Z.val X

private def commutatorGen (Φ : ℝ → Interaction ℂ L S) (Λ X : Finset L) (u : ℝ) :
    Matrix (Λ → S) (Λ → S) ℂ :=
  ∑ Z ∈ overlapFilter Λ X, timeEvolution Φ Λ 0 u
    (inclusion (Finset.mem_powerset.1 Z.property) (Φ u Z))

private def commutatorIntFactor (Φ : ℝ → Interaction ℂ L S) (Λ X : Finset L) (u : ℝ) :
    Matrix (Λ → S) (Λ → S) ℂ :=
  dysonSeriesLeft (fun v => Complex.I • commutatorGen Φ Λ X v) u

private def commutatorRem (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ)
    (O_X : Matrix (X → S) (X → S) ℂ) (u : ℝ) : Matrix (Λ → S) (Λ → S) ℂ :=
  -(Complex.I • ∑ Z ∈ overlapFilter Λ X,
    (timeEvolution Φ Λ 0 u (inclusion hX O_X) *
      commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) u (Φ u Z) -
    commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) u (Φ u Z) *
      timeEvolution Φ Λ 0 u (inclusion hX O_X)))

private theorem hasDerivAt_commutatorCLM_apply {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ)
    (O_X : Matrix (X → S) (X → S) ℂ) (r : ℝ) :
    HasDerivAt (fun u => commutatorCLM Φ Λ hB O_B hX u O_X)
      (Complex.I • (commutatorGen Φ Λ X r * commutatorCLM Φ Λ hB O_B hX r O_X -
          commutatorCLM Φ Λ hB O_B hX r O_X * commutatorGen Φ Λ X r) +
        commutatorRem Φ Λ hB O_B hX O_X r) r := by
  have hd := hasDerivAt_timeEvolution hΦ 0 r (inclusion hX O_X)
  have hdiff : HasDerivAt (fun u => commutatorCLM Φ Λ hB O_B hX u O_X)
      ((Complex.I • timeEvolution Φ Λ 0 r
          ((Φ r).localHamiltonian Λ * inclusion hX O_X -
            inclusion hX O_X * (Φ r).localHamiltonian Λ)) * inclusion hB O_B -
        inclusion hB O_B * (Complex.I • timeEvolution Φ Λ 0 r
          ((Φ r).localHamiltonian Λ * inclusion hX O_X -
            inclusion hX O_X * (Φ r).localHamiltonian Λ))) r := by
    simpa [commutatorCLM_apply] using! (hd.mul_const (inclusion hB O_B)).sub
      (hd.const_mul (inclusion hB O_B))
  refine hdiff.congr_deriv ?_
  rw [localHamiltonian_mul_inclusion_sub_inclusion_mul (Φ r) hX O_X]
  have hsum_eq :
      timeEvolution Φ Λ 0 r (∑ Z ∈ overlapFilter Λ X,
          (inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z) * inclusion hX O_X -
            inclusion hX O_X * inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z))) =
      ∑ Z ∈ overlapFilter Λ X,
        (timeEvolution Φ Λ 0 r (inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z)) *
            timeEvolution Φ Λ 0 r (inclusion hX O_X) -
          timeEvolution Φ Λ 0 r (inclusion hX O_X) *
            timeEvolution Φ Λ 0 r (inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z))) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun Z _ => by
      rw [map_sub, timeEvolution_mul hΦ, timeEvolution_mul hΦ]
  change _ = _ + -(Complex.I • _)
  rw [← sub_eq_add_neg, show (Λ.powerset.attach.filter fun Z : Λ.powerset => ¬Disjoint Z.val X) =
    overlapFilter Λ X from rfl, hsum_eq, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_sub]
  congr 1
  simp only [commutatorGen, commutatorCLM_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  let : LieRing (Matrix (Λ → S) (Λ → S) ℂ) := LieRing.ofAssociativeRing
  refine Finset.sum_congr rfl fun Z _ => ?_
  simpa only [Ring.lie_def] using
    lie_lie (timeEvolution Φ Λ 0 r (inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z)))
      (timeEvolution Φ Λ 0 r (inclusion hX O_X)) (inclusion hB O_B)

private theorem isHermitian_sum_timeEvolution {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (F : Finset Λ.powerset) (r : ℝ) :
    (∑ Z ∈ F, timeEvolution Φ Λ 0 r
      (inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z))).IsHermitian := by
  rw [isHermitian_iff_isSelfAdjoint]
  refine isSelfAdjoint_sum _ fun Z _ => ?_
  rw [IsSelfAdjoint, star_eq_conjTranspose, timeEvolution_conjTranspose,
    ← star_eq_conjTranspose, (((Φ r).isHermitian Z.val).isSelfAdjoint.map _).star_eq]

private theorem star_I_smul_commutatorGen (Φ : ℝ → Interaction ℂ L S) (Λ X : Finset L) (r : ℝ) :
    star (Complex.I • commutatorGen Φ Λ X r) = -(Complex.I • commutatorGen Φ Λ X r) :=
  skewAdjoint.mem_iff.mp <| Complex.I_smul_mem_skewAdjoint_iff_isSelfAdjoint.mpr
    (isHermitian_sum_timeEvolution (overlapFilter Λ X) r).isSelfAdjoint

private theorem norm_commutatorCLM_remainder_le {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ)
    (O_X : Matrix (X → S) (X → S) ℂ) (r : ℝ) :
    ‖commutatorRem Φ Λ hB O_B hX O_X r‖ ≤
      2 * (∑ Z ∈ overlapFilter Λ X, ‖Φ r Z‖ *
        ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r‖) * ‖O_X‖ := by
  simp only [commutatorRem, norm_neg, norm_smul, Complex.norm_I, one_mul]
  refine (norm_sum_le_of_le _ (n := fun Z : Λ.powerset => 2 * ‖O_X‖ * (‖Φ r Z‖ *
      ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r‖)) fun Z _ =>
    (norm_commutator_le_two_mul _ _).trans ?_).trans_eq (by rw [← Finset.mul_sum]; ring)
  have hτ : ‖timeEvolution Φ Λ 0 r (inclusion hX O_X)‖ ≤ ‖O_X‖ :=
    (norm_timeEvolution hΦ 0 r _).trans_le (NonUnitalStarAlgHom.norm_apply_le _ _)
  have hC := ContinuousLinearMap.le_opNorm
    (commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r) (Φ r Z)
  calc
    2 * ‖timeEvolution Φ Λ 0 r (inclusion hX O_X)‖ *
        ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r (Φ r Z)‖
        ≤ 2 * ‖O_X‖ * (‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r‖ *
            ‖Φ r Z‖) := by gcongr
    _ = 2 * ‖O_X‖ * (‖Φ r Z‖ *
          ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r‖) := by ring

private theorem continuous_commutatorCLM_remainder {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ)
    (O_X : Matrix (X → S) (X → S) ℂ) :
    Continuous fun r => commutatorRem Φ Λ hB O_B hX O_X r := by
  have hUc := continuous_timeEvolutionPropagator (continuous_localHamiltonian hΦterm) 0
  refine ((continuous_finsetSum _ fun Z _ => ?_).const_smul Complex.I).neg
  have hτ : Continuous fun r =>
      timeEvolution Φ Λ 0 r (inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z)) := by
    simp_rw [timeEvolution_def]
    exact (hUc.star.mul ((continuous_inclusion _).comp (hΦterm Z.val Z.property))).mul hUc
  have hcZ : Continuous fun r =>
      commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r (Φ r Z) := by
    simp_rw [commutatorCLM_apply]
    exact (hτ.mul continuous_const).sub (continuous_const.mul hτ)
  have hτX : Continuous fun r => timeEvolution Φ Λ 0 r (inclusion hX O_X) := by
    simp_rw [timeEvolution_def]; exact (hUc.star.mul continuous_const).mul hUc
  exact (hτX.mul hcZ).sub (hcZ.mul hτX)

private theorem continuous_commutatorCLM_generator {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z) (X : Finset L) :
    Continuous fun u => Complex.I • commutatorGen Φ Λ X u := by
  have hUc := continuous_timeEvolutionPropagator (continuous_localHamiltonian hΦterm) 0
  exact (continuous_finsetSum _ fun Z _ => by
    simp_rw [timeEvolution_def]
    exact (hUc.star.mul ((continuous_inclusion _).comp
      (hΦterm Z.val Z.property))).mul hUc).const_smul Complex.I

private theorem hasDerivAt_integrating_factor {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ)
    (O_X : Matrix (X → S) (X → S) ℂ) (r : ℝ) :
    HasDerivAt (fun u => (commutatorIntFactor Φ Λ X u)ᴴ *
        commutatorCLM Φ Λ hB O_B hX u O_X * commutatorIntFactor Φ Λ X u)
      ((commutatorIntFactor Φ Λ X r)ᴴ * commutatorRem Φ Λ hB O_B hX O_X r *
        commutatorIntFactor Φ Λ X r) r := by
  have hΦ := continuous_localHamiltonian hΦterm
  have hKcont := continuous_commutatorCLM_generator hΦterm X
  have hWd := hasDerivAt_dysonSeriesLeft hKcont r
  have hWds : HasDerivAt (fun u => (commutatorIntFactor Φ Λ X u)ᴴ)
      ((commutatorIntFactor Φ Λ X r)ᴴ * (-(Complex.I • commutatorGen Φ Λ X r))) r := by
    have := hWd.star; rw [star_mul, star_I_smul_commutatorGen] at this
    simpa [star_eq_conjTranspose, commutatorIntFactor] using! this
  refine ((hWds.mul (hasDerivAt_commutatorCLM_apply hΦ hB O_B hX O_X r)).mul hWd).congr_deriv ?_
  simpa [commutatorIntFactor, add_mul, mul_assoc] using! integrating_factor_deriv_alg
    (commutatorIntFactor Φ Λ X r) (commutatorIntFactor Φ Λ X r)ᴴ (commutatorGen Φ Λ X r)
    (commutatorCLM Φ Λ hB O_B hX r O_X) (commutatorRem Φ Λ hB O_B hX O_X r)

private theorem integrating_factor_ftc {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ)
    (O_X : Matrix (X → S) (X → S) ℂ) (t : ℝ) :
    (commutatorIntFactor Φ Λ X t)ᴴ * commutatorCLM Φ Λ hB O_B hX t O_X *
        commutatorIntFactor Φ Λ X t -
      commutatorCLM Φ Λ hB O_B hX 0 O_X =
      ∫ r in (0 : ℝ)..t, (commutatorIntFactor Φ Λ X r)ᴴ * commutatorRem Φ Λ hB O_B hX O_X r *
        commutatorIntFactor Φ Λ X r := by
  have hKcont := continuous_commutatorCLM_generator hΦterm X
  have hRcont : Continuous fun r => (commutatorIntFactor Φ Λ X r)ᴴ *
      commutatorRem Φ Λ hB O_B hX O_X r * commutatorIntFactor Φ Λ X r :=
    ((continuous_dysonSeriesLeft hKcont).star.mul
      (continuous_commutatorCLM_remainder hΦterm hB O_B hX O_X)).mul
      (continuous_dysonSeriesLeft hKcont)
  have h0 := (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun r _ => hasDerivAt_integrating_factor hΦterm hB O_B hX O_X r)
    (hRcont.intervalIntegrable 0 t)).symm
  simp only [commutatorIntFactor, dysonSeriesLeft_zero, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one] at h0 ⊢
  exact h0

private theorem norm_commutatorCLM_integral_le {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ) {t : ℝ} (ht : 0 ≤ t) :
    ‖commutatorCLM Φ Λ hB O_B hX t‖ ≤ ‖commutatorCLM Φ Λ hB O_B hX 0‖ +
      2 * ∑ Z ∈ overlapFilter Λ X, ∫ r in (0 : ℝ)..t,
        ‖Φ r Z‖ * ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r‖ := by
  have hΦ := continuous_localHamiltonian hΦterm
  have hKcont := continuous_commutatorCLM_generator hΦterm X
  have hcont_norm (Z : Λ.powerset) : Continuous fun r =>
      ‖Φ r Z‖ * ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r‖ :=
    (hΦterm Z.val Z.property).norm.mul (continuous_norm_commutatorCLM hΦ hB O_B _)
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      intervalIntegral.integral_nonneg ht fun _ _ => by positivity))) fun O_X => ?_
  have hconj (u : ℝ) (M : Matrix (Λ → S) (Λ → S) ℂ) :
      ‖(commutatorIntFactor Φ Λ X u)ᴴ * M * commutatorIntFactor Φ Λ X u‖ = ‖M‖ := by
    simpa [star_eq_conjTranspose, commutatorIntFactor] using CStarRing.norm_unitary_conj
      ⟨star (commutatorIntFactor Φ Λ X u),
        Unitary.star_mem (dysonSeriesLeft_mem_unitary hKcont
          (star_I_smul_commutatorGen Φ Λ X) u)⟩ M
  have hle : ‖∫ r in (0 : ℝ)..t, (commutatorIntFactor Φ Λ X r)ᴴ *
        commutatorRem Φ Λ hB O_B hX O_X r * commutatorIntFactor Φ Λ X r‖ ≤
      ∫ r in (0 : ℝ)..t, 2 *
        (∑ Z ∈ overlapFilter Λ X,
          ‖Φ r Z‖ * ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r‖) *
          ‖O_X‖ :=
    intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall fun r _ =>
        (hconj r _).trans_le (norm_commutatorCLM_remainder_le hΦ hB O_B hX O_X r))
      (((continuous_finsetSum _ fun Z _ => hcont_norm Z).const_mul 2 |>.mul_const
        ‖O_X‖).intervalIntegrable _ _)
  calc ‖commutatorCLM Φ Λ hB O_B hX t O_X‖
        = ‖commutatorCLM Φ Λ hB O_B hX 0 O_X +
            ∫ r in (0 : ℝ)..t, (commutatorIntFactor Φ Λ X r)ᴴ *
              commutatorRem Φ Λ hB O_B hX O_X r * commutatorIntFactor Φ Λ X r‖ := by
          rw [← hconj t, ← integrating_factor_ftc hΦterm hB O_B hX O_X t, add_sub_cancel]
    _ ≤ ‖commutatorCLM Φ Λ hB O_B hX 0‖ * ‖O_X‖ + ∫ r in (0 : ℝ)..t, 2 *
          (∑ Z ∈ overlapFilter Λ X,
            ‖Φ r Z‖ * ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r‖) *
            ‖O_X‖ := (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) hle)
    _ = _ := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finsetSum fun Z _ => (hcont_norm Z).intervalIntegrable _ _]
          ring

end CommutatorCLM

section LiebRobinson

variable {L S : Type*} [PseudoMetricSpace L] [DecidableEq L] [Fintype S] [DecidableEq S]

private theorem sum_weighted_step_le (Φ : Interaction ℂ L S) {Λ X B : Finset L}
    {μ a : ℝ} (ha : Φ.weightedNorm Λ μ ≤ a) (hX : X ⊆ Λ)
    (w : Finset L → ℝ) (hw : ∀ Z, 0 ≤ w Z)
    (hstep : ∀ Z : Finset L, ∀ x ∈ Z,
      w Z ≤ Z.card * Real.exp (μ * Metric.diam (Z : Set L)) *
        Real.exp (-μ * Metric.infDist x (B : Set L))) :
    ∑ Z ∈ Λ.powerset.filter (fun Z => ¬Disjoint Z X), ‖Φ Z‖ * w Z ≤
      a * ∑ x ∈ X, Real.exp (-μ * Metric.infDist x (B : Set L)) := by
  refine (sum_powerset_not_disjoint_le Λ X (fun Z => ‖Φ Z‖ * w Z)
    fun Z => mul_nonneg (norm_nonneg _) (hw Z)).trans ?_
  calc
    ∑ x ∈ X, ∑ Z ∈ Λ.powerset.filter (x ∈ ·), ‖Φ Z‖ * w Z
        ≤ ∑ x ∈ X, Φ.siteWeightedNorm Λ μ x * Real.exp (-μ * Metric.infDist x (B : Set L)) :=
          Finset.sum_le_sum fun x _ => by
            rw [siteWeightedNorm_def, Finset.sum_mul]
            exact Finset.sum_le_sum fun Z hZ =>
              (mul_le_mul_of_nonneg_left (hstep Z x (Finset.mem_filter.1 hZ).2)
                (norm_nonneg _)).trans_eq (by ring)
    _ ≤ ∑ x ∈ X, a * Real.exp (-μ * Metric.infDist x (B : Set L)) :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right
            ((Φ.siteWeightedNorm_le_weightedNorm μ (hX hx)).trans ha) (Real.exp_pos _).le
    _ = a * ∑ x ∈ X, Real.exp (-μ * Metric.infDist x (B : Set L)) := (Finset.mul_sum _ _ _).symm

omit [DecidableEq L] in
private theorem exp_neg_mul_infDist_le_of_mem {Z B : Finset L} {μ : ℝ} (hμ : 0 ≤ μ)
    {x z : L} (hx : x ∈ Z) (hz : z ∈ Z) :
    Real.exp (-μ * Metric.infDist z (B : Set L)) ≤
      Real.exp (μ * Metric.diam (Z : Set L)) * Real.exp (-μ * Metric.infDist x (B : Set L)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have htri : Metric.infDist x (B : Set L) ≤ Metric.infDist z (B : Set L) + dist x z :=
    Metric.infDist_le_infDist_add_dist
  have hdiam : dist x z ≤ Metric.diam (Z : Set L) :=
    Metric.dist_le_diam_of_mem Z.finite_toSet.isBounded hx hz
  nlinarith

private theorem sum_exp_step_le (Φ : Interaction ℂ L S) {Λ X B : Finset L}
    {μ a : ℝ} (hμ : 0 ≤ μ) (ha : Φ.weightedNorm Λ μ ≤ a) (hX : X ⊆ Λ) :
    ∑ Z ∈ Λ.powerset.filter (fun Z => ¬Disjoint Z X),
      ‖Φ Z‖ * (∑ z ∈ Z, Real.exp (-μ * Metric.infDist z (B : Set L))) ≤
      a * ∑ x ∈ X, Real.exp (-μ * Metric.infDist x (B : Set L)) :=
  sum_weighted_step_le Φ ha hX
    (fun Z => ∑ z ∈ Z, Real.exp (-μ * Metric.infDist z (B : Set L)))
    (fun _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    fun Z x hx => (Finset.sum_le_sum fun z hz => exp_neg_mul_infDist_le_of_mem hμ hx hz).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc])

private theorem indicator_step_le (Φ : Interaction ℂ L S) {Λ X B : Finset L}
    {μ a : ℝ} (hμ : 0 ≤ μ) (ha : Φ.weightedNorm Λ μ ≤ a) (hX : X ⊆ Λ) :
    ∑ Z ∈ Λ.powerset.filter (fun Z => ¬Disjoint Z X),
      ‖Φ Z‖ * (if Disjoint Z B then (0 : ℝ) else 1) ≤
      a * ∑ x ∈ X, Real.exp (-μ * Metric.infDist x (B : Set L)) :=
  sum_weighted_step_le Φ ha hX (fun Z => if Disjoint Z B then (0 : ℝ) else 1)
    (fun _ => by split_ifs <;> norm_num) fun Z x hx => by
      split_ifs with hd
      · positivity
      · obtain ⟨z, hzZ, hzB⟩ := Finset.not_disjoint_iff.1 hd
        have h1 : (1 : ℝ) ≤ Z.card := by exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
        have h0 : Real.exp (-μ * Metric.infDist z (B : Set L)) = 1 := by
          rw [Metric.infDist_zero_of_mem (Finset.mem_coe.2 hzB)]; simp
        have hle := exp_neg_mul_infDist_le_of_mem (B := B) hμ hx hzZ
        rw [h0] at hle
        exact (hle.trans (le_mul_of_one_le_left (by positivity) h1)).trans_eq (by ring)

private theorem integral_pow_div_factorial_mul (c r : ℝ) (k : ℕ) :
    c * ∫ u in (0 : ℝ)..r, (c * u) ^ k / (k.factorial : ℝ) =
      (c * r) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have heq : (fun u : ℝ => (c * u) ^ k / (k.factorial : ℝ)) =
      fun u => (c ^ k / (k.factorial : ℝ)) * u ^ k := by ext u; rw [mul_pow]; ring
  rw [heq, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero, Nat.factorial_succ, Nat.cast_mul, mul_pow]
  field_simp; push_cast; ring

private theorem sum_Icc_one_succ_eval (c r : ℝ) (N : ℕ) :
    c * ∫ u in (0 : ℝ)..r, (1 + ∑ k ∈ Finset.Icc 1 N, (c * u) ^ k / (k.factorial : ℝ)) =
      ∑ k ∈ Finset.Icc 1 (N + 1), (c * r) ^ k / (k.factorial : ℝ) := by
  have hcont (k : ℕ) : Continuous fun u : ℝ => (c * u) ^ k / (k.factorial : ℝ) := by fun_prop
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_finsetSum _ fun k _ => hcont k).intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    intervalIntegral.integral_finsetSum fun k _ => (hcont k).intervalIntegrable _ _,
    mul_add, Finset.mul_sum]
  have hIcc : Finset.Icc 1 (N + 1) = insert 1 ((Finset.Icc 1 N).image (· + 1)) := by
    rw [Finset.image_add_right_Icc, Finset.insert_Icc_add_one_left_eq_Icc (Nat.le_add_left 1 N)]
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => by omega)]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  congr 1
  exact Finset.sum_congr rfl fun k _ => integral_pow_div_factorial_mul c r k

private theorem norm_commutatorCLM_step_pointwise (Φ : Interaction ℂ L S) {Λ X B : Finset L}
    (hX : X ⊆ Λ) {μ a M b u : ℝ} (hμ : 0 ≤ μ) (ha : Φ.weightedNorm Λ μ ≤ a)
    (hM : ∑ Z ∈ Λ.powerset, ‖Φ Z‖ ≤ M) (hb : 0 ≤ b) (hu : 0 ≤ u) (N : ℕ) :
    let F := Λ.powerset.attach.filter fun Z : Λ.powerset => ¬Disjoint Z.val X
    2 * ∑ Z ∈ F,
        ‖Φ Z‖ * (b * (if Disjoint Z.val B then (0 : ℝ) else 1) +
          b * (∑ z ∈ Z.val, Real.exp (-μ * Metric.infDist z (B : Set L))) *
            (∑ k ∈ Finset.Icc 1 N, (2 * a * u) ^ k / (k.factorial : ℝ)) +
          b * (2 * M * u) ^ N / (N.factorial : ℝ)) ≤
      b * (∑ x ∈ X, Real.exp (-μ * Metric.infDist x (B : Set L))) *
          (2 * a * (1 + ∑ k ∈ Finset.Icc 1 N, (2 * a * u) ^ k / (k.factorial : ℝ))) +
        b * (2 * M) * (2 * M * u) ^ N / (N.factorial : ℝ) := by
  intro F
  have ha0 : 0 ≤ a := (Φ.weightedNorm_nonneg Λ μ).trans ha
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hM
  have hI1 : ∑ Z ∈ F, ‖Φ Z‖ * (if Disjoint Z.val B then (0 : ℝ) else 1) ≤
      a * ∑ x ∈ X, Real.exp (-μ * Metric.infDist x (B : Set L)) := by
    let f₁ (Z : Finset L) : ℝ := ‖Φ Z‖ * (if Disjoint Z B then 0 else 1)
    change ∑ Z ∈ Λ.powerset.attach.filter (fun Z => ¬Disjoint Z.val X), f₁ Z.val ≤ _
    rw [Finset.sum_filter,
      Finset.sum_attach Λ.powerset (fun Z => if ¬Disjoint Z X then f₁ Z else 0),
      ← Finset.sum_filter]
    exact indicator_step_le Φ hμ ha hX
  have hI2 : ∑ Z ∈ F, ‖Φ Z‖ * (∑ z ∈ Z.val, Real.exp (-μ * Metric.infDist z (B : Set L))) ≤
      a * ∑ x ∈ X, Real.exp (-μ * Metric.infDist x (B : Set L)) := by
    let f₂ (Z : Finset L) : ℝ := ‖Φ Z‖ * (∑ z ∈ Z, Real.exp (-μ * Metric.infDist z (B : Set L)))
    change ∑ Z ∈ Λ.powerset.attach.filter (fun Z => ¬Disjoint Z.val X), f₂ Z.val ≤ _
    rw [Finset.sum_filter,
      Finset.sum_attach Λ.powerset (fun Z => if ¬Disjoint Z X then f₂ Z else 0),
      ← Finset.sum_filter]
    exact sum_exp_step_le Φ hμ ha hX
  have hF3 : ∑ Z ∈ F, ‖Φ Z‖ ≤ M :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => norm_nonneg _).trans ((Finset.sum_attach _ _).trans_le hM)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (2 * a * u) ^ k / (k.factorial : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  set P := ∑ k ∈ Finset.Icc 1 N, (2 * a * u) ^ k / (k.factorial : ℝ)
  set I1 := ∑ Z ∈ F, ‖Φ Z‖ * (if Disjoint Z.val B then (0 : ℝ) else 1)
  set I2 := ∑ Z ∈ F, ‖Φ Z‖ * (∑ z ∈ Z.val, Real.exp (-μ * Metric.infDist z (B : Set L)))
  set S3 := ∑ Z ∈ F, ‖Φ Z‖
  have hsplit : ∑ Z ∈ F,
        ‖Φ Z‖ * (b * (if Disjoint Z.val B then (0 : ℝ) else 1) +
          b * (∑ z ∈ Z.val, Real.exp (-μ * Metric.infDist z (B : Set L))) * P +
          b * (2 * M * u) ^ N / (N.factorial : ℝ)) =
      b * I1 + b * P * I2 + (b * (2 * M * u) ^ N / (N.factorial : ℝ)) * S3 := by
    simp only [I1, I2, S3, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit]
  set S_X := ∑ x ∈ X, Real.exp (-μ * Metric.infDist x (B : Set L))
  have hI1' : b * I1 ≤ b * (a * S_X) := mul_le_mul_of_nonneg_left hI1 hb
  have hI2' : b * P * I2 ≤ b * P * (a * S_X) :=
    mul_le_mul_of_nonneg_left hI2 (mul_nonneg hb hsum_nn)
  have hS3' : (b * (2 * M * u) ^ N / (N.factorial : ℝ)) * S3 ≤
      (b * (2 * M * u) ^ N / (N.factorial : ℝ)) * M :=
    mul_le_mul_of_nonneg_left hF3 (by positivity)
  calc
    2 * (b * I1 + b * P * I2 + b * (2 * M * u) ^ N / (N.factorial : ℝ) * S3)
        ≤ 2 * (b * (a * S_X) + b * P * (a * S_X) +
            b * (2 * M * u) ^ N / (N.factorial : ℝ) * M) := by linarith
    _ = b * S_X * (2 * a * (1 + P)) + b * (2 * M) * (2 * M * u) ^ N / (N.factorial : ℝ) := by ring

private theorem norm_commutatorCLM_partial_step_eval (b S_X a M r : ℝ) (N : ℕ) :
    ∫ u in (0 : ℝ)..r,
        (b * S_X * (2 * a * (1 + ∑ k ∈ Finset.Icc 1 N, (2 * a * u) ^ k / (k.factorial : ℝ))) +
          b * (2 * M) * (2 * M * u) ^ N / (N.factorial : ℝ)) =
      b * S_X * (∑ k ∈ Finset.Icc 1 (N + 1), (2 * a * r) ^ k / (k.factorial : ℝ)) +
        b * (2 * M * r) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  have hc1 : Continuous fun u : ℝ =>
      b * S_X * (2 * a * (1 + ∑ k ∈ Finset.Icc 1 N, (2 * a * u) ^ k / (k.factorial : ℝ))) :=
    ((continuous_const.add (continuous_finsetSum _ fun _ _ => by fun_prop)).const_mul _).const_mul _
  have hc2 : Continuous fun u : ℝ => b * (2 * M) * (2 * M * u) ^ N / (N.factorial : ℝ) := by
    fun_prop
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    sum_Icc_one_succ_eval (2 * a) r N,
    show (fun u : ℝ => b * (2 * M) * (2 * M * u) ^ N / (N.factorial : ℝ)) =
      fun u => b * ((2 * M) * ((2 * M * u) ^ N / (N.factorial : ℝ))) by ext u; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow_div_factorial_mul (2 * M) r N]
  ring

private theorem norm_commutatorCLM_step_integral_le {Φ : ℝ → Interaction ℂ L S} {Λ B X : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z)
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ)
    {μ a t M r : ℝ} (hμ : 0 ≤ μ)
    (ha : ∀ u ∈ Set.Icc (0 : ℝ) t, (Φ u).weightedNorm Λ μ ≤ a)
    (hM : ∀ u ∈ Set.Icc (0 : ℝ) t, ∑ Z ∈ Λ.powerset, ‖Φ u Z‖ ≤ M) (N : ℕ)
    (ih : ∀ {Z : Finset L} (hZ : Z ⊆ Λ) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) t),
      ‖commutatorCLM Φ Λ hB O_B hZ u‖ ≤
        ‖commutatorCLM Φ Λ hB O_B hZ 0‖ +
          2 * ‖O_B‖ * (∑ x ∈ Z, Real.exp (-μ * Metric.infDist x (B : Set L))) *
            (∑ k ∈ Finset.Icc 1 N, (2 * a * u) ^ k / (k.factorial : ℝ)) +
          2 * ‖O_B‖ * (2 * M * u) ^ N / (N.factorial : ℝ))
    (hr : r ∈ Set.Icc (0 : ℝ) t) :
    2 * ∑ Z ∈ overlapFilter Λ X, ∫ u in (0 : ℝ)..r,
        ‖Φ u Z‖ * ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) u‖ ≤
      ∫ u in (0 : ℝ)..r,
        (2 * ‖O_B‖ * (∑ x ∈ X, Real.exp (-μ * Metric.infDist x (B : Set L))) *
          (2 * a * (1 + ∑ k ∈ Finset.Icc 1 N, (2 * a * u) ^ k / (k.factorial : ℝ))) +
        2 * ‖O_B‖ * (2 * M) * (2 * M * u) ^ N / (N.factorial : ℝ)) := by
  let F := overlapFilter Λ X
  have hΦ := continuous_localHamiltonian hΦterm
  let gZ (Z : Λ.powerset) (u : ℝ) :=
    ‖Φ u Z‖ * (2 * ‖O_B‖ * (if Disjoint Z.val B then (0 : ℝ) else 1) +
      2 * ‖O_B‖ * (∑ z ∈ Z.val, Real.exp (-μ * Metric.infDist z (B : Set L))) *
        (∑ k ∈ Finset.Icc 1 N, (2 * a * u) ^ k / (k.factorial : ℝ)) +
      2 * ‖O_B‖ * (2 * M * u) ^ N / (N.factorial : ℝ))
  have hpoly : Continuous fun u : ℝ => ∑ k ∈ Finset.Icc 1 N, (2 * a * u) ^ k / (k.factorial : ℝ) :=
    continuous_finsetSum _ fun _ _ => by fun_prop
  have hgZ_cont (Z : Λ.powerset) : Continuous (gZ Z) :=
    (hΦterm Z.val Z.property).norm.mul (by fun_prop)
  have hterm_le (Z : Λ.powerset) :
      ∫ u in (0 : ℝ)..r,
        ‖Φ u Z‖ * ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) u‖ ≤
      ∫ u in (0 : ℝ)..r, gZ Z u :=
    intervalIntegral.integral_mono_on hr.1
      (((hΦterm Z.val Z.property).norm.mul
        (continuous_norm_commutatorCLM hΦ hB O_B _)).intervalIntegrable _ _)
      ((hgZ_cont Z).intervalIntegrable _ _) fun u hu =>
      mul_le_mul_of_nonneg_left ((ih (Finset.mem_powerset.1 Z.property)
        ⟨hu.1, hu.2.trans hr.2⟩).trans (by
          have h0 : ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) 0‖ ≤
              2 * ‖O_B‖ * (if Disjoint Z.val B then (0 : ℝ) else 1) := by
            by_cases hd : Disjoint Z.val B
            · simp [hd, norm_commutatorCLM_zero_eq_zero Φ Λ hB O_B _ hd]
            · simp [hd, norm_commutatorCLM_le hΦ hB O_B _ 0]
          linarith)) (norm_nonneg _)
  calc
    _ ≤ 2 * ∑ Z ∈ F, ∫ u in (0 : ℝ)..r, gZ Z u :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Z _ => hterm_le Z) (by positivity)
    _ = ∫ u in (0 : ℝ)..r, 2 * ∑ Z ∈ F, gZ Z u := by
      rw [← intervalIntegral.integral_finsetSum fun Z _ => (hgZ_cont Z).intervalIntegrable _ _,
        ← intervalIntegral.integral_const_mul]
    _ ≤ _ := intervalIntegral.integral_mono_on hr.1
      (((continuous_finsetSum _ fun Z _ => hgZ_cont Z).const_mul 2).intervalIntegrable _ _)
      (((continuous_const.add hpoly |>.const_mul (2 * a) |>.const_mul _).add
        (by fun_prop)).intervalIntegrable _ _) fun u hu =>
        norm_commutatorCLM_step_pointwise (Φ u) hX hμ (ha u ⟨hu.1, hu.2.trans hr.2⟩)
          (hM u ⟨hu.1, hu.2.trans hr.2⟩) (by positivity) hu.1 N

private theorem norm_commutatorCLM_partial_le {Φ : ℝ → Interaction ℂ L S} {Λ B : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z)
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ)
    {μ a t M : ℝ} (hμ : 0 ≤ μ) (_ht : 0 ≤ t)
    (ha : ∀ r ∈ Set.Icc (0 : ℝ) t, (Φ r).weightedNorm Λ μ ≤ a)
    (hM : ∀ r ∈ Set.Icc (0 : ℝ) t, ∑ Z ∈ Λ.powerset, ‖Φ r Z‖ ≤ M) (N : ℕ) :
    ∀ {X : Finset L} (hX : X ⊆ Λ) {r : ℝ} (_hr : r ∈ Set.Icc (0 : ℝ) t),
      ‖commutatorCLM Φ Λ hB O_B hX r‖ ≤
        ‖commutatorCLM Φ Λ hB O_B hX 0‖ +
          2 * ‖O_B‖ * (∑ x ∈ X, Real.exp (-μ * Metric.infDist x (B : Set L))) *
            (∑ k ∈ Finset.Icc 1 N, (2 * a * r) ^ k / (k.factorial : ℝ)) +
          2 * ‖O_B‖ * (2 * M * r) ^ N / (N.factorial : ℝ) := by
  have hΦ := continuous_localHamiltonian hΦterm
  induction N with
  | zero =>
    intro X hX r _
    simp only [Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty, mul_zero, add_zero,
      pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact (norm_commutatorCLM_le hΦ hB O_B hX r).trans (le_add_of_nonneg_left (norm_nonneg _))
  | succ N ih =>
    intro X hX r hr
    linarith [norm_commutatorCLM_integral_le hΦterm hB O_B hX hr.1,
      norm_commutatorCLM_step_integral_le hΦterm hB O_B hX hμ ha hM N ih hr,
      norm_commutatorCLM_partial_step_eval (2 * ‖O_B‖)
        (∑ x ∈ X, Real.exp (-μ * Metric.infDist x (B : Set L))) a M r N]

private theorem tendsto_sum_Icc_one_pow_div_factorial (x : ℝ) :
    Filter.Tendsto (fun N => ∑ k ∈ Finset.Icc 1 N, x ^ k / (k.factorial : ℝ))
      Filter.atTop (nhds (Real.exp x - 1)) := by
  have h := (expSeries_div_hasSum_exp x).tendsto_sum_nat
  have heq : (fun N => ∑ k ∈ Finset.Icc 1 N, x ^ k / (k.factorial : ℝ)) =
      fun N => (∑ k ∈ Finset.range (N + 1), x ^ k / (k.factorial : ℝ)) - 1 := by
    ext N
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (Nat.le_add_left 1 N)]
    simp
  rw [heq]
  simpa [Real.exp_eq_exp_ℝ] using (h.comp (Filter.tendsto_add_atTop_nat 1)).sub_const 1

private theorem norm_commutatorCLM_le_sum_of_nonneg {Φ : ℝ → Interaction ℂ L S} {Λ B : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z)
    {A : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hd : Disjoint A B)
    (O_B : Matrix (B → S) (B → S) ℂ)
    {μ a t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (ha : ∀ r ∈ Set.Icc (0 : ℝ) t, (Φ r).weightedNorm Λ μ ≤ a) :
    ‖commutatorCLM Φ Λ hB O_B hA t‖ ≤
      2 * ‖O_B‖ * (∑ x ∈ A, Real.exp (-μ * Metric.infDist x (B : Set L))) *
        (Real.exp (2 * a * t) - 1) := by
  have hsum_cont := continuous_finsetSum Λ.powerset fun Z hZ => (hΦterm Z hZ).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsum_cont.continuousOn
  have hM' : ∀ r ∈ Set.Icc (0 : ℝ) t, ∑ Z ∈ Λ.powerset, ‖Φ r Z‖ ≤ M := fun r hr => by
    have := hM r hr
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at this
  have hboundN (N : ℕ) : ‖commutatorCLM Φ Λ hB O_B hA t‖ ≤
      2 * ‖O_B‖ * (∑ x ∈ A, Real.exp (-μ * Metric.infDist x (B : Set L))) *
        (∑ k ∈ Finset.Icc 1 N, (2 * a * t) ^ k / (k.factorial : ℝ)) +
      2 * ‖O_B‖ * ((2 * M * t) ^ N / (N.factorial : ℝ)) := by
    have h := norm_commutatorCLM_partial_le hΦterm hB O_B hμ ht ha hM' N hA ⟨ht, le_rfl⟩
    rw [norm_commutatorCLM_zero_eq_zero Φ Λ hB O_B hA hd, zero_add] at h
    simpa [mul_div_assoc] using h
  have htend : Filter.Tendsto (fun N =>
      2 * ‖O_B‖ * (∑ x ∈ A, Real.exp (-μ * Metric.infDist x (B : Set L))) *
        (∑ k ∈ Finset.Icc 1 N, (2 * a * t) ^ k / (k.factorial : ℝ)) +
      2 * ‖O_B‖ * ((2 * M * t) ^ N / (N.factorial : ℝ)))
      Filter.atTop (nhds (2 * ‖O_B‖ * (∑ x ∈ A, Real.exp (-μ * Metric.infDist x (B : Set L))) *
        (Real.exp (2 * a * t) - 1))) := by
    simpa using ((tendsto_sum_Icc_one_pow_div_factorial (2 * a * t)).const_mul _).add
      (((Real.summable_pow_div_factorial (2 * M * t)).tendsto_atTop_zero).const_mul _)
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hboundN)

/-- **Finite-volume Lieb–Robinson bound (site-sum form).** Let `Φ : ℝ → Interaction ℂ L S` have
continuous terms on `Λ` and satisfy `N_μ(Φ r) ≤ a` for all `r` between `s` and `t`, with `μ ≥ 0`.
For disjoint regions `A, B ⊆ Λ` and observables `O_A ∈ A_A`, `O_B ∈ A_B`,
`‖[τ_{s,t}(ι_A O_A), ι_B O_B]‖ ≤ 2 ‖O_A‖ ‖O_B‖ (∑_{x ∈ A} exp(-μ d(x, B))) (exp(2a |t - s|) - 1)`. -/
theorem norm_commutator_timeEvolution_le_sum {Φ : ℝ → Interaction ℂ L S} {Λ A B : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z)
    (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hd : Disjoint A B)
    (O_A : Matrix (A → S) (A → S) ℂ) (O_B : Matrix (B → S) (B → S) ℂ)
    {μ a s t : ℝ} (hμ : 0 ≤ μ)
    (ha : ∀ r ∈ Set.uIcc s t, (Φ r).weightedNorm Λ μ ≤ a) :
    ‖timeEvolution Φ Λ s t (inclusion hA O_A) * inclusion hB O_B -
      inclusion hB O_B * timeEvolution Φ Λ s t (inclusion hA O_A)‖ ≤
      2 * ‖O_A‖ * ‖O_B‖ * (∑ x ∈ A, Real.exp (-μ * Metric.infDist x (B : Set L))) *
        (Real.exp (2 * a * |t - s|) - 1) := by
  have hΦ := continuous_localHamiltonian hΦterm
  have haux (Ψ : ℝ → Interaction ℂ L S) (u : ℝ)
      (hΨ : ∀ Z ∈ Λ.powerset, Continuous fun r => Ψ r Z) (hu : 0 ≤ u)
      (haΨ : ∀ r ∈ Set.Icc (0 : ℝ) u, (Ψ r).weightedNorm Λ μ ≤ a) :
      ‖timeEvolution Ψ Λ 0 u (inclusion hA O_A) * inclusion hB O_B -
        inclusion hB O_B * timeEvolution Ψ Λ 0 u (inclusion hA O_A)‖ ≤
      2 * ‖O_A‖ * ‖O_B‖ * (∑ x ∈ A, Real.exp (-μ * Metric.infDist x (B : Set L))) *
        (Real.exp (2 * a * u) - 1) := by
    have hclm := norm_commutatorCLM_le_sum_of_nonneg hΨ hA hB hd O_B hμ hu haΨ
    have happ := ContinuousLinearMap.le_opNorm (commutatorCLM Ψ Λ hB O_B hA u) O_A
    rw [commutatorCLM_apply] at happ
    exact happ.trans ((mul_le_mul_of_nonneg_right hclm (norm_nonneg O_A)).trans_eq (by ring))
  rw [timeEvolution_shift]
  rcases le_total 0 (t - s) with hpos | hneg
  · rw [abs_of_nonneg hpos]
    exact haux (fun r => Φ (s + r)) (t - s)
      (fun Z hZ => (hΦterm Z hZ).comp (continuous_const_add s)) hpos fun r hr =>
      ha (s + r) (by
        rw [Set.uIcc_of_le (by linarith : s ≤ t)]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  · rw [abs_of_nonpos hneg,
      ← timeEvolution_neg_comp_neg (hΦ.comp (continuous_const_add s)) (t - s)]
    exact haux (fun r => -(Φ (s + -r))) (-(t - s))
      (fun Z hZ => ((hΦterm Z hZ).comp ((continuous_const_add s).comp continuous_neg)).neg)
      (by linarith) fun r hr => by
        rw [weightedNorm_neg]
        exact ha (s + -r) (by
          rw [Set.uIcc_of_ge (by linarith : t ≤ s)]
          exact ⟨by linarith [hr.2], by linarith [hr.1]⟩)

/-- **Finite-volume Lieb–Robinson bound (with `exp(2a |t - s|) - 1`).** If `d ≤ dist x y` for all
`x ∈ A` and `y ∈ B`, then
`‖[τ_{s,t}(ι_A O_A), ι_B O_B]‖ ≤ 2 |A| ‖O_A‖ ‖O_B‖ exp(-μ d) (exp(2a |t - s|) - 1)`. -/
theorem norm_commutator_timeEvolution_le_exp_sub_one {Φ : ℝ → Interaction ℂ L S}
    {Λ A B : Finset L} (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z)
    (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hd : Disjoint A B)
    (O_A : Matrix (A → S) (A → S) ℂ) (O_B : Matrix (B → S) (B → S) ℂ)
    {μ a s t d : ℝ} (hμ : 0 ≤ μ)
    (ha : ∀ r ∈ Set.uIcc s t, (Φ r).weightedNorm Λ μ ≤ a)
    (hdist : ∀ x ∈ A, ∀ y ∈ B, d ≤ dist x y) :
    ‖timeEvolution Φ Λ s t (inclusion hA O_A) * inclusion hB O_B -
      inclusion hB O_B * timeEvolution Φ Λ s t (inclusion hA O_A)‖ ≤
      2 * A.card * ‖O_A‖ * ‖O_B‖ * Real.exp (-μ * d) * (Real.exp (2 * a * |t - s|) - 1) := by
  have ha0 : 0 ≤ a := ((Φ s).weightedNorm_nonneg Λ μ).trans (ha s Set.left_mem_uIcc)
  have hexp0 : 0 ≤ Real.exp (2 * a * |t - s|) - 1 := by
    linarith [Real.one_le_exp (show 0 ≤ 2 * a * |t - s| by positivity)]
  by_cases hBe : B.Nonempty
  · have hsum : ∑ x ∈ A, Real.exp (-μ * Metric.infDist x (B : Set L)) ≤
        A.card * Real.exp (-μ * d) :=
      (Finset.sum_le_sum (g := fun _ => Real.exp (-μ * d)) fun x hx => Real.exp_le_exp.2 <| by
        have hle := (Metric.le_infDist hBe.to_set).2 fun y hy => hdist x hx y (Finset.mem_coe.1 hy)
        have hmul : μ * d ≤ μ * Metric.infDist x (B : Set L) := mul_le_mul_of_nonneg_left hle hμ
        linarith).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    refine (norm_commutator_timeEvolution_le_sum hΦterm hA hB hd O_A O_B hμ ha).trans ?_
    exact (by gcongr : 2 * ‖O_A‖ * ‖O_B‖ * (∑ x ∈ A, Real.exp (-μ * Metric.infDist x (B : Set L))) *
        (Real.exp (2 * a * |t - s|) - 1) ≤ 2 * ‖O_A‖ * ‖O_B‖ * (A.card * Real.exp (-μ * d)) *
        (Real.exp (2 * a * |t - s|) - 1)).trans_eq (by ring)
  · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.1 hBe
    subst hB0
    have hcomm : Commute (timeEvolution Φ Λ s t (inclusion hA O_A)) (inclusion hB O_B) := by
      simpa using commute_inclusion_inclusion (subset_refl Λ) hB (Finset.disjoint_empty_right Λ)
        (timeEvolution Φ Λ s t (inclusion hA O_A)) O_B
    rw [sub_eq_zero.2 hcomm.eq, norm_zero]; positivity

/-- **Finite-volume Lieb–Robinson bound.** With `C_LR = 2` and velocity `v_LR = 2a / μ` (`μ > 0`),
`‖[τ_{s,t}(ι_A O_A), ι_B O_B]‖ ≤ 2 |A| ‖O_A‖ ‖O_B‖ exp(-μ (d - (2a / μ) |t - s|))`. -/
theorem norm_commutator_timeEvolution_le {Φ : ℝ → Interaction ℂ L S} {Λ A B : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z)
    (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hd : Disjoint A B)
    (O_A : Matrix (A → S) (A → S) ℂ) (O_B : Matrix (B → S) (B → S) ℂ)
    {μ a s t d : ℝ} (hμ : 0 < μ)
    (ha : ∀ r ∈ Set.uIcc s t, (Φ r).weightedNorm Λ μ ≤ a)
    (hdist : ∀ x ∈ A, ∀ y ∈ B, d ≤ dist x y) :
    ‖timeEvolution Φ Λ s t (inclusion hA O_A) * inclusion hB O_B -
      inclusion hB O_B * timeEvolution Φ Λ s t (inclusion hA O_A)‖ ≤
      2 * A.card * ‖O_A‖ * ‖O_B‖ * Real.exp (-μ * (d - (2 * a / μ) * |t - s|)) := by
  refine (norm_commutator_timeEvolution_le_exp_sub_one hΦterm hA hB hd O_A O_B hμ.le ha
    hdist).trans ?_
  have hexp : Real.exp (-μ * d) * (Real.exp (2 * a * |t - s|) - 1) ≤
      Real.exp (-μ * (d - (2 * a / μ) * |t - s|)) :=
    (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Real.exp_pos _).le).trans_eq <| by
      rw [← Real.exp_add]; congr 1; field_simp [hμ.ne']; ring
  exact (show _ = 2 * A.card * ‖O_A‖ * ‖O_B‖ *
      (Real.exp (-μ * d) * (Real.exp (2 * a * |t - s|) - 1)) by ring).trans_le
    (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Time-independent Lieb–Robinson bound (site-sum form) for `Φ.localDynamics`. -/
theorem norm_commutator_localDynamics_le_sum (Φ : Interaction ℂ L S) {Λ A B : Finset L}
    (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hd : Disjoint A B)
    (O_A : Matrix (A → S) (A → S) ℂ) (O_B : Matrix (B → S) (B → S) ℂ)
    {μ a : ℝ} (hμ : 0 ≤ μ) (ha : Φ.weightedNorm Λ μ ≤ a) (t : ℝ) :
    ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hA O_A) * inclusion hB O_B -
      inclusion hB O_B * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hA O_A)‖ ≤
      2 * ‖O_A‖ * ‖O_B‖ * (∑ x ∈ A, Real.exp (-μ * Metric.infDist x (B : Set L))) *
        (Real.exp (2 * a * |t|) - 1) := by
  simpa [timeEvolution_zero_const] using
    norm_commutator_timeEvolution_le_sum (Φ := fun _ => Φ) (fun _ _ => continuous_const)
      hA hB hd O_A O_B hμ (s := 0) (t := t) (fun _ _ => ha)

/-- Time-independent Lieb–Robinson bound (with `exp(2a |t|) - 1`) for `Φ.localDynamics`. -/
theorem norm_commutator_localDynamics_le_exp_sub_one (Φ : Interaction ℂ L S) {Λ A B : Finset L}
    (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hd : Disjoint A B)
    (O_A : Matrix (A → S) (A → S) ℂ) (O_B : Matrix (B → S) (B → S) ℂ)
    {μ a d : ℝ} (hμ : 0 ≤ μ) (ha : Φ.weightedNorm Λ μ ≤ a)
    (hdist : ∀ x ∈ A, ∀ y ∈ B, d ≤ dist x y) (t : ℝ) :
    ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hA O_A) * inclusion hB O_B -
      inclusion hB O_B * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hA O_A)‖ ≤
      2 * A.card * ‖O_A‖ * ‖O_B‖ * Real.exp (-μ * d) * (Real.exp (2 * a * |t|) - 1) := by
  simpa [timeEvolution_zero_const] using
    norm_commutator_timeEvolution_le_exp_sub_one (Φ := fun _ => Φ) (fun _ _ => continuous_const)
      hA hB hd O_A O_B hμ (s := 0) (t := t) (fun _ _ => ha) hdist

/-- Time-independent Lieb–Robinson bound with `C_LR = 2` and `v_LR = 2a / μ` for
`Φ.localDynamics`. -/
theorem norm_commutator_localDynamics_le (Φ : Interaction ℂ L S) {Λ A B : Finset L}
    (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hd : Disjoint A B)
    (O_A : Matrix (A → S) (A → S) ℂ) (O_B : Matrix (B → S) (B → S) ℂ)
    {μ a d : ℝ} (hμ : 0 < μ) (ha : Φ.weightedNorm Λ μ ≤ a)
    (hdist : ∀ x ∈ A, ∀ y ∈ B, d ≤ dist x y) (t : ℝ) :
    ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hA O_A) * inclusion hB O_B -
      inclusion hB O_B * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hA O_A)‖ ≤
      2 * A.card * ‖O_A‖ * ‖O_B‖ * Real.exp (-μ * (d - (2 * a / μ) * |t|)) := by
  simpa [timeEvolution_zero_const] using
    norm_commutator_timeEvolution_le (Φ := fun _ => Φ) (fun _ _ => continuous_const)
      hA hB hd O_A O_B hμ (s := 0) (t := t) (fun _ _ => ha) hdist

/-- **Localization of time-evolved observables.** Approximating `τ_{s,t}(ι_A O_A)` in a larger
region `C` (`A ⊆ C ⊆ Λ`) by its conditional expectation incurs an error controlled by the
Lieb–Robinson bound at the distance `d` from `A` to `Λ \ C`. -/
theorem norm_timeEvolution_sub_inclusion_expectation_le {Φ : ℝ → Interaction ℂ L S}
    {Λ A C : Finset L} (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z)
    (hAC : A ⊆ C) (hC : C ⊆ Λ) (O_A : Matrix (A → S) (A → S) ℂ)
    {μ a s t d : ℝ} (hμ : 0 ≤ μ)
    (ha : ∀ r ∈ Set.uIcc s t, (Φ r).weightedNorm Λ μ ≤ a)
    (hdist : ∀ x ∈ A, ∀ y ∈ Λ \ C, d ≤ dist x y) :
    ‖timeEvolution Φ Λ s t (inclusion (hAC.trans hC) O_A) -
      inclusion hC (expectation hC (timeEvolution Φ Λ s t (inclusion (hAC.trans hC) O_A)))‖ ≤
      2 * A.card * ‖O_A‖ * Real.exp (-μ * d) * (Real.exp (2 * a * |t - s|) - 1) := by
  refine norm_sub_inclusion_expectation_le hC _ fun U => ?_
  have hd : Disjoint A (Λ \ C) :=
    Finset.disjoint_left.2 fun x hxA hx => (Finset.mem_sdiff.1 hx).2 (hAC hxA)
  have hU : ‖(U : Matrix (↥(Λ \ C) → S) (↥(Λ \ C) → S) ℂ)‖ ≤ 1 :=
    CStarRing.norm_coe_unitary_le_one U
  have ha0 : 0 ≤ a := ((Φ s).weightedNorm_nonneg Λ μ).trans (ha s Set.left_mem_uIcc)
  have hexp0 : 0 ≤ Real.exp (2 * a * |t - s|) - 1 := by
    linarith [Real.one_le_exp (show 0 ≤ 2 * a * |t - s| by positivity)]
  refine (norm_commutator_timeEvolution_le_exp_sub_one hΦterm (hAC.trans hC) Finset.sdiff_subset
    hd O_A (U : Matrix (↥(Λ \ C) → S) (↥(Λ \ C) → S) ℂ) hμ ha hdist).trans ?_
  exact (by gcongr : 2 * A.card * ‖O_A‖ * ‖(U : Matrix (↥(Λ \ C) → S) (↥(Λ \ C) → S) ℂ)‖ *
      Real.exp (-μ * d) * (Real.exp (2 * a * |t - s|) - 1) ≤
      2 * A.card * ‖O_A‖ * 1 * Real.exp (-μ * d) * (Real.exp (2 * a * |t - s|) - 1)).trans_eq
    (by ring)

/-- Time-independent localization bound for `Φ.localDynamics`. -/
theorem norm_localDynamics_sub_inclusion_expectation_le (Φ : Interaction ℂ L S)
    {Λ A C : Finset L} (hAC : A ⊆ C) (hC : C ⊆ Λ) (O_A : Matrix (A → S) (A → S) ℂ)
    {μ a d : ℝ} (hμ : 0 ≤ μ) (ha : Φ.weightedNorm Λ μ ≤ a)
    (hdist : ∀ x ∈ A, ∀ y ∈ Λ \ C, d ≤ dist x y) (t : ℝ) :
    ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion (hAC.trans hC) O_A) -
      inclusion hC (expectation hC
        (Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion (hAC.trans hC) O_A)))‖ ≤
      2 * A.card * ‖O_A‖ * Real.exp (-μ * d) * (Real.exp (2 * a * |t|) - 1) := by
  simpa [timeEvolution_zero_const] using
    norm_timeEvolution_sub_inclusion_expectation_le (Φ := fun _ => Φ) (fun _ _ => continuous_const)
      hAC hC O_A hμ (s := 0) (t := t) (fun _ _ => ha) hdist

end LiebRobinson

end TauCeti.QuantumSpin.Interaction
