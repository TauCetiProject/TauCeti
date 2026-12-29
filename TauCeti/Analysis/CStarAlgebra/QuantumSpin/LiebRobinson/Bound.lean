/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LiebRobinson.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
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

private theorem jacobi_commutator_alg {A : Type*} [Ring A] (a b c : A) :
    (a * b - b * a) * c - c * (a * b - b * a) =
      a * (b * c - c * b) - (b * c - c * b) * a -
        (b * (a * c - c * a) - (a * c - c * a) * b) := by
  noncomm_ring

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

private theorem conj_sub_conj_alg {A : Type*} [Ring A] (u₁ u₂ v₁ v₂ y : A) :
    u₁ * y * v₁ - u₂ * y * v₂ = (u₁ - u₂) * y * v₁ + u₂ * y * (v₁ - v₂) := by
  noncomm_ring

private theorem norm_commutator_le_two_mul {A : Type*} [SeminormedRing A] (a b : A) :
    ‖a * b - b * a‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  linarith [norm_sub_le (a * b) (b * a), norm_mul_le a b, norm_mul_le b a]

private theorem sum_attach_filter_eq {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    ∑ x ∈ s.attach.filter (fun x => p x.val), f x.val = ∑ x ∈ s.filter p, f x := by
  rw [← Finset.sum_attach (s.filter p) f]
  refine Finset.sum_bij
    (fun x hx => ⟨x.val, Finset.mem_filter.2 ⟨x.property, (Finset.mem_filter.1 hx).2⟩⟩)
    (fun _ _ => Finset.mem_attach _ _)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun y : s.filter p => y.val) h))
    (fun x _ => ⟨⟨x.val, (Finset.mem_filter.1 x.property).1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_attach _ _, (Finset.mem_filter.1 x.property).2⟩, rfl⟩)
    (fun _ _ => rfl)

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

private theorem norm_timeEvolution_sub_le {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t₁ t₂ : ℝ)
    (Y : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖timeEvolution Φ Λ s t₁ Y - timeEvolution Φ Λ s t₂ Y‖ ≤
      2 * ‖timeEvolutionPropagator Φ Λ s t₁ - timeEvolutionPropagator Φ Λ s t₂‖ * ‖Y‖ := by
  set U₁ := timeEvolutionPropagator Φ Λ s t₁
  set U₂ := timeEvolutionPropagator Φ Λ s t₂
  have hU₁ := timeEvolutionPropagator_mem_unitary hΦ s t₁
  have hU₂ := timeEvolutionPropagator_mem_unitary hΦ s t₂
  rw [timeEvolution_def, timeEvolution_def, conj_sub_conj_alg U₁ᴴ U₂ᴴ U₁ U₂ Y, ← conjTranspose_sub]
  calc
    ‖(U₁ - U₂)ᴴ * Y * U₁ + U₂ᴴ * Y * (U₁ - U₂)‖
        ≤ ‖(U₁ - U₂)ᴴ * Y * U₁‖ + ‖U₂ᴴ * Y * (U₁ - U₂)‖ := norm_add_le _ _
    _ = ‖(U₁ - U₂)ᴴ * Y‖ + ‖Y * (U₁ - U₂)‖ := by
          rw [CStarRing.norm_mul_coe_unitary _ ⟨U₁, hU₁⟩, ← star_eq_conjTranspose U₂,
            Matrix.mul_assoc, CStarRing.norm_coe_unitary_mul ⟨star U₂, Unitary.star_mem hU₂⟩ _]
    _ ≤ ‖(U₁ - U₂)ᴴ‖ * ‖Y‖ + ‖Y‖ * ‖U₁ - U₂‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖U₁ - U₂‖ * ‖Y‖ := by rw [← star_eq_conjTranspose, norm_star]; ring

private def commutatorCLM (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ) (r : ℝ) :
    Matrix (X → S) (X → S) ℂ →L[ℂ] Matrix (Λ → S) (Λ → S) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun O_X =>
        timeEvolution Φ Λ 0 r (inclusion hX O_X) * inclusion hB O_B -
          inclusion hB O_B * timeEvolution Φ Λ 0 r (inclusion hX O_X)
      map_add' := fun _ _ => by simp only [map_add, timeEvolution_add, add_mul, mul_add]; abel
      map_smul' := fun _ _ => by
        simp only [map_smul, timeEvolution_smul, smul_mul_assoc, mul_smul_comm, RingHom.id_apply,
          smul_sub] }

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
  refine continuous_norm.comp (continuous_iff_continuousAt.2 fun r₀ => Metric.continuousAt_iff.2 ?_)
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := Metric.continuousAt_iff.1
    (continuous_timeEvolutionPropagator hΦ 0).continuousAt (ε / (4 * (‖O_B‖ + 1))) (by positivity)
  refine ⟨δ, hδ, fun r hr => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖commutatorCLM Φ Λ hB O_B hX r - commutatorCLM Φ Λ hB O_B hX r₀‖ ≤
      4 * ‖timeEvolutionPropagator Φ Λ 0 r - timeEvolutionPropagator Φ Λ 0 r₀‖ * ‖O_B‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun O_X => ?_
    set Δ := timeEvolution Φ Λ 0 r (inclusion hX O_X) - timeEvolution Φ Λ 0 r₀ (inclusion hX O_X)
    have hΔ := (norm_timeEvolution_sub_le hΦ 0 r r₀ (inclusion hX O_X)).trans
      (mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le _ O_X) (by positivity))
    have hOB : ‖inclusion hB O_B‖ ≤ ‖O_B‖ := NonUnitalStarAlgHom.norm_apply_le _ _
    have heq : (commutatorCLM Φ Λ hB O_B hX r - commutatorCLM Φ Λ hB O_B hX r₀) O_X =
        Δ * inclusion hB O_B - inclusion hB O_B * Δ := by
      change commutatorCLM Φ Λ hB O_B hX r O_X - commutatorCLM Φ Λ hB O_B hX r₀ O_X = _
      simp only [commutatorCLM_apply, Δ, sub_mul, mul_sub]; abel
    rw [heq]
    calc
      _ ≤ 2 * ‖Δ‖ * ‖inclusion hB O_B‖ := norm_commutator_le_two_mul _ _
      _ ≤ 2 * (2 * ‖timeEvolutionPropagator Φ Λ 0 r -
            timeEvolutionPropagator Φ Λ 0 r₀‖ * ‖O_X‖) * ‖O_B‖ := by gcongr
      _ = _ := by ring
  have hUr := hU hr; rw [dist_eq_norm] at hUr
  calc
    _ ≤ 4 * ‖timeEvolutionPropagator Φ Λ 0 r - timeEvolutionPropagator Φ Λ 0 r₀‖ *
          (‖O_B‖ + 1) := by nlinarith [norm_nonneg (timeEvolutionPropagator Φ Λ 0 r -
            timeEvolutionPropagator Φ Λ 0 r₀)]
    _ < 4 * (ε / (4 * (‖O_B‖ + 1))) * (‖O_B‖ + 1) := by nlinarith [show 0 < ‖O_B‖ + 1 by positivity]
    _ = ε := by field_simp [show ‖O_B‖ + 1 ≠ 0 by positivity]

private theorem hasDerivAt_commutatorCLM_apply {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ)
    (O_X : Matrix (X → S) (X → S) ℂ) (r : ℝ) :
    let F := Λ.powerset.attach.filter fun Z : Λ.powerset => ¬Disjoint Z.val X
    let K := ∑ Z ∈ F, timeEvolution Φ Λ 0 r (inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z))
    let g := commutatorCLM Φ Λ hB O_B hX r O_X
    HasDerivAt (fun u => commutatorCLM Φ Λ hB O_B hX u O_X)
      (Complex.I • (K * g - g * K) -
        Complex.I • ∑ Z ∈ F,
          (timeEvolution Φ Λ 0 r (inclusion hX O_X) *
            commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r (Φ r Z) -
          commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r (Φ r Z) *
            timeEvolution Φ Λ 0 r (inclusion hX O_X))) r := by
  intro F K g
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
      timeEvolution Φ Λ 0 r (∑ Z ∈ F,
          (inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z) * inclusion hX O_X -
            inclusion hX O_X * inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z))) =
      ∑ Z ∈ F, (timeEvolution Φ Λ 0 r (inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z)) *
            timeEvolution Φ Λ 0 r (inclusion hX O_X) -
          timeEvolution Φ Λ 0 r (inclusion hX O_X) *
            timeEvolution Φ Λ 0 r (inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z))) := by
    rw [timeEvolution_sum]
    exact Finset.sum_congr rfl fun Z _ => by
      rw [timeEvolution_sub, timeEvolution_mul hΦ, timeEvolution_mul hΦ]
  rw [hsum_eq, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_sub]
  congr 1
  simp only [K, g, commutatorCLM_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun Z _ => jacobi_commutator_alg _ _ _

private theorem isHermitian_sum_timeEvolution {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (F : Finset Λ.powerset) (r : ℝ) :
    (∑ Z ∈ F, timeEvolution Φ Λ 0 r
      (inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z))).IsHermitian := by
  rw [isHermitian_iff_isSelfAdjoint]
  refine isSelfAdjoint_sum _ fun Z _ => ?_
  rw [IsSelfAdjoint, star_eq_conjTranspose, timeEvolution_conjTranspose,
    ← star_eq_conjTranspose, (((Φ r).isHermitian Z.val).isSelfAdjoint.map _).star_eq]

private theorem norm_commutatorCLM_remainder_le {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ)
    (O_X : Matrix (X → S) (X → S) ℂ) (r : ℝ) :
    let F := Λ.powerset.attach.filter fun Z : Λ.powerset => ¬Disjoint Z.val X
    ‖-(Complex.I • ∑ Z ∈ F,
      (timeEvolution Φ Λ 0 r (inclusion hX O_X) *
        commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r (Φ r Z) -
      commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r (Φ r Z) *
        timeEvolution Φ Λ 0 r (inclusion hX O_X)))‖ ≤
      2 * (∑ Z ∈ F, ‖Φ r Z‖ *
        ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r‖) * ‖O_X‖ := by
  intro F
  simp only [norm_neg, norm_smul, Complex.norm_I, one_mul]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun Z : Λ.powerset => 2 * ‖O_X‖ * (‖Φ r Z‖ *
      ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r‖)) fun Z _ =>
    (norm_commutator_le_two_mul _ _).trans ?_).trans_eq
    (by rw [← Finset.mul_sum]; ring)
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
    let F := Λ.powerset.attach.filter fun Z : Λ.powerset => ¬Disjoint Z.val X
    Continuous fun r => -(Complex.I • ∑ Z ∈ F,
      (timeEvolution Φ Λ 0 r (inclusion hX O_X) *
        commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r (Φ r Z) -
      commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r (Φ r Z) *
        timeEvolution Φ Λ 0 r (inclusion hX O_X))) := by
  intro F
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
    let F := Λ.powerset.attach.filter fun Z : Λ.powerset => ¬Disjoint Z.val X
    Continuous fun u => Complex.I • ∑ Z ∈ F,
      timeEvolution Φ Λ 0 u (inclusion (Finset.mem_powerset.1 Z.property) (Φ u Z)) := by
  intro F
  have hUc := continuous_timeEvolutionPropagator (continuous_localHamiltonian hΦterm) 0
  exact (continuous_finsetSum _ fun Z _ => by
    simp_rw [timeEvolution_def]
    exact (hUc.star.mul ((continuous_inclusion _).comp
      (hΦterm Z.val Z.property))).mul hUc).const_smul
    Complex.I

private theorem hasDerivAt_integrating_factor {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ)
    (O_X : Matrix (X → S) (X → S) ℂ) (r : ℝ) :
    let F := Λ.powerset.attach.filter fun Z : Λ.powerset => ¬Disjoint Z.val X
    let K (u : ℝ) := ∑ Z ∈ F, timeEvolution Φ Λ 0 u
      (inclusion (Finset.mem_powerset.1 Z.property) (Φ u Z))
    let W (u : ℝ) := dysonSeriesLeft (fun v => Complex.I • K v) u
    let R (u : ℝ) := -(Complex.I • ∑ Z ∈ F,
      (timeEvolution Φ Λ 0 u (inclusion hX O_X) *
        commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) u (Φ u Z) -
      commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) u (Φ u Z) *
        timeEvolution Φ Λ 0 u (inclusion hX O_X)))
    HasDerivAt (fun u => (W u)ᴴ * commutatorCLM Φ Λ hB O_B hX u O_X * W u)
      ((W r)ᴴ * R r * W r) r := by
  intro F K W R
  have hΦ := continuous_localHamiltonian hΦterm
  have hKcont := continuous_commutatorCLM_generator hΦterm X
  have hKskew : star (Complex.I • K r) = -(Complex.I • K r) := by
    rw [star_smul, Complex.star_def, Complex.conj_I,
      (isHermitian_sum_timeEvolution F r).isSelfAdjoint.star_eq, neg_smul]
  have hWd := hasDerivAt_dysonSeriesLeft hKcont r
  have hWds : HasDerivAt (fun u => (W u)ᴴ) ((W r)ᴴ * (-(Complex.I • K r))) r := by
    have := hWd.star; rw [star_mul, hKskew] at this; simpa [star_eq_conjTranspose] using! this
  refine ((hWds.mul (hasDerivAt_commutatorCLM_apply hΦ hB O_B hX O_X r)).mul hWd).congr_deriv ?_
  simpa [F, R, K, W, sub_eq_add_neg, add_mul, mul_assoc] using! integrating_factor_deriv_alg
    (W r) (W r)ᴴ (K r) (commutatorCLM Φ Λ hB O_B hX r O_X) (R r)

private theorem integrating_factor_ftc {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ)
    (O_X : Matrix (X → S) (X → S) ℂ) (t : ℝ) :
    let F := Λ.powerset.attach.filter fun Z : Λ.powerset => ¬Disjoint Z.val X
    let K (u : ℝ) := ∑ Z ∈ F, timeEvolution Φ Λ 0 u
      (inclusion (Finset.mem_powerset.1 Z.property) (Φ u Z))
    let W (u : ℝ) := dysonSeriesLeft (fun v => Complex.I • K v) u
    let R (u : ℝ) := -(Complex.I • ∑ Z ∈ F,
      (timeEvolution Φ Λ 0 u (inclusion hX O_X) *
        commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) u (Φ u Z) -
      commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) u (Φ u Z) *
        timeEvolution Φ Λ 0 u (inclusion hX O_X)))
    (W t)ᴴ * commutatorCLM Φ Λ hB O_B hX t O_X * W t -
      commutatorCLM Φ Λ hB O_B hX 0 O_X = ∫ r in (0 : ℝ)..t, (W r)ᴴ * R r * W r := by
  intro F K W R
  have hKcont := continuous_commutatorCLM_generator hΦterm X
  have hRcont : Continuous fun r => (W r)ᴴ * R r * W r :=
    ((continuous_dysonSeriesLeft hKcont).star.mul
      (continuous_commutatorCLM_remainder hΦterm hB O_B hX O_X)).mul
      (continuous_dysonSeriesLeft hKcont)
  have h0 := (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun r _ => hasDerivAt_integrating_factor hΦterm hB O_B hX O_X r)
    (hRcont.intervalIntegrable 0 t)).symm
  dsimp only at h0
  rwa [dysonSeriesLeft_zero, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h0

private theorem norm_commutatorCLM_integral_le {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z) {B X : Finset L}
    (hB : B ⊆ Λ) (O_B : Matrix (B → S) (B → S) ℂ) (hX : X ⊆ Λ) {t : ℝ} (ht : 0 ≤ t) :
    let F := Λ.powerset.attach.filter fun Z : Λ.powerset => ¬Disjoint Z.val X
    ‖commutatorCLM Φ Λ hB O_B hX t‖ ≤ ‖commutatorCLM Φ Λ hB O_B hX 0‖ +
      2 * ∑ Z ∈ F, ∫ r in (0 : ℝ)..t,
        ‖Φ r Z‖ * ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r‖ := by
  intro F
  have hΦ := continuous_localHamiltonian hΦterm
  have hKcont := continuous_commutatorCLM_generator hΦterm X
  let K (r : ℝ) := ∑ Z ∈ F,
    timeEvolution Φ Λ 0 r (inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z))
  have hKskew (r : ℝ) : star (Complex.I • K r) = -(Complex.I • K r) := by
    rw [star_smul, Complex.star_def, Complex.conj_I,
      (isHermitian_sum_timeEvolution F r).isSelfAdjoint.star_eq, neg_smul]
  have hcont_norm (Z : Λ.powerset) : Continuous fun r =>
      ‖Φ r Z‖ * ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r‖ :=
    (hΦterm Z.val Z.property).norm.mul (continuous_norm_commutatorCLM hΦ hB O_B _)
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      intervalIntegral.integral_nonneg ht fun _ _ => by positivity))) fun O_X => ?_
  let W (r : ℝ) := dysonSeriesLeft (fun u => Complex.I • K u) r
  let R (r : ℝ) := -(Complex.I • ∑ Z ∈ F,
    (timeEvolution Φ Λ 0 r (inclusion hX O_X) *
      commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r (Φ r Z) -
    commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r (Φ r Z) *
      timeEvolution Φ Λ 0 r (inclusion hX O_X)))
  have hRcont : Continuous fun r => (W r)ᴴ * R r * W r :=
    ((continuous_dysonSeriesLeft hKcont).star.mul
      (continuous_commutatorCLM_remainder hΦterm hB O_B hX O_X)).mul
      (continuous_dysonSeriesLeft hKcont)
  have hconj (u : ℝ) (M : Matrix (Λ → S) (Λ → S) ℂ) : ‖(W u)ᴴ * M * W u‖ = ‖M‖ := by
    simpa [star_eq_conjTranspose] using CStarRing.norm_unitary_conj
      ⟨star (W u), Unitary.star_mem (dysonSeriesLeft_mem_unitary hKcont hKskew u)⟩ M
  have hle : ‖∫ r in (0 : ℝ)..t, (W r)ᴴ * R r * W r‖ ≤ ∫ r in (0 : ℝ)..t, 2 *
      (∑ Z ∈ F, ‖Φ r Z‖ * ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r‖) *
        ‖O_X‖ :=
    (intervalIntegral.norm_integral_le_integral_norm ht).trans
      (intervalIntegral.integral_mono_on ht (hRcont.norm.intervalIntegrable _ _)
        (((continuous_finsetSum _ fun Z _ => hcont_norm Z).const_mul 2 |>.mul_const
          ‖O_X‖).intervalIntegrable _ _) fun r _ =>
          (hconj r _).trans_le (norm_commutatorCLM_remainder_le hΦ hB O_B hX O_X r))
  calc ‖commutatorCLM Φ Λ hB O_B hX t O_X‖
        = ‖commutatorCLM Φ Λ hB O_B hX 0 O_X + ∫ r in (0 : ℝ)..t, (W r)ᴴ * R r * W r‖ := by
          rw [← hconj t, ← integrating_factor_ftc hΦterm hB O_B hX O_X t, add_sub_cancel]
    _ ≤ ‖commutatorCLM Φ Λ hB O_B hX 0‖ * ‖O_X‖ + ∫ r in (0 : ℝ)..t, 2 *
          (∑ Z ∈ F, ‖Φ r Z‖ * ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) r‖) *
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
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h1).elim (fun h => .inl h.symm)
        fun h => .inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩,
      fun h => h.elim (by rintro rfl; omega) fun ⟨j, ⟨hj1, _⟩, hj⟩ => by omega⟩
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
    rw [sum_attach_filter_eq Λ.powerset (fun Z => ¬Disjoint Z X) f₁]
    exact indicator_step_le Φ hμ ha hX
  have hI2 : ∑ Z ∈ F, ‖Φ Z‖ * (∑ z ∈ Z.val, Real.exp (-μ * Metric.infDist z (B : Set L))) ≤
      a * ∑ x ∈ X, Real.exp (-μ * Metric.infDist x (B : Set L)) := by
    let f₂ (Z : Finset L) : ℝ := ‖Φ Z‖ * (∑ z ∈ Z, Real.exp (-μ * Metric.infDist z (B : Set L)))
    change ∑ Z ∈ Λ.powerset.attach.filter (fun Z => ¬Disjoint Z.val X), f₂ Z.val ≤ _
    rw [sum_attach_filter_eq Λ.powerset (fun Z => ¬Disjoint Z X) f₂]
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
    let F := Λ.powerset.attach.filter fun Z : Λ.powerset => ¬Disjoint Z.val X
    2 * ∑ Z ∈ F, ∫ u in (0 : ℝ)..r,
        ‖Φ u Z‖ * ‖commutatorCLM Φ Λ hB O_B (Finset.mem_powerset.1 Z.property) u‖ ≤
      ∫ u in (0 : ℝ)..r,
        (2 * ‖O_B‖ * (∑ x ∈ X, Real.exp (-μ * Metric.infDist x (B : Set L))) *
          (2 * a * (1 + ∑ k ∈ Finset.Icc 1 N, (2 * a * u) ^ k / (k.factorial : ℝ))) +
        2 * ‖O_B‖ * (2 * M) * (2 * M * u) ^ N / (N.factorial : ℝ)) := by
  intro F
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
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      add_sub_cancel_right]
    refine Finset.sum_bij (fun k _ => k - 1)
      (fun k hk => by simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ h => by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj => by simp only [Finset.mem_range] at hj
                      exact ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk => by simp only [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega])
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
    rw [sub_eq_zero.2 (commute_inclusion_empty hB O_B _).symm.eq, norm_zero]; positivity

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
  have hU : ‖(U : Matrix (↥(Λ \ C) → S) (↥(Λ \ C) → S) ℂ)‖ ≤ 1 := by
    by_cases hne : Nonempty (↥(Λ \ C) → S)
    · exact (CStarRing.norm_coe_unitary U).le
    · have : IsEmpty (↥(Λ \ C) → S) := not_nonempty_iff.1 hne
      simp [Subsingleton.elim (U : Matrix (↥(Λ \ C) → S) (↥(Λ \ C) → S) ℂ) 0]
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
