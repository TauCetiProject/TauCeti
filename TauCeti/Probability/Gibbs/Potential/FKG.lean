/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.FourFunctions
public import TauCeti.Order.Lattice.Submodular
public import TauCeti.Probability.Gibbs.Potential.Integral

/-!
# The FKG and Holley inequalities for the Gibbs distributions of a submodular potential

Let `Φ` be an absolutely summable potential on the configurations `I → S` over a finite
distributive lattice `S` of spins, and suppose that every interaction energy `Φ_B` is submodular
for the pointwise order of configurations (`TauCeti.IsSubmodular`): the potential is *attractive*.
Then every Hamiltonian `H_Λ` is submodular, the Boltzmann weight `exp (-H_Λ)` is
log-supermodular, and the finite-volume Gibbs distributions `γ_Λ(· | ω)`
(`TauCeti.Potential.gibbsDistribution`) are positively associated and monotone in the boundary
condition.

## Main results

* `TauCeti.Potential.isSubmodular_hamiltonian`: the Hamiltonians of a potential with submodular
  energies are submodular.
* `TauCeti.Potential.integral_mul_integral_le_integral_mul_gibbsDistribution`: the FKG
  inequality `E[f] E[g] ≤ E[f g]` under `γ_Λ(· | ω)`, for monotone `f` and `g`, and
  `..._of_antitone` for antitone `f` and `g`.
* `TauCeti.Potential.integral_gibbsDistribution_mono`: for monotone `f`, the expectation of `f`
  under `γ_Λ(· | ω)` is monotone in the boundary condition `ω`;
  `TauCeti.Potential.integral_gibbsDistribution_anti` is the antitone form.
* `TauCeti.Potential.integral_gibbsDistribution_bot_mono_volume` and the antitone and
  greatest-boundary variants: volume monotonicity at extremal boundary conditions.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter, 2011, Section 2.1.
* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, Theorems 4.4
  and 4.11, pp. 60 and 63.
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Theorem 3.21 and Lemma 3.23, pp. 104 and 106.
-/

public section

open Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Potential

variable {I S : Type*} (Φ : Potential I S)

/-! ### Submodular energies -/

section Submodular

variable {Φ} [Lattice S] [Finite S]

/-- The Hamiltonians of an absolutely summable potential with submodular energies are
submodular. -/
theorem isSubmodular_hamiltonian (hΦ : Φ.IsAbsSummable) (hsub : ∀ B, IsSubmodular (Φ B))
    (Λ : Finset I) : IsSubmodular (Φ.hamiltonian Λ) := (isSubmodular_def _).2 fun x y ↦
  hasSum_le (fun B : {B : Finset I | ¬Disjoint B Λ} ↦ (hsub B).apply x y)
    ((hΦ.hasSum_hamiltonian Λ (fun B _ ↦ Φ.bddAbove_range_abs_apply B) _).add
      (hΦ.hasSum_hamiltonian Λ (fun B _ ↦ Φ.bddAbove_range_abs_apply B) _))
    ((hΦ.hasSum_hamiltonian Λ (fun B _ ↦ Φ.bddAbove_range_abs_apply B) _).add
      (hΦ.hasSum_hamiltonian Λ (fun B _ ↦ Φ.bddAbove_range_abs_apply B) _))

/-- The Boltzmann weights of a potential with submodular energies satisfy the four-functions
condition between a boundary condition `ω` and a larger one `η`. -/
theorem exp_neg_hamiltonian_mul_le [DecidableEq I] (hΦ : Φ.IsAbsSummable)
    (hsub : ∀ B, IsSubmodular (Φ B)) (Λ : Finset I) {ω η : I → S} (hωη : ω ≤ η) (a b : Λ → S) :
    Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ a)) *
        Real.exp (-Φ.hamiltonian Λ (updateFinset η Λ b)) ≤
      Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ (a ⊓ b))) *
        Real.exp (-Φ.hamiltonian Λ (updateFinset η Λ (a ⊔ b))) := by
  have key := (isSubmodular_hamiltonian hΦ hsub Λ).apply (updateFinset η Λ b) (updateFinset ω Λ a)
  rw [← updateFinset_sup, ← updateFinset_inf, sup_of_le_left hωη, inf_of_le_right hωη,
    sup_comm b, inf_comm b] at key
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

end Submodular

/-! ### Positive association and monotonicity in the boundary condition -/

section FKG

variable {Φ} [DistribLattice S] [Finite S] [MeasurableSpace S] [Countable I]
  [MeasurableSingletonClass S]

/-- **The FKG inequality for the Gibbs distributions of a potential with submodular energies**:
monotone functions are positively correlated under `γ_Λ(· | ω)`. -/
theorem integral_mul_integral_le_integral_mul_gibbsDistribution (hΦ : Φ.IsAbsSummable)
    (hsub : ∀ B, IsSubmodular (Φ B)) (Λ : Finset I) (ω : I → S) {f g : (I → S) → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    (∫ x, f x ∂Φ.gibbsDistribution Λ ω) * ∫ x, g x ∂Φ.gibbsDistribution Λ ω ≤
      ∫ x, f x * g x ∂Φ.gibbsDistribution Λ ω := by
  classical
  have := Fintype.ofFinite S
  have hZ := Φ.partitionFunction_pos Λ ω
  have hu : Monotone (updateFinset ω Λ) := fun a b hab ↦ updateFinset_mono Λ le_rfl hab
  have key := fkg_of_monotone (μ := fun ζ ↦ Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ)))
    (f := fun ζ ↦ f (updateFinset ω Λ ζ)) (g := fun ζ ↦ g (updateFinset ω Λ ζ))
    (fun _ ↦ (Real.exp_pos _).le) (hf.comp hu) (hg.comp hu)
    (exp_neg_hamiltonian_mul_le hΦ hsub Λ le_rfl)
  rw [← Φ.partitionFunction_eq_sum_updateFinset] at key
  have hdiv (u : (I → S) → ℝ) : ∑ ζ : Λ → S, Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ)) /
      Φ.partitionFunction Λ ω * u (updateFinset ω Λ ζ) = (∑ ζ : Λ → S,
        Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ)) * u (updateFinset ω Λ ζ)) /
          Φ.partitionFunction Λ ω := by
    simp only [div_mul_eq_mul_div, sum_div]
  simp only [integral_gibbsDistribution_eq_sum_updateFinset, smul_eq_mul]
  rw [hdiv f, hdiv g, hdiv fun x ↦ f x * g x, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  calc _ ≤ Φ.partitionFunction Λ ω * _ * Φ.partitionFunction Λ ω :=
        mul_le_mul_of_nonneg_right key hZ.le
    _ = _ := by ring

/-- The FKG inequality for the Gibbs distributions of a potential with submodular energies,
for antitone functions. -/
theorem integral_mul_integral_le_integral_mul_gibbsDistribution_of_antitone
    (hΦ : Φ.IsAbsSummable) (hsub : ∀ B, IsSubmodular (Φ B)) (Λ : Finset I) (ω : I → S)
    {f g : (I → S) → ℝ} (hf : Antitone f) (hg : Antitone g) :
    (∫ x, f x ∂Φ.gibbsDistribution Λ ω) * ∫ x, g x ∂Φ.gibbsDistribution Λ ω ≤
      ∫ x, f x * g x ∂Φ.gibbsDistribution Λ ω := by
  simpa only [integral_neg, neg_mul_neg] using
    integral_mul_integral_le_integral_mul_gibbsDistribution hΦ hsub Λ ω hf.neg hg.neg

/-- **Monotonicity in the boundary condition** (Holley's inequality) for a potential with
submodular energies: the expectation of a monotone function under `γ_Λ(· | ω)` is monotone in
`ω`. -/
theorem integral_gibbsDistribution_mono (hΦ : Φ.IsAbsSummable) (hsub : ∀ B, IsSubmodular (Φ B))
    (Λ : Finset I) {ω η : I → S} (hωη : ω ≤ η) {f : (I → S) → ℝ} (hf : Monotone f) :
    ∫ x, f x ∂Φ.gibbsDistribution Λ ω ≤ ∫ x, f x ∂Φ.gibbsDistribution Λ η := by
  classical
  have := Fintype.ofFinite S
  have hZ := Φ.partitionFunction_pos Λ
  have hsum (ω : I → S) : ∑ ζ : Λ → S,
      Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ)) / Φ.partitionFunction Λ ω = 1 := by
    rw [← sum_div, ← Φ.partitionFunction_eq_sum_updateFinset, div_self (hZ ω).ne']
  have key := holley_of_monotone (μ := fun ζ ↦ f (updateFinset η Λ ζ))
    (f := fun ζ ↦ Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ)) / Φ.partitionFunction Λ ω)
    (g := fun ζ ↦ Real.exp (-Φ.hamiltonian Λ (updateFinset η Λ ζ)) / Φ.partitionFunction Λ η)
    (fun _ ↦ div_nonneg (Real.exp_pos _).le (hZ ω).le)
    (fun _ ↦ div_nonneg (Real.exp_pos _).le (hZ η).le)
    (hf.comp fun a b hab ↦ updateFinset_mono Λ le_rfl hab) ((hsum ω).trans (hsum η).symm)
    fun a b ↦ by
      rw [div_mul_div_comm, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (exp_neg_hamiltonian_mul_le hΦ hsub Λ hωη a b)
        (mul_pos (hZ ω) (hZ η)).le
  simp only [integral_gibbsDistribution_eq_sum_updateFinset, smul_eq_mul]
  refine le_trans (sum_le_sum fun ζ _ ↦ ?_) (le_of_le_of_eq key ?_)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hf (updateFinset_mono Λ hωη le_rfl))
      (div_nonneg (Real.exp_pos _).le (hZ ω).le)
  · exact sum_congr rfl fun ζ _ ↦ mul_comm _ _

/-- Monotonicity in the boundary condition for a potential with submodular energies: the
expectation of an antitone function under `γ_Λ(· | ω)` is antitone in `ω`. -/
theorem integral_gibbsDistribution_anti (hΦ : Φ.IsAbsSummable)
    (hsub : ∀ B, IsSubmodular (Φ B)) (Λ : Finset I) {ω η : I → S} (hωη : ω ≤ η)
    {f : (I → S) → ℝ} (hf : Antitone f) :
    ∫ x, f x ∂Φ.gibbsDistribution Λ η ≤ ∫ x, f x ∂Φ.gibbsDistribution Λ ω := by
  simpa only [integral_neg, neg_le_neg_iff] using
    integral_gibbsDistribution_mono hΦ hsub Λ hωη hf.neg

/-- At the least boundary condition, expectations of monotone functions increase with volume. -/
theorem integral_gibbsDistribution_bot_mono_volume [OrderBot S] (hΦ : Φ.IsAbsSummable)
    (hsub : ∀ B, IsSubmodular (Φ B)) {Λ Δ : Finset I} (h : Λ ⊆ Δ)
    {f : (I → S) → ℝ} (hf : Monotone f) :
    ∫ x, f x ∂Φ.gibbsDistribution Λ ⊥ ≤ ∫ x, f x ∂Φ.gibbsDistribution Δ ⊥ := by
  rw [← integral_gibbsDistribution_gibbsDistribution hΦ h]
  calc
    _ = ∫ _, (∫ x, f x ∂Φ.gibbsDistribution Λ ⊥) ∂Φ.gibbsDistribution Δ ⊥ := by
      rw [integral_const, probReal_univ, one_smul]
    _ ≤ _ := integral_mono (integrable_const _) (Φ.integrable_gibbsDistribution _ _ _)
      fun _ ↦ integral_gibbsDistribution_mono hΦ hsub Λ bot_le hf

/-- At the least boundary condition, expectations of antitone functions decrease with volume. -/
theorem integral_gibbsDistribution_bot_anti_volume [OrderBot S] (hΦ : Φ.IsAbsSummable)
    (hsub : ∀ B, IsSubmodular (Φ B)) {Λ Δ : Finset I} (h : Λ ⊆ Δ)
    {f : (I → S) → ℝ} (hf : Antitone f) :
    ∫ x, f x ∂Φ.gibbsDistribution Δ ⊥ ≤ ∫ x, f x ∂Φ.gibbsDistribution Λ ⊥ := by
  simpa only [integral_neg, neg_le_neg_iff] using
    integral_gibbsDistribution_bot_mono_volume hΦ hsub h hf.neg

/-- At the greatest boundary condition, expectations of monotone functions decrease with volume. -/
theorem integral_gibbsDistribution_top_anti_volume [OrderTop S] (hΦ : Φ.IsAbsSummable)
    (hsub : ∀ B, IsSubmodular (Φ B)) {Λ Δ : Finset I} (h : Λ ⊆ Δ)
    {f : (I → S) → ℝ} (hf : Monotone f) :
    ∫ x, f x ∂Φ.gibbsDistribution Δ ⊤ ≤ ∫ x, f x ∂Φ.gibbsDistribution Λ ⊤ := by
  rw [← integral_gibbsDistribution_gibbsDistribution hΦ h]
  calc
    _ ≤ ∫ _, (∫ x, f x ∂Φ.gibbsDistribution Λ ⊤) ∂Φ.gibbsDistribution Δ ⊤ :=
      integral_mono (Φ.integrable_gibbsDistribution _ _ _) (integrable_const _)
        fun _ ↦ integral_gibbsDistribution_mono hΦ hsub Λ le_top hf
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

/-- At the greatest boundary condition, expectations of antitone functions increase with volume. -/
theorem integral_gibbsDistribution_top_mono_volume [OrderTop S] (hΦ : Φ.IsAbsSummable)
    (hsub : ∀ B, IsSubmodular (Φ B)) {Λ Δ : Finset I} (h : Λ ⊆ Δ)
    {f : (I → S) → ℝ} (hf : Antitone f) :
    ∫ x, f x ∂Φ.gibbsDistribution Λ ⊤ ≤ ∫ x, f x ∂Φ.gibbsDistribution Δ ⊤ := by
  simpa only [integral_neg, neg_le_neg_iff] using
    integral_gibbsDistribution_top_anti_volume hΦ hsub h hf.neg

end FKG

end TauCeti.Potential
