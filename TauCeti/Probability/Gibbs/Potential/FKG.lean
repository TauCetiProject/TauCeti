/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import TauCeti.Order.Lattice.Submodular
public import TauCeti.Probability.Gibbs.Potential.Specification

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

* `TauCeti.fkg_of_monotone`, `TauCeti.holley_of_monotone`: the FKG and Holley inequalities of
  Mathlib (`fkg`, `holley`) for real monotone functions of either sign.
* `Function.updateFinset_sup`, `Function.updateFinset_inf`, `Function.updateFinset_mono`: updates
  on a finite set and the pointwise lattice operations.
* `TauCeti.Potential.integrable_gibbsDistribution`,
  `TauCeti.Potential.integral_gibbsDistribution_eq_sum_updateFinset`: every function is
  integrable for `γ_Λ(· | ω)`, and its integral is the Boltzmann-weighted sum over the spins
  placed in `Λ`.
* `TauCeti.Potential.isSubmodular_hamiltonian`: the Hamiltonians of a potential with submodular
  energies are submodular.
* `TauCeti.Potential.integral_mul_integral_le_integral_mul_gibbsDistribution`: the FKG
  inequality `E[f] E[g] ≤ E[f g]` under `γ_Λ(· | ω)`, for monotone `f` and `g`, and
  `..._of_antitone` for antitone `f` and `g`.
* `TauCeti.Potential.integral_gibbsDistribution_mono`: for monotone `f`, the expectation of `f`
  under `γ_Λ(· | ω)` is monotone in the boundary condition `ω`; `..._of_antitone` is the antitone
  form.
* `TauCeti.Potential.integral_gibbsDistribution_gibbsDistribution`: consistency for integrals,
  `∫ (∫ f dγ_Λ(· | y)) dγ_Δ(y | ω) = ∫ f dγ_Δ(· | ω)` for `Λ ⊆ Δ`.
* `TauCeti.Potential.integral_gibbsKernel`: integrals against the Gibbs kernels on the full shift.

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

/-! ### Updates on a finite set and the lattice operations -/

namespace Function

variable {I S : Type*} [DecidableEq I] [Lattice S] (Λ : Finset I)

/-- Updating on a finite set commutes with pointwise suprema. -/
theorem updateFinset_sup (ω η : I → S) (a b : Λ → S) :
    updateFinset (ω ⊔ η) Λ (a ⊔ b) = updateFinset ω Λ a ⊔ updateFinset η Λ b := by
  ext i
  by_cases hi : i ∈ Λ <;> simp [updateFinset, hi]

/-- Updating on a finite set commutes with pointwise infima. -/
theorem updateFinset_inf (ω η : I → S) (a b : Λ → S) :
    updateFinset (ω ⊓ η) Λ (a ⊓ b) = updateFinset ω Λ a ⊓ updateFinset η Λ b := by
  ext i
  by_cases hi : i ∈ Λ <;> simp [updateFinset, hi]

/-- Updating on a finite set is monotone in the function and in the new values. -/
theorem updateFinset_mono {ω η : I → S} {a b : Λ → S} (hω : ω ≤ η) (hab : a ≤ b) :
    updateFinset ω Λ a ≤ updateFinset η Λ b := by
  intro i
  by_cases hi : i ∈ Λ
  · simpa [updateFinset, hi] using hab ⟨i, hi⟩
  · simpa [updateFinset, hi] using hω i

end Function

namespace TauCeti

/-! ### The FKG and Holley inequalities for functions of either sign -/

section Signed

variable {α : Type*} [DistribLattice α] [Fintype α] {μ f g : α → ℝ}

/-- **The FKG inequality** for monotone functions of either sign: Mathlib's `fkg` without the
hypotheses `0 ≤ f` and `0 ≤ g`. -/
theorem fkg_of_monotone (hμ₀ : 0 ≤ μ) (hf : Monotone f) (hg : Monotone g)
    (hμ : ∀ a b, μ a * μ b ≤ μ (a ⊓ b) * μ (a ⊔ b)) :
    (∑ a, μ a * f a) * ∑ a, μ a * g a ≤ (∑ a, μ a) * ∑ a, μ a * (f a * g a) := by
  have hc (u : α → ℝ) (a : α) : 0 ≤ u a + ∑ b, |u b| := by
    have := single_le_sum (f := fun b ↦ |u b|) (fun _ _ ↦ abs_nonneg _) (mem_univ a)
    linarith [neg_abs_le (u a)]
  have key := fkg (fun a ↦ f a + ∑ b, |f b|) (fun a ↦ g a + ∑ b, |g b|) μ hμ₀ (hc f)
    (hc g) (hf.add_const _) (hg.add_const _) hμ
  have h1 (u : α → ℝ) (c : ℝ) : ∑ a, μ a * (u a + c) = ∑ a, μ a * u a + (∑ a, μ a) * c := by
    simp only [mul_add, sum_add_distrib, sum_mul]
  have h2 (c d : ℝ) : ∑ a, μ a * ((f a + c) * (g a + d)) =
      ∑ a, μ a * (f a * g a) + d * ∑ a, μ a * f a + c * ∑ a, μ a * g a + c * d * ∑ a, μ a := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  rw [h1, h1, h2] at key
  linarith

/-- **The Holley inequality** for a monotone function of either sign: Mathlib's `holley`
without the hypothesis `0 ≤ μ`. -/
theorem holley_of_monotone (hf : 0 ≤ f) (hg : 0 ≤ g) (hμ : Monotone μ)
    (hfg : ∑ a, f a = ∑ a, g a) (h : ∀ a b, f a * g b ≤ f (a ⊓ b) * g (a ⊔ b)) :
    ∑ a, μ a * f a ≤ ∑ a, μ a * g a := by
  have hc (a : α) : 0 ≤ μ a + ∑ b, |μ b| := by
    have := single_le_sum (f := fun b ↦ |μ b|) (fun _ _ ↦ abs_nonneg _) (mem_univ a)
    linarith [neg_abs_le (μ a)]
  have key := holley f g (fun a ↦ μ a + ∑ b, |μ b|) hc hf hg (hμ.add_const _) hfg h
  simp only [add_mul, sum_add_distrib, ← mul_sum, hfg] at key
  linarith

end Signed

namespace Potential

variable {I S : Type*} (Φ : Potential I S)

/-! ### Integrals against the Gibbs distributions -/

section Integral

variable [Finite S] [MeasurableSpace S] [Countable I] [MeasurableSingletonClass S]
  {E : Type*} [NormedAddCommGroup E]

/-- Every function is integrable for a finite-volume Gibbs distribution, a finite sum of Dirac
masses. -/
theorem integrable_gibbsDistribution (Λ : Finset I) (ω : I → S) (f : (I → S) → E) :
    Integrable f (Φ.gibbsDistribution Λ ω) := by
  rw [gibbsDistribution_eq_sum]
  exact integrable_finsetSum_measure.2 fun x _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Integrating against `γ_Λ(· | ω)` is the weighted sum of the values at the configurations
equal to `ω` off `Λ`. -/
theorem integral_gibbsDistribution (Λ : Finset I) (ω : I → S) (f : (I → S) → E) :
    ∫ x, f x ∂Φ.gibbsDistribution Λ ω =
      ∑ x ∈ (Λ.finite_setOf_forall_notMem_eq ω).toFinset,
        (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ ω) • f x := by
  have hZ := Φ.partitionFunction_pos Λ ω
  rw [gibbsDistribution_eq_sum, integral_finsetSum_measure fun x _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le)]

/-- **Integrals against the Gibbs distribution as sums over the spins in `Λ`.** The integral of
`f` under `γ_Λ(· | ω)` is the sum over `ζ : Λ → S` of `f (ζ ω_{Λᶜ})` with the Boltzmann weight
`exp (-H_Λ(ζ ω_{Λᶜ})) / Z_Λ(ω)`. -/
theorem integral_gibbsDistribution_eq_sum_updateFinset [Fintype S] [DecidableEq I]
    (Λ : Finset I) (ω : I → S) (f : (I → S) → E) :
    ∫ x, f x ∂Φ.gibbsDistribution Λ ω = ∑ ζ : Λ → S,
      (Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ)) / Φ.partitionFunction Λ ω) •
        f (updateFinset ω Λ ζ) := by
  rw [integral_gibbsDistribution, Λ.sum_toFinset_setOf_forall_notMem_eq]

variable {Φ}

/-- **Consistency of the Gibbs distributions, for integrals.** For an absolutely summable
potential and `Λ ⊆ Δ`, `∫ (∫ f dγ_Λ(· | y)) dγ_Δ(y | ω) = ∫ f dγ_Δ(· | ω)`. -/
theorem integral_gibbsDistribution_gibbsDistribution (hΦ : Φ.IsAbsSummable) {Λ Δ : Finset I}
    (h : Λ ⊆ Δ) (ω : I → S) (f : (I → S) → E) :
    ∫ y, ∫ x, f x ∂Φ.gibbsDistribution Λ y ∂Φ.gibbsDistribution Δ ω =
      ∫ x, f x ∂Φ.gibbsDistribution Δ ω := by
  have hZ := Φ.partitionFunction_pos Δ ω
  have hμ : ∑ y ∈ (Δ.finite_setOf_forall_notMem_eq ω).toFinset,
      ENNReal.ofReal (Real.exp (-Φ.hamiltonian Δ y) / Φ.partitionFunction Δ ω) •
        Φ.gibbsDistribution Λ y = Φ.gibbsDistribution Δ ω := by
    ext A -
    rw [← lintegral_gibbsDistribution_gibbsDistribution hΦ h ω A, lintegral_gibbsDistribution]
    simp
  rw [integral_gibbsDistribution]
  conv_rhs => rw [← hμ]
  rw [integral_finsetSum_measure fun y _ ↦
    (Φ.integrable_gibbsDistribution Λ y f).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le)]

end Integral

/-! ### Submodular energies -/

section Submodular

variable {Φ} [Lattice S] [Finite S]

/-- The Hamiltonians of an absolutely summable potential with submodular energies are
submodular. -/
theorem isSubmodular_hamiltonian (hΦ : Φ.IsAbsSummable) (hsub : ∀ B, IsSubmodular (Φ B))
    (Λ : Finset I) : IsSubmodular (Φ.hamiltonian Λ) := (isSubmodular_def _).2 fun x y ↦
  hasSum_le (fun B : {B : Finset I | ¬Disjoint B Λ} ↦ (hsub B).apply x y)
    ((hΦ.hasSum_hamiltonian Φ.bddAbove_range_abs_apply Λ _).add
      (hΦ.hasSum_hamiltonian Φ.bddAbove_range_abs_apply Λ _))
    ((hΦ.hasSum_hamiltonian Φ.bddAbove_range_abs_apply Λ _).add
      (hΦ.hasSum_hamiltonian Φ.bddAbove_range_abs_apply Λ _))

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
theorem integral_gibbsDistribution_mono_of_antitone (hΦ : Φ.IsAbsSummable)
    (hsub : ∀ B, IsSubmodular (Φ B)) (Λ : Finset I) {ω η : I → S} (hωη : ω ≤ η)
    {f : (I → S) → ℝ} (hf : Antitone f) :
    ∫ x, f x ∂Φ.gibbsDistribution Λ η ≤ ∫ x, f x ∂Φ.gibbsDistribution Λ ω := by
  simpa only [integral_neg, neg_le_neg_iff] using
    integral_gibbsDistribution_mono hΦ hsub Λ hωη hf.neg

end FKG

/-! ### Integrals against the Gibbs kernels on the full shift -/

section Kernel

variable {Φ} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Countable I]
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrating against `γ_Λ(· | ω)` on the full shift is integrating against the Gibbs
distribution. -/
theorem integral_gibbsKernel (hΦ : Φ.IsAbsSummable) (Λ : Finset I) (ω : (⊤ : Subshift Γ I S))
    (f : (I → S) → E) :
    ∫ x, f x.val ∂gibbsKernel Γ hΦ Λ ω = ∫ x, f x ∂Φ.gibbsDistribution Λ ω.val := by
  rw [← map_val_gibbsKernel Γ hΦ Λ ω,
    (MeasurableEmbedding.subtypeVal Subshift.measurableSet_coe_top).integral_map]
  rfl

end Kernel

end Potential

end TauCeti
