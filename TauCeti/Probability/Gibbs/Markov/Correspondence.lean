/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Markov.Chain
public import TauCeti.Probability.Gibbs.Markov.Specification
public import TauCeti.Probability.Gibbs.Potential.Homogeneous
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
import TauCeti.MeasureTheory.Constructions.Cylinder.FullShift

/-!
# Markov specifications, stationary chains and homogeneous potentials on `ℤ`

On the integer line `ℤ` over a finite spin space `E`, three descriptions of one-dimensional
nearest-neighbour equilibrium models coincide (Georgii, Chapter 3, Theorem (3.5) and
Corollary (3.9)):

1. **Positive homogeneous Markov specifications** (`TauCeti.IsPositiveHomogeneousMarkov γ g`),
   whose single-site kernels are `γ_{{i}}(σ_i = y ∣ ω) = g(ω_{i-1}, y, ω_{i+1})` with `g > 0`.
2. **Stationary Markov chains of positive stochastic matrices**
   (`TauCeti.IsStationaryMarkovChain P`), paired with the specification via the determining
   function `g(x, y, z) = P(x, y) P(y, z) / P²(x, z)` (Georgii, (3.11)) and recovered through the
   Perron–Frobenius eigenpair of `Q(x, y) = g(a, x, y) / g(a, a, y)` via
   `P = TauCeti.transitionOfDetermining g a q r` (Georgii, (3.7)).
3. **Gibbsian specifications of homogeneous nearest-neighbour potentials**
   (`TauCeti.homogeneousPotential φ₁ φ₂`), with one-site energy `φ₁(ω_i)` on `{i}`, bond energy
   `φ₂(ω_i, ω_{i+1})` on `{i, i + 1}` and zero energy on all other finite sets.

For a positive homogeneous Markov specification `γ` with determining function `g`, consistency of
the two-site kernel `γ_{{0, 1}}` with `γ_{{0}}` and `γ_{{1}}` implies that
`g(x, y, z) = P(x, y) P(y, z) / P²(x, z)` for `P = transitionOfDetermining g a q r`
(`TauCeti.IsPositiveHomogeneousMarkov.determining_eq_mul_div_sq`), so `γ` agrees with the
Gibbsian specification of `homogeneousPotential 0 (-log P)`. Conversely, the stationary Markov
chain of a positive matrix `P` satisfies the DLR equations of that specification on every
interval `[-n, n]`, and homogeneous nearest-neighbour potentials on `ℤ` have at most one Gibbs
probability measure (`TauCeti.subsingleton_gibbsMeasures_gibbsSpecification_homogeneousPotential`).
Combining these yields Georgii's Theorem (3.5) and Corollary (3.9).

## Main results

* `TauCeti.isPositiveHomogeneousMarkov_gibbsSpecification_homogeneousPotential`: the Gibbsian
  specification of `homogeneousPotential φ₁ φ₂` is positive homogeneous Markov.
* `TauCeti.isPositiveHomogeneousMarkov_gibbsSpecification_neg_log`: the Gibbsian specification of
  `homogeneousPotential 0 (-log P)` is positive homogeneous Markov with determining function
  `P(x, y) P(y, z) / P²(x, z)`.
* `TauCeti.isGibbs_gibbsSpecification_neg_log_of_isStationaryMarkovChain`,
  `TauCeti.isGibbs_gibbsSpecification_neg_log_iff_isStationaryMarkovChain`: the Gibbs probability
  measures of `homogeneousPotential 0 (-log P)` for a positive stochastic matrix `P` are precisely
  its stationary Markov chains.
* `TauCeti.exists_isPositiveHomogeneousMarkov_of_stochastic`: every positive stochastic matrix
  `P` arises from a positive homogeneous Markov specification with determining function
  `g(x, y, z) = P(x, y) P(y, z) / P²(x, z)`, whose Gibbs probability measures are precisely the
  stationary Markov chains of `P` (Georgii, Theorem (3.5) and (3.11)).
* `TauCeti.existsUnique_isGibbs_of_isPositiveHomogeneousMarkov`: a positive homogeneous Markov
  specification on a nonempty finite spin space has a unique Gibbs probability measure, which is
  the stationary Markov chain of `transitionOfDetermining g a q r` for every reference state `a`
  and positive eigenpair `(q, r)` of `Q` (Georgii, Theorem (3.5), (3.6)–(3.7)).
* `TauCeti.exists_isPositiveHomogeneousMarkov_iff`: a specification on `ℤ` is positive
  homogeneous Markov if and only if it is the Gibbsian specification of a homogeneous
  nearest-neighbour potential (Georgii, Corollary (3.9)).

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd edition, de Gruyter, 2011,
  Chapter 3, Theorem (3.5), (3.6)–(3.7), Corollary (3.9) and (3.11), pp. 45–49.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set SymbolicDynamics
open scoped ENNReal Matrix

namespace TauCeti

variable {E : Type*}

/-! ### Gibbsian specifications of homogeneous potentials as Markov specifications -/

section HomogeneousMarkov

variable [TopologicalSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The Gibbsian specification of a homogeneous nearest-neighbour potential on `ℤ` is positive
homogeneous Markov. -/
theorem isPositiveHomogeneousMarkov_gibbsSpecification_homogeneousPotential [Fintype E]
    (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) :
    IsPositiveHomogeneousMarkov
      (Potential.gibbsSpecification (Multiplicative ℤ)
        (isAbsSummable_homogeneousPotential φ₁ φ₂))
      (fun x y z ↦
        Real.exp (-(φ₁ y + φ₂ x y + φ₂ y z)) / ∑ w, Real.exp (-(φ₁ w + φ₂ x w + φ₂ w z))) := by
  refine isPositiveHomogeneousMarkov_iff.2 ⟨fun x y z ↦ div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨y, Finset.mem_univ y⟩), fun i y ω ↦ ?_⟩
  have hH (s : E) : (homogeneousPotential φ₁ φ₂).hamiltonian {i} (Function.update ω.val i s) =
      φ₁ s + φ₂ (ω.val (i - 1)) s + φ₂ s (ω.val (i + 1)) := by
    rw [hamiltonian_homogeneousPotential_singleton, Function.update_self,
      Function.update_of_ne (by omega : i - 1 ≠ i), Function.update_of_ne (by omega : i + 1 ≠ i)]
  have hset : {σ : (⊤ : Subshift (Multiplicative ℤ) ℤ E) | σ.val i = y} =
      Subtype.val ⁻¹' {x : ℤ → E | x i ∈ ({y} : Finset E)} := by
    ext σ; simp
  rw [Potential.gibbsSpecification_kernel, hset, Potential.gibbsKernel_apply_preimage,
    Potential.gibbsDistribution_singleton_apply_setOf_mem _ i ω.val {y}
      (Finset.finite_toSet _).measurableSet]
  simp only [Finset.sum_singleton, hH]

/-- The Gibbsian specification of `homogeneousPotential 0 (-log P)` for a positive matrix `P`
is positive homogeneous Markov with determining function
`g(x, y, z) = P(x, y) P(y, z) / P²(x, z)` (Georgii, (3.11) and proof of Corollary (3.9)). -/
theorem isPositiveHomogeneousMarkov_gibbsSpecification_neg_log [Fintype E] {P : Matrix E E ℝ}
    (hP : ∀ x y, 0 < P x y) :
    IsPositiveHomogeneousMarkov
      (Potential.gibbsSpecification (Multiplicative ℤ)
        (isAbsSummable_homogeneousPotential 0 fun x y ↦ -Real.log (P x y)))
      (fun x y z ↦ P x y * P y z / (P * P) x z) := by
  have h := isPositiveHomogeneousMarkov_gibbsSpecification_homogeneousPotential (E := E)
    0 fun x y ↦ -Real.log (P x y)
  have hfun : (fun x y z ↦ Real.exp (-((0 : E → ℝ) y + -Real.log (P x y) + -Real.log (P y z))) /
      ∑ w, Real.exp (-((0 : E → ℝ) w + -Real.log (P x w) + -Real.log (P w z)))) =
      fun x y z ↦ P x y * P y z / (P * P) x z := by
    ext x y z
    have hexp (u : E) :
        Real.exp (-((0 : E → ℝ) u + -Real.log (P x u) + -Real.log (P u z))) = P x u * P u z := by
      simp only [Pi.zero_apply, zero_add, neg_add_rev, neg_neg, Real.exp_add, Real.exp_log (hP _ _)]
      ring
    simp_rw [hexp, Matrix.mul_apply]
  rwa [hfun] at h

/-- Every positive homogeneous Markov specification `γ` with determining function `g` equals the
Gibbsian specification of `homogeneousPotential 0 (-log P)` for
`P = transitionOfDetermining g a q r`, for any reference state `a`, positive scalar `q` and
entrywise positive vector `r`. -/
private theorem IsPositiveHomogeneousMarkov.eq_gibbsSpecification_neg_log [Finite E]
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (hg : IsPositiveHomogeneousMarkov γ g) (a : E) {q : ℝ} (hq : 0 < q) {r : E → ℝ}
    (hr : ∀ x, 0 < r x) :
    γ = Potential.gibbsSpecification (Multiplicative ℤ)
      (isAbsSummable_homogeneousPotential 0 fun x y ↦
        -Real.log (transitionOfDetermining g a q r x y)) := by
  have := Fintype.ofFinite E
  let P := transitionOfDetermining g a q r
  have hP : ∀ x y, 0 < P x y := transitionOfDetermining_pos (fun x y ↦ hg.pos a x y) hq hr
  have hγ' := isPositiveHomogeneousMarkov_gibbsSpecification_neg_log hP
  have hg_eq : (fun x y z ↦ P x y * P y z / (P * P) x z) = g := by
    ext x y z
    exact (hg.determining_eq_mul_div_sq a hq.ne' (fun u ↦ (hr u).ne') x y z).symm
  rw [hg_eq] at hγ'
  exact eq_of_isPositiveHomogeneousMarkov hg hγ'

end HomogeneousMarkov

/-! ### Stationary Markov chains as Gibbs measures -/

section StationaryChainHelpers

/-- The Boltzmann weight of `homogeneousPotential 0 (-log P)` on `Icc a b` (`a ≤ b`) is the
product of the transition entries along `Icc (a - 1) b`. -/
private theorem exp_neg_hamiltonian_neg_log_Icc {P : Matrix E E ℝ} (hP : ∀ x y, 0 < P x y)
    {a b : ℤ} (hab : a ≤ b) (ω : ℤ → E) :
    Real.exp (-(homogeneousPotential 0 fun x y ↦ -Real.log (P x y)).hamiltonian
      (Finset.Icc a b) ω) = ∏ i ∈ Finset.Icc (a - 1) b, P (ω i) (ω (i + 1)) := by
  rw [hamiltonian_homogeneousPotential_Icc _ _ hab]
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add, Finset.sum_neg_distrib, neg_neg,
    Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hP _ _)

/-- The partition function of `homogeneousPotential 0 (-log P)` on `Icc a b` depends on the
boundary condition only through its values at `a - 1` and `b + 1`. -/
private theorem partitionFunction_neg_log_Icc_congr [Finite E] {P : Matrix E E ℝ}
    (hP : ∀ x y, 0 < P x y) {a b : ℤ} (hab : a ≤ b) {ω y : ℤ → E}
    (ha : ω (a - 1) = y (a - 1)) (hb : ω (b + 1) = y (b + 1)) :
    (homogeneousPotential 0 fun x y ↦ -Real.log (P x y)).partitionFunction (Finset.Icc a b) ω =
      (homogeneousPotential 0 fun x y ↦ -Real.log (P x y)).partitionFunction
        (Finset.Icc a b) y := by
  have := Fintype.ofFinite E
  rw [Potential.partitionFunction_eq_sum_updateFinset,
    Potential.partitionFunction_eq_sum_updateFinset]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [exp_neg_hamiltonian_neg_log_Icc hP hab, exp_neg_hamiltonian_neg_log_Icc hP hab]
  have heq (j : ℤ) (hj : j ∈ Finset.Icc (a - 1) (b + 1)) :
      Function.updateFinset ω (Finset.Icc a b) ζ j =
        Function.updateFinset y (Finset.Icc a b) ζ j := by
    by_cases hjΛ : j ∈ Finset.Icc a b
    · simp [hjΛ]
    · rw [Function.updateFinset_apply_of_notMem hjΛ, Function.updateFinset_apply_of_notMem hjΛ]
      rw [Finset.mem_Icc] at hj hjΛ
      have hcases : j = a - 1 ∨ j = b + 1 := by omega
      rcases hcases with rfl | rfl <;> assumption
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [heq i (Finset.mem_Icc.2 ⟨by omega, by omega⟩),
    heq (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]

/-- Splitting the Markov chain product on `Ico c d` into prefix, middle `Icc (a - 1) b` and
suffix when `x` agrees with `y` off `Icc a b`. -/
private theorem prod_Ico_split_of_eqOn_sdiff {P : Matrix E E ℝ} {α : E → ℝ}
    {a b c d : ℤ} (hab : a ≤ b) (hca : c ≤ a - 1) (hbd : b + 1 ≤ d) {x y : ℤ → E}
    (hx : ∀ j ∈ Finset.Icc c d \ Finset.Icc a b, x j = y j) :
    α (x c) * ∏ i ∈ Finset.Ico c d, P (x i) (x (i + 1)) =
      (α (y c) * ∏ i ∈ Finset.Ico c (a - 1), P (y i) (y (i + 1))) *
        (∏ i ∈ Finset.Icc (a - 1) b, P (x i) (x (i + 1))) *
        (∏ i ∈ Finset.Ico (b + 1) d, P (y i) (y (i + 1))) := by
  have hc : x c = y c := hx c (Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, by omega⟩,
    by simp only [Finset.mem_Icc]; omega⟩)
  have h1 : Finset.Ico c d = Finset.Ico c (a - 1) ∪ Finset.Ico (a - 1) d :=
    (Finset.Ico_union_Ico_eq_Ico hca (by omega)).symm
  have h2 : Finset.Ico (a - 1) d = Finset.Ico (a - 1) (b + 1) ∪ Finset.Ico (b + 1) d :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) hbd).symm
  rw [hc, h1, Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), h2,
    Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
    Finset.Ico_add_one_right_eq_Icc (a - 1) b]
  have hp1 : ∏ i ∈ Finset.Ico c (a - 1), P (x i) (x (i + 1)) =
      ∏ i ∈ Finset.Ico c (a - 1), P (y i) (y (i + 1)) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [Finset.mem_Ico] at hi
      rw [hx i (Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨hi.1, by omega⟩, by simp; omega⟩),
        hx (i + 1) (Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp; omega⟩)]
  have hp2 : ∏ i ∈ Finset.Ico (b + 1) d, P (x i) (x (i + 1)) =
      ∏ i ∈ Finset.Ico (b + 1) d, P (y i) (y (i + 1)) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [Finset.mem_Ico] at hi
      rw [hx i (Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp; omega⟩),
        hx (i + 1) (Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp; omega⟩)]
  rw [hp1, hp2]; ring

end StationaryChainHelpers

section StationaryChainGibbs

variable [TopologicalSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]

omit [TopologicalSpace E] in
/-- Evaluation of the interval Gibbs distribution of `homogeneousPotential 0 (-log P)` on a larger
consecutive cylinder `Icc c d`. -/
private theorem gibbsDistribution_neg_log_cylinder_Icc [Finite E] {P : Matrix E E ℝ}
    (hP : ∀ x y, 0 < P x y) {a b c d : ℤ} (hab : a ≤ b) (hca : c ≤ a - 1) (hbd : b + 1 ≤ d)
    (y ω : ℤ → E) :
    (homogeneousPotential 0 fun x y ↦ -Real.log (P x y)).gibbsDistribution
        (Finset.Icc a b) ω (FullShift.cylinder (Finset.Icc c d) y) =
      (FullShift.cylinder (Finset.Icc c d \ Finset.Icc a b) y).indicator
        (fun _ ↦ ENNReal.ofReal ((∏ i ∈ Finset.Icc (a - 1) b, P (y i) (y (i + 1))) /
          (homogeneousPotential 0 fun x y ↦ -Real.log (P x y)).partitionFunction
            (Finset.Icc a b) y)) ω := by
  have := Fintype.ofFinite E
  let Φ := homogeneousPotential 0 fun x y ↦ -Real.log (P x y)
  let Λ := Finset.Icc a b
  have hΛsub : Λ ⊆ Finset.Icc c d := Finset.Icc_subset_Icc (by omega) (by omega)
  rw [Φ.gibbsDistribution_apply_eq_sum_updateFinset]
  by_cases hω : ω ∈ FullShift.cylinder (Finset.Icc c d \ Λ) y
  · rw [indicator_of_mem hω, Finset.sum_eq_single (Λ.restrict y)]
    · have hmem : Function.updateFinset ω Λ (Λ.restrict y) ∈
          FullShift.cylinder (Finset.Icc c d) y := fun j hj ↦ by
        by_cases hjΛ : j ∈ Λ
        · simp [hjΛ]
        · rw [Function.updateFinset_apply_of_notMem hjΛ]
          exact hω j (Finset.mem_sdiff.2 ⟨hj, hjΛ⟩)
      rw [indicator_of_mem hmem, exp_neg_hamiltonian_neg_log_Icc hP hab,
        partitionFunction_neg_log_Icc_congr hP hab
          (hmem (a - 1) (Finset.mem_Icc.2 ⟨hca, by omega⟩))
          (hmem (b + 1) (Finset.mem_Icc.2 ⟨by omega, hbd⟩))]
      congr 2
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [hmem i (Finset.mem_Icc.2 ⟨by omega, by omega⟩),
        hmem (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]
    · intro ζ _ hζ
      refine indicator_of_notMem (fun hmem ↦ hζ (funext fun j ↦ ?_)) _
      simpa [j.property] using hmem j.val (hΛsub j.property)
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [indicator_of_notMem hω]
    refine Finset.sum_eq_zero fun ζ _ ↦ indicator_of_notMem (fun hmem ↦ hω fun j hj ↦ ?_) _
    have hj' := Finset.mem_sdiff.1 hj
    have hm := hmem j hj'.1
    rwa [Function.updateFinset_apply_of_notMem hj'.2] at hm

omit [TopologicalSpace E] in
/-- The interval DLR identity on a larger consecutive cylinder: for a positive matrix `P` and a
stationary Markov chain `ν` of `P`, resampling `Λ = Icc a b` preserves the mass of every cylinder
on `Icc c d` with `c ≤ a - 1` and `b + 1 ≤ d`. -/
private theorem lintegral_gibbsDistribution_neg_log_cylinder_Icc [Fintype E] {P : Matrix E E ℝ}
    (hP : ∀ x y, 0 < P x y) {ν : Measure (ℤ → E)} (hν : IsStationaryMarkovChain P ν)
    {a b c d : ℤ} (hab : a ≤ b) (hca : c ≤ a - 1) (hbd : b + 1 ≤ d) (y : ℤ → E) :
    ∫⁻ ω, (homogeneousPotential 0 fun x y ↦ -Real.log (P x y)).gibbsDistribution
        (Finset.Icc a b) ω (FullShift.cylinder (Finset.Icc c d) y) ∂ν =
      ν (FullShift.cylinder (Finset.Icc c d) y) := by
  obtain ⟨α, hα₀, -, -, hcyl⟩ := isStationaryMarkovChain_iff.1 hν
  let Φ := homogeneousPotential 0 fun x y ↦ -Real.log (P x y)
  let Λ := Finset.Icc a b
  let W (x : ℤ → E) : ℝ := ∏ i ∈ Finset.Icc (a - 1) b, P (x i) (x (i + 1))
  let pre : ℝ := α (y c) * ∏ i ∈ Finset.Ico c (a - 1), P (y i) (y (i + 1))
  let suf : ℝ := ∏ i ∈ Finset.Ico (b + 1) d, P (y i) (y (i + 1))
  let Eext := FullShift.cylinder (Finset.Icc c d \ Λ) y
  have hΛsub : Λ ⊆ Finset.Icc c d := Finset.Icc_subset_Icc (by omega) (by omega)
  have hZ_eq : Φ.partitionFunction Λ y = ∑ ζ : Λ → E, W (Function.updateFinset y Λ ζ) := by
    rw [Φ.partitionFunction_eq_sum_updateFinset Λ y]
    exact Finset.sum_congr rfl fun ζ _ ↦ exp_neg_hamiltonian_neg_log_Icc hP hab _
  have hEext : ν Eext = ENNReal.ofReal (pre * Φ.partitionFunction Λ y * suf) := by
    dsimp only [Eext]
    rw [FullShift.cylinder_sdiff_eq_iUnion_updateFinset Λ (Finset.Icc c d) y,
      measure_iUnion (FullShift.pairwise_disjoint_cylinder_updateFinset hΛsub y)
        (fun ζ ↦ FullShift.measurableSet_cylinder _ _), tsum_fintype]
    have hterm (ζ : Λ → E) :
        ν (FullShift.cylinder (Finset.Icc c d) (Function.updateFinset y Λ ζ)) =
          ENNReal.ofReal (pre * W (Function.updateFinset y Λ ζ) * suf) := by
      rw [measure_cylinder_Icc_of_forall_setOf_add_eq hcyl (by omega)]
      congr 1
      exact prod_Ico_split_of_eqOn_sdiff hab hca hbd fun j hj ↦
        Function.updateFinset_apply_of_notMem (Finset.mem_sdiff.1 hj).2
    simp_rw [hterm]
    have hnonneg (ζ : Λ → E) : 0 ≤ pre * W (Function.updateFinset y Λ ζ) * suf :=
      mul_nonneg (mul_nonneg (mul_nonneg (hα₀ _) (Finset.prod_nonneg fun _ _ ↦ (hP _ _).le))
        (Finset.prod_nonneg fun _ _ ↦ (hP _ _).le))
        (Finset.prod_nonneg fun _ _ ↦ (hP _ _).le)
    rw [← ENNReal.ofReal_sum_of_nonneg fun ζ _ ↦ hnonneg ζ, hZ_eq]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
  simp_rw [gibbsDistribution_neg_log_cylinder_Icc hP hab hca hbd y]
  rw [lintegral_indicator_const (FullShift.measurableSet_cylinder _ _), hEext,
    ← ENNReal.ofReal_mul (div_nonneg (Finset.prod_nonneg fun _ _ ↦ (hP _ _).le)
      (Φ.partitionFunction_pos Λ y).le),
    measure_cylinder_Icc_of_forall_setOf_add_eq hcyl (by omega),
    prod_Ico_split_of_eqOn_sdiff hab hca hbd fun _ _ ↦ rfl]
  congr 1
  have hZpos : Φ.partitionFunction Λ y ≠ 0 := (Φ.partitionFunction_pos Λ y).ne'
  dsimp only [pre, suf]
  field_simp [hZpos]

/-- Invariance of a stationary Markov chain under the interval kernel `γ_{[-n, n]}` of
`homogeneousPotential 0 (-log P)`. -/
private theorem bind_gibbsSpecification_neg_log_Icc [Fintype E] {P : Matrix E E ℝ}
    (hP : ∀ x y, 0 < P x y) {μ : Measure (⊤ : Subshift (Multiplicative ℤ) ℤ E)}
    (hμ : IsStationaryMarkovChain P (μ.map Subtype.val)) (n : ℕ) :
    μ.bind ((Potential.gibbsSpecification (Multiplicative ℤ)
      (isAbsSummable_homogeneousPotential 0 fun x y ↦ -Real.log (P x y))).kernel
        (Finset.Icc (-(n : ℤ)) n)) = μ := by
  let Φ := homogeneousPotential 0 fun x y ↦ -Real.log (P x y)
  let γ := Potential.gibbsSpecification (Multiplicative ℤ)
    (isAbsSummable_homogeneousPotential 0 fun x y ↦ -Real.log (P x y))
  let Λ : Finset ℤ := Finset.Icc (-(n : ℤ)) n
  have : IsProbabilityMeasure (μ.map Subtype.val) := hμ.isProbabilityMeasure
  refine (MeasurableEmbedding.subtypeVal Subshift.measurableSet_coe_top).map_injective ?_
  refine (FullShift.measure_ext_of_cylinder fun U y ↦ ?_).symm
  let m : ℕ := max (U.sup Int.natAbs) n + 1
  have hUV : U ⊆ Finset.Icc (-(m : ℤ)) m := fun i hi ↦ Finset.mem_Icc.2 <| by
    have : i.natAbs ≤ U.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hi
    omega
  rw [← Finset.sdiff_sdiff_eq_self hUV,
    FullShift.cylinder_sdiff_eq_iUnion_updateFinset
      (Finset.Icc (-(m : ℤ)) m \ U) (Finset.Icc (-(m : ℤ)) m) y,
    measure_iUnion (FullShift.pairwise_disjoint_cylinder_updateFinset Finset.sdiff_subset y)
      (fun _ ↦ FullShift.measurableSet_cylinder _ _),
    measure_iUnion (FullShift.pairwise_disjoint_cylinder_updateFinset Finset.sdiff_subset y)
      (fun _ ↦ FullShift.measurableSet_cylinder _ _)]
  refine tsum_congr fun ζ ↦ ?_
  set x := Function.updateFinset y (Finset.Icc (-(m : ℤ)) m \ U) ζ
  have hC : MeasurableSet (FullShift.cylinder (Finset.Icc (-(m : ℤ)) m) x) :=
    FullShift.measurableSet_cylinder _ _
  have hmeas : Measurable fun ω : ℤ → E ↦
      Φ.gibbsDistribution Λ ω (FullShift.cylinder (Finset.Icc (-(m : ℤ)) m) x) :=
    ((Potential.measurable_gibbsDistribution_apply (Γ := Multiplicative ℤ)
      (isAbsSummable_homogeneousPotential 0 fun u v ↦ -Real.log (P u v)) ⊤ Λ hC).mono
      ((⊤ : Subshift (Multiplicative ℤ) ℤ E).exterior_le Λ) le_rfl).comp
      (Measurable.subtype_mk measurable_id (h := fun _ ↦ Subshift.mem_top _))
  calc (μ.map Subtype.val) (FullShift.cylinder (Finset.Icc (-(m : ℤ)) m) x)
      = ∫⁻ ω, Φ.gibbsDistribution Λ ω (FullShift.cylinder (Finset.Icc (-(m : ℤ)) m) x)
          ∂(μ.map Subtype.val) :=
        (lintegral_gibbsDistribution_neg_log_cylinder_Icc hP hμ (by omega) (by omega)
          (by omega) x).symm
    _ = ∫⁻ ω, Φ.gibbsDistribution Λ ω.val (FullShift.cylinder (Finset.Icc (-(m : ℤ)) m) x) ∂μ :=
        lintegral_map hmeas measurable_subtypeVal
    _ = ∫⁻ ω, γ.kernel Λ ω (Subtype.val ⁻¹' FullShift.cylinder (Finset.Icc (-(m : ℤ)) m) x) ∂μ := by
        simp_rw [γ, Potential.gibbsSpecification_kernel, Potential.gibbsKernel_apply_preimage]; rfl
    _ = (μ.bind (γ.kernel Λ)) (Subtype.val ⁻¹' FullShift.cylinder (Finset.Icc (-(m : ℤ)) m) x) :=
        (Measure.bind_apply (measurable_subtypeVal hC) (γ.measurable_kernel Λ).aemeasurable).symm
    _ = ((μ.bind (γ.kernel Λ)).map Subtype.val) (FullShift.cylinder (Finset.Icc (-(m : ℤ)) m) x) :=
        (Measure.map_apply measurable_subtypeVal hC).symm

/-- **Every stationary Markov chain of a positive matrix `P` is Gibbs for the specification of
`homogeneousPotential 0 (-log P)`** (Georgii, Theorem (3.5)). -/
theorem isGibbs_gibbsSpecification_neg_log_of_isStationaryMarkovChain [Fintype E] {P : Matrix E E ℝ}
    (hP : ∀ x y, 0 < P x y) {μ : Measure (⊤ : Subshift (Multiplicative ℤ) ℤ E)}
    (hμ : IsStationaryMarkovChain P (μ.map Subtype.val)) :
    (Potential.gibbsSpecification (Multiplicative ℤ)
      (isAbsSummable_homogeneousPotential 0 fun x y ↦ -Real.log (P x y))).IsGibbs μ := by
  refine Specification.isGibbs_of_forall_exists_subset fun Λ₀ ↦ ?_
  let n : ℕ := Λ₀.sup Int.natAbs
  refine ⟨Finset.Icc (-(n : ℤ)) n, fun i hi ↦ Finset.mem_Icc.2 ?_,
    bind_gibbsSpecification_neg_log_Icc hP hμ n⟩
  have : i.natAbs ≤ n := Finset.le_sup (f := Int.natAbs) hi
  omega

/-- For a positive stochastic matrix `P`, a probability measure on the full shift is Gibbs for the
specification of `homogeneousPotential 0 (-log P)` if and only if its pushforward to `ℤ → E` is a
stationary Markov chain of `P`. -/
theorem isGibbs_gibbsSpecification_neg_log_iff_isStationaryMarkovChain [Fintype E]
    {P : Matrix E E ℝ} (hP : ∀ x y, 0 < P x y) (hs : ∀ x, ∑ y, P x y = 1)
    {μ : Measure (⊤ : Subshift (Multiplicative ℤ) ℤ E)} [IsProbabilityMeasure μ] :
    (Potential.gibbsSpecification (Multiplicative ℤ)
      (isAbsSummable_homogeneousPotential 0 fun x y ↦ -Real.log (P x y))).IsGibbs μ ↔
      IsStationaryMarkovChain P (μ.map Subtype.val) := by
  let γ := Potential.gibbsSpecification (Multiplicative ℤ)
    (isAbsSummable_homogeneousPotential 0 fun x y ↦ -Real.log (P x y))
  refine ⟨fun hγμ ↦ ?_, isGibbs_gibbsSpecification_neg_log_of_isStationaryMarkovChain hP⟩
  have : Nonempty E := ⟨(nonempty_of_isProbabilityMeasure μ).some.val 0⟩
  obtain ⟨ν, ⟨hνprob, hν⟩, -⟩ := existsUnique_isStationaryMarkovChain P hP hs
  let μ₀ : Measure (⊤ : Subshift (Multiplicative ℤ) ℤ E) := ν.comap Subtype.val
  have hμ₀_map : μ₀.map Subtype.val = ν := Subshift.map_comap_val_top ν
  have hμ₀_prob : IsProbabilityMeasure μ₀ := Subshift.isProbabilityMeasure_comap_val_top ν
  have hμ₀_gibbs : γ.IsGibbs μ₀ :=
    isGibbs_gibbsSpecification_neg_log_of_isStationaryMarkovChain hP (hμ₀_map.symm ▸ hν)
  have heq : μ = μ₀ := subsingleton_gibbsMeasures_gibbsSpecification_homogeneousPotential 0 _
    (Specification.mem_gibbsMeasures_iff.2 ⟨inferInstance, hγμ⟩)
    (Specification.mem_gibbsMeasures_iff.2 ⟨hμ₀_prob, hμ₀_gibbs⟩)
  rwa [heq, hμ₀_map]

end StationaryChainGibbs

/-! ### Georgii's Theorem (3.5) and Corollary (3.9) -/

section MainTheorems

variable [TopologicalSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- **Every positive stochastic matrix comes from a positive homogeneous Markov specification**
(Georgii, Theorem (3.5) and (3.11)): its determining function is
`g(x, y, z) = P(x, y) P(y, z) / P²(x, z)`, and the Gibbs probability measures of the specification
are precisely the stationary Markov chains of `P`. -/
theorem exists_isPositiveHomogeneousMarkov_of_stochastic [Fintype E]
    (P : Matrix E E ℝ) (hP : ∀ x y, 0 < P x y) (hs : ∀ x, ∑ y, P x y = 1) :
    ∃ γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E),
      IsPositiveHomogeneousMarkov γ (fun x y z ↦ P x y * P y z / (P * P) x z) ∧
      ∀ μ : Measure (⊤ : Subshift (Multiplicative ℤ) ℤ E), IsProbabilityMeasure μ →
        (γ.IsGibbs μ ↔ IsStationaryMarkovChain P (μ.map Subtype.val)) :=
  ⟨_, isPositiveHomogeneousMarkov_gibbsSpecification_neg_log hP, fun _ _ ↦
    isGibbs_gibbsSpecification_neg_log_iff_isStationaryMarkovChain hP hs⟩

/-- **Georgii, Theorem (3.5), (3.6) and (3.7).** A positive homogeneous Markov specification on a
nonempty finite spin space has exactly one Gibbs probability measure. For every reference state
`a`, every scalar `q` and every entrywise positive eigenvector `r` of
`Q(x, y) = g(a, x, y) / g(a, a, y)` with `Q *ᵥ r = q • r`, the transition matrix
`P = transitionOfDetermining g a q r` is stochastic with positive entries, and the Gibbs measure
is its stationary Markov chain. -/
theorem existsUnique_isGibbs_of_isPositiveHomogeneousMarkov [Fintype E] [Nonempty E]
    (γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E))
    (g : E → E → E → ℝ) (hg : IsPositiveHomogeneousMarkov γ g) :
    (∃! μ : Measure (⊤ : Subshift (Multiplicative ℤ) ℤ E),
      IsProbabilityMeasure μ ∧ γ.IsGibbs μ) ∧
      ∀ (a : E) (q : ℝ) (r : E → ℝ), (∀ x, 0 < r x) →
        (Matrix.of fun x y ↦ g a x y / g a a y) *ᵥ r = q • r →
          (∀ x y, 0 < transitionOfDetermining g a q r x y) ∧
          (∀ x, ∑ y, transitionOfDetermining g a q r x y = 1) ∧
          ∀ μ : Measure (⊤ : Subshift (Multiplicative ℤ) ℤ E),
            IsProbabilityMeasure μ → γ.IsGibbs μ →
              IsStationaryMarkovChain (transitionOfDetermining g a q r) (μ.map Subtype.val) := by
  have heigen (a : E) (q : ℝ) (r : E → ℝ) (hr : ∀ x, 0 < r x)
      (hQ : (Matrix.of fun x y ↦ g a x y / g a a y) *ᵥ r = q • r) :
      (∀ x y, 0 < transitionOfDetermining g a q r x y) ∧
      (∀ x, ∑ y, transitionOfDetermining g a q r x y = 1) ∧
      (∀ μ : Measure (⊤ : Subshift (Multiplicative ℤ) ℤ E), IsProbabilityMeasure μ →
        (γ.IsGibbs μ ↔
          IsStationaryMarkovChain (transitionOfDetermining g a q r) (μ.map Subtype.val))) := by
    have hq : 0 < q := by
      have ha := congrFun hQ a
      simp only [Matrix.mulVec_apply_eq_sum, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at ha
      have hpos : 0 < q * r a := ha ▸ Finset.sum_pos
        (fun y _ ↦ mul_pos (div_pos (hg.pos a a y) (hg.pos a a y)) (hr y)) ⟨a, Finset.mem_univ a⟩
      exact pos_of_mul_pos_left hpos (hr a).le
    have hP : ∀ x y, 0 < transitionOfDetermining g a q r x y :=
      transitionOfDetermining_pos (fun x y ↦ hg.pos a x y) hq hr
    have hs : ∀ x, ∑ y, transitionOfDetermining g a q r x y = 1 :=
      sum_transitionOfDetermining_apply_eq_one hq.ne' (fun x ↦ (hr x).ne') hQ
    refine ⟨hP, hs, fun μ _ ↦ ?_⟩
    rw [hg.eq_gibbsSpecification_neg_log a hq hr]
    exact isGibbs_gibbsSpecification_neg_log_iff_isStationaryMarkovChain hP hs
  refine ⟨?_, fun a q r hr hQ ↦ ?_⟩
  · let a : E := Classical.arbitrary E
    obtain ⟨q, -, r, hr, hQ⟩ := Matrix.exists_mulVec_eq_smul_of_pos
      (A := Matrix.of fun x y ↦ g a x y / g a a y) fun x y ↦
        div_pos (hg.pos a x y) (hg.pos a a y)
    obtain ⟨hP, hs, hiff⟩ := heigen a q r hr hQ
    let P := transitionOfDetermining g a q r
    obtain ⟨ν, ⟨hνprob, hν⟩, hνuniq⟩ := existsUnique_isStationaryMarkovChain P hP hs
    let μ : Measure (⊤ : Subshift (Multiplicative ℤ) ℤ E) := ν.comap Subtype.val
    have hμ_map : μ.map Subtype.val = ν := Subshift.map_comap_val_top ν
    have hμ_prob : IsProbabilityMeasure μ := Subshift.isProbabilityMeasure_comap_val_top ν
    refine ⟨μ, ⟨hμ_prob, (hiff μ hμ_prob).2 (hμ_map.symm ▸ hν)⟩, ?_⟩
    rintro μ' ⟨hμ'prob, hμ'gibbs⟩
    have hμ'chain : IsStationaryMarkovChain P (μ'.map Subtype.val) :=
      (hiff μ' hμ'prob).1 hμ'gibbs
    exact (MeasurableEmbedding.subtypeVal Subshift.measurableSet_coe_top).map_injective
      ((hνuniq _ ⟨hμ'chain.isProbabilityMeasure, hμ'chain⟩).trans hμ_map.symm)
  · obtain ⟨hP, hs, hiff⟩ := heigen a q r hr hQ
    exact ⟨hP, hs, fun μ hμ hγμ ↦ (hiff μ hμ).1 hγμ⟩

/-- **Georgii, Corollary (3.9):** a specification on `ℤ` over a finite spin space is positive
homogeneous Markov if and only if it is the Gibbsian specification of a homogeneous
nearest-neighbour potential. -/
theorem exists_isPositiveHomogeneousMarkov_iff [Finite E]
    (γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)) :
    (∃ g, IsPositiveHomogeneousMarkov γ g) ↔
      ∃ (φ₁ : E → ℝ) (φ₂ : E → E → ℝ),
        γ = Potential.gibbsSpecification (Multiplicative ℤ)
          (isAbsSummable_homogeneousPotential φ₁ φ₂) := by
  have := Fintype.ofFinite E
  constructor
  · rintro ⟨g, hg⟩
    rcases isEmpty_or_nonempty E with hE | hE
    · refine ⟨0, 0, Specification.ext fun Λ ↦ Kernel.ext fun ω ↦ ?_⟩
      exact hE.elim (ω.val 0)
    · exact ⟨0, _, hg.eq_gibbsSpecification_neg_log (Classical.arbitrary E) one_pos
        fun _ ↦ one_pos⟩
  · rintro ⟨φ₁, φ₂, rfl⟩
    exact ⟨_, isPositiveHomogeneousMarkov_gibbsSpecification_homogeneousPotential φ₁ φ₂⟩

end MainTheorems

end TauCeti
