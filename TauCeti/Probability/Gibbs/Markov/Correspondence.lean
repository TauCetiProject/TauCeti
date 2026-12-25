/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Markov.Chain
public import TauCeti.Probability.Gibbs.Markov.Specification
public import TauCeti.Probability.Gibbs.Potential.Specification
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
import TauCeti.MeasureTheory.Constructions.Cylinder.FullShift
import TauCeti.Probability.Gibbs.Potential.APriori
import TauCeti.Probability.Gibbs.Potential.Boundary
import TauCeti.Probability.Gibbs.Potential.FiniteRange
import TauCeti.Probability.Gibbs.Tail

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
interval `[-n, n]`, and bounded finite-range interactions on `ℤ` have at most one Gibbs
probability measure. Combining these yields Georgii's Theorem (3.5) and Corollary (3.9).

## Main definitions

* `TauCeti.homogeneousPotential φ₁ φ₂`: the homogeneous nearest-neighbour potential on `ℤ` with
  one-site energy `φ₁` and bond energy `φ₂`.

## Main results

* `TauCeti.isAbsSummable_homogeneousPotential`: every homogeneous nearest-neighbour potential
  on `ℤ` is absolutely summable.
* `TauCeti.hamiltonian_homogeneousPotential_Icc`,
  `TauCeti.hamiltonian_homogeneousPotential_singleton`: explicit Hamiltonians on intervals and
  singletons.
* `TauCeti.isPositiveHomogeneousMarkov_gibbsSpecification_homogeneousPotential`: the Gibbsian
  specification of `homogeneousPotential φ₁ φ₂` is positive homogeneous Markov.
* `TauCeti.existsUnique_isGibbs_of_isPositiveHomogeneousMarkov`: a positive homogeneous Markov
  specification on a nonempty finite spin space has a unique Gibbs probability measure, which is
  the stationary Markov chain of `transitionOfDetermining g a q r` for every reference state `a`
  and positive eigenpair `(q, r)` of `Q` (Georgii, Theorem (3.5), (3.6)–(3.7)).
* `TauCeti.exists_isPositiveHomogeneousMarkov_of_stochastic`: every positive stochastic matrix
  `P` arises from a positive homogeneous Markov specification with determining function
  `g(x, y, z) = P(x, y) P(y, z) / P²(x, z)`, whose Gibbs probability measures are precisely the
  stationary Markov chains of `P` (Georgii, Theorem (3.5) and (3.11)).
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

/-! ### Homogeneous nearest-neighbour potentials on `ℤ` -/

section HomogeneousPotential

/-- The homogeneous nearest-neighbour potential on `ℤ` with one-site energy `φ₁` on `{i}`,
bond energy `φ₂` on `{i, i + 1}` and zero energy on all other finite sets (Georgii, before
Corollary (3.9)). -/
def homogeneousPotential (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) : Potential ℤ E where
  toFun B ω :=
    if h : B.Nonempty then
      if B = {B.min' h} then φ₁ (ω (B.min' h))
      else if B = {B.min' h, B.min' h + 1} then φ₂ (ω (B.min' h)) (ω (B.min' h + 1)) else 0
    else 0
  dependsOn' B ω η hωη := by
    dsimp only
    split_ifs with h h₁ h₂
    · rw [hωη _ (B.min'_mem h)]
    · rw [hωη _ (B.min'_mem h), hωη _ (Finset.mem_coe.2 <| (Finset.ext_iff.1 h₂ _).2 (by simp))]
    · rfl
    · rfl
  toFun_empty' := by ext ω; simp

/-- The defining formula of `homogeneousPotential φ₁ φ₂`. -/
theorem homogeneousPotential_apply (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) (B : Finset ℤ) (ω : ℤ → E) :
    homogeneousPotential φ₁ φ₂ B ω =
      if h : B.Nonempty then
        if B = {B.min' h} then φ₁ (ω (B.min' h))
        else if B = {B.min' h, B.min' h + 1} then φ₂ (ω (B.min' h)) (ω (B.min' h + 1)) else 0
      else 0 :=
  (rfl)

@[simp]
theorem homogeneousPotential_singleton (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) (i : ℤ) (ω : ℤ → E) :
    homogeneousPotential φ₁ φ₂ {i} ω = φ₁ (ω i) := by
  simp [homogeneousPotential_apply]

@[simp]
theorem homogeneousPotential_pair (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) (i : ℤ) (ω : ℤ → E) :
    homogeneousPotential φ₁ φ₂ {i, i + 1} ω = φ₂ (ω i) (ω (i + 1)) := by
  have hne : ({i, i + 1} : Finset ℤ).Nonempty := ⟨i, by simp⟩
  have hmin : ({i, i + 1} : Finset ℤ).min' hne = i := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (by simp)
    · rw [Finset.le_min'_iff]
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      omega
  have hnot : ({i, i + 1} : Finset ℤ) ≠ {i} := by
    intro h
    have : i + 1 ∈ ({i} : Finset ℤ) := h ▸ (by simp)
    simp at this
  simp [homogeneousPotential_apply, hne, hmin, hnot]

/-- The energy of `homogeneousPotential φ₁ φ₂` vanishes on every finite set that is neither a
singleton `{i}` nor a nearest-neighbour pair `{i, i + 1}`. -/
theorem homogeneousPotential_eq_zero (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) {B : Finset ℤ}
    (h₁ : ∀ i, B ≠ {i}) (h₂ : ∀ i, B ≠ {i, i + 1}) (ω : ℤ → E) :
    homogeneousPotential φ₁ φ₂ B ω = 0 := by
  by_cases h : B.Nonempty
  · simp [homogeneousPotential_apply, h, h₁ (B.min' h), h₂ (B.min' h)]
  · simp [homogeneousPotential_apply, h]

/-- The energy of `homogeneousPotential φ₁ φ₂` vanishes on every finite set containing two sites
at distance greater than `1`. -/
theorem homogeneousPotential_eq_zero_of_one_lt_abs_sub (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) {B : Finset ℤ}
    (h : ∃ i ∈ B, ∃ j ∈ B, (1 : ℤ) < |i - j|) (ω : ℤ → E) :
    homogeneousPotential φ₁ φ₂ B ω = 0 := by
  refine homogeneousPotential_eq_zero φ₁ φ₂ (fun k hk ↦ ?_) (fun k hk ↦ ?_) ω
  · obtain ⟨i, hi, j, hj, hij⟩ := h
    rw [hk, Finset.mem_singleton] at hi hj
    subst hi; subst hj
    simp at hij
  · obtain ⟨i, hi, j, hj, hij⟩ := h
    rw [hk, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp at hij

/-- Every homogeneous nearest-neighbour potential on `ℤ` is absolutely summable. -/
theorem isAbsSummable_homogeneousPotential (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) :
    (homogeneousPotential φ₁ φ₂).IsAbsSummable :=
  Potential.isAbsSummable_of_finiteRange_int (R := 1) fun _ _ h ↦
    homogeneousPotential_eq_zero_of_one_lt_abs_sub φ₁ φ₂ h _

/-- The Hamiltonian of `homogeneousPotential φ₁ φ₂` on a nonempty interval `Icc a b` is the sum of
`φ₁ (ω i)` over `i ∈ Icc a b` and `φ₂ (ω i) (ω (i + 1))` over `i ∈ Icc (a - 1) b`. -/
theorem hamiltonian_homogeneousPotential_Icc (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) {a b : ℤ}
    (hab : a ≤ b) (ω : ℤ → E) :
    (homogeneousPotential φ₁ φ₂).hamiltonian (Finset.Icc a b) ω =
      (∑ i ∈ Finset.Icc a b, φ₁ (ω i)) + ∑ i ∈ Finset.Icc (a - 1) b, φ₂ (ω i) (ω (i + 1)) := by
  let S₁ : Finset (Finset ℤ) := (Finset.Icc a b).image fun i ↦ ({i} : Finset ℤ)
  let S₂ : Finset (Finset ℤ) := (Finset.Icc (a - 1) b).image fun i ↦ ({i, i + 1} : Finset ℤ)
  let P : Finset ℤ → Prop := fun B ↦ B ∈ {B : Finset ℤ | ¬Disjoint B (Finset.Icc a b)}
  let T : Finset {B : Finset ℤ // P B} := (S₁ ∪ S₂).subtype P
  rw [Potential.hamiltonian_def, tsum_eq_sum (s := T)]
  · have hmem (B : Finset ℤ) (hB : B ∈ S₁ ∪ S₂) : P B := by
      rcases Finset.mem_union.1 hB with hB | hB
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hB
        exact Finset.not_disjoint_iff.2 ⟨i, by simp, hi⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hB
        rw [Finset.mem_Icc] at hi
        by_cases hia : i = a - 1
        · exact Finset.not_disjoint_iff.2 ⟨a, by simp [hia], Finset.mem_Icc.2 ⟨le_rfl, hab⟩⟩
        · exact Finset.not_disjoint_iff.2 ⟨i, by simp, Finset.mem_Icc.2 ⟨by omega, hi.2⟩⟩
    dsimp only [T]
    rw [Finset.sum_subtype_of_mem (f := fun B ↦ homogeneousPotential φ₁ φ₂ B ω) hmem,
      Finset.sum_union]
    · congr 1
      · rw [Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
        exact Finset.sum_congr rfl fun i _ ↦ homogeneousPotential_singleton φ₁ φ₂ i ω
      · rw [Finset.sum_image]
        · exact Finset.sum_congr rfl fun i _ ↦ homogeneousPotential_pair φ₁ φ₂ i ω
        · intro i _ j _ h
          dsimp only at h
          have hi : i ∈ ({j, j + 1} : Finset ℤ) := h ▸ (by simp)
          have hj : j ∈ ({i, i + 1} : Finset ℤ) := h.symm ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
          omega
    · refine Finset.disjoint_left.2 fun B hB₁ hB₂ ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB₁
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hB₂
      have hcard := congrArg Finset.card hj
      rw [Finset.card_singleton, Finset.card_pair (by omega : j ≠ j + 1)] at hcard
      omega
  · intro B hBT
    refine homogeneousPotential_eq_zero φ₁ φ₂ (fun i hi ↦ hBT ?_) (fun i hi ↦ hBT ?_) ω
    · obtain ⟨k, hkB, hkI⟩ := Finset.not_disjoint_iff.1 B.property
      rw [hi, Finset.mem_singleton] at hkB
      exact Finset.mem_subtype.2 (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨k, hkI, hkB ▸ hi.symm⟩))
    · obtain ⟨k, hkB, hkI⟩ := Finset.not_disjoint_iff.1 B.property
      rw [hi, Finset.mem_insert, Finset.mem_singleton] at hkB
      rw [Finset.mem_Icc] at hkI
      exact Finset.mem_subtype.2 (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨i, Finset.mem_Icc.2 (by omega), hi.symm⟩))

/-- The single-site Hamiltonian of `homogeneousPotential φ₁ φ₂` at `i` is
`φ₁ (ω i) + φ₂ (ω (i - 1)) (ω i) + φ₂ (ω i) (ω (i + 1))`. -/
theorem hamiltonian_homogeneousPotential_singleton (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) (i : ℤ)
    (ω : ℤ → E) :
    (homogeneousPotential φ₁ φ₂).hamiltonian {i} ω =
      φ₁ (ω i) + φ₂ (ω (i - 1)) (ω i) + φ₂ (ω i) (ω (i + 1)) := by
  have hIcc : Finset.Icc (i - 1) i = {i - 1, i} := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← Finset.Icc_self i, hamiltonian_homogeneousPotential_Icc φ₁ φ₂ le_rfl ω,
    Finset.Icc_self, Finset.sum_singleton, hIcc, Finset.sum_pair (by omega : i - 1 ≠ i)]
  ring_nf

/-- The Gibbsian specification of a homogeneous nearest-neighbour potential on `ℤ` is positive
homogeneous Markov. -/
theorem isPositiveHomogeneousMarkov_gibbsSpecification_homogeneousPotential [Fintype E]
    [TopologicalSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]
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

/-- A homogeneous nearest-neighbour potential on `ℤ` over a finite spin space has at most one
Gibbs probability measure. -/
theorem subsingleton_gibbsMeasures_gibbsSpecification_homogeneousPotential [Finite E]
    [TopologicalSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) :
    (Potential.gibbsSpecification (Multiplicative ℤ)
      (isAbsSummable_homogeneousPotential φ₁ φ₂)).gibbsMeasures.Subsingleton := by
  rcases isEmpty_or_nonempty E with hE | hE
  · intro μ hμ
    have : IsProbabilityMeasure μ := (Specification.mem_gibbsMeasures_iff.1 hμ).1
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact hE.elim (ω.val 0)
  · have := Fintype.ofFinite E
    let Φ := homogeneousPotential φ₁ φ₂
    let hΦ := isAbsSummable_homogeneousPotential φ₁ φ₂
    let M : ℝ := max (Finset.univ.sup' Finset.univ_nonempty fun x ↦ |φ₁ x|)
      (Finset.univ.sup' Finset.univ_nonempty fun p : E × E ↦ |φ₂ p.1 p.2|)
    have hM0 : 0 ≤ M := le_trans (abs_nonneg (φ₁ (Classical.arbitrary E)))
      (le_trans (Finset.le_sup' (f := fun x ↦ |φ₁ x|) (Finset.mem_univ _)) (le_max_left _ _))
    have hM (B : Finset ℤ) (ω : ℤ → E) : |Φ B ω| ≤ M := by
      dsimp only [Φ]
      rw [homogeneousPotential_apply]
      split_ifs with h h₁ h₂
      · exact le_trans (Finset.le_sup' (f := fun x ↦ |φ₁ x|) (Finset.mem_univ _)) (le_max_left _ _)
      · exact le_trans (Finset.le_sup' (f := fun p : E × E ↦ |φ₂ p.1 p.2|)
          (Finset.mem_univ (_, _))) (le_max_right _ _)
      · simp [hM0]
      · simp [hM0]
    rw [← Potential.gibbsSpecificationWith_count (Γ := Multiplicative ℤ) hΦ]
    refine Specification.subsingleton_gibbsMeasures_of_absolutelyContinuous fun μ hμ ν hν ↦ ?_
    obtain ⟨_, hγμ⟩ := Specification.mem_gibbsMeasures_iff.1 hμ
    obtain ⟨_, hγν⟩ := Specification.mem_gibbsMeasures_iff.1 hν
    refine Measure.absolutelyContinuous_of_le_smul
      (Potential.le_smul_of_isGibbs_of_boundary_bounded
        (D := (2 ^ (2 * 1 + 1) + 2 ^ (2 * 1 + 1) : ℝ) * (2 * M)) hγμ hγν fun s ↦ ?_)
    let n : ℕ := s.sup Int.natAbs
    refine ⟨Finset.Icc (-(n : ℤ)) n, fun i hi ↦ Finset.mem_Icc.2 ?_,
      fun _ _ h ↦ Potential.abs_hamiltonian_sub_le_of_finiteRange_int (R := 1)
        (fun _ _ hr ↦ homogeneousPotential_eq_zero_of_one_lt_abs_sub φ₁ φ₂ hr _) hM h⟩
    have : i.natAbs ≤ n := Finset.le_sup (f := Int.natAbs) hi
    omega

end HomogeneousPotential

/-! ### Determining functions and consistency on `{0, 1}` -/

section DeterminingConsistency

variable [TopologicalSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The determining function of a positive homogeneous Markov specification sums to `1` over the
middle spin. -/
theorem IsPositiveHomogeneousMarkov.sum_eq_one [Fintype E]
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (hg : IsPositiveHomogeneousMarkov γ g) (x z : E) : ∑ y, g x y z = 1 := by
  let ω₀ : (⊤ : Subshift (Multiplicative ℤ) ℤ E) :=
    ⟨fun k ↦ if k = -1 then x else z, Subshift.mem_top _⟩
  have hunion : (⋃ y : E, {σ : (⊤ : Subshift (Multiplicative ℤ) ℤ E) | σ.val 0 = y}) = univ := by
    ext σ; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun y : E ↦
      {σ : (⊤ : Subshift (Multiplicative ℤ) ℤ E) | σ.val 0 = y}) := fun y₁ y₂ h ↦
    Set.disjoint_left.2 fun σ h₁ h₂ ↦ h (h₁.symm.trans h₂)
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (∑ y, g x y z) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ (hg.pos x y z).le,
      ← measure_univ (μ := γ.kernel {0} ω₀), ← hunion,
      measure_iUnion hdisj fun y ↦ Subshift.measurableSet_setOf_apply_eq 0 y, tsum_fintype]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hg.kernel_singleton_apply]
    simp [ω₀]
  exact ENNReal.ofReal_eq_one.1 h1.symm

/-- Single-site factorization of the two-site kernel `γ_{{0, 1}}` for a positive homogeneous Markov
specification with boundary `a` at `-1` and `z` elsewhere. -/
private theorem IsPositiveHomogeneousMarkov.kernel_pair_apply_singleton_eq_mul
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (hg : IsPositiveHomogeneousMarkov γ g) (a z : E) :
    ∃ (t₀ t₁ : E → ℝ≥0∞),
      ∀ x y : E,
        let base : ℤ → E := fun k ↦ if k = -1 then a else z
        let ω₀ : (⊤ : Subshift (Multiplicative ℤ) ℤ E) := ⟨base, Subshift.mem_top _⟩
        let cfg : (⊤ : Subshift (Multiplicative ℤ) ℤ E) :=
          ⟨Function.update (Function.update base 0 x) 1 y, Subshift.mem_top _⟩
        γ.kernel {0, 1} ω₀ {cfg} = ENNReal.ofReal (g a x y) * t₀ y ∧
          γ.kernel {0, 1} ω₀ {cfg} = ENNReal.ofReal (g x y z) * t₁ x := by
  let base : ℤ → E := fun k ↦ if k = -1 then a else z
  let ω₀ : (⊤ : Subshift (Multiplicative ℤ) ℤ E) := ⟨base, Subshift.mem_top _⟩
  let cfg (x y : E) : (⊤ : Subshift (Multiplicative ℤ) ℤ E) :=
    ⟨Function.update (Function.update base 0 x) 1 y, Subshift.mem_top _⟩
  refine ⟨fun y ↦ γ.kernel {0, 1} ω₀ {σ | ∀ k ∉ ({0} : Finset ℤ), σ.val k = (cfg a y).val k},
    fun x ↦ γ.kernel {0, 1} ω₀ {σ | ∀ k ∉ ({1} : Finset ℤ), σ.val k = (cfg x a).val k},
    fun x y ↦ ⟨?_, ?_⟩⟩
  · have h := γ.kernel_apply_singleton_eq_mul (Λ := {0, 1}) (i := 0) (by simp) ω₀ (cfg x y)
    have hset : {σ : (⊤ : Subshift (Multiplicative ℤ) ℤ E) |
        ∀ k ∉ ({0} : Finset ℤ), σ.val k = (cfg x y).val k} =
        {σ | ∀ k ∉ ({0} : Finset ℤ), σ.val k = (cfg a y).val k} := by
      ext σ; refine forall₂_congr fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by simpa using hk
      by_cases hk1 : k = 1 <;> simp [cfg, hk0, hk1]
    rw [hg.kernel_singleton_apply, hset] at h
    simpa [cfg, base] using h
  · have h := γ.kernel_apply_singleton_eq_mul (Λ := {0, 1}) (i := 1) (by simp) ω₀ (cfg x y)
    have hset : {σ : (⊤ : Subshift (Multiplicative ℤ) ℤ E) |
        ∀ k ∉ ({1} : Finset ℤ), σ.val k = (cfg x y).val k} =
        {σ | ∀ k ∉ ({1} : Finset ℤ), σ.val k = (cfg x a).val k} := by
      ext σ; refine forall₂_congr fun k hk ↦ ?_
      have hk1 : k ≠ 1 := by simpa using hk
      simp [cfg, hk1]
    rw [hg.kernel_singleton_apply, hset] at h
    simpa [cfg, base] using h

/-- Strict positivity and real-valued single-site factorization of the two-site kernel on
`{0, 1}`. -/
private theorem IsPositiveHomogeneousMarkov.exists_pair_weights [Finite E]
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (hg : IsPositiveHomogeneousMarkov γ g) (a z : E) :
    ∃ (r : E → E → ℝ) (s₀ s₁ : E → ℝ),
      (∀ y, s₀ y ≠ 0) ∧ (∀ x, s₁ x ≠ 0) ∧
      (∀ x y, r x y = g a x y * s₀ y) ∧ (∀ x y, r x y = g x y z * s₁ x) := by
  have := Fintype.ofFinite E
  let base : ℤ → E := fun k ↦ if k = -1 then a else z
  let ω₀ : (⊤ : Subshift (Multiplicative ℤ) ℤ E) := ⟨base, Subshift.mem_top _⟩
  let cfg (x y : E) : (⊤ : Subshift (Multiplicative ℤ) ℤ E) :=
    ⟨Function.update (Function.update base 0 x) 1 y, Subshift.mem_top _⟩
  let p (x y : E) : ℝ≥0∞ := γ.kernel {0, 1} ω₀ {cfg x y}
  obtain ⟨t₀, t₁, ht⟩ := hg.kernel_pair_apply_singleton_eq_mul a z
  have hp₀ (x y : E) : p x y = ENNReal.ofReal (g a x y) * t₀ y := (ht x y).1
  have hp₁ (x y : E) : p x y = ENNReal.ofReal (g x y z) * t₁ x := (ht x y).2
  have hsum : ∑ ζ : ({0, 1} : Finset ℤ) → E,
      γ.kernel {0, 1} ω₀ {⟨Function.updateFinset base {0, 1} ζ, Subshift.mem_top _⟩} = 1 := by
    have h := congrArg (· univ) (γ.kernel_eq_sum_updateFinset {0, 1} ω₀)
    simpa [Measure.sum_apply, smul_apply] using h.symm
  obtain ⟨ζ₀, -, hζ₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.symm ▸ one_ne_zero)
  have hcfgζ : (⟨Function.updateFinset base {0, 1} ζ₀, Subshift.mem_top _⟩ :
      (⊤ : Subshift (Multiplicative ℤ) ℤ E)) =
      cfg (ζ₀ ⟨0, by simp⟩) (ζ₀ ⟨1, by simp⟩) := by
    ext k
    by_cases hk1 : k = 1
    · subst hk1; simp [cfg]
    · by_cases hk0 : k = 0
      · subst hk0; simp [cfg]
      · have hk : k ∉ ({0, 1} : Finset ℤ) := by simp [hk0, hk1]
        simp [cfg, hk, hk0, hk1]
  have hp_pos (x y : E) : p x y ≠ 0 := by
    have h0 : p (ζ₀ ⟨0, by simp⟩) (ζ₀ ⟨1, by simp⟩) ≠ 0 := by dsimp only [p]; rwa [← hcfgζ]
    rw [hp₀] at h0
    have h1 : p x (ζ₀ ⟨1, by simp⟩) ≠ 0 := by
      rw [hp₀]
      exact mul_ne_zero (ENNReal.ofReal_pos.2 (hg.pos _ _ _)).ne' (right_ne_zero_of_mul h0)
    rw [hp₁] at h1
    rw [hp₁]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 (hg.pos _ _ _)).ne' (right_ne_zero_of_mul h1)
  have hr₀ (x y : E) : (p x y).toReal = g a x y * (t₀ y).toReal := by
    rw [hp₀, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg.pos _ _ _).le]
  have hr₁ (x y : E) : (p x y).toReal = g x y z * (t₁ x).toReal := by
    rw [hp₁, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg.pos _ _ _).le]
  refine ⟨fun x y ↦ (p x y).toReal, fun y ↦ (t₀ y).toReal, fun x ↦ (t₁ x).toReal,
    fun y ↦ right_ne_zero_of_mul (hr₀ a y ▸ (ENNReal.toReal_pos (hp_pos a y)
      (measure_ne_top _ _)).ne'),
    fun x ↦ right_ne_zero_of_mul (hr₁ x a ▸ (ENNReal.toReal_pos (hp_pos x a)
      (measure_ne_top _ _)).ne'),
    hr₀, hr₁⟩

/-- Consistency of the two-site kernel `γ_{{0, 1}}` with the single-site kernels `γ_{{0}}` and
`γ_{{1}}` relates the matrix `Q(x, y) = g(a, x, y) / g(a, a, y)` to the determining function `g`
(Georgii, proof of Theorem (3.5), stage 1). -/
private theorem IsPositiveHomogeneousMarkov.mul_determining_eq [Finite E]
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (hg : IsPositiveHomogeneousMarkov γ g) (a u v z : E) :
    g a u v / g a a v * (g a v z / g a a z) = g u v z * (g a u a / (g a a a * g u a z)) := by
  obtain ⟨r, s₀, s₁, hs₀, hs₁, hr₀, hr₁⟩ := hg.exists_pair_weights a z
  have hmul : g a u v * g a v z * (g a a a * g u a z) * (s₀ v * s₁ a * s₁ u * s₀ a) =
      g u v z * g a u a * (g a a v * g a a z) * (s₀ v * s₁ a * s₁ u * s₀ a) := by
    calc _ = (g a u v * s₀ v) * (g a v z * s₁ a) * (g a a a * s₀ a) * (g u a z * s₁ u) := by ring
      _ = r u v * r a v * r a a * r u a := by rw [← hr₀ u v, ← hr₁ a v, ← hr₀ a a, ← hr₁ u a]
      _ = (g u v z * s₁ u) * (g a u a * s₀ a) * (g a a v * s₀ v) * (g a a z * s₁ a) := by
            rw [← hr₁ u v, ← hr₀ u a, ← hr₀ a v, ← hr₁ a a]; ring
      _ = _ := by ring
  have hcancel := mul_right_cancel₀
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs₀ v) (hs₁ a)) (hs₁ u)) (hs₀ a)) hmul
  have hg1 := (hg.pos a a v).ne'; have hg2 := (hg.pos a a z).ne'
  have hg3 := (hg.pos a a a).ne'; have hg4 := (hg.pos u a z).ne'
  field_simp [hg1, hg2, hg3, hg4]
  linarith

/-- **Determining function in terms of the transition matrix** (Georgii, proof of Theorem (3.5),
stage 1): for any positive homogeneous Markov specification with determining function `g`, any
reference state `a`, any nonzero scalar `q` and any nowhere-zero vector `r`, the matrix
`P = transitionOfDetermining g a q r` satisfies `g(x, y, z) = P(x, y) P(y, z) / P²(x, z)`. -/
theorem IsPositiveHomogeneousMarkov.determining_eq_mul_div_sq [Fintype E]
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (hg : IsPositiveHomogeneousMarkov γ g) (a : E) {q : ℝ} (hq : q ≠ 0) {r : E → ℝ}
    (hr : ∀ x, r x ≠ 0) (x y z : E) :
    g x y z = transitionOfDetermining g a q r x y * transitionOfDetermining g a q r y z /
      (transitionOfDetermining g a q r * transitionOfDetermining g a q r) x z := by
  let Q : Matrix E E ℝ := Matrix.of fun u v ↦ g a u v / g a a v
  let P : Matrix E E ℝ := transitionOfDetermining g a q r
  have hQ_pos (u v : E) : 0 < Q u v := div_pos (hg.pos a u v) (hg.pos a a v)
  have hQ_mul (u v w : E) : Q u v * Q v w = g u v w * (g a u a / (g a a a * g u a w)) :=
    hg.mul_determining_eq a u v w
  have hQ2 (u w : E) : (Q * Q) u w = g a u a / (g a a a * g u a w) := by
    rw [Matrix.mul_apply]
    simp_rw [hQ_mul]
    rw [← Finset.sum_mul, hg.sum_eq_one u w, one_mul]
  have hQ2_pos : 0 < (Q * Q) x z := by
    rw [Matrix.mul_apply]
    exact Finset.sum_pos (fun v _ ↦ mul_pos (hQ_pos x v) (hQ_pos v z)) ⟨a, Finset.mem_univ a⟩
  have hP_mul (u v w : E) : P u v * P v w = r w / (q ^ 2 * r u) * (Q u v * Q v w) := by
    simp only [P, Q, transitionOfDetermining_apply, Matrix.of_apply]
    field_simp [hq, hr u, hr v, hr w]
  have hP2 : (P * P) x z = r z / (q ^ 2 * r x) * (Q * Q) x z := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ hP_mul x v z
  have hfac : r z / (q ^ 2 * r x) ≠ 0 :=
    div_ne_zero (hr z) (mul_ne_zero (pow_ne_zero 2 hq) (hr x))
  rw [hP_mul, hP2, mul_div_mul_left _ _ hfac, hQ_mul, hQ2,
    mul_div_cancel_right₀ _ (hQ2 x z ▸ hQ2_pos.ne')]

end DeterminingConsistency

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
  have h3 : Finset.Ico (a - 1) (b + 1) = Finset.Icc (a - 1) b := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hc, h1, Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), h2,
    Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), h3]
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

/-- On an interval `Icc c d`, the cylinder probability under a stationary Markov chain with
stationary vector `α` and transition matrix `P` is `α (y c) ∏_{i ∈ Ico c d} P (y i) (y (i + 1))`. -/
private theorem measure_cylinder_Icc_of_forall_setOf_add_eq [MeasurableSpace E]
    {P : Matrix E E ℝ} {α : E → ℝ} {ν : Measure (ℤ → E)}
    (hν : ∀ (i : ℤ) (n : ℕ) (x : Fin (n + 1) → E),
      ν {ω | ∀ k : Fin (n + 1), ω (i + k) = x k} =
        ENNReal.ofReal (α (x 0) * ∏ k : Fin n, P (x k.castSucc) (x k.succ)))
    {c d : ℤ} (hcd : c ≤ d) (y : ℤ → E) :
    ν (FullShift.cylinder (Finset.Icc c d) y) =
      ENNReal.ofReal (α (y c) * ∏ i ∈ Finset.Ico c d, P (y i) (y (i + 1))) := by
  let n : ℕ := (d - c).toNat
  have hcyl : FullShift.cylinder (Finset.Icc c d) y =
      {ω | ∀ k : Fin (n + 1), ω (c + k) = y (c + k)} := by
    ext ω
    simp only [FullShift.mem_cylinder, Finset.mem_Icc, mem_ofPred_eq]
    refine ⟨fun h k ↦ h (c + k) ⟨by omega, by omega⟩, fun h j hj ↦ ?_⟩
    have hjc : c + ((j - c).toNat : ℤ) = j := by omega
    simpa only [Fin.val_mk, hjc] using h ⟨(j - c).toNat, by omega⟩
  rw [hcyl, hν c n (fun k ↦ y (c + k))]
  congr 2
  · simp
  · refine Finset.prod_nbij (fun k : Fin n ↦ c + (k : ℤ)) (fun k _ ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_)
      (fun j hj ↦ ?_) (fun k _ ↦ ?_)
    · rw [Finset.mem_Ico]; omega
    · dsimp only at h
      exact Fin.ext (by omega)
    · rw [Finset.mem_coe, Finset.mem_Ico] at hj
      refine ⟨⟨(j - c).toNat, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
      dsimp only
      omega
    · simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_assoc]

end StationaryChainHelpers

section StationaryChainGibbs

variable [TopologicalSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]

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

end StationaryChainGibbs

/-! ### Georgii's Theorem (3.5) and Corollary (3.9) -/

section MainTheorems

variable [TopologicalSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]

omit [MeasurableSingletonClass E] in
/-- Pulling a probability measure on `ℤ → E` back to the full shift `⊤` gives a probability
measure whose pushforward along `Subtype.val` is the original measure. -/
private theorem map_comap_val_top (ν : Measure (ℤ → E)) [IsProbabilityMeasure ν] :
    (ν.comap (Subtype.val : (⊤ : Subshift (Multiplicative ℤ) ℤ E) → ℤ → E)).map Subtype.val = ν ∧
      IsProbabilityMeasure
        (ν.comap (Subtype.val : (⊤ : Subshift (Multiplicative ℤ) ℤ E) → ℤ → E)) := by
  have hemb : MeasurableEmbedding (Subtype.val : (⊤ : Subshift (Multiplicative ℤ) ℤ E) → ℤ → E) :=
    .subtypeVal Subshift.measurableSet_coe_top
  refine ⟨?_, hemb.isProbabilityMeasure_comap (ae_of_all _ fun ω ↦ ⟨⟨ω, Subshift.mem_top _⟩, rfl⟩)⟩
  ext A hA
  rw [Measure.map_apply hemb.measurable hA, hemb.comap_apply, image_preimage_eq_iff.2]
  simp [Subtype.range_coe_subtype]

/-- **Every positive stochastic matrix comes from a positive homogeneous Markov specification**
(Georgii, Theorem (3.5) and (3.11)): its determining function is
`g(x, y, z) = P(x, y) P(y, z) / P²(x, z)`, and the Gibbs probability measures of the specification
are precisely the stationary Markov chains of `P`. -/
theorem exists_isPositiveHomogeneousMarkov_of_stochastic [Fintype E]
    (P : Matrix E E ℝ) (hP : ∀ x y, 0 < P x y) (hs : ∀ x, ∑ y, P x y = 1) :
    ∃ γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E),
      IsPositiveHomogeneousMarkov γ (fun x y z ↦ P x y * P y z / (P * P) x z) ∧
      ∀ μ : Measure (⊤ : Subshift (Multiplicative ℤ) ℤ E), IsProbabilityMeasure μ →
        (γ.IsGibbs μ ↔ IsStationaryMarkovChain P (μ.map Subtype.val)) := by
  let γ := Potential.gibbsSpecification (Multiplicative ℤ)
    (isAbsSummable_homogeneousPotential 0 fun x y ↦ -Real.log (P x y))
  refine ⟨γ, isPositiveHomogeneousMarkov_gibbsSpecification_neg_log hP, fun μ hμ ↦ ?_⟩
  refine ⟨fun hγμ ↦ ?_, isGibbs_gibbsSpecification_neg_log_of_isStationaryMarkovChain hP⟩
  have : Nonempty E := ⟨(nonempty_of_isProbabilityMeasure μ).some.val 0⟩
  obtain ⟨ν, ⟨hνprob, hν⟩, -⟩ := existsUnique_isStationaryMarkovChain P hP hs
  let μ₀ : Measure (⊤ : Subshift (Multiplicative ℤ) ℤ E) := ν.comap Subtype.val
  obtain ⟨hμ₀_map, hμ₀_prob⟩ := map_comap_val_top ν
  have hμ₀_gibbs : γ.IsGibbs μ₀ :=
    isGibbs_gibbsSpecification_neg_log_of_isStationaryMarkovChain hP (hμ₀_map.symm ▸ hν)
  have heq : μ = μ₀ := subsingleton_gibbsMeasures_gibbsSpecification_homogeneousPotential 0 _
    (Specification.mem_gibbsMeasures_iff.2 ⟨hμ, hγμ⟩)
    (Specification.mem_gibbsMeasures_iff.2 ⟨hμ₀_prob, hμ₀_gibbs⟩)
  rwa [heq, hμ₀_map]

/-- **Georgii, Theorem (3.5), (3.6) and (3.7).** A positive homogeneous Markov specification on a
nonempty finite spin space has exactly one Gibbs probability measure. For every reference state
`a`, every scalar `q` and every entrywise positive eigenvector `r` of
`Q(x, y) = g(a, x, y) / g(a, a, y)` with `Q *ᵥ r = q • r`, the eigenvalue `q` is positive, the
transition matrix `P = transitionOfDetermining g a q r` is stochastic with positive entries, and
the Gibbs measure is its stationary Markov chain. -/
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
    let P := transitionOfDetermining g a q r
    have hP : ∀ x y, 0 < P x y := transitionOfDetermining_pos (fun x y ↦ hg.pos a x y) hq hr
    have hs : ∀ x, ∑ y, P x y = 1 :=
      sum_transitionOfDetermining_apply_eq_one hq.ne' (fun x ↦ (hr x).ne') hQ
    obtain ⟨γ', hγ', hiff⟩ := exists_isPositiveHomogeneousMarkov_of_stochastic P hP hs
    have hg_eq : (fun x y z ↦ P x y * P y z / (P * P) x z) = g := by
      ext x y z
      exact (hg.determining_eq_mul_div_sq a hq.ne' (fun u ↦ (hr u).ne') x y z).symm
    have hγeq : γ = γ' := eq_of_isPositiveHomogeneousMarkov hg (hg_eq ▸ hγ')
    exact ⟨hP, hs, hγeq ▸ hiff⟩
  refine ⟨?_, fun a q r hr hQ ↦ ?_⟩
  · let a : E := Classical.arbitrary E
    obtain ⟨q, -, r, hr, hQ⟩ := Matrix.exists_mulVec_eq_smul_of_pos
      (A := Matrix.of fun x y ↦ g a x y / g a a y) fun x y ↦
        div_pos (hg.pos a x y) (hg.pos a a y)
    obtain ⟨hP, hs, hiff⟩ := heigen a q r hr hQ
    let P := transitionOfDetermining g a q r
    obtain ⟨ν, ⟨hνprob, hν⟩, hνuniq⟩ := existsUnique_isStationaryMarkovChain P hP hs
    let μ : Measure (⊤ : Subshift (Multiplicative ℤ) ℤ E) := ν.comap Subtype.val
    obtain ⟨hμ_map, hμ_prob⟩ := map_comap_val_top ν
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
    · let a : E := Classical.arbitrary E
      let P := transitionOfDetermining g a (1 : ℝ) (fun _ ↦ 1)
      have hP : ∀ x y, 0 < P x y :=
        transitionOfDetermining_pos (fun x y ↦ hg.pos a x y) one_pos fun _ ↦ one_pos
      have hγ' := isPositiveHomogeneousMarkov_gibbsSpecification_neg_log hP
      have hg_eq : (fun x y z ↦ P x y * P y z / (P * P) x z) = g := by
        ext x y z
        exact (hg.determining_eq_mul_div_sq a one_ne_zero (fun _ ↦ one_ne_zero) x y z).symm
      exact ⟨0, fun x y ↦ -Real.log (P x y),
        eq_of_isPositiveHomogeneousMarkov hg (hg_eq ▸ hγ')⟩
  · rintro ⟨φ₁, φ₂, rfl⟩
    exact ⟨_, isPositiveHomogeneousMarkov_gibbsSpecification_homogeneousPotential φ₁ φ₂⟩

end MainTheorems

end TauCeti
