/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.InformationTheory.Coding.Krawtchouk.Basic
public import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk.Step
public import TauCeti.Probability.MarkovChain.Lumpability
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Data.Fintype.BoolFun
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.MarkovChain.KemenyConstant.Basic

/-!
# The Ehrenfest chain

There are `n` balls in two urns, and at each step a uniform ball is moved to the other urn. The
*Ehrenfest chain* `TauCeti.Probability.ehrenfestChain n` is the number of balls in the first urn: a
chain on `{0, …, n}` which moves from `k` to `k - 1` with probability `k/n` and to `k + 1` with
probability `(n - k)/n`.

Recording for each ball the urn that contains it gives the simple random walk
`TauCeti.Probability.hypercubeStep n` on the hypercube `Fin n → Bool`, and the number of ones
`TauCeti.Probability.countTrue` lumps this walk onto the Ehrenfest chain
(`TauCeti.Probability.isLumping_hypercubeStep_ehrenfestChain`), by the block condition of Kemeny and
Snell. Likewise the lazy walk `TauCeti.Probability.hypercubeWalk n` lumps onto the lazy Ehrenfest
chain. The Ehrenfest chain inherits irreducibility and a reversible law from the walk: the image of
the uniform law, which is the binomial law with masses `(n choose k) / 2ⁿ`.

The eigenvalues of the walk are the numbers `1 - 2k/n`, for `0 ≤ k ≤ n`, with multiplicities
`n.choose k`. The sum of the eigenfunctions `x ↦ ∏ i ∈ S, spin x i` over the sets `S` with `k`
elements only depends on the number of ones: it is the binary Krawtchouk polynomial
`TauCeti.krawtchouk 2 n k`. For `k ≤ n` its value at `0` is `n.choose k ≠ 0`, so it is an
eigenfunction of the Ehrenfest chain. Hence the Ehrenfest chain has the same eigenvalues, each with
multiplicity one. Its Kemeny constant is therefore `(n/2) H_n`, with `H_n` the harmonic number,
against `(n/2) ∑_{k=1}^n (n choose k) / k` for the walk on the hypercube.

## Main definitions

* `TauCeti.Probability.ehrenfestChain n`: the transition kernel of the chain.
* `TauCeti.Probability.countTrue`: the number of ones of a vertex of the hypercube.

## Main statements

* `TauCeti.Probability.isLumping_hypercubeStep_ehrenfestChain`,
  `TauCeti.Probability.isLumping_hypercubeWalk_lazyKernel_ehrenfestChain`: the simple walk and the
  lazy walk on the hypercube lump onto the Ehrenfest chain and its lazy version.
* `TauCeti.Probability.isReversible_ehrenfestChain`,
  `TauCeti.Probability.map_countTrue_uniformOn_real_singleton`: the binomial law is reversible.
* `TauCeti.Probability.transitionMatrix_ehrenfestChain_mulVec_krawtchouk`: the eigenfunctions, which
  are the binary Krawtchouk polynomials of degree `k ≤ n`.
* `TauCeti.Probability.charpoly_transitionMatrix_ehrenfestChain`: the characteristic polynomial is
  `∏_{k=0}^n (X - (1 - 2k/n))`.
* `TauCeti.Probability.trace_fundamentalMatrix_ehrenfestChain`: Kemeny's constant is `(n/2) H_n`.

## References

* J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960, §6.3 for lumpability and
  §7.3 for the Ehrenfest chain.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 2.3 for the Ehrenfest urn and its
  relation to the hypercube, and Lemma 12.9 for the eigenfunctions of a lumped chain.
-/

public section

open Finset MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal Matrix

namespace TauCeti.Probability

/-! ### The number of ones -/

/-- The number of coordinates of a vertex of the hypercube `Fin n → Bool` that are equal to
`true`, as an element of `{0, …, n}`. -/
def countTrue {n : ℕ} (x : Fin n → Bool) : Fin (n + 1) :=
  ⟨#{i | x i = true}, Nat.lt_succ_of_le (card_finset_fin_le _)⟩

/-- The value of `countTrue x` is the number of coordinates of `x` equal to `true`. -/
@[simp]
theorem val_countTrue {n : ℕ} (x : Fin n → Bool) : (countTrue x : ℕ) = #{i | x i = true} := (rfl)

/-- The numbers of ones and of zeros of a vertex of the hypercube add up to its dimension. -/
private theorem val_countTrue_add_card_false {n : ℕ} (x : Fin n → Bool) :
    (countTrue x : ℕ) + #{i | x i = false} = n := by
  simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (x · = true)

/-- Flipping a one lowers the number of ones by one. -/
theorem countTrue_bitFlip_of_true {n : ℕ} {x : Fin n → Bool} {i : Fin n} (h : x i = true) :
    countTrue (bitFlip i x) = countTrue x - 1 := by
  have h₁ := val_countTrue_add_card_false x
  have h₂ := val_countTrue_add_card_false (bitFlip i x)
  rw [card_false_bitFlip_of_true i h] at h₂
  have h₀ : countTrue x ≠ 0 := fun h₀ ↦ by
    rw [h₀, Fin.val_zero] at h₁
    omega
  refine Fin.ext ?_
  rw [Fin.val_sub_one_of_ne_zero h₀]
  omega

/-- Flipping a zero raises the number of ones by one. -/
theorem countTrue_bitFlip_of_false {n : ℕ} {x : Fin n → Bool} {i : Fin n} (h : x i = false) :
    countTrue (bitFlip i x) = countTrue x + 1 := by
  rw [← sub_eq_iff_eq_add, ← countTrue_bitFlip_of_true (i := i) (by simp [h]), bitFlip_bitFlip]

/-- There are `n.choose k` vertices of the hypercube with `k` ones. -/
theorem card_filter_countTrue_eq {n : ℕ} (k : Fin (n + 1)) :
    #{x : Fin n → Bool | countTrue x = k} = n.choose k := by
  simpa [Fin.ext_iff] using
    Fintype.card_filter_card_eq_true_and_forall_mem (∅ : Finset (Fin n)) (Nat.zero_le k)

/-- Every number in `{0, …, n}` is the number of ones of a vertex of the hypercube. -/
theorem countTrue_surjective (n : ℕ) :
    Function.Surjective (countTrue : (Fin n → Bool) → Fin (n + 1)) := fun k ↦ by
  have h : 0 < #{x : Fin n → Bool | countTrue x = k} := by
    rw [card_filter_countTrue_eq]
    exact Nat.choose_pos (Nat.le_of_lt_succ k.is_lt)
  obtain ⟨x, hx⟩ := card_pos.1 h
  exact ⟨x, by simpa using hx⟩

/-- The number of ones of a uniform vertex of the hypercube is binomial: it is `k` with probability
`(n choose k) / 2ⁿ`. -/
theorem map_countTrue_uniformOn_real_singleton {n : ℕ} (k : Fin (n + 1)) :
    ((uniformOn (Set.univ : Set (Fin n → Bool))).map countTrue).real {k} = n.choose k / 2 ^ n := by
  rw [map_measureReal_apply .of_discrete (measurableSet_singleton k), ← card_filter_countTrue_eq,
    show countTrue ⁻¹' {k} = ((univ.filter fun x : Fin n → Bool ↦ countTrue x = k : Finset _) :
      Set (Fin n → Bool)) by ext; simp, uniformOn_univ_real_finset]
  simp

/-! ### The chain -/

/-- The Ehrenfest chain: from the number `k` of balls in the first of two urns that contain `n`
balls in total, it moves to `k - 1` with probability `k/n` and to `k + 1` with probability
`(n - k)/n`. The subtraction at `k = 0` and the addition at `k = n` are cyclic, but these moves have
probability `0`. For `n = 0` there is no ball to move, and the kernel is `0`. -/
noncomputable def ehrenfestChain (n : ℕ) : Kernel (Fin (n + 1)) (Fin (n + 1)) :=
  Kernel.ofFunOfCountable fun k ↦ ((k : ℕ) / n : ℝ≥0∞) • Measure.dirac (k - 1) +
    ((n - k : ℕ) / n : ℝ≥0∞) • Measure.dirac (k + 1)

/-- The rows of the Ehrenfest chain. -/
@[simp]
theorem ehrenfestChain_apply (n : ℕ) (k : Fin (n + 1)) :
    ehrenfestChain n k = ((k : ℕ) / n : ℝ≥0∞) • Measure.dirac (k - 1) +
      ((n - k : ℕ) / n : ℝ≥0∞) • Measure.dirac (k + 1) := (rfl)

/-- **The hypercube lumps onto the Ehrenfest chain.** The simple random walk on the hypercube lumps
by the number of ones onto the Ehrenfest chain. -/
theorem isLumping_hypercubeStep_ehrenfestChain (n : ℕ) :
    (hypercubeStep n).IsLumping countTrue (ehrenfestChain n) := by
  refine Kernel.isLumping_def.2 fun x t ↦ ?_
  have hcard : #{i | ¬x i = true} = n - countTrue x := by
    rw [val_countTrue, filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ,
      Fintype.card_fin]
  have hmeas (ν : Measure (Fin n → Bool)) : AEMeasurable countTrue ν :=
    Measurable.of_discrete.aemeasurable
  rw [← Measure.map_apply .of_discrete (measurableSet_singleton t), hypercubeStep_apply,
    Measure.map_smul (hf := hmeas _), Measure.map_finset_sum (hmeas _), ehrenfestChain_apply]
  have hmap (i : Fin n) : (Measure.dirac (bitFlip i x)).map countTrue =
      if x i = true then Measure.dirac (countTrue x - 1) else Measure.dirac (countTrue x + 1) := by
    rw [Measure.map_dirac' .of_discrete]
    split_ifs with h
    · rw [countTrue_bitFlip_of_true h]
    · rw [countTrue_bitFlip_of_false (by simpa using h)]
  simp only [hmap, sum_ite, sum_const, hcard, ← val_countTrue, smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.div_eq_inv_mul]

instance (n : ℕ) [NeZero n] : IsMarkovKernel (ehrenfestChain n) :=
  (isLumping_hypercubeStep_ehrenfestChain n).isMarkovKernel .of_discrete (countTrue_surjective n)

/-- For `n ≥ 1`, the lazy random walk on the hypercube lumps by the number of ones onto the lazy
Ehrenfest chain. -/
theorem isLumping_hypercubeWalk_lazyKernel_ehrenfestChain (n : ℕ) [NeZero n] :
    (hypercubeWalk n).IsLumping countTrue (ehrenfestChain n).lazyKernel := by
  rw [hypercubeWalk_eq_lazyKernel]
  exact (isLumping_hypercubeStep_ehrenfestChain n).lazyKernel .of_discrete

instance (n : ℕ) : IsFiniteKernel (ehrenfestChain n) := by
  refine ⟨(hypercubeStep n).bound, (hypercubeStep n).bound_lt_top,
    (countTrue_surjective n).forall.2 fun x ↦ ?_⟩
  rw [← (isLumping_hypercubeStep_ehrenfestChain n).map_apply .of_discrete,
    Measure.map_apply .of_discrete .univ, Set.preimage_univ]
  exact (hypercubeStep n).measure_le_bound x _

/-- One step of the Ehrenfest chain on functions. -/
theorem transitionMatrix_ehrenfestChain_mulVec {n : ℕ} (g : Fin (n + 1) → ℝ) :
    (ehrenfestChain n).transitionMatrix *ᵥ g =
      fun k : Fin (n + 1) ↦ (k : ℕ) / n * g (k - 1) + (n - (k : ℕ)) / n * g (k + 1) := by
  rw [Kernel.transitionMatrix_mulVec]
  ext k
  have hk : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.is_lt
  have h₀ (a : ℕ) (ha : a ≤ n) : (a / n : ℝ≥0∞) ≠ ∞ := by
    obtain rfl | hn := eq_or_ne n 0
    · simp [Nat.le_zero.1 ha]
    · exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast hn)
  rw [ehrenfestChain_apply, integral_add_measure
    (Integrable.of_finite.smul_measure (h₀ _ hk)) (Integrable.of_finite.smul_measure
      (h₀ _ (Nat.sub_le _ _))), integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_sub hk, smul_eq_mul]

/-- The transition probabilities of the Ehrenfest chain. -/
theorem transitionMatrix_ehrenfestChain_apply {n : ℕ} (k l : Fin (n + 1)) :
    (ehrenfestChain n).transitionMatrix k l =
      (if k - 1 = l then ((k : ℕ) / n : ℝ) else 0) +
        if k + 1 = l then ((n - (k : ℕ)) / n : ℝ) else 0 := by
  have h := congrFun (transitionMatrix_ehrenfestChain_mulVec (n := n) (Pi.single l 1)) k
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at h
  simp only [h, Pi.single_apply, mul_ite, mul_one, mul_zero]

/-- The Ehrenfest chain is irreducible. -/
instance (n : ℕ) : Kernel.IsIrreducible Measure.count (ehrenfestChain n) :=
  (isLumping_hypercubeStep_ehrenfestChain n).isIrreducible .of_discrete inferInstance
    (countTrue_surjective n)

/-- The Ehrenfest chain is reversible for the law of the number of ones of a uniform vertex of the
hypercube, which is a binomial law
(`TauCeti.Probability.map_countTrue_uniformOn_real_singleton`). -/
theorem isReversible_ehrenfestChain (n : ℕ) :
    (ehrenfestChain n).IsReversible
      ((uniformOn (Set.univ : Set (Fin n → Bool))).map countTrue) :=
  (isLumping_hypercubeStep_ehrenfestChain n).isReversible_map .of_discrete
    (isReversible_hypercubeStep n)

/-! ### The spectrum and Kemeny's constant -/

/-- The sum of the products of `k` spins of a vertex of the hypercube is the value of the binary
Krawtchouk polynomial of degree `k` at the number of ones. -/
theorem sum_powersetCard_prod_spin {n : ℕ} (k : ℕ) (x : Fin n → Bool) :
    ∑ S ∈ univ.powersetCard k, ∏ i ∈ S, spin x i = krawtchouk 2 n k (countTrue x) := by
  have h := krawtchouk_hammingDist_eq_sum x (fun _ ↦ false) 2 k
  rw [Fintype.card_fin] at h
  have hdist : hammingDist x (fun _ ↦ false) = countTrue x := by simp [hammingDist]
  rw [← hdist, h]
  push_cast
  refine sum_congr rfl fun S _ ↦ prod_congr rfl fun i _ ↦ ?_
  cases hi : x i <;> norm_num [spin_def, hi]

/-- **The eigenfunctions of the Ehrenfest chain.** One step of the Ehrenfest chain multiplies the
binary Krawtchouk polynomial of degree `k` by `1 - 2k/n`. For `k ≤ n` this polynomial does not
vanish at `0` (`TauCeti.krawtchouk_zero_right`), so it is an eigenfunction with eigenvalue
`1 - 2k/n`; for `k > n` it is zero on `{0, …, n}` (`TauCeti.krawtchouk_eq_zero_of_lt`), and the
identity is trivial. -/
theorem transitionMatrix_ehrenfestChain_mulVec_krawtchouk (n k : ℕ) [NeZero n] :
    (ehrenfestChain n).transitionMatrix *ᵥ (fun j ↦ (krawtchouk 2 n k j : ℝ)) =
      (1 - 2 * k / n : ℝ) • fun j : Fin (n + 1) ↦ (krawtchouk 2 n k j : ℝ) := by
  refine (countTrue_surjective n).injective_comp_right ?_
  have hcomp : (fun j : Fin (n + 1) ↦ (krawtchouk 2 n k j : ℝ)) ∘ countTrue =
      ∑ S ∈ univ.powersetCard k, fun x : Fin n → Bool ↦ ∏ i ∈ S, spin x i := by
    ext x
    simp [← sum_powersetCard_prod_spin, -val_countTrue]
  beta_reduce
  rw [← (isLumping_hypercubeStep_ehrenfestChain n).transitionMatrix_mulVec_comp, Pi.smul_comp,
    hcomp, Matrix.mulVec_sum, smul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [transitionMatrix_hypercubeStep_mulVec_prod_spin, (mem_powersetCard.1 hS).2]

/-- **The characteristic polynomial of the Ehrenfest chain.** For `n ≥ 1`, the eigenvalues are the
numbers `1 - 2k/n` for `0 ≤ k ≤ n`, each with multiplicity one. -/
theorem charpoly_transitionMatrix_ehrenfestChain (n : ℕ) [NeZero n] :
    (ehrenfestChain n).transitionMatrix.charpoly =
      ∏ k ∈ range (n + 1), (X - C (1 - 2 * k / n : ℝ)) := by
  have hn := NeZero.ne (n : ℝ)
  have heig (k : Fin (n + 1)) :
      Module.End.HasEigenvector (ehrenfestChain n).transitionMatrix.mulVecLin
        (1 - 2 * (k : ℕ) / n) fun j : Fin (n + 1) ↦ (krawtchouk 2 n k j : ℝ) := by
    refine ⟨Module.End.mem_eigenspace_iff.2
      (transitionMatrix_ehrenfestChain_mulVec_krawtchouk n k), fun h ↦ ?_⟩
    have h₀ := congrFun h 0
    simp [(Nat.choose_pos (Nat.le_of_lt_succ k.is_lt)).ne'] at h₀
  have hinj : Function.Injective fun k : Fin (n + 1) ↦ (1 - 2 * (k : ℕ) / n : ℝ) := fun k l h ↦ by
    have h' : ((k : ℕ) : ℝ) = (l : ℕ) := by
      field_simp at h
      linarith
    exact Fin.ext (by exact_mod_cast h')
  have hli := Module.End.eigenvectors_linearIndependent' _ _ hinj _ heig
  rw [← Matrix.charpoly_mulVecLin, LinearMap.charpoly_eq_prod_of_apply_eq_smul
    (basisOfLinearIndependentOfCardEqFinrank hli (by simp))
    (d := fun k : Fin (n + 1) ↦ (1 - 2 * (k : ℕ) / n : ℝ)) fun k ↦ ?_,
    Fin.prod_univ_eq_prod_range (fun k ↦ X - C (1 - 2 * (k : ℝ) / n))]
  simpa using (heig k).apply_eq_smul

/-- **Kemeny's constant of the Ehrenfest chain.** For `n ≥ 1` and any probability measure `π`, the
trace of the fundamental matrix is `(n/2) H_n`, where `H_n` is the harmonic number. -/
theorem trace_fundamentalMatrix_ehrenfestChain {n : ℕ} [NeZero n] (π : Measure (Fin (n + 1)))
    [IsProbabilityMeasure π] :
    ((ehrenfestChain n).fundamentalMatrix π).trace = n / 2 * harmonic n := by
  have hn := NeZero.ne (n : ℝ)
  rw [Kernel.trace_fundamentalMatrix_eq_sum_of_charpoly_eq (s := range n)
    (μ := fun k ↦ 1 - 2 * (k + 1 : ℕ) / n) (m := fun _ ↦ 1), harmonic, Rat.cast_sum, mul_sum]
  · refine sum_congr rfl fun k _ ↦ ?_
    push_cast
    field_simp
    ring
  · rw [charpoly_transitionMatrix_ehrenfestChain, prod_range_succ', mul_comm]
    simp

end TauCeti.Probability
