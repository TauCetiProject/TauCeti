/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Probability.MarkovChain.MetricPoincare.FrechetVariance
import TauCeti.Analysis.Convex.DoublyStochasticMatrix

/-!
# Random rounds of midpoint averaging

Let `m` be a midpoint map on a pseudometric space `X` satisfying the CN inequality, for instance the
midpoint of a CAT(0) space. One round of midpoint averaging along a permutation `σ` of a finite set
`V` replaces a map `f : V → X` by `f^σ x = m (f x) (f (σ x))`. This file bounds what happens to the
pairwise energy `Var` and to the Fréchet variance `V*` of `f`, for the squared distance:

* one round decreases `Var` by at least half, and `V*` by at least a quarter, of the energy
  `Σ_x π x d(f x, f (σ x))²` of `σ`;
* if the permutations are drawn independently from a probability `μ` whose kernel
  `P x y = μ {σ | σ x = y}` satisfies a Poincaré inequality `Var g ≤ K E(P; g)` for all
  `g : V → X`, then after `t` rounds both quantities have decreased in expectation by the factor
  `(1 - 1 / (2 K)) ^ t`.

The Poincaré inequality is only assumed for maps into the given space `X`. The space need not be
complete, and no barycenter is used.

## Main definitions

* `TauCeti.uniformWeights V`: the weights `1 / |V|` on a finite set.
* `TauCeti.permKernel μ`: the matrix `Σ_σ μ σ • σ.permMatrix ℝ`.
* `TauCeti.midpointRound m f σ`, `TauCeti.midpointRun m f σ`: the map after one round along `σ`, and
  after the rounds along `σ 0, …, σ (t - 1)`.
* `TauCeti.runExpect μ t F`: the expectation of `F` over `t` independent draws from `μ`.

## Main results

* `TauCeti.IsCNMidpoint.pairEnergy_midpointRound_le`,
  `TauCeti.IsCNMidpoint.frechetVariance_midpointRound_le`: the effect of one round.
* `TauCeti.IsCNMidpoint.runExpect_pairEnergy_midpointRun_le`,
  `TauCeti.IsCNMidpoint.runExpect_frechetVariance_midpointRun_le`: geometric decay of `Var` and of
  `V*` under a Poincaré inequality.
* `TauCeti.IsCNMidpoint.sum_runExpect_kernelEnergy_midpointRun_le`: without a Poincaré inequality,
  the energies along the whole run add up to at most twice the initial pairwise energy.

## References

* M. Mendel and A. Naor, *Nonlinear spectral calculus and super-expanders*, Publ. Math. IHÉS 119
  (2014), 1--95.
-/

public section

noncomputable section

open Equiv Finset Matrix

namespace Matrix

open TauCeti

variable {V X : Type*} [Fintype V] [DecidableEq V]

/-- The energy along a permutation matrix is the weighted sum of the kernel over the pairs
`(x, σ x)`. -/
theorem kernelEnergy_permMatrix (σ : Perm V) (π : V → ℝ) (K : X → X → ℝ) (f g : V → X) :
    (σ.permMatrix ℝ).kernelEnergy π K f g = ∑ x, π x * K (f x) (g (σ x)) := by
  simp [kernelEnergy_def, PEquiv.toMatrix_apply]

end Matrix

namespace TauCeti

/-! ### Uniform weights and the kernel of a law on permutations -/

/-- The uniform probability on a finite set `V`, as a vector of weights: `1 / |V|` at each point. -/
def uniformWeights (V : Type*) [Fintype V] : V → ℝ := fun _ => (Fintype.card V : ℝ)⁻¹

@[simp]
theorem uniformWeights_apply {V : Type*} [Fintype V] (x : V) :
    uniformWeights V x = (Fintype.card V : ℝ)⁻¹ := (rfl)

theorem uniformWeights_nonneg {V : Type*} [Fintype V] (x : V) : 0 ≤ uniformWeights V x := by
  simp

theorem sum_uniformWeights (V : Type*) [Fintype V] [Nonempty V] :
    ∑ x, uniformWeights V x = 1 := by
  simp

variable {V X : Type*} [Fintype V] [DecidableEq V]

/-- The kernel `Σ_σ μ σ • σ.permMatrix ℝ` of a weight `μ` on the permutations of `V`. If `μ` is a
probability, its entry at `(x, y)` is the probability that `σ x = y`. -/
def permKernel (μ : Perm V → ℝ) : Matrix V V ℝ := ∑ σ, μ σ • σ.permMatrix ℝ

/-- The defining formula of the kernel of a law on permutations. -/
theorem permKernel_def (μ : Perm V → ℝ) : permKernel μ = ∑ σ, μ σ • σ.permMatrix ℝ := (rfl)

/-- The entry of `permKernel μ` at `(x, y)` is the mass of the permutations with `σ x = y`. -/
theorem permKernel_apply (μ : Perm V → ℝ) (x y : V) :
    permKernel μ x y = ∑ σ with σ x = y, μ σ := by
  simp [permKernel_def, Matrix.sum_apply, PEquiv.toMatrix_apply, Finset.sum_filter]

/-- The kernel of a probability on permutations is doubly stochastic. -/
theorem permKernel_mem_doublyStochastic {μ : Perm V → ℝ} (hμ : ∀ σ, 0 ≤ μ σ)
    (hμ1 : ∑ σ, μ σ = 1) : permKernel μ ∈ doublyStochastic ℝ V :=
  sum_smul_permMatrix_mem_doublyStochastic (fun σ _ => hμ σ) hμ1

/-- The energy along `permKernel μ` is the average over `μ` of the energies along the
permutations. -/
theorem kernelEnergy_permKernel (μ : Perm V → ℝ) (π : V → ℝ) (K : X → X → ℝ) (f g : V → X) :
    (permKernel μ).kernelEnergy π K f g =
      ∑ σ, μ σ * (σ.permMatrix ℝ).kernelEnergy π K f g := by
  simp only [kernelEnergy_def, permKernel_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => by ring

/-! ### One round -/

section Round

variable {V X : Type*} (m : X → X → X)

/-- One **round of midpoint averaging** along the permutation `σ`: the map `f` is replaced by
`x ↦ m (f x) (f (σ x))`. -/
def midpointRound (f : V → X) (σ : Perm V) : V → X := fun x => m (f x) (f (σ x))

@[simp]
theorem midpointRound_apply (f : V → X) (σ : Perm V) (x : V) :
    midpointRound m f σ x = m (f x) (f (σ x)) := (rfl)

/-- The **run of midpoint averaging** from `f` along the permutations `σ 0, …, σ (t - 1)`, one round
after the other in this order. -/
def midpointRun (f : V → X) {t : ℕ} (σ : Fin t → Perm V) : V → X :=
  (List.ofFn σ).foldl (midpointRound m) f

/-- The run along no permutation is the initial map. -/
@[simp]
theorem midpointRun_zero (f : V → X) (σ : Fin 0 → Perm V) : midpointRun m f σ = f := by
  simp [midpointRun]

/-- A run is its first round followed by the run along the remaining permutations. -/
@[simp]
theorem midpointRun_cons (f : V → X) {t : ℕ} (τ : Perm V) (σ : Fin t → Perm V) :
    midpointRun m f (Fin.cons τ σ : Fin (t + 1) → Perm V) =
      midpointRun m (midpointRound m f τ) σ := by
  simp [midpointRun, List.ofFn_succ]

/-- A run is the run along all permutations but the last, followed by the last round. -/
@[simp]
theorem midpointRun_snoc (f : V → X) {t : ℕ} (σ : Fin t → Perm V) (τ : Perm V) :
    midpointRun m f (Fin.snoc σ τ : Fin (t + 1) → Perm V) =
      midpointRound m (midpointRun m f σ) τ := by
  rw [midpointRun, List.ofFn_succ', List.concat_eq_append, List.foldl_concat]
  simp [midpointRun]

end Round

namespace IsCNMidpoint

variable [PseudoMetricSpace X] {m : X → X → X} {π : V → ℝ} {σ : Perm V}

/-- One round of midpoint averaging along a permutation that preserves the weights: the weighted sum
of the squared distances from any point `z` decreases by at least a quarter of the energy along the
permutation. -/
theorem sum_mul_dist_sq_midpointRound_le (hm : IsCNMidpoint m) (hπ : ∀ x, 0 ≤ π x)
    (hσ : ∀ x, π (σ x) = π x) (f : V → X) (z : X) :
    ∑ x, π x * dist z (midpointRound m f σ x) ^ 2 ≤
      ∑ x, π x * dist z (f x) ^ 2 - (σ.permMatrix ℝ).kernelEnergy π (distPow X 2) f f / 4 := by
  have hsum : ∑ x, π x * dist z (f (σ x)) ^ 2 = ∑ x, π x * dist z (f x) ^ 2 := by
    rw [← Equiv.sum_comp σ fun x => π x * dist z (f x) ^ 2]
    simp only [hσ]
  calc ∑ x, π x * dist z (midpointRound m f σ x) ^ 2
      ≤ ∑ x, ((π x * dist z (f x) ^ 2 + π x * dist z (f (σ x)) ^ 2) / 2 -
          π x * dist (f x) (f (σ x)) ^ 2 / 4) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h := mul_le_mul_of_nonneg_left (hm.dist_sq_le (f x) (f (σ x)) z) (hπ x)
        rw [midpointRound_apply]
        linarith
    _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib,
          hsum, add_self_div_two, kernelEnergy_permMatrix]
        simp only [distPow_two]

/-- **One round of midpoint averaging decreases the pairwise energy** by at least half of the energy
along the permutation, for a probability vector of weights that the permutation preserves. -/
theorem pairEnergy_midpointRound_le (hm : IsCNMidpoint m) (hπ : ∀ x, 0 ≤ π x)
    (hπ1 : ∑ x, π x = 1) (hσ : ∀ x, π (σ x) = π x) (f : V → X) :
    pairEnergy π (distPow X 2) (midpointRound m f σ) (midpointRound m f σ) ≤
      pairEnergy π (distPow X 2) f f -
        (σ.permMatrix ℝ).kernelEnergy π (distPow X 2) f f / 2 := by
  set E := (σ.permMatrix ℝ).kernelEnergy π (distPow X 2) f f
  -- Average the estimate for one point `z` over the values `z = g x` of a map `g`.
  have key (g : V → X) : pairEnergy π (distPow X 2) g (midpointRound m f σ) ≤
      pairEnergy π (distPow X 2) g f - E / 4 := by
    simp only [pairEnergy_distPow_two]
    calc ∑ x, π x * ∑ y, π y * dist (g x) (midpointRound m f σ y) ^ 2
        ≤ ∑ x, π x * (∑ y, π y * dist (g x) (f y) ^ 2 - E / 4) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (hm.sum_mul_dist_sq_midpointRound_le hπ hσ f (g x)) (hπ x)
      _ = _ := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]
  have hcomm : pairEnergy π (distPow X 2) (midpointRound m f σ) f =
      pairEnergy π (distPow X 2) f (midpointRound m f σ) :=
    pairEnergy_comm π (distPow_comm 2) _ _
  linarith [key (midpointRound m f σ), key f]

/-- **One round of midpoint averaging decreases the Fréchet variance** by at least a quarter of the
energy along the permutation, if the permutation preserves the weights. -/
theorem frechetVariance_midpointRound_le (hm : IsCNMidpoint m) (hπ : ∀ x, 0 ≤ π x)
    (hσ : ∀ x, π (σ x) = π x) (f : V → X) :
    frechetVariance π (midpointRound m f σ) ≤
      frechetVariance π f - (σ.permMatrix ℝ).kernelEnergy π (distPow X 2) f f / 4 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty V := ⟨fun x => hX.false (f x)⟩
    simp [frechetVariance_def, kernelEnergy_def]
  · rw [le_sub_iff_add_le]
    refine le_frechetVariance fun z => ?_
    linarith [frechetVariance_le hπ (midpointRound m f σ) z,
      hm.sum_mul_dist_sq_midpointRound_le hπ hσ f z]

end IsCNMidpoint

/-! ### Independent draws -/

section RunExpect

variable {ι : Type*} [Fintype ι]

/-- The **expectation over `t` independent draws** from a weight `μ` on a finite type: the sum of
`F σ` over `σ : Fin t → ι` with the weights `∏ i, μ (σ i)`. -/
def runExpect (μ : ι → ℝ) (t : ℕ) (F : (Fin t → ι) → ℝ) : ℝ :=
  ∑ σ : Fin t → ι, (∏ i, μ (σ i)) * F σ

/-- The defining formula of the expectation over independent draws. -/
theorem runExpect_def (μ : ι → ℝ) (t : ℕ) (F : (Fin t → ι) → ℝ) :
    runExpect μ t F = ∑ σ : Fin t → ι, (∏ i, μ (σ i)) * F σ := (rfl)

/-- The expectation over no draw is the value at the empty family. -/
@[simp]
theorem runExpect_zero (μ : ι → ℝ) (F : (Fin 0 → ι) → ℝ) : runExpect μ 0 F = F Fin.elim0 := by
  rw [runExpect_def, Fintype.sum_unique, Fin.prod_univ_zero, one_mul]
  exact congrArg F (Subsingleton.elim _ _)

/-- The expectation over `t + 1` draws, by averaging over the first draw at the end. -/
theorem runExpect_succ (μ : ι → ℝ) (t : ℕ) (F : (Fin (t + 1) → ι) → ℝ) :
    runExpect μ (t + 1) F = ∑ i, μ i * runExpect μ t fun σ => F (Fin.cons i σ) := by
  rw [runExpect_def, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [runExpect_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Fin.prod_univ_succ, mul_assoc]

end RunExpect

/-- If a functional `Φ` of maps `V → X` is multiplied by at most `c ≥ 0` in expectation by one
random round, then it is multiplied by at most `c ^ t` in expectation by `t` independent rounds. -/
theorem runExpect_midpointRun_le_pow_mul {V X : Type*} [Fintype V] [DecidableEq V]
    {m : X → X → X} {μ : Perm V → ℝ} (hμ : ∀ σ, 0 ≤ μ σ) {Φ : (V → X) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ g, ∑ σ, μ σ * Φ (midpointRound m g σ) ≤ c * Φ g) (f : V → X) (t : ℕ) :
    runExpect μ t (fun σ => Φ (midpointRun m f σ)) ≤ c ^ t * Φ f := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [runExpect_succ]
    simp only [midpointRun_cons]
    calc ∑ σ, μ σ * runExpect μ t (fun τ => Φ (midpointRun m (midpointRound m f σ) τ))
        ≤ ∑ σ, μ σ * (c ^ t * Φ (midpointRound m f σ)) :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (ih _) (hμ σ)
      _ = c ^ t * ∑ σ, μ σ * Φ (midpointRound m f σ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by ring
      _ ≤ c ^ t * (c * Φ f) := mul_le_mul_of_nonneg_left (h f) (pow_nonneg hc t)
      _ = c ^ (t + 1) * Φ f := by ring

namespace IsCNMidpoint

variable [PseudoMetricSpace X] {m : X → X → X} {μ : Perm V → ℝ}

/-- **One random round and the pairwise energy.** One round along a permutation drawn from `μ`
decreases the pairwise energy in expectation by at least half of the energy along the kernel of
`μ`. -/
theorem sum_mul_pairEnergy_midpointRound_le (hm : IsCNMidpoint m) (hμ : ∀ σ, 0 ≤ μ σ)
    (hμ1 : ∑ σ, μ σ = 1) (f : V → X) :
    ∑ σ, μ σ * pairEnergy (uniformWeights V) (distPow X 2) (midpointRound m f σ)
        (midpointRound m f σ) ≤
      pairEnergy (uniformWeights V) (distPow X 2) f f -
        (permKernel μ).kernelEnergy (uniformWeights V) (distPow X 2) f f / 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [pairEnergy_def, kernelEnergy_def]
  refine (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
    (hm.pairEnergy_midpointRound_le uniformWeights_nonneg (sum_uniformWeights V)
      (fun _ => by simp) f) (hμ σ)).trans_eq ?_
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul, ← mul_div_assoc,
    ← Finset.sum_div, kernelEnergy_permKernel]

/-- **One random round and the Fréchet variance.** One round along a permutation drawn from `μ`
decreases the Fréchet variance in expectation by at least a quarter of the energy along the kernel
of `μ`. -/
theorem sum_mul_frechetVariance_midpointRound_le (hm : IsCNMidpoint m) (hμ : ∀ σ, 0 ≤ μ σ)
    (hμ1 : ∑ σ, μ σ = 1) (f : V → X) :
    ∑ σ, μ σ * frechetVariance (uniformWeights V) (midpointRound m f σ) ≤
      frechetVariance (uniformWeights V) f -
        (permKernel μ).kernelEnergy (uniformWeights V) (distPow X 2) f f / 4 := by
  refine (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
    (hm.frechetVariance_midpointRound_le uniformWeights_nonneg (fun _ => by simp) f)
      (hμ σ)).trans_eq ?_
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul, ← mul_div_assoc,
    ← Finset.sum_div, kernelEnergy_permKernel]

/-- **The total energy along a run.** With no Poincaré inequality, the expected energies of
the successive maps of a run along the kernel of `μ` add up to at most twice the expected decrease
of the pairwise energy. -/
theorem sum_runExpect_kernelEnergy_midpointRun_le (hm : IsCNMidpoint m) (hμ : ∀ σ, 0 ≤ μ σ)
    (hμ1 : ∑ σ, μ σ = 1) (f : V → X) (t : ℕ) :
    ∑ s ∈ range t, runExpect μ s (fun σ => (permKernel μ).kernelEnergy (uniformWeights V)
        (distPow X 2) (midpointRun m f σ) (midpointRun m f σ)) ≤
      2 * pairEnergy (uniformWeights V) (distPow X 2) f f -
        2 * runExpect μ t (fun σ => pairEnergy (uniformWeights V) (distPow X 2)
          (midpointRun m f σ) (midpointRun m f σ)) := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    -- Split off the first round, and apply the induction hypothesis to the map after it.
    rw [Finset.sum_range_succ']
    simp only [runExpect_succ, runExpect_zero, midpointRun_cons, midpointRun_zero]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have h := Finset.sum_le_sum fun σ (_ : σ ∈ univ) =>
      mul_le_mul_of_nonneg_left (ih (midpointRound m f σ)) (hμ σ)
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] at h
    linarith [hm.sum_mul_pairEnergy_midpointRound_le hμ hμ1 f]

section Poincare

variable {K : ℝ}

/-- Under a Poincaré inequality with a constant `K < 1 / 2` every map has pairwise energy `0`. -/
private theorem pairEnergy_eq_zero_of_lt_half (hm : IsCNMidpoint m) (hμ : ∀ σ, 0 ≤ μ σ)
    (hμ1 : ∑ σ, μ σ = 1) (hK : 0 < K) (hK2 : K < 1 / 2)
    (hP : ∀ g : V → X, pairEnergy (uniformWeights V) (distPow X 2) g g ≤
      K * (permKernel μ).kernelEnergy (uniformWeights V) (distPow X 2) g g) (g : V → X) :
    pairEnergy (uniformWeights V) (distPow X 2) g g = 0 := by
  have hnonneg (g : V → X) : 0 ≤ pairEnergy (uniformWeights V) (distPow X 2) g g :=
    pairEnergy_nonneg uniformWeights_nonneg (distPow_nonneg 2) g g
  -- The energy of the kernel is at most twice the pairwise energy, by the estimate for one round.
  have h : 0 ≤ ∑ σ, μ σ * pairEnergy (uniformWeights V) (distPow X 2) (midpointRound m g σ)
      (midpointRound m g σ) := Finset.sum_nonneg fun σ _ => mul_nonneg (hμ σ) (hnonneg _)
  have h2 := h.trans (hm.sum_mul_pairEnergy_midpointRound_le hμ hμ1 g)
  nlinarith [hnonneg g, hP g]

/-- **Random rounds of midpoint averaging: the pairwise energy.** Let the permutations be drawn
independently from a probability `μ` whose kernel satisfies the Poincaré inequality with constant
`K` for all maps into `X`. Then `t` rounds decrease the expected pairwise energy by the factor
`(1 - 1 / (2 K)) ^ t`. -/
theorem runExpect_pairEnergy_midpointRun_le (hm : IsCNMidpoint m) (hμ : ∀ σ, 0 ≤ μ σ)
    (hμ1 : ∑ σ, μ σ = 1) (hK : 0 < K)
    (hP : ∀ g : V → X, pairEnergy (uniformWeights V) (distPow X 2) g g ≤
      K * (permKernel μ).kernelEnergy (uniformWeights V) (distPow X 2) g g)
    (f : V → X) (t : ℕ) :
    runExpect μ t (fun σ => pairEnergy (uniformWeights V) (distPow X 2) (midpointRun m f σ)
        (midpointRun m f σ)) ≤
      (1 - 1 / (2 * K)) ^ t * pairEnergy (uniformWeights V) (distPow X 2) f f := by
  rcases lt_or_ge K (1 / 2) with hK2 | hK2
  · simp [hm.pairEnergy_eq_zero_of_lt_half hμ hμ1 hK hK2 hP, runExpect_def]
  · refine runExpect_midpointRun_le_pow_mul (Φ := fun g =>
      pairEnergy (uniformWeights V) (distPow X 2) g g) hμ ?_ (fun g => ?_) f t
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    · have h : pairEnergy (uniformWeights V) (distPow X 2) g g / K ≤
          (permKernel μ).kernelEnergy (uniformWeights V) (distPow X 2) g g :=
        (div_le_iff₀' hK).2 (hP g)
      refine (hm.sum_mul_pairEnergy_midpointRound_le hμ hμ1 g).trans ?_
      calc _ ≤ pairEnergy (uniformWeights V) (distPow X 2) g g -
            pairEnergy (uniformWeights V) (distPow X 2) g g / K / 2 := by linarith
        _ = _ := by ring

/-- **Random rounds of midpoint averaging: the Fréchet variance.** Let the permutations be drawn
independently from a probability `μ` whose kernel satisfies the Poincaré inequality with constant
`K` for all maps into `X`. Then `t` rounds decrease the expected Fréchet variance by the factor
`(1 - 1 / (2 K)) ^ t`. -/
theorem runExpect_frechetVariance_midpointRun_le (hm : IsCNMidpoint m) (hμ : ∀ σ, 0 ≤ μ σ)
    (hμ1 : ∑ σ, μ σ = 1) (hK : 0 < K)
    (hP : ∀ g : V → X, pairEnergy (uniformWeights V) (distPow X 2) g g ≤
      K * (permKernel μ).kernelEnergy (uniformWeights V) (distPow X 2) g g)
    (f : V → X) (t : ℕ) :
    runExpect μ t (fun σ => frechetVariance (uniformWeights V) (midpointRun m f σ)) ≤
      (1 - 1 / (2 * K)) ^ t * frechetVariance (uniformWeights V) f := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [frechetVariance_def, runExpect_def]
  rcases lt_or_ge K (1 / 2) with hK2 | hK2
  · have h0 (g : V → X) : frechetVariance (uniformWeights V) g = 0 :=
      le_antisymm ((frechetVariance_le_pairEnergy uniformWeights_nonneg (sum_uniformWeights V)
        g).trans_eq (hm.pairEnergy_eq_zero_of_lt_half hμ hμ1 hK hK2 hP g))
        (frechetVariance_nonneg uniformWeights_nonneg g)
    simp [h0, runExpect_def]
  · refine runExpect_midpointRun_le_pow_mul (Φ := frechetVariance (uniformWeights V)) hμ ?_
      (fun g => ?_) f t
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    · have h : 2 * frechetVariance (uniformWeights V) g / K ≤
          (permKernel μ).kernelEnergy (uniformWeights V) (distPow X 2) g g :=
        (div_le_iff₀' hK).2 ((hm.two_mul_frechetVariance_le_pairEnergy uniformWeights_nonneg
          (sum_uniformWeights V) g).trans (hP g))
      refine (hm.sum_mul_frechetVariance_midpointRound_le hμ hμ1 g).trans ?_
      calc _ ≤ frechetVariance (uniformWeights V) g -
            2 * frechetVariance (uniformWeights V) g / K / 4 := by linarith
        _ = _ := by ring

end Poincare

end IsCNMidpoint

end TauCeti
