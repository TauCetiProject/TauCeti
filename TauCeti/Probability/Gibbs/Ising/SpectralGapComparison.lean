/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Probability.Gibbs.Ising.Glauber
public import TauCeti.Probability.MarkovChain.DirichletForm
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Moments.Variance

/-!
# Spectral gap comparison for the Ising Glauber dynamics

Let `V` be a finite type of vertices, `G` and `G'` simple graphs on `V`, and `β, β' : ℝ` inverse
temperatures. This file expresses the Dirichlet form of `(G.isingGibbs β).glauber` as a sum over
single-site bit flips and proves comparison inequalities for Dirichlet forms and spectral gaps
across changes in both the graph and the inverse temperature.

Each off-diagonal transition flips a single spin `v` with probability
`|V|⁻¹ * Real.sigmoid (-(2 * β * spin x v * G.neighborSum x v))`. Uniform bounds `L` on the
local-field difference `|β * G.neighborSum x v - β' * G'.neighborSum x v|` and `D` on the scaled
energy difference yield a unified Dirichlet form comparison with factor `exp (2 * (L + D))` and,
via `ProbabilityTheory.Kernel.spectralGap_le_of_dirichletForm_le`, a spectral gap comparison with
factor `exp (2 * (L + 2 * D))`.

## Main statements

* `SimpleGraph.glauber_isingGibbs_real_bitFlip` and `SimpleGraph.dirichletForm_glauber_isingGibbs`:
  single-site-flip transition probabilities and Dirichlet form representation.
* `SimpleGraph.dirichletForm_glauber_isingGibbs_le_of_bounds` and
  `SimpleGraph.spectralGap_glauber_isingGibbs_le_of_bounds`: unified comparison for `(G, β)` and
  `(G', β')`.
* `SimpleGraph.dirichletForm_glauber_isingGibbs_le` and
  `SimpleGraph.spectralGap_glauber_isingGibbs_le`: comparison between arbitrary graphs `G` and `G'`
  at any real `β` via their symmetric difference.
* `SimpleGraph.dirichletForm_glauber_isingGibbs_le_of_le` and
  `SimpleGraph.spectralGap_glauber_isingGibbs_le_of_le`: comparison under removing edges (`G' ≤ G`,
  `0 ≤ β`), giving Levin–Peres Proposition 15.8.
* `SimpleGraph.dirichletForm_glauber_isingGibbs_temp_le` and
  `SimpleGraph.spectralGap_glauber_isingGibbs_temp_le`: comparison across inverse temperatures
  `β, β' : ℝ` on a fixed graph.
* `SimpleGraph.dirichletForm_glauber_isingGibbs_spin`,
  `SimpleGraph.spectralGap_glauber_isingGibbs_le_inv_card`,
  `SimpleGraph.spectralGap_glauber_isingGibbs_zero`,
  `SimpleGraph.spectralGap_glauber_isingGibbs_bot`,
  `SimpleGraph.exp_neg_div_card_le_spectralGap_glauber_isingGibbs`, and
  `SimpleGraph.spectralGap_glauber_isingGibbs_pos`: exact gap `|V|⁻¹` at `β = 0` and on `⊥`,
  universal upper and lower bounds, and strict positivity for every nonempty graph.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Proposition 15.8 (pp. 221–222).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real TauCeti
open scoped ENNReal symmDiff

namespace SimpleGraph

variable {V : Type*}

/-! ### Elementary ratio bounds -/

/-- Comparing values of the logistic sigmoid: `sigmoid a ≤ exp |a - b| * sigmoid b`. -/
private theorem sigmoid_le_exp_abs_sub_mul_sigmoid (a b : ℝ) :
    sigmoid a ≤ exp |a - b| * sigmoid b := by
  rw [sigmoid_def, sigmoid_def, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1 : (1 : ℝ) ≤ exp |a - b| := one_le_exp (abs_nonneg _)
  have h2 : exp (-b) ≤ exp |a - b| * exp (-a) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith [le_abs_self (a - b)])
  linarith

/-- `(1 + tanh x) / 2 = sigmoid (2 * x)`. -/
private theorem one_add_tanh_div_two_eq_sigmoid (x : ℝ) : (1 + tanh x) / 2 = sigmoid (2 * x) := by
  have hpos : 0 < exp x + exp (-x) := by positivity
  have h2 : exp (-(2 * x)) = exp (-x) / exp x := by rw [← exp_sub]; congr 1; ring
  rw [tanh_eq, sigmoid_def, h2]; field_simp [hpos.ne', (exp_pos x).ne']; ring

/-- `(1 - tanh x) / 2 = sigmoid (-(2 * x))`. -/
private theorem one_sub_tanh_div_two_eq_sigmoid (x : ℝ) :
    (1 - tanh x) / 2 = sigmoid (-(2 * x)) := by
  rw [sigmoid_neg, ← one_add_tanh_div_two_eq_sigmoid]; ring

/-- Point-mass comparison between two Gibbs laws whose log-weights differ within `[a, b]`. -/
private theorem gibbs_real_singleton_le_exp_mul {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (U U' : S → ℝ) (β β' a b : ℝ)
    (ha : ∀ y, a ≤ -(β * U y) - -(β' * U' y)) (hb : ∀ y, -(β * U y) - -(β' * U' y) ≤ b) (x : S) :
    (gibbs U β).real {x} ≤ exp (b - a) * (gibbs U' β').real {x} := by
  cases nonempty_fintype S
  rw [gibbs_real_singleton, gibbs_real_singleton]
  have hZ' : 0 < ∑ y, exp (-(β' * U' y)) := sum_pos (fun _ _ ↦ exp_pos _) ⟨x, mem_univ x⟩
  have hZle : exp a * ∑ y, exp (-(β' * U' y)) ≤ ∑ y, exp (-(β * U y)) := by
    rw [mul_sum]
    exact sum_le_sum fun y _ ↦ by rw [← exp_add]; exact exp_le_exp.2 (by linarith [ha y])
  have hhi : exp (-(β * U x)) ≤ exp b * exp (-(β' * U' x)) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith [hb x])
  calc exp (-(β * U x)) / ∑ y, exp (-(β * U y))
      ≤ (exp b * exp (-(β' * U' x))) / (exp a * ∑ y, exp (-(β' * U' y))) :=
        div_le_div₀ (by positivity) hhi (by positivity) hZle
    _ = exp (b - a) * (exp (-(β' * U' x)) / ∑ y, exp (-(β' * U' y))) := by rw [exp_sub]; field_simp

/-- Every Ising law is absolutely continuous with respect to every other Ising law. -/
private theorem isingGibbs_absolutelyContinuous [Fintype V] [MeasurableSpace (V → Bool)]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj] (β β' : ℝ) :
    G.isingGibbs β ≪ G'.isingGibbs β' := fun s hs ↦ by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hle : G'.isingGibbs β' {x} ≤ 0 := hs ▸ measure_mono (Set.singleton_subset_iff.2 hx)
    exact absurd (le_antisymm hle bot_le) (G'.isingGibbs_singleton_pos β' x).ne'

/-- Point-mass comparison between two Ising laws whose scaled energies differ by at most `D`. -/
theorem isingGibbs_real_singleton_le_of_abs_sub_le [Fintype V] [MeasurableSpace (V → Bool)]
    [MeasurableSingletonClass (V → Bool)] (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] {β β' D : ℝ}
    (hD : ∀ y, |β * ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 y -
      β' * ising (-(1 / 2 : ℝ) • G'.adjMatrix ℝ) 0 y| ≤ D) (x : V → Bool) :
    (G.isingGibbs β).real {x} ≤ exp (2 * D) * (G'.isingGibbs β').real {x} := by
  have h := gibbs_real_singleton_le_exp_mul
    (ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0) (ising (-(1 / 2 : ℝ) • G'.adjMatrix ℝ) 0)
    β β' (-D) D (fun y ↦ by linarith [(abs_le.1 (hD y)).right])
    (fun y ↦ by linarith [(abs_le.1 (hD y)).left]) x
  simpa only [isingGibbs_def, show D - -D = 2 * D by ring] using h

/-! ### Single-site flips and the Dirichlet form -/

/-- Updating `x` at `w` to `b` produces `bitFlip v x` exactly when `w = v` and `b = !x v`. -/
private theorem update_eq_bitFlip_iff [DecidableEq V] (x : V → Bool) (w v : V) (b : Bool) :
    Function.update x w b = bitFlip v x ↔ w = v ∧ b = !x v := by
  constructor
  · intro h
    have hwv : w = v := by
      by_contra hne
      have hv := congrFun h v
      simp [Function.update_of_ne (Ne.symm hne)] at hv
    subst hwv
    have hv := congrFun h w
    simp only [Function.update_self, bitFlip_apply_self] at hv
    exact ⟨rfl, hv⟩
  · rintro ⟨rfl, rfl⟩
    exact (bitFlip_apply w x).symm

/-- Distinct sites yield distinct single-site bit flips of a configuration. -/
private theorem bitFlip_injective_site [DecidableEq V] (x : V → Bool) :
    Function.Injective (fun v ↦ bitFlip v x) := fun v w h ↦ by
  by_contra hne
  have hv := congrFun h v
  simp [bitFlip_apply_of_ne hne] at hv

section GlauberDirichlet

variable [Fintype V] [DecidableEq V] [MeasurableSpace (V → Bool)]
  [MeasurableSingletonClass (V → Bool)]

/-- Exact real transition probability for flipping a single site `v` under Ising Glauber dynamics.
-/
theorem glauber_isingGibbs_real_bitFlip (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (x : V → Bool) (v : V) :
    ((G.isingGibbs β).glauber x).real {bitFlip v x} =
      (Fintype.card V : ℝ)⁻¹ * sigmoid (-(2 * β * spin x v * G.neighborSum x v)) := by
  have hrow : ((G.isingGibbs β).glauber x) {bitFlip v x} = (Fintype.card V : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal (sigmoid (-(2 * β * spin x v * G.neighborSum x v))) := by
    rw [glauber_isingGibbs_apply]
    simp only [_root_.smul_apply, FunLike.coe_sum, Finset.sum_apply, _root_.add_apply, smul_eq_mul]
    congr 1
    rw [Finset.sum_eq_single v]
    · simp only [Measure.dirac_apply' _ (measurableSet_singleton _)]
      cases hx : x v
      · rw [Set.indicator_of_notMem (by simp [update_eq_bitFlip_iff, hx]),
          Set.indicator_of_mem (by simp [update_eq_bitFlip_iff, hx]), Pi.one_apply, mul_zero,
          zero_add, mul_one, one_sub_tanh_div_two_eq_sigmoid]
        simp [hx, mul_assoc]
      · rw [Set.indicator_of_mem (by simp [update_eq_bitFlip_iff, hx]),
          Set.indicator_of_notMem (by simp [update_eq_bitFlip_iff, hx]), Pi.one_apply, mul_zero,
          add_zero, mul_one, one_add_tanh_div_two_eq_sigmoid]
        simp [hx, mul_assoc]
    · intro w _ hwv
      have h1 : Function.update x w false ≠ bitFlip v x := by simp [update_eq_bitFlip_iff, hwv]
      have h2 : Function.update x w true ≠ bitFlip v x := by simp [update_eq_bitFlip_iff, hwv]
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), h1, h2]
    · simp
  rw [measureReal_def, hrow, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (sigmoid_pos _).le]

/-- Ising Glauber dynamics cannot jump in one step outside `{x}` and single-site flips of `x`. -/
private theorem glauber_isingGibbs_real_singleton_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) {x y : V → Bool} (hyx : y ≠ x) (hflip : ∀ v, y ≠ bitFlip v x) :
    ((G.isingGibbs β).glauber x).real {y} = 0 := by
  have hne (w : V) (b : Bool) : Function.update x w b ≠ y := fun h ↦ by
    by_cases hb : b = x w
    · subst hb; exact hyx (by simpa using h.symm)
    · have hb' : b = !x w := by cases b <;> cases hx : x w <;> simp_all
      exact hflip w (by rw [← h, hb', bitFlip_apply])
  have hzero : ((G.isingGibbs β).glauber x) {y} = 0 := by
    rw [glauber_isingGibbs_apply]
    simp only [_root_.smul_apply, FunLike.coe_sum, Finset.sum_apply, _root_.add_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne w false, hne w true]
  rw [measureReal_def, hzero, ENNReal.toReal_zero]

/-- **Single-site-flip representation of the Ising Dirichlet form.** -/
theorem dirichletForm_glauber_isingGibbs (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (f : (V → Bool) → ℝ) :
    (G.isingGibbs β).glauber.dirichletForm (G.isingGibbs β) f =
      (2 * (Fintype.card V : ℝ))⁻¹ *
        ∑ x, ∑ v, (f x - f (bitFlip v x)) ^ 2 * (G.isingGibbs β).real {x} *
          sigmoid (-(2 * β * spin x v * G.neighborSum x v)) := by
  have hinner (x : V → Bool) :
      ∑ y, (f x - f y) ^ 2 * (G.isingGibbs β).real {x} * ((G.isingGibbs β).glauber x).real {y} =
        (Fintype.card V : ℝ)⁻¹ * ∑ v, (f x - f (bitFlip v x)) ^ 2 *
          (G.isingGibbs β).real {x} * sigmoid (-(2 * β * spin x v * G.neighborSum x v)) := by
    have hsub :
        ∑ y, (f x - f y) ^ 2 * (G.isingGibbs β).real {x} * ((G.isingGibbs β).glauber x).real {y} =
          ∑ y ∈ univ.image (fun v ↦ bitFlip v x), (f x - f y) ^ 2 * (G.isingGibbs β).real {x} *
            ((G.isingGibbs β).glauber x).real {y} := by
      refine (Finset.sum_subset (subset_univ _) fun y _ hy ↦ ?_).symm
      rcases eq_or_ne y x with rfl | hyx
      · simp
      · rw [glauber_isingGibbs_real_singleton_eq_zero G β hyx
          (fun v hv ↦ hy (mem_image.2 ⟨v, mem_univ v, hv.symm⟩)), mul_zero]
    rw [hsub, Finset.sum_image (fun v _ w _ h ↦ bitFlip_injective_site x h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [glauber_isingGibbs_real_bitFlip]; ring
  rw [Kernel.dirichletForm_def]; simp_rw [hinner, ← Finset.mul_sum]; ring

/-! ### Master comparison theorems -/

/-- **Unified Dirichlet form comparison for Ising Glauber dynamics.** If the scaled local fields of
`(G, β)` and `(G', β')` differ uniformly by at most `L` and their scaled energies differ uniformly
by at most `D`, then `E'(f) ≤ exp (2 * (L + D)) * E(f)` for every observable `f`. -/
theorem dirichletForm_glauber_isingGibbs_le_of_bounds (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] {β β' L D : ℝ}
    (hL : ∀ x v, |β * G.neighborSum x v - β' * G'.neighborSum x v| ≤ L)
    (hD : ∀ x, |β * ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 x -
      β' * ising (-(1 / 2 : ℝ) • G'.adjMatrix ℝ) 0 x| ≤ D)
    (f : (V → Bool) → ℝ) :
    (G'.isingGibbs β').glauber.dirichletForm (G'.isingGibbs β') f ≤
      exp (2 * (L + D)) * (G.isingGibbs β).glauber.dirichletForm (G.isingGibbs β) f := by
  have hD' (x : V → Bool) :
      |β' * ising (-(1 / 2 : ℝ) • G'.adjMatrix ℝ) 0 x -
        β * ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 x| ≤ D := by
    rw [abs_sub_comm]; exact hD x
  have hpos : (0 : ℝ) ≤ (2 * (Fintype.card V : ℝ))⁻¹ := by positivity
  rw [dirichletForm_glauber_isingGibbs, dirichletForm_glauber_isingGibbs,
    mul_left_comm (exp (2 * (L + D)))]
  refine mul_le_mul_of_nonneg_left ?_ hpos
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hπ := isingGibbs_real_singleton_le_of_abs_sub_le G' G hD' x
  have hsig : sigmoid (-(2 * β' * spin x v * G'.neighborSum x v)) ≤
      exp (2 * L) * sigmoid (-(2 * β * spin x v * G.neighborSum x v)) := by
    refine (sigmoid_le_exp_abs_sub_mul_sigmoid _ _).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (sigmoid_pos _).le)
    have hfac : -(2 * β' * spin x v * G'.neighborSum x v) -
        -(2 * β * spin x v * G.neighborSum x v) =
        2 * spin x v * (β * G.neighborSum x v - β' * G'.neighborSum x v) := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_spin, mul_one]
    linarith [hL x v]
  calc (f x - f (bitFlip v x)) ^ 2 * (G'.isingGibbs β').real {x} *
        sigmoid (-(2 * β' * spin x v * G'.neighborSum x v))
      ≤ (f x - f (bitFlip v x)) ^ 2 * (exp (2 * D) * (G.isingGibbs β).real {x}) *
        (exp (2 * L) * sigmoid (-(2 * β * spin x v * G.neighborSum x v))) := by
        gcongr; exact (sigmoid_pos _).le
    _ = exp (2 * (L + D)) * ((f x - f (bitFlip v x)) ^ 2 * (G.isingGibbs β).real {x} *
        sigmoid (-(2 * β * spin x v * G.neighborSum x v))) := by rw [mul_add, exp_add]; ring

/-- **Unified spectral gap comparison for Ising Glauber dynamics.** Under uniform bounds `L` on
the local-field difference and `D` on the scaled energy difference between `(G, β)` and `(G', β')`,
the spectral gaps satisfy `γ' ≤ exp (2 * (L + 2 * D)) * γ`. -/
theorem spectralGap_glauber_isingGibbs_le_of_bounds (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] {β β' L D : ℝ}
    (hL : ∀ x v, |β * G.neighborSum x v - β' * G'.neighborSum x v| ≤ L)
    (hD : ∀ x, |β * ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 x -
      β' * ising (-(1 / 2 : ℝ) • G'.adjMatrix ℝ) 0 x| ≤ D) :
    (G'.isingGibbs β').glauber.spectralGap (G'.isingGibbs β') ≤
      exp (2 * (L + 2 * D)) * (G.isingGibbs β).glauber.spectralGap (G.isingGibbs β) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  have hcomp := Kernel.spectralGap_le_of_dirichletForm_le
    (Measure.invariant_glauber (G.isingGibbs β)) (isingGibbs_absolutelyContinuous G G' β β')
    (dirichletForm_glauber_isingGibbs_le_of_bounds G G' hL hD)
  have hsup : (⨆ x, (G.isingGibbs β).real {x} / (G'.isingGibbs β').real {x}) ≤ exp (2 * D) :=
    ciSup_le fun x ↦ (div_le_iff₀ (by rw [isingGibbs_def]; exact gibbs_real_singleton_pos _ _ x)).2
      (isingGibbs_real_singleton_le_of_abs_sub_le G G' hD x)
  calc (G'.isingGibbs β').glauber.spectralGap (G'.isingGibbs β')
      ≤ (⨆ x, (G.isingGibbs β).real {x} / (G'.isingGibbs β').real {x}) *
          exp (2 * (L + D)) * (G.isingGibbs β).glauber.spectralGap (G.isingGibbs β) := hcomp
    _ ≤ exp (2 * D) * exp (2 * (L + D)) *
          (G.isingGibbs β).glauber.spectralGap (G.isingGibbs β) := by
        gcongr; exact Kernel.spectralGap_nonneg
    _ = exp (2 * (L + 2 * D)) * (G.isingGibbs β).glauber.spectralGap (G.isingGibbs β) := by
        rw [← exp_add]; congr 2; ring

end GlauberDirichlet

/-! ### Graph and inverse-temperature bounds -/

section GraphBounds

variable [Fintype V] [DecidableEq V]

/-- The neighbor-sum difference between two graphs at `v` is bounded by the degree of `v` in their
symmetric difference `G ∆ G'`. -/
theorem abs_neighborSum_sub_neighborSum_le (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (x : V → Bool) (v : V) :
    |G.neighborSum x v - G'.neighborSum x v| ≤ (G.neighborFinset v ∆ G'.neighborFinset v).card := by
  have hA := Finset.sum_sdiff (f := fun w ↦ spin x w)
    (Finset.inter_subset_left (s₁ := G.neighborFinset v) (s₂ := G'.neighborFinset v))
  have hB := Finset.sum_sdiff (f := fun w ↦ spin x w)
    (Finset.inter_subset_right (s₁ := G.neighborFinset v) (s₂ := G'.neighborFinset v))
  rw [Finset.sdiff_inter_self_left] at hA
  rw [Finset.sdiff_inter_self_right] at hB
  have hdiff : G.neighborSum x v - G'.neighborSum x v =
      (∑ w ∈ G.neighborFinset v \ G'.neighborFinset v, spin x w) -
        ∑ w ∈ G'.neighborFinset v \ G.neighborFinset v, spin x w := by
    rw [neighborSum_def, neighborSum_def]; linarith
  have hbound (s : Finset V) : |∑ w ∈ s, spin x w| ≤ s.card :=
    (abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_spin])
  have hcard : (G.neighborFinset v ∆ G'.neighborFinset v).card =
      (G.neighborFinset v \ G'.neighborFinset v).card +
        (G'.neighborFinset v \ G.neighborFinset v).card := by
    rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  rw [hdiff, hcard, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (hbound _) (hbound _))

/-- The sum of symmetric-difference neighbor counts equals twice the number of symmetric-difference
edges. -/
private theorem sum_card_symmDiff_neighborFinset (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] :
    ∑ v : V, (G.neighborFinset v ∆ G'.neighborFinset v).card =
      2 * (G.edgeFinset ∆ G'.edgeFinset).card := by
  classical
  let H : SimpleGraph V := G ∆ G'
  have hadj (a b : V) : H.Adj a b ↔ (G.Adj a b ∧ ¬G'.Adj a b) ∨ (G'.Adj a b ∧ ¬G.Adj a b) := by
    simp [H, symmDiff_def]
  have hdeg (v : V) : (G.neighborFinset v ∆ G'.neighborFinset v).card = H.degree v := by
    rw [← card_neighborFinset_eq_degree]; congr 1; ext w
    simp [symmDiff_def, mem_neighborFinset, hadj]
  simp_rw [hdeg, H.sum_degrees_eq_twice_card_edges]
  have hedge : H.edgeFinset = G.edgeFinset ∆ G'.edgeFinset := by
    ext e; induction e using Sym2.ind with | _ a b => simp [symmDiff_def, mem_edgeFinset, hadj]
  rw [hedge]

/-- The Ising energies of two graphs differ by at most `#(G.edgeFinset ∆ G'.edgeFinset)`. -/
theorem abs_ising_sub_ising_le (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (x : V → Bool) :
    |ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 x - ising (-(1 / 2 : ℝ) • G'.adjMatrix ℝ) 0 x| ≤
      (G.edgeFinset ∆ G'.edgeFinset).card := by
  rw [ising_neg_half_smul_adjMatrix, ising_neg_half_smul_adjMatrix]
  have hrew : -(1 / 2 : ℝ) * (∑ v, spin x v * G.neighborSum x v) -
      -(1 / 2 : ℝ) * (∑ v, spin x v * G'.neighborSum x v) =
      -(1 / 2 : ℝ) * ∑ v, spin x v * (G.neighborSum x v - G'.neighborSum x v) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hrew, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsum : |∑ v, spin x v * (G.neighborSum x v - G'.neighborSum x v)| ≤
      ∑ v : V, ((G.neighborFinset v ∆ G'.neighborFinset v).card : ℝ) :=
    (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ by
      rw [abs_mul, abs_spin, one_mul]; exact abs_neighborSum_sub_neighborSum_le G G' x v)
  have hcast : ∑ v : V, ((G.neighborFinset v ∆ G'.neighborFinset v).card : ℝ) =
      2 * ((G.edgeFinset ∆ G'.edgeFinset).card : ℝ) := by
    exact_mod_cast sum_card_symmDiff_neighborFinset G G'
  linarith

/-- Shared local-field and energy bounds for comparing `G` and `G'` at the same `β`. -/
private theorem symmDiff_field_and_energy_bounds (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (β : ℝ) :
    (∀ x v, |β * G.neighborSum x v - β * G'.neighborSum x v| ≤
        |β| * (univ.sup fun w ↦ (G.neighborFinset w ∆ G'.neighborFinset w).card : ℕ)) ∧
      (∀ x, |β * ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 x -
        β * ising (-(1 / 2 : ℝ) • G'.adjMatrix ℝ) 0 x| ≤
          |β| * (G.edgeFinset ∆ G'.edgeFinset).card) :=
  ⟨fun x v ↦ by
      rw [← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_neighborSum_sub_neighborSum_le G G' x v).trans ?_)
        (abs_nonneg β)
      exact_mod_cast Finset.le_sup (f := fun w ↦ (G.neighborFinset w ∆ G'.neighborFinset w).card)
        (mem_univ v),
    fun x ↦ by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_ising_sub_ising_le G G' x) (abs_nonneg β)⟩

/-- When `G' ≤ G`, the symmetric difference bounds reduce to `G.maxDegree` and
`G.edgeFinset \ G'.edgeFinset`. -/
private theorem symmDiff_bounds_of_le {G G' : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (hle : G' ≤ G) :
    (univ.sup fun v ↦ (G.neighborFinset v ∆ G'.neighborFinset v).card) ≤ G.maxDegree ∧
      G.edgeFinset ∆ G'.edgeFinset = G.edgeFinset \ G'.edgeFinset := by
  refine ⟨Finset.sup_le fun v _ ↦ ?_, ?_⟩
  · have hsub : G'.neighborFinset v ⊆ G.neighborFinset v := fun w hw ↦
      (mem_neighborFinset G v w).2 (hle ((mem_neighborFinset G' v w).1 hw))
    rw [symmDiff_def, sdiff_eq_empty_iff_subset.2 hsub, union_empty]
    exact (card_le_card sdiff_subset).trans
      ((card_neighborFinset_eq_degree G v).le.trans (G.degree_le_maxDegree v))
  · have hsub : G'.edgeFinset ⊆ G.edgeFinset := fun e he ↦
      G.mem_edgeFinset.2 (SimpleGraph.edgeSet_mono hle (G'.mem_edgeFinset.1 he))
    rw [symmDiff_def, sdiff_eq_empty_iff_subset.2 hsub, union_empty]

end GraphBounds

/-- The Ising energy of a graph has magnitude at most its number of edges. -/
theorem abs_ising_le_card_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) :
    |ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 x| ≤ G.edgeFinset.card := by
  rw [ising_neg_half_smul_adjMatrix, abs_mul, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsum : |∑ v, spin x v * G.neighborSum x v| ≤ ∑ v : V, (G.degree v : ℝ) :=
    (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ by
      rw [abs_mul, abs_spin, one_mul]; exact G.abs_neighborSum_le_degree x v)
  have hcast : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  linarith

/-- Shared local-field and energy bounds for comparing two inverse temperatures on the same graph.
-/
private theorem temp_field_and_energy_bounds [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β β' : ℝ) :
    (∀ x v, |β * G.neighborSum x v - β' * G.neighborSum x v| ≤ |β - β'| * G.maxDegree) ∧
      (∀ x, |β * ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 x -
        β' * ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 x| ≤ |β - β'| * G.edgeFinset.card) :=
  ⟨fun x v ↦ by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (G.abs_neighborSum_le_maxDegree x v) (abs_nonneg _),
    fun x ↦ by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (G.abs_ising_le_card_edgeFinset x) (abs_nonneg _)⟩

/-- Flipping every spin preserves the Ising mass of a configuration (zero external field). -/
private theorem isingGibbs_real_not [Fintype V] [MeasurableSpace (V → Bool)]
    [MeasurableSingletonClass (V → Bool)] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (x : V → Bool) :
    (G.isingGibbs β).real {fun w ↦ !x w} = (G.isingGibbs β).real {x} := by
  classical
  simp only [isingGibbs_def, gibbs_real_singleton, ising_not, neg_zero]

/-- Under zero external field, every single spin has mean `0` and variance `1`. -/
private theorem variance_spin_isingGibbs [Fintype V] [MeasurableSpace (V → Bool)]
    [MeasurableSingletonClass (V → Bool)] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (v : V) :
    Var[fun x ↦ spin x v; G.isingGibbs β] = 1 := by
  classical
  have hmean : ∫ x, spin x v ∂G.isingGibbs β = 0 := by
    rw [integral_fintype Integrable.of_finite]
    have hneg : ∑ x, (G.isingGibbs β).real {x} • spin x v =
        -(∑ x, (G.isingGibbs β).real {x} • spin x v) := by
      conv_lhs => rw [← Equiv.sum_comp (involutive_not.toPerm : Equiv.Perm (V → Bool))]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by
        change (G.isingGibbs β).real {fun w ↦ !x w} • spin (fun w ↦ !x w) v = _
        rw [isingGibbs_real_not, spin_not, smul_neg]
    linarith
  rw [TauCeti.variance_fintype, hmean]
  simp only [sub_zero, spin_sq, mul_one, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-! ### Graph and temperature comparison corollaries -/

section ComparisonCorollaries

variable [Fintype V] [DecidableEq V] [MeasurableSpace (V → Bool)]
  [MeasurableSingletonClass (V → Bool)]

/-- **Dirichlet form comparison between arbitrary graphs.** For any two simple graphs `G` and `G'`
on `V` and any real `β`, the Dirichlet forms are controlled by the maximum degree and edge count
of their symmetric difference `G ∆ G'`. -/
theorem dirichletForm_glauber_isingGibbs_le (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (β : ℝ) (f : (V → Bool) → ℝ) :
    (G'.isingGibbs β).glauber.dirichletForm (G'.isingGibbs β) f ≤
      exp (2 * |β| * ((univ.sup fun v ↦ (G.neighborFinset v ∆ G'.neighborFinset v).card : ℕ) +
          (G.edgeFinset ∆ G'.edgeFinset).card)) *
        (G.isingGibbs β).glauber.dirichletForm (G.isingGibbs β) f := by
  obtain ⟨hL, hD⟩ := symmDiff_field_and_energy_bounds G G' β
  refine (dirichletForm_glauber_isingGibbs_le_of_bounds G G' hL hD f).trans_eq ?_
  congr 2; ring

/-- **Spectral gap comparison between arbitrary graphs.** For any two simple graphs `G` and `G'`
on `V` and any real `β`, the spectral gaps satisfy
`γ' ≤ exp (2 * |β| * (Δ_∆ + 2 * |E_∆|)) * γ`, where `Δ_∆` is the maximum degree and `|E_∆|` is
the number of edges of the symmetric difference `G ∆ G'`. -/
theorem spectralGap_glauber_isingGibbs_le (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (β : ℝ) :
    (G'.isingGibbs β).glauber.spectralGap (G'.isingGibbs β) ≤
      exp (2 * |β| * ((univ.sup fun v ↦ (G.neighborFinset v ∆ G'.neighborFinset v).card : ℕ) +
          2 * (G.edgeFinset ∆ G'.edgeFinset).card)) *
        (G.isingGibbs β).glauber.spectralGap (G.isingGibbs β) := by
  obtain ⟨hL, hD⟩ := symmDiff_field_and_energy_bounds G G' β
  refine (spectralGap_glauber_isingGibbs_le_of_bounds G G' hL hD).trans_eq ?_
  congr 2; ring

/-- **Dirichlet form comparison under removing edges.** For `G' ≤ G` and `0 ≤ β`,
`E'(f) ≤ exp (2 * β * (G.maxDegree + #(G \ G'))) * E(f)`. -/
theorem dirichletForm_glauber_isingGibbs_le_of_le (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (hle : G' ≤ G) {β : ℝ} (hβ : 0 ≤ β) (f : (V → Bool) → ℝ) :
    (G'.isingGibbs β).glauber.dirichletForm (G'.isingGibbs β) f ≤
      exp (2 * β * (G.maxDegree + (G.edgeFinset \ G'.edgeFinset).card)) *
        (G.isingGibbs β).glauber.dirichletForm (G.isingGibbs β) f := by
  obtain ⟨hd, he⟩ := symmDiff_bounds_of_le hle
  refine (dirichletForm_glauber_isingGibbs_le G G' β f).trans ?_
  rw [abs_of_nonneg hβ, he]; gcongr; exact Kernel.dirichletForm_nonneg _ _ _

/-- **Spectral gap comparison under removing edges** (Levin–Peres, Proposition 15.8). For `G' ≤ G`
and `0 ≤ β`, `γ' ≤ exp (2 * β * (G.maxDegree + 2 * #(G \ G'))) * γ`. -/
theorem spectralGap_glauber_isingGibbs_le_of_le (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (hle : G' ≤ G) {β : ℝ} (hβ : 0 ≤ β) :
    (G'.isingGibbs β).glauber.spectralGap (G'.isingGibbs β) ≤
      exp (2 * β * (G.maxDegree + 2 * (G.edgeFinset \ G'.edgeFinset).card)) *
        (G.isingGibbs β).glauber.spectralGap (G.isingGibbs β) := by
  obtain ⟨hd, he⟩ := symmDiff_bounds_of_le hle
  refine (spectralGap_glauber_isingGibbs_le G G' β).trans ?_
  rw [abs_of_nonneg hβ, he]; gcongr; exact Kernel.spectralGap_nonneg

/-- **Dirichlet form comparison across inverse temperatures.** On `G`,
`E_{β'}(f) ≤ exp (2 * |β - β'| * (G.maxDegree + G.edgeFinset.card)) * E_β(f)`. -/
theorem dirichletForm_glauber_isingGibbs_temp_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (β β' : ℝ) (f : (V → Bool) → ℝ) :
    (G.isingGibbs β').glauber.dirichletForm (G.isingGibbs β') f ≤
      exp (2 * |β - β'| * (G.maxDegree + G.edgeFinset.card)) *
        (G.isingGibbs β).glauber.dirichletForm (G.isingGibbs β) f := by
  obtain ⟨hL, hD⟩ := temp_field_and_energy_bounds G β β'
  refine (dirichletForm_glauber_isingGibbs_le_of_bounds G G hL hD f).trans_eq ?_; congr 2; ring

/-- **Spectral gap comparison across inverse temperatures.** On `G`,
`γ(β') ≤ exp (2 * |β - β'| * (G.maxDegree + 2 * G.edgeFinset.card)) * γ(β)`. -/
theorem spectralGap_glauber_isingGibbs_temp_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (β β' : ℝ) :
    (G.isingGibbs β').glauber.spectralGap (G.isingGibbs β') ≤
      exp (2 * |β - β'| * (G.maxDegree + 2 * G.edgeFinset.card)) *
        (G.isingGibbs β).glauber.spectralGap (G.isingGibbs β) := by
  obtain ⟨hL, hD⟩ := temp_field_and_energy_bounds G β β'
  refine (spectralGap_glauber_isingGibbs_le_of_bounds G G hL hD).trans_eq ?_; congr 2; ring

/-! ### Single-spin Dirichlet form, infinite-temperature gap, and universal bounds -/

/-- Detailed balance between `x` and `bitFlip v x` in terms of the sigmoid flip weight. -/
private theorem isingGibbs_real_mul_sigmoid_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (x : V → Bool) (v : V) :
    (G.isingGibbs β).real {x} * sigmoid (-(2 * β * spin x v * G.neighborSum x v)) =
      (G.isingGibbs β).real {bitFlip v x} *
        (1 - sigmoid (-(2 * β * spin x v * G.neighborSum x v))) := by
  have hrev := (Kernel.isReversible_iff_singleton.1
    (Measure.isReversible_glauber (G.isingGibbs β))) x (bitFlip v x)
  have hreal : (G.isingGibbs β).real {x} * ((G.isingGibbs β).glauber x).real {bitFlip v x} =
      (G.isingGibbs β).real {bitFlip v x} * ((G.isingGibbs β).glauber (bitFlip v x)).real {x} := by
    simpa only [measureReal_def, ← ENNReal.toReal_mul] using congrArg ENNReal.toReal hrev
  have hback : ((G.isingGibbs β).glauber (bitFlip v x)).real {x} =
      (Fintype.card V : ℝ)⁻¹ * (1 - sigmoid (-(2 * β * spin x v * G.neighborSum x v))) := by
    have hbf := glauber_isingGibbs_real_bitFlip G β (bitFlip v x) v
    have hns : G.neighborSum (bitFlip v x) v = G.neighborSum x v := by
      rw [bitFlip_apply, neighborSum_update_self]
    rw [bitFlip_bitFlip, spin_bitFlip_self, hns] at hbf
    rw [hbf, show -(2 * β * -spin x v * G.neighborSum x v) =
      -(-(2 * β * spin x v * G.neighborSum x v)) by ring, sigmoid_neg]
  rw [glauber_isingGibbs_real_bitFlip, hback] at hreal
  exact mul_right_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨v⟩).ne'))
    (by linarith)

/-- Pairing `x` and `bitFlip v x` expresses the single-site flip flux in terms of `1 - tanh²`. -/
private theorem isingGibbs_real_mul_sigmoid_eq_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (x : V → Bool) (v : V) :
    (G.isingGibbs β).real {x} * sigmoid (-(2 * β * spin x v * G.neighborSum x v)) =
      ((G.isingGibbs β).real {x} + (G.isingGibbs β).real {bitFlip v x}) *
        ((1 - tanh (β * G.neighborSum x v) ^ 2) / 4) := by
  set q := sigmoid (-(2 * β * spin x v * G.neighborSum x v))
  have hdb : (G.isingGibbs β).real {x} * q = (G.isingGibbs β).real {bitFlip v x} * (1 - q) :=
    isingGibbs_real_mul_sigmoid_eq G β x v
  have hq : q = (1 - spin x v * tanh (β * G.neighborSum x v)) / 2 := by
    cases hx : x v <;>
      simp [q, hx, one_sub_tanh_div_two_eq_sigmoid, one_add_tanh_div_two_eq_sigmoid, mul_assoc]
  have hprod : q * (1 - q) = (1 - tanh (β * G.neighborSum x v) ^ 2) / 4 := by
    rw [hq]
    calc (1 - spin x v * tanh (β * G.neighborSum x v)) / 2 *
          (1 - (1 - spin x v * tanh (β * G.neighborSum x v)) / 2)
        = (1 - spin x v ^ 2 * tanh (β * G.neighborSum x v) ^ 2) / 4 := by ring
      _ = (1 - tanh (β * G.neighborSum x v) ^ 2) / 4 := by rw [spin_sq, one_mul]
  rw [← hprod]
  linear_combination q * hdb

/-- Exact Dirichlet form of a single spin observable `x ↦ spin x v` under Ising Glauber dynamics.
-/
theorem dirichletForm_glauber_isingGibbs_spin (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (v : V) :
    (G.isingGibbs β).glauber.dirichletForm (G.isingGibbs β) (fun x ↦ spin x v) =
      (Fintype.card V : ℝ)⁻¹ *
        (1 - ∑ x, (G.isingGibbs β).real {x} * tanh (β * G.neighborSum x v) ^ 2) := by
  have hcollapse (x : V → Bool) :
      ∑ w : V, (spin x v - spin (bitFlip w x) v) ^ 2 * (G.isingGibbs β).real {x} *
          sigmoid (-(2 * β * spin x w * G.neighborSum x w)) =
        4 * ((G.isingGibbs β).real {x} * sigmoid (-(2 * β * spin x v * G.neighborSum x v))) := by
    rw [Finset.sum_eq_single v]
    · rw [spin_bitFlip_self, show (spin x v - -spin x v) ^ 2 = 4 * spin x v ^ 2 by ring, spin_sq]
      ring
    · intro w _ hwv; rw [spin_bitFlip_of_ne (Ne.symm hwv), sub_self]; ring
    · simp
  have hflip_sum :
      ∑ x, (G.isingGibbs β).real {bitFlip v x} * (1 - tanh (β * G.neighborSum x v) ^ 2) =
        ∑ x, (G.isingGibbs β).real {x} * (1 - tanh (β * G.neighborSum x v) ^ 2) := by
    conv_rhs => rw [← Equiv.sum_comp (bitFlip v)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [bitFlip_apply, neighborSum_update_self]
  rw [dirichletForm_glauber_isingGibbs]
  simp_rw [hcollapse, isingGibbs_real_mul_sigmoid_eq_pair, ← Finset.mul_sum, add_mul,
    Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div, hflip_sum]
  have h1 : ∑ x, (G.isingGibbs β).real {x} * (1 - tanh (β * G.neighborSum x v) ^ 2) =
      1 - ∑ x, (G.isingGibbs β).real {x} * tanh (β * G.neighborSum x v) ^ 2 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_measureReal_singleton, Finset.coe_univ,
      probReal_univ]
  rw [h1]; ring

/-- **Universal upper bound on the Ising spectral gap.** For every graph `G` on `V` and every real
`β`, the Glauber spectral gap is at most `|V|⁻¹` (with `0⁻¹ = 0` when `V` is empty). -/
theorem spectralGap_glauber_isingGibbs_le_inv_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) :
    (G.isingGibbs β).glauber.spectralGap (G.isingGibbs β) ≤ (Fintype.card V : ℝ)⁻¹ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  obtain ⟨v⟩ := hV
  have hvar : Var[fun x ↦ spin x v; G.isingGibbs β] = 1 := variance_spin_isingGibbs G β v
  have hle := Kernel.spectralGap_le_dirichletForm_div_variance
    (κ := (G.isingGibbs β).glauber) (f := fun x ↦ spin x v) (by rw [hvar]; exact one_ne_zero)
  rw [hvar, div_one, dirichletForm_glauber_isingGibbs_spin] at hle
  refine hle.trans (mul_le_of_le_one_right (by positivity) ?_)
  have hnn : 0 ≤ ∑ x, (G.isingGibbs β).real {x} * tanh (β * G.neighborSum x v) ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)
  linarith

end ComparisonCorollaries

/-- Orthogonal decomposition of squared deviations under averaging over a single coordinate `v`. -/
private theorem sum_sq_sub_eq_bitFlip_add_avg [Fintype V] [DecidableEq V] (v : V)
    (f : (V → Bool) → ℝ) (m : ℝ) :
    ∑ x : V → Bool, (f x - m) ^ 2 =
      (1 / 4 : ℝ) * ∑ x, (f x - f (bitFlip v x)) ^ 2 +
        ∑ x, ((f x + f (bitFlip v x)) / 2 - m) ^ 2 := by
  set g : (V → Bool) → ℝ := fun x ↦ (f x + f (bitFlip v x)) / 2
  have hg (x : V → Bool) : g (bitFlip v x) = g x := by simp only [g, bitFlip_bitFlip, add_comm]
  have hcross : ∑ x, (f x - g x) * (g x - m) = 0 := by
    have hneg : ∑ x, (f x - g x) * (g x - m) = -∑ x, (f x - g x) * (g x - m) := by
      conv_lhs => rw [← Equiv.sum_comp (bitFlip v)]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hg x]; simp only [g]; ring
    linarith
  have hexp : ∑ x, (f x - m) ^ 2 = (1 / 4 : ℝ) * ∑ x, (f x - f (bitFlip v x)) ^ 2 +
      2 * ∑ x, (f x - g x) * (g x - m) + ∑ x, (g x - m) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [g]; ring
  rw [hexp, hcross, mul_zero, add_zero]

/-- Averaging over coordinate `v` does not increase the discrete energy along any coordinate `w`. -/
private theorem sum_sq_avg_sub_bitFlip_le [Fintype V] [DecidableEq V] (v w : V)
    (f : (V → Bool) → ℝ) :
    ∑ x : V → Bool,
        ((f x + f (bitFlip v x)) / 2 - (f (bitFlip w x) + f (bitFlip v (bitFlip w x))) / 2) ^ 2 ≤
      ∑ x : V → Bool, (f x - f (bitFlip w x)) ^ 2 := by
  have hpt (x : V → Bool) :
      ((f x + f (bitFlip v x)) / 2 - (f (bitFlip w x) + f (bitFlip v (bitFlip w x))) / 2) ^ 2 ≤
        ((f x - f (bitFlip w x)) ^ 2 +
          (f (bitFlip v x) - f (bitFlip w (bitFlip v x))) ^ 2) / 2 := by
    have hcomm : bitFlip v (bitFlip w x) = bitFlip w (bitFlip v x) :=
      Equiv.congr_fun (commute_bitFlip v w) x
    rw [hcomm]
    nlinarith [sq_nonneg ((f x - f (bitFlip w x)) -
      (f (bitFlip v x) - f (bitFlip w (bitFlip v x))))]
  calc ∑ x, ((f x + f (bitFlip v x)) / 2 -
          (f (bitFlip w x) + f (bitFlip v (bitFlip w x))) / 2) ^ 2
      ≤ ∑ x, ((f x - f (bitFlip w x)) ^ 2 +
          (f (bitFlip v x) - f (bitFlip w (bitFlip v x))) ^ 2) / 2 :=
        Finset.sum_le_sum fun x _ ↦ hpt x
    _ = (∑ x, (f x - f (bitFlip w x)) ^ 2 +
          ∑ x, (f (bitFlip v x) - f (bitFlip w (bitFlip v x))) ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = ∑ x, (f x - f (bitFlip w x)) ^ 2 := by
        rw [Equiv.sum_comp (bitFlip v) (fun y ↦ (f y - f (bitFlip w y)) ^ 2)]; ring

/-- Discrete Poincaré inequality on the Boolean cube for functions depending only on `s`. -/
private theorem sum_sq_sub_mean_le_of_bitFlip_inv [Fintype V] [DecidableEq V] :
    ∀ (s : Finset V) (f : (V → Bool) → ℝ), (∀ w ∉ s, ∀ x, f (bitFlip w x) = f x) →
      ∑ x : V → Bool, (f x - (2 ^ Fintype.card V : ℝ)⁻¹ * ∑ y, f y) ^ 2 ≤
        (1 / 4 : ℝ) * ∑ w ∈ s, ∑ x : V → Bool, (f x - f (bitFlip w x)) ^ 2 := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f hf
    set x₀ : V → Bool := fun _ ↦ false
    have hconst (x : V → Bool) : f x = f x₀ :=
      Relation.ReflTransGen.head_induction_on
        (reflTransGen_of_forall_bitFlip (r := fun a b ↦ f a = f b)
          (fun a w ↦ (hf w (notMem_empty w) a).symm) x x₀) rfl fun h _ ih ↦ h.trans ih
    have hmean : (2 ^ Fintype.card V : ℝ)⁻¹ * ∑ y : V → Bool, f y = f x₀ := by
      simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    simp_rw [hmean, hconst]; simp
  | insert v s hv ih =>
    intro f hf
    set g : (V → Bool) → ℝ := fun x ↦ (f x + f (bitFlip v x)) / 2
    have hsum_g : ∑ y, g y = ∑ y, f y := by
      simp only [g, ← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp (bitFlip v)]; ring
    have hg_inv : ∀ w ∉ s, ∀ x, g (bitFlip w x) = g x := fun w hw x ↦ by
      rcases eq_or_ne w v with rfl | hwv
      · simp only [g, bitFlip_bitFlip, add_comm]
      · have hw' : w ∉ insert v s := by simp [hw, hwv]
        have hcomm : bitFlip v (bitFlip w x) = bitFlip w (bitFlip v x) :=
          Equiv.congr_fun (commute_bitFlip v w) x
        simp only [g, hf w hw' x, hcomm, hf w hw' (bitFlip v x)]
    rw [sum_sq_sub_eq_bitFlip_add_avg v f, Finset.sum_insert hv, mul_add]
    gcongr
    calc ∑ x, (g x - (2 ^ Fintype.card V : ℝ)⁻¹ * ∑ y, f y) ^ 2
        = ∑ x, (g x - (2 ^ Fintype.card V : ℝ)⁻¹ * ∑ y, g y) ^ 2 := by rw [hsum_g]
      _ ≤ (1 / 4 : ℝ) * ∑ w ∈ s, ∑ x, (g x - g (bitFlip w x)) ^ 2 := ih g hg_inv
      _ ≤ (1 / 4 : ℝ) * ∑ w ∈ s, ∑ x, (f x - f (bitFlip w x)) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ sum_sq_avg_sub_bitFlip_le v w f)
            (by norm_num)

/-- On the empty graph `⊥`, the Ising law does not depend on `β` and coincides with `β = 0`. -/
theorem isingGibbs_bot [Fintype V] [MeasurableSpace (V → Bool)] (β : ℝ) :
    (⊥ : SimpleGraph V).isingGibbs β = (⊥ : SimpleGraph V).isingGibbs 0 := by
  simp [isingGibbs_def, gibbs_def]

section UniversalBounds

variable [Fintype V] [DecidableEq V] [MeasurableSpace (V → Bool)]
  [MeasurableSingletonClass (V → Bool)]

/-- **Exact spectral gap at infinite temperature (`β = 0`).** At `β = 0` the Ising Glauber dynamics
is the hypercube coordinate-refresh walk, whose spectral gap is `|V|⁻¹`. -/
theorem spectralGap_glauber_isingGibbs_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.isingGibbs 0).glauber.spectralGap (G.isingGibbs 0) = (Fintype.card V : ℝ)⁻¹ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  obtain ⟨v₀⟩ := hV
  refine le_antisymm (spectralGap_glauber_isingGibbs_le_inv_card G 0) ?_
  have hmass (x : V → Bool) : (G.isingGibbs 0).real {x} = (2 ^ Fintype.card V : ℝ)⁻¹ := by
    rw [isingGibbs_def, gibbs_real_singleton]; simp [Fintype.card_bool]
  refine Kernel.le_spectralGap ⟨fun x ↦ spin x v₀, ?_⟩ fun f hf ↦ ?_
  · rw [variance_spin_isingGibbs]; exact one_ne_zero
  rw [le_div_iff₀ ((variance_nonneg f _).lt_of_ne' hf)]
  have hvar : Var[f; G.isingGibbs 0] = (2 ^ Fintype.card V : ℝ)⁻¹ *
      ∑ x, (f x - (2 ^ Fintype.card V : ℝ)⁻¹ * ∑ y, f y) ^ 2 := by
    rw [TauCeti.variance_fintype, integral_fintype Integrable.of_finite]
    simp only [hmass, smul_eq_mul, ← Finset.mul_sum]
  have hdir : (G.isingGibbs 0).glauber.dirichletForm (G.isingGibbs 0) f =
      (Fintype.card V : ℝ)⁻¹ * (2 ^ Fintype.card V : ℝ)⁻¹ *
        ((1 / 4 : ℝ) * ∑ w, ∑ x, (f x - f (bitFlip w x)) ^ 2) := by
    rw [dirichletForm_glauber_isingGibbs, Finset.sum_comm]
    simp only [hmass, mul_zero, zero_mul, neg_zero, sigmoid_zero, ← Finset.sum_mul]; ring
  rw [hvar, hdir, mul_assoc]
  gcongr
  exact sum_sq_sub_mean_le_of_bitFlip_inv Finset.univ f (by simp)

/-- **Exact spectral gap on the empty graph `⊥`.** -/
theorem spectralGap_glauber_isingGibbs_bot (β : ℝ) :
    ((⊥ : SimpleGraph V).isingGibbs β).glauber.spectralGap ((⊥ : SimpleGraph V).isingGibbs β) =
      (Fintype.card V : ℝ)⁻¹ := by
  rw [isingGibbs_bot, spectralGap_glauber_isingGibbs_zero]

/-- **Universal positive lower bound on the Ising spectral gap.** Comparing with `β = 0` yields
`exp (-(2 * |β| * (G.maxDegree + 2 * G.edgeFinset.card))) / |V| ≤ γ`. -/
theorem exp_neg_div_card_le_spectralGap_glauber_isingGibbs (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) :
    exp (-(2 * |β| * (G.maxDegree + 2 * G.edgeFinset.card))) / Fintype.card V ≤
      (G.isingGibbs β).glauber.spectralGap (G.isingGibbs β) := by
  have h := spectralGap_glauber_isingGibbs_temp_le G β 0
  rw [spectralGap_glauber_isingGibbs_zero, sub_zero] at h
  rw [div_eq_mul_inv, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact h

/-- Every nonempty finite graph has a strictly positive Ising Glauber spectral gap at every `β`. -/
theorem spectralGap_glauber_isingGibbs_pos [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) :
    0 < (G.isingGibbs β).glauber.spectralGap (G.isingGibbs β) :=
  lt_of_lt_of_le (div_pos (exp_pos _) (Nat.cast_pos.2 Fintype.card_pos))
    (exp_neg_div_card_le_spectralGap_glauber_isingGibbs G β)

end UniversalBounds

/-! ### Sharpness examples -/

/-- Necessity of `0 ≤ β` in `spectralGap_glauber_isingGibbs_le_of_le`: on `⊤` on `Fin 2` with
`G' = G` and `β = -1`, the gap is positive whereas `exp (-2) < 1`. -/
example :
    let G : SimpleGraph (Fin 2) := ⊤
    ¬ ((G.isingGibbs (-1)).glauber.spectralGap (G.isingGibbs (-1)) ≤
        exp (2 * (-1 : ℝ) * (G.maxDegree + 2 * (G.edgeFinset \ G.edgeFinset).card)) *
          (G.isingGibbs (-1)).glauber.spectralGap (G.isingGibbs (-1))) := by
  intro G hle
  have hpos := spectralGap_glauber_isingGibbs_pos G (-1)
  have hdeg : G.maxDegree = 1 := by decide
  simp only [sdiff_self, Finset.bot_eq_empty, card_empty, hdeg] at hle
  have hexp : exp (2 * (-1 : ℝ) * ((1 : ℕ) + 2 * (0 : ℕ))) < 1 := by norm_num
  nlinarith

/-- The single-edge graph `{0, 1}` on `Fin 3`. -/
private abbrev fin3SingleEdge : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i j : Fin 3 ↦ i = 0 ∧ j = 1

/-- Explicit 8-term expansion of a sum over `Fin 3 → Bool`. -/
private theorem fin3_sum_eq (F : (Fin 3 → Bool) → ℝ) :
    ∑ x : Fin 3 → Bool, F x =
      F ![false, false, false] + F ![false, false, true] + F ![false, true, false] +
      F ![false, true, true] + F ![true, false, false] + F ![true, false, true] +
      F ![true, true, false] + F ![true, true, true] := by
  let e : Bool × Bool × Bool ≃ (Fin 3 → Bool) :=
    { toFun := fun p ↦ ![p.fst, p.snd.fst, p.snd.snd], invFun := fun x ↦ (x 0, x 1, x 2),
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]; ring

/-- Point masses of the single-edge Ising law on `Fin 3` at `β = log 2`. -/
private theorem isingGibbs_fin3SingleEdge_log2 (x : Fin 3 → Bool) :
    (fin3SingleEdge.isingGibbs (log 2)).real {x} = if x 0 = x 1 then 1 / 5 else 1 / 20 := by
  rw [isingGibbs_def, gibbs_real_singleton]
  have hn0 : fin3SingleEdge.neighborFinset 0 = {1} := by decide
  have hn1 : fin3SingleEdge.neighborFinset 1 = {0} := by decide
  have hn2 : fin3SingleEdge.neighborFinset 2 = ∅ := by decide
  have hen (y : Fin 3 → Bool) :
      exp (-(log 2 * ising (-(1 / 2 : ℝ) • fin3SingleEdge.adjMatrix ℝ) 0 y)) =
        if y 0 = y 1 then 2 else 1 / 2 := by
    rw [ising_neg_half_smul_adjMatrix, Fin.sum_univ_three]
    simp only [neighborSum_def, hn0, hn1, hn2, Finset.sum_singleton, Finset.sum_empty]
    rw [show -(log 2 * (-(1 / 2 : ℝ) * (spin y 0 * spin y 1 + spin y 1 * spin y 0 +
      spin y 2 * 0))) = spin y 0 * spin y 1 * log 2 by ring]
    cases hy0 : y 0 <;> cases hy1 : y 1 <;>
      simp [hy0, hy1, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
  simp_rw [hen, fin3_sum_eq]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> norm_num

/-- Necessity of `G' ≤ G` in `dirichletForm_glauber_isingGibbs_le_of_le`: on `Fin 3`, taking
`G = ⊥`, `G' = fin3SingleEdge`, `β = log 2 > 0`, and `f x = if x 0 = x 1 then spin x 2 else 0`
gives `E(f) = 1 / 3 < 28 / 75 = E'(f)` while the comparison factor is `1`. -/
example :
    let G : SimpleGraph (Fin 3) := ⊥
    let G' : SimpleGraph (Fin 3) := fin3SingleEdge
    let f : (Fin 3 → Bool) → ℝ := fun x ↦ if x 0 = x 1 then spin x 2 else 0
    ¬ ((G'.isingGibbs (log 2)).glauber.dirichletForm (G'.isingGibbs (log 2)) f ≤
        exp (2 * log 2 * (G.maxDegree + (G.edgeFinset \ G'.edgeFinset).card)) *
          (G.isingGibbs (log 2)).glauber.dirichletForm (G.isingGibbs (log 2)) f) := by
  intro G G' f hle
  have hfac : exp (2 * log 2 * (G.maxDegree + (G.edgeFinset \ G'.edgeFinset).card)) = 1 := by
    have h1 : G.maxDegree = 0 := by decide
    simp [G, h1]
  have hE : (G.isingGibbs (log 2)).glauber.dirichletForm (G.isingGibbs (log 2)) f = 1 / 3 := by
    have hm (x : Fin 3 → Bool) : ((⊥ : SimpleGraph (Fin 3)).isingGibbs 0).real {x} = 1 / 8 := by
      rw [isingGibbs_def, gibbs_real_singleton]; norm_num [Fintype.card_bool]
    rw [isingGibbs_bot, dirichletForm_glauber_isingGibbs, fin3_sum_eq]
    simp only [hm, Fin.sum_univ_three, bitFlip_apply, mul_zero, zero_mul, neg_zero, sigmoid_zero,
      Fintype.card_fin, f, spin_def, Function.update]; norm_num
  have hE' : (G'.isingGibbs (log 2)).glauber.dirichletForm (G'.isingGibbs (log 2)) f = 28 / 75 := by
    have hn0 : fin3SingleEdge.neighborFinset 0 = {1} := by decide
    have hn1 : fin3SingleEdge.neighborFinset 1 = {0} := by decide
    have hn2 : fin3SingleEdge.neighborFinset 2 = ∅ := by decide
    have h2l : 2 * log 2 = log 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; ring
    rw [dirichletForm_glauber_isingGibbs, fin3_sum_eq]
    simp only [G', isingGibbs_fin3SingleEdge_log2, Fin.sum_univ_three, neighborSum_def, hn0, hn1,
      hn2, Finset.sum_singleton, Finset.sum_empty, bitFlip_apply, Fintype.card_fin, f, spin_def,
      Function.update, sigmoid_def]
    norm_num [h2l, exp_neg, exp_log (by norm_num : (0 : ℝ) < 4)]
  rw [hfac, hE, hE'] at hle; norm_num at hle

/-- Necessity of `Nonempty V` in `spectralGap_glauber_isingGibbs_pos`: on `Empty`, the gap is `0`.
-/
example :
    ((⊥ : SimpleGraph Empty).isingGibbs 0).glauber.spectralGap
      ((⊥ : SimpleGraph Empty).isingGibbs 0) = 0 := by simp

/-- Explicit lower bound for the 3-vertex path (`Fin 3`, edges `{0, 1}` and `{1, 2}`):
`exp (-(12 * β)) / 3 ≤ γ` for every `β ≥ 0`. -/
example {β : ℝ} (hβ : 0 ≤ β) :
    let G : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)
    exp (-(12 * β)) / 3 ≤ (G.isingGibbs β).glauber.spectralGap (G.isingGibbs β) := by
  intro G
  have h := exp_neg_div_card_le_spectralGap_glauber_isingGibbs G β
  have hdeg : G.maxDegree = 2 := by decide
  have hedges : G.edgeFinset.card = 2 := by decide
  rw [hdeg, hedges, abs_of_nonneg hβ, Fintype.card_fin] at h
  have hexp : 2 * β * (2 + 2 * 2 : ℝ) = 12 * β := by ring
  simpa [hexp] using h

end SimpleGraph
