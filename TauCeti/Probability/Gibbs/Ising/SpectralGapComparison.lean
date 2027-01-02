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
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Combinatorics.SimpleGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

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

/-- Measure comparison between two Gibbs laws whose log-weights differ within `[a, b]`. -/
private theorem gibbs_le_ofReal_exp_smul {S : Type*} [Finite S] [MeasurableSpace S]
    (U U' : S → ℝ) (β β' a b : ℝ)
    (ha : ∀ y, a ≤ -(β * U y) - -(β' * U' y)) (hb : ∀ y, -(β * U y) - -(β' * U' y) ≤ b) :
    gibbs U β ≤ ENNReal.ofReal (exp (b - a)) • gibbs U' β' := by
  cases nonempty_fintype S
  refine Measure.le_iff'.2 fun s ↦ ?_
  simp only [gibbs_eq_sum_smul_dirac, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
  have : 0 < ∑ y, exp (-(β' * U' y)) := sum_pos (fun _ _ ↦ exp_pos _) ⟨x, mem_univ x⟩
  have hZle : exp a * ∑ y, exp (-(β' * U' y)) ≤ ∑ y, exp (-(β * U y)) := by
    rw [mul_sum]
    exact sum_le_sum fun y _ ↦ by rw [← exp_add]; exact exp_le_exp.2 (by linarith [ha y])
  have hhi : exp (-(β * U x)) ≤ exp b * exp (-(β' * U' x)) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith [hb x])
  calc exp (-(β * U x)) / ∑ y, exp (-(β * U y))
      ≤ (exp b * exp (-(β' * U' x))) / (exp a * ∑ y, exp (-(β' * U' y))) :=
        div_le_div₀ (by positivity) hhi (by positivity) hZle
    _ = exp (b - a) * (exp (-(β' * U' x)) / ∑ y, exp (-(β' * U' y))) := by
        rw [exp_sub]; field_simp

/-- Point-mass comparison between two Ising laws whose scaled energies differ by at most `D`. -/
theorem isingGibbs_real_singleton_le_of_abs_sub_le [Fintype V] [MeasurableSpace (V → Bool)]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj] {β β' D : ℝ}
    (hD : ∀ y, |β * ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 y -
      β' * ising (-(1 / 2 : ℝ) • G'.adjMatrix ℝ) 0 y| ≤ D) (x : V → Bool) :
    (G.isingGibbs β).real {x} ≤ exp (2 * D) * (G'.isingGibbs β').real {x} := by
  have h := gibbs_le_ofReal_exp_smul
    (ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0) (ising (-(1 / 2 : ℝ) • G'.adjMatrix ℝ) 0)
    β β' (-D) D (fun y ↦ by linarith [(abs_le.1 (hD y)).right])
    (fun y ↦ by linarith [(abs_le.1 (hD y)).left])
  have hle := Measure.le_iff'.1 h {x}
  rw [_root_.smul_apply, smul_eq_mul, show D - -D = 2 * D by ring] at hle
  simpa only [isingGibbs_def, measureReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exp_pos _).le] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hle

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
          zero_add, mul_one, one_sub_tanh_div_two]
        simp [hx, mul_assoc]
      · rw [Set.indicator_of_mem (by simp [update_eq_bitFlip_iff, hx]),
          Set.indicator_of_notMem (by simp [update_eq_bitFlip_iff, hx]), Pi.one_apply, mul_zero,
          add_zero, mul_one, one_add_tanh_div_two]
        simp [hx, mul_assoc]
    · intro w _ hwv
      have h1 : Function.update x w false ≠ bitFlip v x := by simp [update_eq_bitFlip_iff, hwv]
      have h2 : Function.update x w true ≠ bitFlip v x := by simp [update_eq_bitFlip_iff, hwv]
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), h1, h2]
    · simp
  rw [measureReal_def, hrow, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (sigmoid_pos _).le]

/-- Glauber dynamics cannot jump in one step outside `{x}` and single-site flips of `x`. -/
private theorem glauber_real_singleton_eq_zero (μ : Measure (V → Bool))
    {x y : V → Bool} (hyx : y ≠ x) (hflip : ∀ v, y ≠ bitFlip v x) :
    (μ.glauber x).real {y} = 0 := by
  have hzero : μ.glauber x {y} = 0 := Measure.glauber_apply_eq_zero μ fun z hz v hzv ↦ by
    rcases Set.mem_singleton_iff.1 hz with rfl
    by_cases hv : z v = x v
    · exact hyx (funext fun w ↦ by
        by_cases hw : w = v
        · exact hw ▸ hv
        · exact Set.mem_singleton_iff.1 (Set.mem_pi.1 hzv w hw))
    · exact hflip v (funext fun w ↦ by
        by_cases hw : w = v
        · subst hw; simp [Bool.eq_not_of_ne hv]
        · simp [hw, Set.mem_singleton_iff.1 (Set.mem_pi.1 hzv w hw)])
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
      · rw [glauber_real_singleton_eq_zero (G.isingGibbs β) hyx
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
    (Measure.invariant_glauber (G.isingGibbs β))
    (absolutelyContinuous_of_forall_singleton_ne_zero fun x ↦
      (G'.isingGibbs_singleton_pos β' x).ne')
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
  have hbound (s : Finset V) : |∑ w ∈ s, spin x w| ≤ s.card :=
    (abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_spin])
  rw [neighborSum_def, neighborSum_def, ← Finset.sum_sdiff_sub_sum_sdiff, symmDiff_def,
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (hbound _) (hbound _))

/-- The sum of symmetric-difference neighbor counts equals twice the number of symmetric-difference
edges. -/
private theorem sum_card_symmDiff_neighborFinset (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] :
    ∑ v : V, (G.neighborFinset v ∆ G'.neighborFinset v).card =
      2 * (G.edgeFinset ∆ G'.edgeFinset).card := by
  classical
  have hdeg (v : V) : (G.neighborFinset v ∆ G'.neighborFinset v).card = (G ∆ G').degree v := by
    rw [← card_neighborFinset_eq_degree]
    congr 1; ext w
    simp [Finset.mem_symmDiff, SimpleGraph.symmDiff_adj, Xor]
  simp_rw [hdeg, (G ∆ G').sum_degrees_eq_twice_card_edges, edgeFinset_symmDiff]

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

/-- When `G' ≤ G`, the maximum degree of `G ∆ G'` is at most `G.maxDegree`. -/
private theorem sup_card_symmDiff_neighborFinset_le_maxDegree {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (hle : G' ≤ G) :
    (univ.sup fun v ↦ (G.neighborFinset v ∆ G'.neighborFinset v).card) ≤ G.maxDegree :=
  Finset.sup_le fun v _ ↦ by
    have hsub : G'.neighborFinset v ⊆ G.neighborFinset v := fun w hw ↦
      (mem_neighborFinset G v w).2 (hle ((mem_neighborFinset G' v w).1 hw))
    rw [symmDiff_of_ge hsub]
    exact (card_le_card sdiff_subset).trans
      ((card_neighborFinset_eq_degree G v).le.trans (G.degree_le_maxDegree v))

end GraphBounds

/-- The Ising energy of a graph has magnitude at most its number of edges. -/
theorem abs_ising_le_card_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) :
    |ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 x| ≤ G.edgeFinset.card := by
  classical
  have h := abs_ising_sub_ising_le G ⊥ x
  have hbot : ising (-(1 / 2 : ℝ) • (⊥ : SimpleGraph V).adjMatrix ℝ) 0 x = 0 := by
    simp [ising_def]
  rw [hbot, sub_zero] at h
  refine h.trans_eq ?_
  congr 2; ext e; simp [Finset.mem_symmDiff]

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

/-- Under zero external field, every single spin has mean `0` and variance `1`. -/
private theorem variance_spin_isingGibbs [Fintype V] [MeasurableSpace (V → Bool)]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (v : V) :
    Var[fun x ↦ spin x v; G.isingGibbs β] = 1 := by
  classical
  have hmean : ∫ x, spin x v ∂G.isingGibbs β = 0 := by
    by_cases hsm : AEStronglyMeasurable (fun x : V → Bool ↦ spin x v) (G.isingGibbs β)
    · obtain ⟨g, hg, hfg⟩ := hsm
      have heq : (fun x : V → Bool ↦ spin x v) = g := funext fun x ↦ by
        by_contra hne
        exact (G.isingGibbs_singleton_pos β x).ne'
          (measure_mono_null (Set.singleton_subset_iff.2 hne) hfg)
      rw [isingGibbs_def, gibbs_eq_sum_smul_dirac, integral_finsetSum_measure
        (fun x _ ↦ Integrable.smul_measure ⟨(heq ▸ hg).aestronglyMeasurable, by
          simp [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_spin]⟩ ENNReal.ofReal_ne_top)]
      have hterm (x : V → Bool) :
          ∫ y, spin y v ∂(ENNReal.ofReal (exp (-(β * ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 x)) /
            ∑ z, exp (-(β * ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 z))) • Measure.dirac x) =
            (exp (-(β * ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 x)) /
              ∑ z, exp (-(β * ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 z))) * spin x v := by
        rw [integral_smul_measure, integral_dirac' _ _ (heq ▸ hg), smul_eq_mul,
          ENNReal.toReal_ofReal (by positivity)]
      simp_rw [hterm]
      have hneg : ∀ (w : (V → Bool) → ℝ), (∀ x, w (fun i ↦ !x i) = w x) →
          ∑ x, w x * spin x v = 0 := fun w hw ↦ by
        have h : ∑ x, w x * spin x v = -(∑ x, w x * spin x v) := by
          conv_lhs => rw [← Equiv.sum_comp (involutive_not.toPerm : Equiv.Perm (V → Bool))]
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by
            change w (fun i ↦ !x i) * spin (fun i ↦ !x i) v = _; rw [hw, spin_not]; ring
        linarith
      exact hneg _ fun x ↦ by simp only [ising_not, neg_zero]
    · exact integral_undef (fun hi ↦ hsm hi.aestronglyMeasurable)
  rw [variance, evariance, hmean]
  simp [sub_zero, Real.eNorm_eq_ofReal_abs, abs_spin]

/-! ### Graph and temperature comparison corollaries -/

section ComparisonCorollaries

variable [Fintype V] [DecidableEq V] [MeasurableSpace (V → Bool)]
  [MeasurableSingletonClass (V → Bool)]

/-- **Dirichlet form comparison between arbitrary graphs.** For any two simple graphs `G` and `G'`
on `V` and any real `β`, the Dirichlet forms are controlled by the maximum degree and edge count
of their symmetric difference `G ∆ G'`. -/
theorem dirichletForm_glauber_isingGibbs_le (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (β : ℝ) (f : (V → Bool) → ℝ) :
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
theorem spectralGap_glauber_isingGibbs_le (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (β : ℝ) :
    (G'.isingGibbs β).glauber.spectralGap (G'.isingGibbs β) ≤
      exp (2 * |β| * ((univ.sup fun v ↦ (G.neighborFinset v ∆ G'.neighborFinset v).card : ℕ) +
          2 * (G.edgeFinset ∆ G'.edgeFinset).card)) *
        (G.isingGibbs β).glauber.spectralGap (G.isingGibbs β) := by
  obtain ⟨hL, hD⟩ := symmDiff_field_and_energy_bounds G G' β
  refine (spectralGap_glauber_isingGibbs_le_of_bounds G G' hL hD).trans_eq ?_
  congr 2; ring

/-- **Dirichlet form comparison under removing edges.** For `G' ≤ G` and `0 ≤ β`,
`E'(f) ≤ exp (2 * β * (G.maxDegree + #(G \ G'))) * E(f)`. -/
theorem dirichletForm_glauber_isingGibbs_le_of_le (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (hle : G' ≤ G) {β : ℝ} (hβ : 0 ≤ β)
    (f : (V → Bool) → ℝ) :
    (G'.isingGibbs β).glauber.dirichletForm (G'.isingGibbs β) f ≤
      exp (2 * β * (G.maxDegree + (G.edgeFinset \ G'.edgeFinset).card)) *
        (G.isingGibbs β).glauber.dirichletForm (G.isingGibbs β) f := by
  have hd := sup_card_symmDiff_neighborFinset_le_maxDegree hle
  refine (dirichletForm_glauber_isingGibbs_le G G' β f).trans ?_
  rw [abs_of_nonneg hβ, symmDiff_of_ge (edgeFinset_mono hle)]
  gcongr; exact Kernel.dirichletForm_nonneg _ _ _

/-- **Spectral gap comparison under removing edges** (Levin–Peres, Proposition 15.8). For `G' ≤ G`
and `0 ≤ β`, `γ' ≤ exp (2 * β * (G.maxDegree + 2 * #(G \ G'))) * γ`. -/
theorem spectralGap_glauber_isingGibbs_le_of_le (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (hle : G' ≤ G) {β : ℝ} (hβ : 0 ≤ β) :
    (G'.isingGibbs β).glauber.spectralGap (G'.isingGibbs β) ≤
      exp (2 * β * (G.maxDegree + 2 * (G.edgeFinset \ G'.edgeFinset).card)) *
        (G.isingGibbs β).glauber.spectralGap (G.isingGibbs β) := by
  have hd := sup_card_symmDiff_neighborFinset_le_maxDegree hle
  refine (spectralGap_glauber_isingGibbs_le G G' β).trans ?_
  rw [abs_of_nonneg hβ, symmDiff_of_ge (edgeFinset_mono hle)]
  gcongr; exact Kernel.spectralGap_nonneg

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
private theorem isingGibbs_real_mul_sigmoid_eq (G : SimpleGraph V)
    [DecidableRel G.Adj] (β : ℝ) (x : V → Bool) (v : V) :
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
private theorem isingGibbs_real_mul_sigmoid_eq_pair (G : SimpleGraph V)
    [DecidableRel G.Adj] (β : ℝ) (x : V → Bool) (v : V) :
    (G.isingGibbs β).real {x} * sigmoid (-(2 * β * spin x v * G.neighborSum x v)) =
      ((G.isingGibbs β).real {x} + (G.isingGibbs β).real {bitFlip v x}) *
        ((1 - tanh (β * G.neighborSum x v) ^ 2) / 4) := by
  set q := sigmoid (-(2 * β * spin x v * G.neighborSum x v))
  have hdb : (G.isingGibbs β).real {x} * q = (G.isingGibbs β).real {bitFlip v x} * (1 - q) :=
    isingGibbs_real_mul_sigmoid_eq G β x v
  have hq : q = (1 - spin x v * tanh (β * G.neighborSum x v)) / 2 := by
    cases hx : x v <;>
      simp [q, hx, one_sub_tanh_div_two, one_add_tanh_div_two, mul_assoc]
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

/-- Discrete Poincaré inequality on the Boolean cube via the Efron–Stein inequality. -/
private theorem variance_uniformOn_le_sum_bitFlip [Fintype V] [DecidableEq V]
    [m : MeasurableSpace (V → Bool)] [MeasurableSingletonClass (V → Bool)]
    (f : (V → Bool) → ℝ) :
    Var[f; uniformOn (Set.univ : Set (V → Bool))] ≤
      (1 / 4 : ℝ) * ∑ v : V, ∑ x : V → Bool,
        (uniformOn (Set.univ : Set (V → Bool))).real {x} * (f x - f (bitFlip v x)) ^ 2 := by
  obtain rfl : m = MeasurableSpace.pi := MeasurableSpace.ext fun s ↦ by
    simp [@MeasurableSet.of_discrete _ m _, @MeasurableSet.of_discrete _ MeasurableSpace.pi _]
  rw [TauCeti.Probability.uniformOn_univ_pi]
  refine (TauCeti.Probability.variance_pi_le_sum_integral_variance
    (fun _ : V ↦ uniformOn (Set.univ : Set Bool)) (measurable_of_finite f)
    MemLp.of_discrete).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, Measure.variance_bool, TauCeti.Probability.uniformOn_univ_real_singleton,
    TauCeti.Probability.uniformOn_univ_real_singleton, Fintype.card_bool]
  cases hx : x v
  · have h1 : Function.update x v false = x := Function.update_eq_self_iff.2 hx.symm
    have h2 : Function.update x v true = bitFlip v x := by rw [bitFlip_apply, hx]; rfl
    rw [h1, h2]; ring
  · have h1 : Function.update x v true = x := Function.update_eq_self_iff.2 hx.symm
    have h2 : Function.update x v false = bitFlip v x := by rw [bitFlip_apply, hx]; rfl
    rw [h1, h2]; ring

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
  refine Kernel.le_spectralGap ⟨fun x ↦ spin x v₀, ?_⟩ fun f hf ↦ ?_
  · rw [variance_spin_isingGibbs]; exact one_ne_zero
  rw [le_div_iff₀ ((variance_nonneg f _).lt_of_ne' hf)]
  have hdir : (G.isingGibbs 0).glauber.dirichletForm (G.isingGibbs 0) f =
      (Fintype.card V : ℝ)⁻¹ * ((1 / 4 : ℝ) * ∑ v, ∑ x,
        (G.isingGibbs 0).real {x} * (f x - f (bitFlip v x)) ^ 2) := by
    rw [dirichletForm_glauber_isingGibbs, Finset.sum_comm]
    simp only [mul_zero, zero_mul, neg_zero, sigmoid_zero, ← Finset.sum_mul,
      mul_comm ((f _ - _) ^ 2)]
    ring
  rw [hdir, isingGibbs_def, gibbs_zero_right]
  exact mul_le_mul_of_nonneg_left (variance_uniformOn_le_sum_bitFlip f) (by positivity)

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
  rw [Fintype.sum_finThreeArrow]; simp only [Fintype.sum_bool]; ring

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
