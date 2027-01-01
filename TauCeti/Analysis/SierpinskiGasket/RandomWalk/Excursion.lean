/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.SierpinskiGasket.Neighbors
public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Crossing.Law
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.Process.Markov.Chain
import TauCeti.Analysis.SierpinskiGasket.Decimation
import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Basic
import TauCeti.Analysis.SierpinskiGasket.Renormalisation
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.MeasureTheory.Measure.Domination
import TauCeti.MeasureTheory.Measure.NatCast
import TauCeti.Probability.MarkovChain.HitBefore
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Excursions of the random walk on the Sierpiński gasket

The vertices `V_n` of the level-`n` graph of the Sierpiński gasket are among those of level `n + 1`.
Run the simple random walk of level `n + 1`, the walk of `levelNetwork (n + 1)`, from a point `x` of
`V_n` until it first reaches a point of `V_n` other than `x`. This *excursion* from `x` has the same
length in law for every `n` and `x`: it takes `k + 2` steps with probability `(1/4) (3/4)^k`.
The point reached is independent of the length, and its law is that of one step from `x` of the walk
of level `n`, that is, each neighbour of `x` in the level-`n` graph is equally likely. This is one
step of the decimation of the walk, by which the walk of level `n + 1` watched on `V_n` is the walk
of level `n`, slowed down by independent durations. That statement about whole paths,
`TauCeti.SierpinskiGasket.map_skeleton_durations_succ`, follows from the one-step form with the
strong Markov property.

For `n = 0` and `x = p₀` the excursion is the crossing of the level-`1` graph, from `p₀` to `p₁` or
`p₂` (Barlow, Lemma 2.16). Barlow deduces the case of a general `x` from the symmetries of the two
cells at `x`. The proof here treats all cases at once by first-step analysis. Let `A` be the number
of neighbours of `x` times the probability that the walk from `x` ends its excursion at time `k` in
a given set, and let `S` and `O` be the sums of this probability over the starting points that are
midpoints of the sides through `x`, and of the sides opposite `x`, of the cells of level `n` with a
corner at `x`. These three sums, over one cell or two, satisfy a closed linear recursion in `k`.
From one step to the next `S` is multiplied by `3/4` from the time `1` on, and `A` and `O` from the
time `2` on.

## Main results

* `markovChainLaw_hittingAfter_vertices_sdiff_singleton_eq_add_two_and_mem`: the joint law of the
  length of an excursion and of the point where it ends, and
  `markovChainLaw_hittingAfter_vertices_sdiff_singleton_eq_add_two_and_eq`: its value at a neighbour
  of `x`.
* `map_hittingAfter_prodMk_exit_vertices_sdiff_singleton`: the same joint law as a product of
  measures, the crossing-time law `crossingLaw` and the law of one step of the walk of level `n`.
* `markovChainLaw_hittingAfter_vertices_sdiff_singleton_eq_add_two` and
  `markovChainLaw_stoppedValue_hittingAfter_vertices_sdiff_singleton_mem`: the laws of the length
  and of the end point. Almost surely an excursion has at least two steps
  (`ae_two_le_hittingAfter_vertices_sdiff_singleton`) and is finite
  (`ae_hittingAfter_vertices_sdiff_singleton_ne_top`).

## References

* M. T. Barlow, *Diffusions on fractals*, in *Lectures on probability theory and statistics*
  (Saint-Flour, 1995), Lecture Notes in Mathematics 1690, Springer, 1998, Lemmas 2.15 and 2.16.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal

namespace TauCeti.SierpinskiGasket

/-! ### One step of the walk -/

/-- The probability that the walk moves from `x` into `B`, as an average over the neighbours. -/
private theorem measureReal_levelNetwork_walk (n : ℕ) (x : ↥(vertices n)) (B : Set Plane) :
    ((levelNetwork n).walk x).real {y | (y : Plane) ∈ B} =
      ((neighbors n x).card : ℝ)⁻¹ * ∑ y ∈ neighbors n x, B.indicator 1 y := by
  classical
  rw [inv_mul_eq_div, ← integral_levelNetwork_walk n (B.indicator 1) x,
    ← integral_indicator_one (toFinite _).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]

/-! ### The recursion -/

open Classical in
/-- The sum of `f` over the midpoints of the sides opposite `x`, for the cells of level `n` with a
corner at `x`. -/
private def oppositeSum (n : ℕ) (x : Plane) (f : Plane → ℝ) : ℝ :=
  ∑ p : (Fin n → Fin 3) × Fin 3 with sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2) = x,
    f (sierpinskiIFS.wordMap (List.ofFn p.1) (midpoint ℝ (corner (p.2 + 1)) (corner (p.2 + 2))))

/-- One step of the walk of level `n + 1` from the midpoints of the sides of the cells of level `n`
with a corner at `x`: if `g` is the mean of `f` after the step, the sums of `g` over the midpoints
opposite `x` and over the neighbours of `x` are given by sums of `f`. -/
private theorem sum_midpoint_step {n : ℕ} {x : Plane} (hx : x ∈ vertices n) {f g : Plane → ℝ}
    (hstep : ∀ v ∈ vertices (n + 1), v ∉ vertices n →
      g v = ((neighbors (n + 1) v).card : ℝ)⁻¹ * ∑ y ∈ neighbors (n + 1) v, f y) :
    4 * oppositeSum n x g = ∑ y ∈ neighbors (n + 1) x, f y + ∑ y ∈ neighbors n x, f y ∧
      4 * ∑ y ∈ neighbors (n + 1) x, g y = (neighbors n x).card * f x +
        ∑ y ∈ neighbors (n + 1) x, f y + 2 * oppositeSum n x f + ∑ y ∈ neighbors n x, f y := by
  have hg : ∀ v ∈ vertices (n + 1), v ∉ vertices n →
      4 * g v = ∑ y ∈ neighbors (n + 1) v, f y := fun v hv hv' ↦ by
    rw [hstep v hv hv', card_neighbors_of_notMem_vertices_zero hv
      fun h ↦ hv' (monotone_vertices (Nat.zero_le n) h), Nat.cast_ofNat,
      mul_inv_cancel_left₀ four_ne_zero]
  exact ⟨four_mul_sum_wordMap_midpoint_eq hg hx, four_mul_sum_neighbors_succ_eq hg hx⟩

/-- **The recursion of the excursion.** Let `g k v` be the mean of a function `φ` of the exit point
on the event that the walk of level `n + 1` from `v` first reaches a point of `V_n` other than `x`
at time `k`. The hypotheses are the first-step equations of `g`; they determine `g k x`.

Write `S`, `O` and `D` for the sums of `g k` over the midpoints of the sides through `x`, over the
midpoints of the opposite sides, and over the points `F_w pⱼ ≠ x`, for the cells of level `n` with a
corner at `x`, and `A = deg x * g k x`. One step gives `A' = S`, `4 S' = A + S + 2 O + D` and
`4 O' = S + D`, and `D` vanishes after the first step. So `A + 2 O = 2 S` from the time `1` on, and
there `S' = (3 / 4) S`. -/
private theorem excursion_recursion {n : ℕ} {x : Plane} (hx : x ∈ vertices n) (φ : Plane → ℝ)
    (g : ℕ → Plane → ℝ) (h₀ : ∀ v ∈ vertices n, v ≠ x → g 0 v = φ v)
    (h₀' : ∀ v ∈ vertices (n + 1), v ∉ vertices n ∨ v = x → g 0 v = 0)
    (hold : ∀ k, ∀ v ∈ vertices n, v ≠ x → g (k + 1) v = 0)
    (hstep : ∀ k, ∀ v ∈ vertices (n + 1), v ∉ vertices n ∨ v = x →
      g (k + 1) v = ((neighbors (n + 1) v).card : ℝ)⁻¹ * ∑ y ∈ neighbors (n + 1) v, g k y) :
    g 0 x = 0 ∧ g 1 x = 0 ∧ ∀ k, g (k + 2) x =
      1 / 4 * (3 / 4) ^ k * (((neighbors n x).card : ℝ)⁻¹ * ∑ y ∈ neighbors n x, φ y) := by
  have hx' := vertices_subset_vertices_succ n hx
  have hnbr (y : Plane) (hy : y ∈ neighbors n x) : y ∈ vertices n ∧ y ≠ x :=
    ⟨mem_vertices_of_mem_neighbors (mem_neighbors_comm.1 hy),
      fun h ↦ notMem_neighbors_self n x (h ▸ hy)⟩
  set d : ℝ := ((neighbors n x).card : ℝ)
  have hd0 : d ≠ 0 := Nat.cast_ne_zero.2 (two_pos.trans_le (two_le_card_neighbors hx)).ne'
  have hdeg : ((neighbors (n + 1) x).card : ℝ) = d := by rw [card_neighbors_succ hx]
  have hstep' (k : ℕ) := sum_midpoint_step hx fun v hv hv' ↦ hstep k v hv (.inl hv')
  have hA (k : ℕ) : d * g (k + 1) x = ∑ y ∈ neighbors (n + 1) x, g k y := by
    rw [hstep k x hx' (.inr rfl), hdeg, mul_inv_cancel_left₀ hd0]
  have hg0 : g 0 x = 0 := h₀' x hx' (.inr rfl)
  have hS0 : ∑ y ∈ neighbors (n + 1) x, g 0 y = 0 := Finset.sum_eq_zero fun y hy ↦
    h₀' y (mem_vertices_of_mem_neighbors (mem_neighbors_comm.1 hy))
      (.inl (Finset.disjoint_left.1 (disjoint_neighbors_succ_vertices hx) hy))
  have hO0 : oppositeSum n x (g 0) = 0 := Finset.sum_eq_zero fun p _ ↦ h₀' _
    (wordMap_midpoint_mem_vertices_succ p.1 p.2) (.inl (wordMap_midpoint_notMem_vertices p.1 p.2))
  have hD0 : ∑ y ∈ neighbors n x, g 0 y = ∑ y ∈ neighbors n x, φ y :=
    Finset.sum_congr rfl fun y hy ↦ h₀ y (hnbr y hy).1 (hnbr y hy).2
  have hD (k : ℕ) : ∑ y ∈ neighbors n x, g (k + 1) y = 0 :=
    Finset.sum_eq_zero fun y hy ↦ hold k y (hnbr y hy).1 (hnbr y hy).2
  have key (k : ℕ) : ∑ y ∈ neighbors (n + 1) x, g (k + 1) y =
        1 / 4 * (3 / 4) ^ k * ∑ y ∈ neighbors n x, φ y ∧
      d * g (k + 1) x + 2 * oppositeSum n x (g (k + 1)) =
        2 * ∑ y ∈ neighbors (n + 1) x, g (k + 1) y := by
    induction k with
    | zero => constructor <;> linarith [hA 0, hstep' 0, congrArg (d * ·) hg0]
    | succ k ih =>
      rw [pow_succ]
      constructor <;> linarith [hA (k + 1), hstep' (k + 1), hD k]
  refine ⟨hg0, by simpa [hS0, hd0] using hA 0, fun k ↦ ?_⟩
  rw [← mul_right_inj' hd0, hA, (key k).1]
  field_simp

/-! ### The law of an excursion -/

variable {n : ℕ} {x : ↥(vertices (n + 1))}

/-- The masses of the joint law of the length of an excursion and of its end, as real numbers. -/
private theorem measureReal_hittingAfter_eq_and_mem (hx : (x : Plane) ∈ vertices n)
    (B : Set Plane) :
    let m (k : ℕ) : ℝ := (markovChainLaw (Measure.dirac x) (levelNetwork (n + 1)).walk).real
      {ω | Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0 = k ∧
        (ω k : Plane) ∈ B}
    m 0 = 0 ∧ m 1 = 0 ∧ ∀ k, m (k + 2) =
      1 / 4 * (3 / 4) ^ k * ((levelNetwork n).walk ⟨x, hx⟩).real {y | (y : Plane) ∈ B} := by
  classical
  intro m
  let A : Set ↥(vertices (n + 1)) := {v | (v : Plane) ∈ vertices n} \ {x}
  let B' : Set ↥(vertices (n + 1)) := {v | (v : Plane) ∈ B}
  let E (k : ℕ) : Set (ℕ → ↥(vertices (n + 1))) :=
    {ω | Function.hittingAfter ω A 0 = k ∧ ω k ∈ B'}
  let P (v : ↥(vertices (n + 1))) := markovChainLaw (Measure.dirac v) (levelNetwork (n + 1)).walk
  -- The same masses for a start at any point, extended by zero to the plane.
  let g (k : ℕ) (v : Plane) : ℝ := if h : v ∈ vertices (n + 1) then (P ⟨v, h⟩).real (E k) else 0
  have hg (k : ℕ) (v : Plane) (h : v ∈ vertices (n + 1)) : g k v = (P ⟨v, h⟩).real (E k) :=
    dite_eq_left h
  have hA (v : ↥(vertices (n + 1))) : v ∈ A ↔ (v : Plane) ∈ vertices n ∧ (v : Plane) ≠ x :=
    Iff.rfl.and (not_congr Subtype.ext_iff)
  have hA' (v : ↥(vertices (n + 1))) (hv : (v : Plane) ∉ vertices n ∨ (v : Plane) = x) : v ∉ A :=
    fun h ↦ hv.elim (fun h' ↦ h' ((hA v).1 h).1) ((hA v).1 h).2
  have hP₀ (v : ↥(vertices (n + 1))) : P v (E 0) = (A ∩ B').indicator 1 v := by
    simpa only [E, Nat.cast_zero] using markovChainLaw_dirac_hittingAfter_eq_zero_and_mem v A B'
  have hgx (k : ℕ) : g k x = m k := hg k x x.property
  simp only [← hgx, measureReal_levelNetwork_walk]
  refine excursion_recursion hx (B.indicator 1) g (fun v hv hvx ↦ ?_) (fun v hv hv' ↦ ?_)
    (fun k v hv hvx ↦ ?_) fun k v hv hv' ↦ ?_
  · have hvn := vertices_subset_vertices_succ n hv
    rw [hg 0 v hvn, measureReal_def, hP₀, indicator_apply, indicator_apply]
    simp only [mem_inter_iff, (hA ⟨v, hvn⟩).2 ⟨hv, hvx⟩, true_and, B', mem_ofPred_eq]
    split_ifs <;> simp
  · rw [hg 0 v hv, measureReal_def, hP₀,
      indicator_of_notMem fun h : _ ∈ A ∩ B' ↦ hA' ⟨v, hv⟩ hv' h.1, ENNReal.toReal_zero]
  · have hvn := vertices_subset_vertices_succ n hv
    rw [hg (k + 1) v hvn, measureReal_def,
      markovChainLaw_dirac_hittingAfter_eq_add_one_and_mem_of_mem ((hA ⟨v, hvn⟩).2 ⟨hv, hvx⟩) B' k,
      ENNReal.toReal_zero]
  · rw [inv_mul_eq_div, ← integral_levelNetwork_walk (n + 1) (g k) ⟨v, hv⟩, hg (k + 1) v hv]
    simp only [hg k _ (Subtype.property _), Subtype.coe_eta, measureReal_def]
    rw [integral_toReal (measurable_of_countable _).aemeasurable
      (ae_of_all _ fun y ↦ measure_lt_top _ _)]
    exact congrArg ENNReal.toReal
      (markovChainLaw_dirac_hittingAfter_eq_add_one_and_mem_of_notMem
        (toFinite A).measurableSet (toFinite B').measurableSet (hA' ⟨v, hv⟩ hv') k)

/-- **The law of an excursion.** Run the walk of level `n + 1` from a vertex `x` of level `n` until
it reaches a vertex of level `n` other than `x`. The number of steps is `k + 2` with probability
`(1/4) (3/4)^k`, and it is independent of the vertex reached, whose law is that of one step from
`x` of the walk of level `n`. -/
theorem markovChainLaw_hittingAfter_vertices_sdiff_singleton_eq_add_two_and_mem
    (hx : (x : Plane) ∈ vertices n) (k : ℕ) (B : Set Plane) :
    markovChainLaw (Measure.dirac x) (levelNetwork (n + 1)).walk
        {ω | Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0 = (k + 2 : ℕ) ∧
          (ω (k + 2) : Plane) ∈ B} =
      ENNReal.ofReal (1 / 4 * (3 / 4) ^ k) *
        (levelNetwork n).walk ⟨x, hx⟩ {y | (y : Plane) ∈ B} := by
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  exact (measureReal_hittingAfter_eq_and_mem hx B).2.2 k

/-- Almost surely an excursion has at least two steps, since no two vertices of level `n` are
neighbours at level `n + 1`. -/
theorem ae_two_le_hittingAfter_vertices_sdiff_singleton (hx : (x : Plane) ∈ vertices n) :
    ∀ᵐ ω : ℕ → ↥(vertices (n + 1)) ∂markovChainLaw (Measure.dirac x) (levelNetwork (n + 1)).walk,
      2 ≤ Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0 := by
  have h := measureReal_hittingAfter_eq_and_mem hx univ
  simp only [mem_univ, and_true] at h
  rw [measureReal_eq_zero_iff, measureReal_eq_zero_iff] at h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h.1, measure_eq_zero_iff_ae_notMem.1 h.2.1]
    with ω h₀ h₁
  generalize Function.hittingAfter ω _ 0 = t at h₀ h₁ ⊢
  induction t using WithTop.recTopCoe with
  | top => exact le_top
  | coe t =>
    rw [← Nat.cast_withTop] at h₀ h₁ ⊢
    rw [Nat.cast_inj] at h₀ h₁
    exact Nat.ofNat_le_cast.2 (by omega)

/-- **The length of an excursion.** Run from a vertex `x` of level `n`, the walk of level `n + 1`
first reaches a vertex of level `n` other than `x` after `k + 2` steps with probability
`(1/4) (3/4)^k`, whatever `n` and `x` are. -/
theorem markovChainLaw_hittingAfter_vertices_sdiff_singleton_eq_add_two
    (hx : (x : Plane) ∈ vertices n) (k : ℕ) :
    markovChainLaw (Measure.dirac x) (levelNetwork (n + 1)).walk
        {ω | Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0 = (k + 2 : ℕ)} =
      ENNReal.ofReal (1 / 4 * (3 / 4) ^ k) := by
  simpa using markovChainLaw_hittingAfter_vertices_sdiff_singleton_eq_add_two_and_mem hx k univ

/-- **The neighbours are equally likely.** Run from a vertex `x` of level `n`, the walk of level
`n + 1` first reaches a vertex of level `n` other than `x` after `k + 2` steps and at a given
neighbour `z` of `x` at level `n` with probability `(1/4) (3/4)^k` divided by the number of
neighbours. -/
theorem markovChainLaw_hittingAfter_vertices_sdiff_singleton_eq_add_two_and_eq
    {z : ↥(vertices (n + 1))} (hz : (z : Plane) ∈ neighbors n x) (k : ℕ) :
    markovChainLaw (Measure.dirac x) (levelNetwork (n + 1)).walk
        {ω | Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0 = (k + 2 : ℕ) ∧
          ω (k + 2) = z} =
      ENNReal.ofReal (1 / 4 * (3 / 4) ^ k) * ((neighbors n x).card : ℝ≥0∞)⁻¹ := by
  classical
  have hx := mem_vertices_of_mem_neighbors hz
  have h := markovChainLaw_hittingAfter_vertices_sdiff_singleton_eq_add_two_and_mem hx k
    ({(z : Plane)} : Set Plane)
  simp only [mem_singleton_iff, SetLike.coe_eq_coe] at h
  rw [h]
  congr 1
  have hreal := measureReal_levelNetwork_walk n ⟨x, hx⟩ {(z : Plane)}
  simp only [mem_singleton_iff, indicator_apply, Pi.one_apply, Finset.sum_ite_eq', hz, ite_true,
    mul_one] at hreal
  have hcard : ((neighbors n x).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hz)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.inv_ne_top.2 hcard)]
  simpa [measureReal_def] using hreal

/-- **The law of an excursion as a product.** Run the walk of level `n + 1` from a vertex `x` of
level `n` until it reaches a vertex of level `n` other than `x`. The joint law of the number of
steps and of the vertex reached is the product of the crossing-time law `crossingLaw` and of the law
of one step from `x` of the walk of level `n`. -/
theorem map_hittingAfter_prodMk_exit_vertices_sdiff_singleton (hx : (x : Plane) ∈ vertices n) :
    (markovChainLaw (Measure.dirac x) (levelNetwork (n + 1)).walk).map
        (fun ω : ℕ → ↥(vertices (n + 1)) ↦
          (Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0,
            ω ((Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0).untopD 0))) =
      (crossingLaw.map (Nat.cast : ℕ → WithTop ℕ)).prod
        (((levelNetwork n).walk ⟨x, hx⟩).map (inclusion (vertices_subset_vertices_succ n))) := by
  have hι := measurable_of_countable (inclusion (vertices_subset_vertices_succ n))
  have hτ : Measurable fun ω : ℕ → ↥(vertices (n + 1)) ↦
      Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0 :=
    measurable_hittingAfter_coord (toFinite _).measurableSet 0
  have hm : Measurable fun ω : ℕ → ↥(vertices (n + 1)) ↦
      (Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0,
        ω ((Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0).untopD 0)) :=
    hτ.prodMk (measurable_id.eval_index ((measurable_of_countable (WithTop.untopD 0)).comp hτ))
  -- Two probability measures are equal as soon as one is bounded by the other. The space is
  -- countable, so it is enough to compare them at points, and the right-hand side has all its mass
  -- at the points `(k + 2, z)`.
  refine (Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff_singleton.2 fun p ↦ ?_)).symm
  obtain ⟨t, z⟩ := p
  rw [← singleton_prod_singleton, Measure.prod_prod]
  by_cases ht : ∃ k : ℕ, ((k + 2 : ℕ) : WithTop ℕ) = t
  · obtain ⟨k, rfl⟩ := ht
    have hpre : inclusion (vertices_subset_vertices_succ n) ⁻¹' {z} =
        {y : ↥(vertices n) | (y : Plane) ∈ ({(z : Plane)} : Set Plane)} := by
      ext y
      simp [Subtype.ext_iff]
    rw [Measure.map_natCast_singleton, crossingLaw_singleton_add_two, mul_comm ((3 / 4 : ℝ) ^ k),
      Measure.map_apply hι (measurableSet_singleton z), hpre,
      ← markovChainLaw_hittingAfter_vertices_sdiff_singleton_eq_add_two_and_mem hx,
      Measure.map_apply hm .of_discrete]
    refine measure_mono fun ω hω ↦ ?_
    simp only [mem_preimage, mem_prod, mem_singleton_iff]
    exact ⟨hω.1, by rw [hω.1, Nat.cast_withTop, WithTop.untopD_coe]; exact Subtype.ext hω.2⟩
  · rw [map_natCast_crossingLaw_singleton_eq_zero (not_exists.1 ht), zero_mul]
    exact zero_le

private theorem measurableSet_hittingAfter_eq_and_mem (B : Set Plane) (k : ℕ) :
    MeasurableSet {ω : ℕ → ↥(vertices (n + 1)) |
      Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0 = k ∧
        (ω k : Plane) ∈ B} :=
  (measurable_hittingAfter_coord (toFinite _).measurableSet 0 (measurableSet_singleton _)).inter
    (measurable_pi_apply k (toFinite {v : ↥(vertices (n + 1)) | (v : Plane) ∈ B}).measurableSet)

/-- The probability that an excursion ends in `B`, as the measure of a union over its lengths. -/
private theorem measure_iUnion_hittingAfter_eq_add_two_and_mem (hx : (x : Plane) ∈ vertices n)
    (B : Set Plane) :
    markovChainLaw (Measure.dirac x) (levelNetwork (n + 1)).walk
        (⋃ k : ℕ, {ω | Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0 =
          (k + 2 : ℕ) ∧ (ω (k + 2) : Plane) ∈ B}) =
      (levelNetwork n).walk ⟨x, hx⟩ {y | (y : Plane) ∈ B} := by
  have hsum : ∑' k : ℕ, ENNReal.ofReal (1 / 4 * (3 / 4) ^ k) = 1 := by
    have hgeom : Summable fun k : ℕ ↦ (3 / 4 : ℝ) ^ k :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (hgeom.mul_left _), tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [measure_iUnion]
  · simp_rw [markovChainLaw_hittingAfter_vertices_sdiff_singleton_eq_add_two_and_mem hx,
      ENNReal.tsum_mul_right, hsum, one_mul]
  · intro j k hjk
    refine disjoint_left.2 fun ω hj hk ↦ hjk ?_
    simpa using hj.1.symm.trans hk.1
  · exact fun k ↦ measurableSet_hittingAfter_eq_and_mem B (k + 2)

/-- Run from a vertex `x` of level `n`, the walk of level `n + 1` almost surely reaches a vertex of
level `n` other than `x`. -/
theorem ae_hittingAfter_vertices_sdiff_singleton_ne_top (hx : (x : Plane) ∈ vertices n) :
    ∀ᵐ ω : ℕ → ↥(vertices (n + 1)) ∂markovChainLaw (Measure.dirac x) (levelNetwork (n + 1)).walk,
      Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0 ≠ ⊤ := by
  have h := measure_iUnion_hittingAfter_eq_add_two_and_mem hx univ
  rw [show {y : ↥(vertices n) | (y : Plane) ∈ univ} = univ by simp, measure_univ,
    ← mem_ae_iff_prob_eq_one (.iUnion fun k ↦ measurableSet_hittingAfter_eq_and_mem univ (k + 2))]
    at h
  filter_upwards [h] with ω hω
  obtain ⟨k, hk, -⟩ := mem_iUnion.1 hω
  rw [hk]
  exact WithTop.natCast_ne_top _

/-- **One step of decimation.** Run from a vertex `x` of level `n`, the walk of level `n + 1` first
reaches the vertices of level `n` other than `x` at a point whose law is that of one step from `x`
of the walk of level `n`. -/
theorem markovChainLaw_stoppedValue_hittingAfter_vertices_sdiff_singleton_mem
    (hx : (x : Plane) ∈ vertices n) (B : Set Plane) :
    markovChainLaw (Measure.dirac x) (levelNetwork (n + 1)).walk
        {ω | (stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k)
          (fun ω ↦ Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0) ω : Plane) ∈
            B} =
      (levelNetwork n).walk ⟨x, hx⟩ {y | (y : Plane) ∈ B} := by
  rw [← measure_iUnion_hittingAfter_eq_add_two_and_mem hx B]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [ae_hittingAfter_vertices_sdiff_singleton_ne_top hx,
    ae_two_le_hittingAfter_vertices_sdiff_singleton hx] with ω htop htwo
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast htop
  rw [ht] at htwo
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.ofNat_le_cast.1 htwo)
  simp only [mem_iUnion, mem_ofPred_eq]
  rw [stoppedValue_of_eq_natCast
    (τ := fun ω : ℕ → ↥(vertices (n + 1)) ↦
      Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0) ht]
  constructor
  · exact fun h ↦ ⟨k, ht, h⟩
  · rintro ⟨j, hj, h⟩
    obtain rfl : k = j := by simpa using ht.symm.trans hj
    exact h

end TauCeti.SierpinskiGasket
