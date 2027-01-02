/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Basic
public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Crossing.Law
public import TauCeti.Probability.MarkovChain.HittingPGF

import Mathlib.Data.Nat.Cast.WithTop
import TauCeti.Analysis.SierpinskiGasket.Decimation
import TauCeti.MeasureTheory.Measure.NatCast
import TauCeti.Probability.GaltonWatson.Process
import TauCeti.Probability.GeneratingFunction.RandomSum
import TauCeti.Probability.WithTop

/-!
# The crossing times of the level graphs of the Sierpiński gasket

The crossing time `τ_n` is the time that the simple random walk on the level-`n` graph of the
gasket, started at the corner `p₀`, needs to reach `p₁` or `p₂`. Its law is that of generation `n`
of the Galton–Watson process started from one individual whose offspring law is `crossingLaw`, the
law `ν` of `2 + G` for `G` geometric with success probability `1/4` (`map_crossingTime`). In
particular `τ_n` is almost surely finite, and it has mean `5 ^ n` and variance
`(3/5) (25 ^ n - 5 ^ n)` (`integral_crossingTime`, `variance_crossingTime`): the walk needs on
average five times as many steps on the next graph, whose edges are half as long.

The proof compares generating functions. Let `A` be a set of vertices of level `n`. For the walk of
level `n + 1`, the function `x ↦ E_x s ^ τ_A` is `1` on `A`, and elsewhere it equals `s` times its
mean over the neighbours. Eliminating the vertices that are not of level `n`
(`mul_card_neighbors_mul_eq_sq_mul_sum_neighbors`) turns this into the same system on the graph of
level `n`, with `s` replaced by `s² / (4 - 3 s)`, the generating function `Ψ(s)` of `ν`. For
`|s| < 1` also `|Ψ(s)| < 1`, and that system has only one bounded solution. So if both walks start
at the same vertex of level `n`, then for `|s| < 1` the generating function at `s` of the hitting
time of `A` for the walk of level `n + 1` is that for the walk of level `n` at `Ψ(s)`
(`hittingPGF_levelNetwork_succ`), as if every step took an independent time of law `ν`.

Now let `A` be a set of vertices of level `m`, let `n ≥ m`, and start the walks of levels `n` and
`m` at the same vertex of level `m`. By iteration, and by continuity at `s = ±1`, the generating
functions of their hitting times of `A` are related by the `(n - m)`-th iterate of `Ψ`
(`hittingPGF_levelNetwork_of_le`), which is the generating function of generation `n - m`. If the
hitting time of level `m` is almost surely finite, so that its law is a law `ρ` on `ℕ`, this
determines the law of the hitting time of level `n`: it is that of a sum of `N` independent times
with the law of generation `n - m`, where `N` is independent of them and has the law `ρ`
(`map_hittingAfter_preimage_of_le`). On the triangle the walk started at `p₀` hits `{p₁, p₂}` after
one step, so for `m = 0` and this set the sum has one term: `τ_n` has the law of generation `n`, and
`E s ^ τ_n = Ψ^[n](s)` for `|s| ≤ 1` (`hittingPGF_levelNetwork_cornerVertex`).

For `n = 1` the law of `τ₁` is `ν` itself (`map_crossingTime_one`). For every `n` the crossing takes
at least `2 ^ n` steps, the graph distance from `p₀` to `{p₁, p₂}` (`ae_two_pow_le_crossingTime`).

## Main results

* `TauCeti.SierpinskiGasket.hittingPGF_levelNetwork_succ`: the generating functions of the hitting
  times of a set of vertices of level `n`, for the walks of levels `n + 1` and `n` and `|s| < 1`.
* `TauCeti.SierpinskiGasket.hittingPGF_levelNetwork_of_le`,
  `TauCeti.SierpinskiGasket.map_hittingAfter_preimage_of_le`: the generating functions and the laws
  of these hitting times for the walks of two levels `m ≤ n`.
* `TauCeti.SierpinskiGasket.map_crossingTime`: the crossing time is a Galton–Watson generation.
* `TauCeti.SierpinskiGasket.hittingPGF_levelNetwork_cornerVertex`: its generating function on
  `[-1, 1]` is an iterate of that of the crossing-time law.
* `TauCeti.SierpinskiGasket.integral_crossingTime`,
  `TauCeti.SierpinskiGasket.variance_crossingTime`: its mean and variance.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, §2, Lemmas 2.15 and 2.16, (2.10)
  and Proposition 2.17.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace TauCeti.SierpinskiGasket

variable {n : ℕ}

/-- **Hitting times on consecutive levels.** Let `A` be a set of vertices of level `n`, and let both
walks start at the same vertex of level `n`. The generating function at `s` of the time at which the
walk of level `n + 1` first hits `A` is, for `|s| < 1`, the generating function at `Ψ(s)` of the
time at which the walk of level `n` does, for `Ψ` the generating function of the crossing-time
law. -/
theorem hittingPGF_levelNetwork_succ {A : Set Plane} (hA : A ⊆ vertices n) {s : ℝ} (hs : |s| < 1)
    {x : ↥(vertices n)} {x' : ↥(vertices (n + 1))} (hx : (x' : Plane) = x) :
    (levelNetwork (n + 1)).walk.hittingPGF (Measure.dirac x') (Subtype.val ⁻¹' A) s =
      (levelNetwork n).walk.hittingPGF (Measure.dirac x) (Subtype.val ⁻¹' A)
        (pgf id crossingLaw s) := by
  classical
  -- `f` is the generating function of level `n + 1` in the starting point, on the whole plane.
  set f : Plane → ℝ := fun y ↦ if h : y ∈ vertices (n + 1) then
    (levelNetwork (n + 1)).walk.hittingPGF (Measure.dirac ⟨y, h⟩) (Subtype.val ⁻¹' A) s else 0
    with hf
  have hfv (y : ↥(vertices (n + 1))) : (levelNetwork (n + 1)).walk.hittingPGF (Measure.dirac y)
      (Subtype.val ⁻¹' A) s = f y := by simp [hf]
  have hAm (k : ℕ) : MeasurableSet (Subtype.val ⁻¹' A : Set ↥(vertices k)) :=
    (Set.toFinite _).measurableSet
  have hcard (k : ℕ) (y : ↥(vertices k)) : ((neighbors k y).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_neighbors_pos y.property).ne'
  -- The first-step equations at level `n + 1`.
  have hstep (y : Plane) (hy : y ∈ vertices (n + 1)) (hyA : y ∉ A) :
      (neighbors (n + 1) y).card * f y = s * ∑ z ∈ neighbors (n + 1) y, f z := by
    rw [← hfv ⟨y, hy⟩, Kernel.hittingPGF_dirac_of_notMem (hAm _) hyA hs.le]
    simp only [hfv]
    rw [integral_levelNetwork_walk, mul_left_comm, mul_div_cancel₀ _ (hcard _ ⟨y, hy⟩)]
  have hnew (y : Plane) (hy : y ∈ vertices (n + 1)) (hy' : y ∉ vertices n) :
      4 * f y = s * ∑ z ∈ neighbors (n + 1) y, f z := by
    rw [← hstep y hy fun h ↦ hy' (hA h), card_neighbors_of_notMem_vertices_zero hy fun h ↦
      hy' (monotone_vertices n.zero_le h)]
    norm_num
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  rw [hfv, hx]
  refine Kernel.eq_hittingPGF_dirac (κ := (levelNetwork n).walk) (hAm n)
    (abs_pgf_crossingLaw_lt_one hs) (f := fun y ↦ f y) (measurable_of_countable _) (C := 1)
    (fun y ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_) x
  · rw [← hfv ⟨y, vertices_subset_vertices_succ n y.property⟩]
    exact Kernel.abs_hittingPGF_le_one _ _ hs.le
  · rw [← hfv ⟨y, vertices_subset_vertices_succ n y.property⟩]
    exact Kernel.hittingPGF_dirac_of_mem (κ := (levelNetwork (n + 1)).walk) (hAm _) hy s
  · -- Eliminate the new vertices.
    have h := mul_card_neighbors_mul_eq_sq_mul_sum_neighbors (by linarith) hnew y.property
      (by rw [← card_neighbors_succ y.property]
          exact hstep y (vertices_subset_vertices_succ n y.property) hy)
    rw [pgf_crossingLaw (hs.trans (by norm_num)), integral_levelNetwork_walk,
      div_mul_div_comm, eq_div_iff (mul_ne_zero (by linarith) (hcard n y))]
    linear_combination h

/-- **Hitting times on two levels.** Let `A` be a set of vertices of level `m`, let `m ≤ n`, and let
the walks of levels `m` and `n` start at the same vertex of level `m`. The generating function at
`s` of the time at which the walk of level `n` first hits `A` is, for `|s| ≤ 1`, that of the time at
which the walk of level `m` does, at the `(n - m)`-th iterate at `s` of the generating function of
the crossing-time law. -/
theorem hittingPGF_levelNetwork_of_le {m : ℕ} (hmn : m ≤ n) {A : Set Plane} (hA : A ⊆ vertices m)
    {s : ℝ} (hs : |s| ≤ 1) {x : ↥(vertices m)} {x' : ↥(vertices n)} (hx : (x' : Plane) = x) :
    (levelNetwork n).walk.hittingPGF (Measure.dirac x') (Subtype.val ⁻¹' A) s =
      (levelNetwork m).walk.hittingPGF (Measure.dirac x) (Subtype.val ⁻¹' A)
        ((pgf id crossingLaw)^[n - m] s) := by
  have hAm (k : ℕ) : MeasurableSet (Subtype.val ⁻¹' A : Set ↥(vertices k)) :=
    (Set.toFinite _).measurableSet
  have hmaps : MapsTo (pgf id crossingLaw) (Icc (-1) 1) (Icc (-1) 1) := fun t ht ↦
    abs_le.1 (by simpa using abs_pgf_le (μ := crossingLaw) id (abs_le.2 ht))
  -- Both sides are continuous on `[-1, 1]`, so it is enough to compare them on `(-1, 1)`.
  refine EqOn.of_subset_closure (s := Ioo (-1) 1) (t := Icc (-1) 1) (fun t ht ↦ ?_)
    (Kernel.continuousOn_hittingPGF (hAm n) _)
    ((Kernel.continuousOn_hittingPGF (hAm m) _).comp
      ((continuousOn_pgf crossingLaw).iterate hmaps _) (hmaps.iterate _))
    Ioo_subset_Icc_self (closure_Ioo (by norm_num)).ge (abs_le.1 hs)
  replace ht : |t| < 1 := abs_lt.2 ht
  clear hs
  induction n, hmn using Nat.le_induction generalizing t with
  | base =>
    obtain rfl : x' = x := Subtype.ext hx
    simp
  | succ n hmn ih =>
    rw [hittingPGF_levelNetwork_succ (hA.trans (monotone_vertices hmn)) ht
      (x := ⟨x, monotone_vertices hmn x.property⟩) hx]
    simpa only [Nat.succ_sub hmn, Function.comp_apply, Function.iterate_succ_apply] using
      ih rfl _ (abs_pgf_crossingLaw_lt_one ht)

/-- **The law of a hitting time on two levels.** Let `A` be a set of vertices of level `m`, let
`m ≤ n`, and let the walks of levels `m` and `n` start at the same vertex of level `m`. If the
walk of level `m` needs a time of law `ρ` to hit `A`, then the walk of level `n` needs a sum of `N`
independent times with the law of the crossing time of the level-`(n - m)` graph, where `N` has law
`ρ` and is independent of them. -/
theorem map_hittingAfter_preimage_of_le {m : ℕ} (hmn : m ≤ n) {A : Set Plane}
    (hA : A ⊆ vertices m) {x : ↥(vertices m)} {x' : ↥(vertices n)} (hx : (x' : Plane) = x)
    {ρ : Measure ℕ}
    (h : (walkLaw m x).map (Function.hittingAfter · (Subtype.val ⁻¹' A) 0) =
      ρ.map (Nat.cast : ℕ → WithTop ℕ)) :
    (walkLaw n x').map (Function.hittingAfter · (Subtype.val ⁻¹' A) 0) =
      (ρ.bind ((crossingLaw.gwKernel ^ (n - m)) 1).convolutionPower).map
        (Nat.cast : ℕ → WithTop ℕ) := by
  have hAm (k : ℕ) : MeasurableSet (Subtype.val ⁻¹' A : Set ↥(vertices k)) :=
    (Set.toFinite _).measurableSet
  rw [walkLaw_def] at h ⊢
  have hρ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).1 (h ▸
      (Measure.isProbabilityMeasure_map_iff
        (measurable_hittingAfter_coord (hAm m) 0).aemeasurable).2 inferInstance)
  have : IsProbabilityMeasure (ρ.bind ((crossingLaw.gwKernel ^ (n - m)) 1).convolutionPower) :=
    isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
      (.of_forall fun _ ↦ inferInstance)
  rw [Kernel.map_hittingAfter_eq_map_natCast_iff (hAm n)]
  intro s hs
  rw [hittingPGF_levelNetwork_of_le hmn hA hs.le hx, Kernel.hittingPGF_eq_pgf (hAm m) h,
    Measure.pgf_bind_convolutionPower _ _ hs.le, Measure.pgf_gwKernel_pow_apply _ 1 hs.le, pow_one]

/-- **The crossing time is a Galton–Watson generation.** The crossing time of the level-`n` graph,
for the walk started at `p₀`, has the law of generation `n` of the Galton–Watson process with
offspring law `crossingLaw` started from one individual. -/
theorem map_crossingTime (n : ℕ) :
    (walkLaw n (cornerVertex n 0)).map (crossingTime n) =
      ((crossingLaw.gwKernel ^ n) 1).map (Nat.cast : ℕ → WithTop ℕ) := by
  have hset (k : ℕ) : ({cornerVertex k 1, cornerVertex k 2} : Set ↥(vertices k)) =
      Subtype.val ⁻¹' {corner 1, corner 2} := by
    ext y
    simp [Subtype.ext_iff]
  have h0 : (walkLaw 0 (cornerVertex 0 0)).map
      (Function.hittingAfter · (Subtype.val ⁻¹' {corner 1, corner 2}) 0) =
        (Measure.dirac 1).map (Nat.cast : ℕ → WithTop ℕ) := by
    rw [← hset, ← funext (crossingTime_def 0), map_crossingTime_zero,
      Measure.map_dirac' .of_discrete, Nat.cast_one]
  rw [funext (crossingTime_def n), hset, map_hittingAfter_preimage_of_le n.zero_le
    (by simp [Set.insert_subset_iff]) (by simp) h0,
    Measure.dirac_bind (measurable_of_countable _), Measure.convolutionPower_one, Nat.sub_zero]

/-- For `|s| ≤ 1`, the generating function at `s` of the crossing time of the level-`n` graph is the
`n`-th iterate of that of the crossing-time law. -/
theorem hittingPGF_levelNetwork_cornerVertex (n : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    (levelNetwork n).walk.hittingPGF (Measure.dirac (cornerVertex n 0))
      {cornerVertex n 1, cornerVertex n 2} s = (pgf id crossingLaw)^[n] s := by
  have h := map_crossingTime n
  rw [walkLaw_def, funext (crossingTime_def n)] at h
  rw [Kernel.hittingPGF_eq_pgf (Set.toFinite _).measurableSet h,
    Measure.pgf_gwKernel_pow_apply n 1 hs, pow_one]

/-- `τ₁` has the law `ν` of `2 + G`, for `G` geometric with success probability `1/4`. -/
theorem map_crossingTime_one :
    (walkLaw 1 (cornerVertex 1 0)).map (crossingTime 1) =
      crossingLaw.map (Nat.cast : ℕ → WithTop ℕ) := by
  rw [map_crossingTime, pow_one, Measure.gwKernel_one]

/-- The probability that the crossing takes `t` steps is the mass of `t` in generation `n`. -/
theorem walkLaw_real_crossingTime_eq (n t : ℕ) :
    (walkLaw n (cornerVertex n 0)).real {ω | crossingTime n ω = t} =
      ((crossingLaw.gwKernel ^ n) 1).real {t} := by
  rw [measureReal_def, measureReal_def, ← Measure.map_natCast_singleton (R := WithTop ℕ),
    ← map_crossingTime, Measure.map_apply (measurable_crossingTime n) (measurableSet_singleton _),
    Set.preimage_singleton]

/-- The walk started at `p₀` almost surely reaches `p₁` or `p₂`. -/
theorem ae_crossingTime_ne_top (n : ℕ) :
    ∀ᵐ ω ∂walkLaw n (cornerVertex n 0), crossingTime n ω ≠ ⊤ :=
  ae_ne_top_of_map_eq_map_coe (measurable_crossingTime n).aemeasurable
    (by rw [map_crossingTime, funext Nat.cast_withTop])

/-- The crossing time of the level-`n` graph, for the walk started at `p₀`, read as a natural number
(and as `0` on the null event that it is infinite), has the law of generation `n` of the
Galton–Watson process with offspring law `crossingLaw` started from one individual. -/
theorem hasLaw_untopD_crossingTime (n : ℕ) :
    HasLaw (fun ω ↦ (crossingTime n ω).untopD 0) ((crossingLaw.gwKernel ^ n) 1)
      (walkLaw n (cornerVertex n 0)) :=
  hasLaw_untopD_of_map_eq_map_coe (measurable_crossingTime n).aemeasurable
    (by rw [map_crossingTime, funext Nat.cast_withTop]) 0

/-- The walk on the level-`n` graph needs at least `2 ^ n` steps to go from `p₀` to `p₁` or
`p₂`. -/
theorem ae_two_pow_le_crossingTime (n : ℕ) :
    ∀ᵐ ω ∂walkLaw n (cornerVertex n 0), 2 ^ n ≤ (crossingTime n ω).untopD 0 :=
  ((hasLaw_untopD_crossingTime n).ae_iff (measurable_of_countable _)).2
    (by simpa using ae_two_pow_mul_le_gwKernel_pow_crossingLaw n 1)

/-- The crossing time of the level-`n` graph, for the walk started at `p₀`, has a second moment. -/
theorem memLp_two_crossingTime (n : ℕ) :
    MemLp (fun ω ↦ (((crossingTime n ω).untopD 0 : ℕ) : ℝ)) 2 (walkLaw n (cornerVertex n 0)) :=
  (hasLaw_untopD_crossingTime n).memLp_comp
    (Measure.memLp_gwKernel_pow_apply (memLp_crossingLaw 2) n 1)

/-- The crossing time of the level-`n` graph, for the walk started at `p₀`, has mean `5 ^ n`. -/
theorem integral_crossingTime (n : ℕ) :
    ∫ ω, (((crossingTime n ω).untopD 0 : ℕ) : ℝ) ∂walkLaw n (cornerVertex n 0) = 5 ^ n := by
  have h := (hasLaw_untopD_crossingTime n).integral_comp (f := fun k : ℕ ↦ (k : ℝ))
    (measurable_of_countable _).aestronglyMeasurable
  simp only [Function.comp_def] at h
  rw [h, Measure.integral_gwKernel_pow_apply, integral_crossingLaw, Nat.cast_one, one_mul]

/-- The crossing time of the level-`n` graph, for the walk started at `p₀`, has variance
`(3/5) (25 ^ n - 5 ^ n)`. -/
theorem variance_crossingTime (n : ℕ) :
    Var[fun ω ↦ (((crossingTime n ω).untopD 0 : ℕ) : ℝ); walkLaw n (cornerVertex n 0)] =
      3 / 5 * (25 ^ n - 5 ^ n) := by
  rw [(hasLaw_untopD_crossingTime n).variance_fun_comp (f := fun k : ℕ ↦ (k : ℝ)) .of_discrete,
    Measure.variance_gwKernel_pow_apply (memLp_crossingLaw 2), variance_crossingLaw,
    integral_crossingLaw]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel, pow_add, ← Finset.mul_sum,
      geom_sum_eq (by norm_num : (5 : ℝ) ≠ 1)]
    rw [show (25 : ℝ) = 5 * 5 by norm_num, mul_pow]
    ring

end TauCeti.SierpinskiGasket
