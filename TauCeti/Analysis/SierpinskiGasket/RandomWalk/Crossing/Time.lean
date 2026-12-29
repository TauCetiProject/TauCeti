/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Basic
public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Crossing.Law
public import TauCeti.Probability.MarkovChain.HittingPGF

import TauCeti.Analysis.SierpinskiGasket.Decimation
import TauCeti.Data.Set.Image
import TauCeti.Probability.GaltonWatson.Process
import TauCeti.Probability.Moments.Basic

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
`|s| < 1` also `|Ψ(s)| < 1`, and that system has only one bounded solution. So for `|s| < 1` the
hitting time of `A` for the walk of level `n + 1` has at `s` the generating function that the
hitting time of `A` for the walk of level `n` has at `Ψ(s)` (`hittingPGF_levelNetwork_succ`), as if
every step took an independent time of law `ν`. On the triangle the crossing takes one step, so on
`(-1, 1)` the generating function of `τ_n` is the `n`-th iterate of `Ψ`, which is that of generation
`n`. This determines the law of `τ_n`, and then `E s ^ τ_n = Ψ^[n](s)` holds for `|s| ≤ 1`
(`hittingPGF_levelNetwork_cornerVertex`).

For `n = 1` the law of `τ₁` is `ν` itself (`map_crossingTime_one`). For every `n` the crossing takes
at least `2 ^ n` steps, the graph distance from `p₀` to `{p₁, p₂}` (`ae_two_pow_le_crossingTime`).

## Main results

* `TauCeti.SierpinskiGasket.hittingPGF_levelNetwork_succ`: the generating functions of the hitting
  times of a set of vertices of level `n`, for the walks of levels `n + 1` and `n` and `|s| < 1`.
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

/-- On `(-1, 1)` the generating function of the crossing time of the level-`n` graph is the `n`-th
iterate of that of the crossing-time law. This determines the law of the crossing time, from which
`hittingPGF_levelNetwork_cornerVertex` gets the identity on `[-1, 1]`. -/
private theorem hittingPGF_levelNetwork_cornerVertex_of_lt_one (n : ℕ) {s : ℝ} (hs : |s| < 1) :
    (levelNetwork n).walk.hittingPGF (Measure.dirac (cornerVertex n 0))
      {cornerVertex n 1, cornerVertex n 2} s = (pgf id crossingLaw)^[n] s := by
  have hset (k : ℕ) : ({cornerVertex k 1, cornerVertex k 2} : Set ↥(vertices k)) =
      Subtype.val ⁻¹' {corner 1, corner 2} := by
    ext y
    simp [Subtype.ext_iff]
  induction n generalizing s with
  | zero =>
    have h := (Kernel.map_hittingAfter_eq_map_natCast_iff (κ := (levelNetwork 0).walk)
      (Set.toFinite {cornerVertex 0 1, cornerVertex 0 2}).measurableSet
      (Measure.dirac (cornerVertex 0 0)) (Measure.dirac 1)).1 ?_ s hs
    · simpa using h
    · rw [Measure.map_dirac, Nat.cast_one, ← map_crossingTime_zero,
        walkLaw_def, funext (crossingTime_def 0)]
  | succ n ih =>
    have hA : ({corner 1, corner 2} : Set Plane) ⊆ vertices n := by
      simp [Set.insert_subset_iff]
    rw [hset, Function.iterate_succ_apply, ← ih (abs_pgf_crossingLaw_lt_one hs), hset]
    exact hittingPGF_levelNetwork_succ hA hs (by simp)

/-- **The crossing time is a Galton–Watson generation.** The crossing time of the level-`n` graph,
for the walk started at `p₀`, has the law of generation `n` of the Galton–Watson process with
offspring law `crossingLaw` started from one individual. -/
theorem map_crossingTime (n : ℕ) :
    (walkLaw n (cornerVertex n 0)).map (crossingTime n) =
      ((crossingLaw.gwKernel ^ n) 1).map (Nat.cast : ℕ → WithTop ℕ) := by
  rw [walkLaw_def, funext (crossingTime_def n),
    Kernel.map_hittingAfter_eq_map_natCast_iff (Set.toFinite _).measurableSet]
  intro s hs
  rw [hittingPGF_levelNetwork_cornerVertex_of_lt_one n hs,
    Measure.pgf_gwKernel_pow_apply n 1 hs.le, pow_one]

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
  rw [← (Nat.cast_injective (R := WithTop ℕ)).preimage_singleton t,
    ← map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _),
    ← map_crossingTime, map_measureReal_apply (measurable_crossingTime n)
      (measurableSet_singleton _), Set.preimage_singleton]

/-- The walk started at `p₀` almost surely reaches `p₁` or `p₂`. -/
theorem ae_crossingTime_ne_top (n : ℕ) :
    ∀ᵐ ω ∂walkLaw n (cornerVertex n 0), crossingTime n ω ≠ ⊤ := by
  have h : ∀ᵐ t ∂(walkLaw n (cornerVertex n 0)).map (crossingTime n), t ≠ ⊤ := by
    rw [map_crossingTime, ae_map_iff (measurable_of_countable _).aemeasurable
      (Set.to_countable _).measurableSet]
    exact .of_forall fun k ↦ WithTop.natCast_ne_top k
  exact ae_of_ae_map (measurable_crossingTime n).aemeasurable h

/-- The crossing time of the level-`n` graph, for the walk started at `p₀`, read as a natural number
(and as `0` on the null event that it is infinite), has the law of generation `n` of the
Galton–Watson process with offspring law `crossingLaw` started from one individual. -/
theorem hasLaw_untopD_crossingTime (n : ℕ) :
    HasLaw (fun ω ↦ (crossingTime n ω).untopD 0) ((crossingLaw.gwKernel ^ n) 1)
      (walkLaw n (cornerVertex n 0)) where
  aemeasurable := ((WithTop.measurable_untopD 0).comp (measurable_crossingTime n)).aemeasurable
  map_eq := by
    have hid : WithTop.untopD 0 ∘ (Nat.cast : ℕ → WithTop ℕ) = id := by
      funext k
      simp only [Function.comp_apply, Nat.cast_withTop, WithTop.untopD_coe, id_eq]
    have h := congrArg (Measure.map (WithTop.untopD 0)) (map_crossingTime n)
    rw [Measure.map_map (WithTop.measurable_untopD 0) (measurable_crossingTime n),
      Measure.map_map (WithTop.measurable_untopD 0) (measurable_of_countable _), hid,
      Measure.map_id] at h
    exact h

/-- The walk on the level-`n` graph needs at least `2 ^ n` steps to go from `p₀` to `p₁` or
`p₂`. -/
theorem ae_two_pow_le_crossingTime (n : ℕ) :
    ∀ᵐ ω ∂walkLaw n (cornerVertex n 0), 2 ^ n ≤ (crossingTime n ω).untopD 0 :=
  ((hasLaw_untopD_crossingTime n).ae_iff (measurable_of_countable _)).2
    (ae_two_pow_le_gwKernel_pow_crossingLaw n)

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
