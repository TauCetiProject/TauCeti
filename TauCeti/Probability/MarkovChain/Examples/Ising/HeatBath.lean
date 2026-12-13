/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
public import TauCeti.Probability.Distributions.Gibbs.Basic
public import TauCeti.Probability.Kernel.Glauber
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.ConditionalProbability

/-!
# The Ising model and its heat-bath dynamics

Let `G` be a finite simple graph on `V`. A configuration is `x : V → Bool`, with spin
`TauCeti.spin x v`, equal to `-1` when `x v` is true and to `1` otherwise. The Ising law
`isingGibbs G β` at inverse temperature `β` is the Gibbs law of the energy
`TauCeti.ising (-(1 / 2) • A) 0`, where `A` is the adjacency matrix of `G`. The energy sums over
ordered pairs, so the factor `1 / 2` makes it `-Σ σ(v) σ(w)` over the edges `{v, w}`, and the mass
of `σ` is proportional to `exp (β Σ_{{v, w} ∈ E} σ(v) σ(w))`. The local field
`neighbourSum G x v` is the sum of the spins of the neighbours of `v`.

The Glauber dynamics `(isingGibbs G β).glauber` picks a uniform vertex `v` and redraws its spin
from the Ising law conditioned on the other spins. Changing the spin at `v` from `-1` to `1`
changes the energy by `-2 S(x, v)`, so the conditional law gives the spin `1` the probability
`(1 + tanh (β S(x, v))) / 2`: this is the heat-bath formula. Drawing a number `u` uniformly in
`[0, 1]` and setting the spin to `1` exactly when `u ≤ (1 + tanh (β S(x, v))) / 2` realizes the
dynamics, and for `β ≥ 0` this update is monotone in the configuration, since a configuration with
more spins `-1` has a smaller local field.

## Main definitions

* `TauCeti.isingGibbs`: the Ising law of a finite simple graph.
* `TauCeti.neighbourSum`: the sum of the spins of the neighbours of a vertex.
* `TauCeti.isingUpdate`: the heat-bath update driven by a vertex and a number in `[0, 1]`.

## Main results

* `TauCeti.isingGibbs_singleton`: the mass of a configuration.
* `TauCeti.neighbourSum_update_self`, `TauCeti.neighbourSum_eq_degree_sub`,
  `TauCeti.abs_neighbourSum_le_degree`: the local field ignores the spin at `v`, equals the degree
  minus twice the number of neighbours with spin `-1`, and is at most the degree in absolute value.
* `TauCeti.glauber_isingGibbs_apply`: the heat-bath formula.
* `TauCeti.map_isingUpdate`: the update realizes the Glauber dynamics.
* `TauCeti.monotone_isingUpdate`: for `β ≥ 0` the update is monotone.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society (2017), Section 3.3.5, (15.1) on p. 215, and Example 22.2 on pp. 305–306.
-/

public section

open MeasureTheory ProbabilityTheory Finset Function Real
open scoped ENNReal

namespace TauCeti

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The local field -/

/-- The sum `S(x, v) = Σ_{w ∼ v} σ(w)` of the spins of the neighbours of `v`. -/
noncomputable def neighbourSum (x : V → Bool) (v : V) : ℝ :=
  ∑ w ∈ G.neighborFinset v, spin x w

/-- The defining formula of `TauCeti.neighbourSum`. -/
theorem neighbourSum_def (x : V → Bool) (v : V) :
    neighbourSum G x v = ∑ w ∈ G.neighborFinset v, spin x w :=
  (rfl)

/-- The local field at `v` does not depend on the spin at `v`, since `v` is not its own
neighbour. -/
@[simp]
theorem neighbourSum_update_self [DecidableEq V] (x : V → Bool) (v : V) (b : Bool) :
    neighbourSum G (update x v b) v = neighbourSum G x v := by
  refine sum_congr rfl fun w hw => ?_
  rw [spin_def, spin_def, update_of_ne (G.ne_of_adj ((G.mem_neighborFinset v w).1 hw)).symm]

/-- The local field at `v` is the degree of `v` minus twice the number of neighbours with spin
`-1`. In particular it has the parity of the degree. -/
theorem neighbourSum_eq_degree_sub (x : V → Bool) (v : V) :
    neighbourSum G x v = G.degree v - 2 * #{w ∈ G.neighborFinset v | x w = true} := by
  have h (w : V) : spin x w = 1 - 2 * if x w = true then 1 else 0 := by
    cases hx : x w <;> norm_num [hx]
  rw [neighbourSum_def, sum_congr rfl fun w _ => h w, sum_sub_distrib, ← mul_sum, sum_boole,
    sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_one]

/-- The local field at `v` is at most the degree of `v` in absolute value. -/
theorem abs_neighbourSum_le_degree (x : V → Bool) (v : V) :
    |neighbourSum G x v| ≤ G.degree v := by
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  simp [abs_spin, SimpleGraph.card_neighborFinset_eq_degree]

/-- The local field at `v` is at most the maximal degree in absolute value. -/
theorem abs_neighbourSum_le_maxDegree (x : V → Bool) (v : V) :
    |neighbourSum G x v| ≤ G.maxDegree :=
  (abs_neighbourSum_le_degree G x v).trans (by exact_mod_cast G.degree_le_maxDegree v)

/-- The local field is antitone in the configuration: more spins `-1` give a smaller field. -/
theorem antitone_neighbourSum (v : V) : Antitone fun x ↦ neighbourSum G x v :=
  fun _ _ hxy => sum_le_sum fun w _ => antitone_spin w hxy

/-! ### The energy -/

/-- The Ising energy of `G` is `-1/2` times the sum of `σ(v) S(x, v)` over the vertices, that is,
minus the sum of `σ(v) σ(w)` over the edges. -/
theorem ising_neg_half_adjMatrix (x : V → Bool) :
    ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 x = -(1 / 2) * ∑ v, spin x v * neighbourSum G x v := by
  rw [ising_def, mul_sum]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  refine sum_congr rfl fun v _ => ?_
  rw [neighbourSum_def, ← G.adjMatrix_mulVec_apply, Matrix.mulVec, dotProduct, mul_sum, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

variable [DecidableEq V]

/-- Changing the spin at `v` from `-1` to `1` changes the Ising energy by `-2 S(x, v)`. -/
theorem ising_update_false_sub_ising_update_true (x : V → Bool) (v : V) :
    ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 (update x v false) -
      ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 (update x v true) = -2 * neighbourSum G x v := by
  have hS : ∑ w, G.adjMatrix ℝ v w * spin x w = neighbourSum G x v := by
    rw [neighbourSum_def, ← G.adjMatrix_mulVec_apply, Matrix.mulVec, dotProduct]
  have hS' : ∑ w, G.adjMatrix ℝ w v * spin x w = neighbourSum G x v := by
    rw [← hS]
    exact sum_congr rfl fun w _ => by simp only [SimpleGraph.adjMatrix_apply, G.adj_comm]
  -- only the terms with `i = v` or `j = v` change
  have hterm (i j : V) :
      G.adjMatrix ℝ i j * (spin (update x v false) i * spin (update x v false) j -
        spin (update x v true) i * spin (update x v true) j) =
      (if i = v then 2 * (G.adjMatrix ℝ v j * spin x j) else 0) +
        (if j = v then 2 * (G.adjMatrix ℝ i v * spin x i) else 0) := by
    by_cases hi : i = v <;> by_cases hj : j = v
    · subst hi hj
      simp
    · subst hi
      simp only [spin_def, update_self, update_of_ne hj, hj, ite_true, ite_false]
      cases x j <;> by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h] <;> norm_num
    · subst hj
      simp only [spin_def, update_self, update_of_ne hi, hi, ite_true, ite_false]
      cases x i <;> by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h] <;> norm_num
    · simp only [spin_def, update_of_ne hi, update_of_ne hj, hi, hj, sub_self, mul_zero,
        ite_false, add_zero]
  have hsum : ∑ i, ∑ j, G.adjMatrix ℝ i j * (spin (update x v false) i *
      spin (update x v false) j - spin (update x v true) i * spin (update x v true) j) =
      4 * neighbourSum G x v := by
    simp only [hterm, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum, sum_ite_irrel,
      sum_const_zero, hS, hS']
    ring
  simp only [ising_def, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, Matrix.smul_apply,
    smul_eq_mul, ← sum_sub_distrib]
  rw [show ∑ i, ∑ j, (-(1 / 2 : ℝ) * G.adjMatrix ℝ i j * spin (update x v false) i *
      spin (update x v false) j - -(1 / 2) * G.adjMatrix ℝ i j * spin (update x v true) i *
      spin (update x v true) j) = -(1 / 2) * ∑ i, ∑ j, G.adjMatrix ℝ i j *
      (spin (update x v false) i * spin (update x v false) j -
        spin (update x v true) i * spin (update x v true) j) by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring,
    hsum]
  ring

/-! ### The Ising law -/

section Law

variable [MeasurableSpace (V → Bool)]

/-- The Ising law `π_β(σ) ∝ exp (β Σ_{{v, w} ∈ E} σ(v) σ(w))` of a finite simple graph `G` at
inverse temperature `β`, with no external field: the Gibbs law of the energy `ising (-½ A) 0`,
where `A` is the adjacency matrix of `G`. -/
noncomputable def isingGibbs (β : ℝ) : Measure (V → Bool) :=
  gibbs (ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0) β

omit [DecidableEq V] in
/-- The defining formula of `TauCeti.isingGibbs`. -/
theorem isingGibbs_def (β : ℝ) :
    isingGibbs G β = gibbs (ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0) β :=
  (rfl)

/-- The Ising law is a probability measure. -/
instance isProbabilityMeasure_isingGibbs (β : ℝ) : IsProbabilityMeasure (isingGibbs G β) :=
  isProbabilityMeasure_gibbs _ _

variable [MeasurableSingletonClass (V → Bool)]

/-- The mass of a configuration `x` under the Ising law is
`exp (β / 2 * Σ_v σ(v) S(x, v)) / Z(β)`; the sum is twice the sum of `σ(v) σ(w)` over the
edges. -/
theorem isingGibbs_singleton (β : ℝ) (x : V → Bool) :
    isingGibbs G β {x} = ENNReal.ofReal (exp (β / 2 * ∑ v, spin x v * neighbourSum G x v) /
      ∑ y, exp (β / 2 * ∑ v, spin y v * neighbourSum G y v)) := by
  have h (y : V → Bool) : -(β * ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 y) =
      β / 2 * ∑ v, spin y v * neighbourSum G y v := by
    rw [ising_neg_half_adjMatrix]
    ring
  rw [isingGibbs_def, gibbs_singleton, h]
  simp only [h]

omit [DecidableEq V] in
/-- The Ising law gives every configuration positive mass. -/
theorem isingGibbs_singleton_pos (β : ℝ) (x : V → Bool) : 0 < isingGibbs G β {x} :=
  gibbs_singleton_pos _ _ _

omit [Fintype V] [MeasurableSpace (V → Bool)] [MeasurableSingletonClass (V → Bool)] in
/-- The configurations that agree with `x` off `v` are the two updates of `x` at `v`. -/
theorem pi_compl_singleton_eq_pair (x : V → Bool) (v : V) :
    ((({v}ᶜ : Set V).pi fun w ↦ {x w}) : Set (V → Bool)) =
      {update x v false, update x v true} := by
  ext y
  simp only [Set.mem_pi, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · intro h
    have hy : y = update x v (y v) := funext fun w => by
      by_cases hw : w = v
      · subst hw
        simp
      · rw [update_of_ne hw, h w hw]
    cases hv : y v
    · exact Or.inl (hv ▸ hy)
    · exact Or.inr (hv ▸ hy)
  · rintro (rfl | rfl) w hw <;> simp [update_of_ne hw]

/-- Two weights `exp K * exp t / Z` and `exp K * exp (-t) / Z` normalize to the heat-bath
probabilities `(1 + tanh t) / 2` and `(1 - tanh t) / 2`. -/
private theorem heatBath_weights (K t : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    (ENNReal.ofReal (exp K * exp t / Z) + ENNReal.ofReal (exp K * exp (-t) / Z))⁻¹ *
        ENNReal.ofReal (exp K * exp t / Z) = ENNReal.ofReal ((1 + tanh t) / 2) ∧
    (ENNReal.ofReal (exp K * exp t / Z) + ENNReal.ofReal (exp K * exp (-t) / Z))⁻¹ *
        ENNReal.ofReal (exp K * exp (-t) / Z) = ENNReal.ofReal ((1 - tanh t) / 2) := by
  have hcosh : 2 * cosh t = exp t + exp (-t) := by
    rw [cosh_eq]
    ring
  have hmass (w : ℝ) (hw : 0 < w) :
      (ENNReal.ofReal (exp K * exp t / Z) + ENNReal.ofReal (exp K * exp (-t) / Z))⁻¹ *
        ENNReal.ofReal (exp K * w / Z) = ENNReal.ofReal (w / (exp t + exp (-t))) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have := exp_pos K
    field_simp
  rw [hmass _ (exp_pos t), hmass _ (exp_pos _), one_add_tanh, one_sub_tanh, ← hcosh]
  constructor <;> congr 1 <;> field_simp

/-- **The heat-bath probabilities.** Under the Ising law, given the spins off `v`, the spin at
`v` is `1` with probability `(1 + tanh (β S(x, v))) / 2` and `-1` with probability
`(1 - tanh (β S(x, v))) / 2`. -/
theorem cond_isingGibbs_pi_compl_singleton (β : ℝ) (x : V → Bool) (v : V) :
    (isingGibbs G β)[|({v}ᶜ : Set V).pi fun w ↦ {x w}] =
      ENNReal.ofReal ((1 + tanh (β * neighbourSum G x v)) / 2) • Measure.dirac (update x v false) +
        ENNReal.ofReal ((1 - tanh (β * neighbourSum G x v)) / 2) •
          Measure.dirac (update x v true) := by
  classical
  set U := ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0
  set t := β * neighbourSum G x v
  set Z := ∑ y, exp (-(β * U y))
  have hZ : 0 < Z := sum_pos (fun _ _ => exp_pos _) ⟨x, mem_univ x⟩
  have hab : update x v false ≠ update x v true := fun h => by
    simpa using congr_fun h v
  -- the Boltzmann weights of the two updates are `exp (K + t)` and `exp (K - t)`
  set K := -(β * (U (update x v false) + U (update x v true))) / 2
  have hdiff := ising_update_false_sub_ising_update_true G x v
  have ha : exp (-(β * U (update x v false))) = exp K * exp t := by
    rw [← exp_add]
    congr 1
    simp only [K, t]
    linear_combination (-β / 2) * hdiff
  have hb : exp (-(β * U (update x v true))) = exp K * exp (-t) := by
    rw [← exp_add]
    congr 1
    simp only [K, t]
    linear_combination (β / 2) * hdiff
  obtain ⟨h1, h2⟩ := heatBath_weights K t hZ
  refine Measure.ext_of_singleton fun y => ?_
  have hpair : isingGibbs G β {update x v false, update x v true} =
      isingGibbs G β {update x v false} + isingGibbs G β {update x v true} := by
    rw [Set.insert_eq, measure_union (Set.disjoint_singleton.2 hab) (measurableSet_singleton _)]
  have hA : isingGibbs G β {update x v false} = ENNReal.ofReal (exp K * exp t / Z) := by
    rw [isingGibbs_def, gibbs_singleton, ha]
  have hB : isingGibbs G β {update x v true} = ENNReal.ofReal (exp K * exp (-t) / Z) := by
    rw [isingGibbs_def, gibbs_singleton, hb]
  rw [cond_apply_singleton, pi_compl_singleton_eq_pair, hpair, hA, hB]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply]
  by_cases hya : y = update x v false
  · subst hya
    rw [hA, h1]
    simp [hab]
  by_cases hyb : y = update x v true
  · subst hyb
    rw [hB, h2]
    simp [hab.symm]
  simp [hya, hyb]

/-- **The heat-bath formula.** The Glauber dynamics of the Ising law picks a uniform vertex `v`
and gives it the spin `1` (the value `false`) with probability `(1 + tanh (β S(x, v))) / 2` and
the spin `-1` (the value `true`) with the complementary probability; every real `β` is
allowed. -/
theorem glauber_isingGibbs_apply (β : ℝ) (x : V → Bool) :
    (isingGibbs G β).glauber x = (Fintype.card V : ℝ≥0∞)⁻¹ • ∑ v : V,
      (ENNReal.ofReal ((1 + tanh (β * neighbourSum G x v)) / 2) •
          Measure.dirac (update x v false) +
        ENNReal.ofReal ((1 - tanh (β * neighbourSum G x v)) / 2) •
          Measure.dirac (update x v true)) := by
  rw [Measure.glauber_apply]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have hpos : isingGibbs G β (({v}ᶜ : Set V).pi fun w ↦ {x w}) ≠ 0 :=
    (measure_pos_of_superset (Set.singleton_subset_iff.2 fun w _ => rfl)
      (isingGibbs_singleton_pos G β x).ne').ne'
  rw [ite_eq_right_of_eq_false _ _ (eq_false hpos), cond_isingGibbs_pi_compl_singleton]

/-! ### The monotone grand coupling -/

/-- The heat-bath update driven by a site `v` and a number `u ∈ [0, 1]`: the spin at `v` becomes
`1` (the value `false`) when `u ≤ (1 + tanh (β S(x, v))) / 2` and `-1` (the value `true`)
otherwise; the other spins are kept. -/
noncomputable def isingUpdate (β : ℝ) (x : V → Bool) (vu : V × unitInterval) : V → Bool :=
  update x vu.1 (decide ((1 + tanh (β * neighbourSum G x vu.1)) / 2 < (vu.2 : ℝ)))

omit [MeasurableSpace (V → Bool)] [MeasurableSingletonClass (V → Bool)] in
/-- The defining formula of `TauCeti.isingUpdate`. -/
theorem isingUpdate_def (β : ℝ) (x : V → Bool) (vu : V × unitInterval) :
    isingUpdate G β x vu =
      update x vu.1 (decide ((1 + tanh (β * neighbourSum G x vu.1)) / 2 < (vu.2 : ℝ))) :=
  (rfl)

omit [MeasurableSpace (V → Bool)] [MeasurableSingletonClass (V → Bool)] in
/-- The heat-bath update sets the spin `-1` exactly when `u` exceeds the heat-bath probability. -/
theorem isingUpdate_eq_ite (β : ℝ) (x : V → Bool) (v : V) (u : unitInterval) :
    isingUpdate G β x (v, u) = if (1 + tanh (β * neighbourSum G x v)) / 2 < (u : ℝ) then
      update x v true else update x v false := by
  by_cases h : (1 + tanh (β * neighbourSum G x v)) / 2 < (u : ℝ) <;> simp [isingUpdate_def, h]

omit [MeasurableSpace (V → Bool)] [MeasurableSingletonClass (V → Bool)] in
/-- For `β ≥ 0` every heat-bath update is monotone for the coordinatewise order on `V → Bool`
(`false < true`, so a larger configuration has more spins `-1`). -/
theorem monotone_isingUpdate {β : ℝ} (hβ : 0 ≤ β) (vu : V × unitInterval) :
    Monotone fun x ↦ isingUpdate G β x vu := by
  intro x y hxy w
  have hp : (1 + tanh (β * neighbourSum G y vu.1)) / 2 ≤
      (1 + tanh (β * neighbourSum G x vu.1)) / 2 := by
    gcongr
    exact tanh_strictMono.monotone
      (mul_le_mul_of_nonneg_left (antitone_neighbourSum G vu.1 hxy) hβ)
  simp only [isingUpdate_def]
  by_cases hw : w = vu.1
  · rw [hw, update_self, update_self]
    by_cases h : (1 + tanh (β * neighbourSum G x vu.1)) / 2 < (vu.2 : ℝ)
    · simp [hp.trans_lt h]
    · simp [h]
  · simp only [update_of_ne hw]
    exact hxy w

omit [MeasurableSingletonClass (V → Bool)] in
/-- For fixed `x` and `v`, the heat-bath update is measurable in `u`. -/
theorem measurable_isingUpdate (β : ℝ) (x : V → Bool) (v : V) :
    Measurable fun u : unitInterval ↦ isingUpdate G β x (v, u) := by
  simp_rw [isingUpdate_eq_ite]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_subtypeVal)
    measurable_const measurable_const

/-- With `u` uniform in `[0, 1]`, the heat-bath update at `v` gives the spin `1` at `v` with
probability `(1 + tanh (β S(x, v))) / 2` and the spin `-1` with the complementary probability. -/
theorem map_volume_isingUpdate (β : ℝ) (x : V → Bool) (v : V) :
    (volume : Measure unitInterval).map (fun u ↦ isingUpdate G β x (v, u)) =
      ENNReal.ofReal ((1 + tanh (β * neighbourSum G x v)) / 2) • Measure.dirac (update x v false) +
        ENNReal.ofReal ((1 - tanh (β * neighbourSum G x v)) / 2) •
          Measure.dirac (update x v true) := by
  set c := (1 + tanh (β * neighbourSum G x v)) / 2
  have hc : c ∈ unitInterval := by
    simp only [c]
    exact ⟨by linarith [neg_one_lt_tanh (β * neighbourSum G x v)],
      by linarith [tanh_lt_one (β * neighbourSum G x v)]⟩
  set p : unitInterval := ⟨c, hc⟩
  have hab : update x v false ≠ update x v true := fun h => by
    simpa using congr_fun h v
  refine Measure.ext_of_singleton fun y => ?_
  rw [Measure.map_apply (measurable_isingUpdate G β x v) (measurableSet_singleton y)]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply]
  by_cases hya : y = update x v false
  · subst hya
    have hpre : (fun u ↦ isingUpdate G β x (v, u)) ⁻¹' {update x v false} = Set.Iic p := by
      ext u
      have : u ∈ Set.Iic p ↔ (u : ℝ) ≤ c := Iff.rfl
      rw [this, Set.mem_preimage, Set.mem_singleton_iff, isingUpdate_eq_ite]
      by_cases h : c < (u : ℝ)
      · simp only [c] at h
        simp [h, hab.symm, c]
      · simp only [c] at h
        simp [h, c, le_of_not_gt h]
    rw [hpre, unitInterval.volume_Iic]
    simp [hab, p]
  by_cases hyb : y = update x v true
  · subst hyb
    have hpre : (fun u ↦ isingUpdate G β x (v, u)) ⁻¹' {update x v true} = Set.Ioi p := by
      ext u
      have : u ∈ Set.Ioi p ↔ c < (u : ℝ) := Iff.rfl
      rw [this, Set.mem_preimage, Set.mem_singleton_iff, isingUpdate_eq_ite]
      simp only [c]
      by_cases h : (1 + tanh (β * neighbourSum G x v)) / 2 < (u : ℝ) <;> simp [h, hab]
    rw [hpre, unitInterval.volume_Ioi,
      show (1 : ℝ) - (p : ℝ) = (1 - tanh (β * neighbourSum G x v)) / 2 by simp only [p, c]; ring]
    simp [hab]
  have hpre : (fun u ↦ isingUpdate G β x (v, u)) ⁻¹' {y} = ∅ := by
    ext u
    rw [Set.mem_preimage, Set.mem_singleton_iff, isingUpdate_eq_ite]
    by_cases h : (1 + tanh (β * neighbourSum G x v)) / 2 < (u : ℝ) <;>
      simp [h, Ne.symm hya, Ne.symm hyb]
  simp [hpre, hya, hyb]

/-- **The heat-bath update realizes the Glauber dynamics.** With a uniform site and an
independent uniform number in `[0, 1]`, the heat-bath update from `x` has law
`(isingGibbs G β).glauber x`, for every real `β`. -/
theorem map_isingUpdate [MeasurableSpace V] [MeasurableSingletonClass V] (β : ℝ) (x : V → Bool) :
    ((Measure.uniformOfFinset (univ : Finset V)).prod (volume : Measure unitInterval)).map
      (isingUpdate G β x) = (isingGibbs G β).glauber x := by
  have hmeas_v := measurable_isingUpdate G β x
  have hmeas : Measurable (isingUpdate G β x) := measurable_from_prod_countable_right hmeas_v
  refine Measure.ext_of_singleton fun y => ?_
  have hpre : isingUpdate G β x ⁻¹' {y} =
      ⋃ v, {v} ×ˢ ((fun u ↦ isingUpdate G β x (v, u)) ⁻¹' {y}) := by
    ext ⟨v, u⟩
    simp
  rw [Measure.map_apply hmeas (measurableSet_singleton y), hpre, measure_iUnion, tsum_fintype,
    glauber_isingGibbs_apply]
  · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.prod_prod,
      Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ _), card_univ,
      ← map_volume_isingUpdate, _root_.sum_apply, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [Measure.map_apply (hmeas_v v) (measurableSet_singleton y)]
  · intro v w hvw
    exact Set.disjoint_left.2 fun ⟨a, b⟩ h h' => hvw ((Set.mem_singleton_iff.1
      (Set.mem_prod.1 h).1).symm.trans (Set.mem_singleton_iff.1 (Set.mem_prod.1 h').1))
  · exact fun v => (measurableSet_singleton v).prod (hmeas_v v (measurableSet_singleton y))

end Law

end TauCeti
