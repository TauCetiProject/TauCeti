/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Simple
public import TauCeti.Probability.IndependentSeries.PartialSum
public import Mathlib.Probability.UniformOn
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.MeasureTheory.Group.Arithmetic
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# The simple random walk on the lattice `ℤ^d`

The simple random walk on `ℤ^d = Fin d → ℤ` moves at each step to one of the `2 d` neighbours
`x ± eⱼ` of its position `x`, each with probability `(2 d)⁻¹`, where `eⱼ = Pi.single j 1`.

* `TauCeti.Probability.latticeStepLaw d` is its step law `(2 d)⁻¹ ∑ⱼ (δ_{eⱼ} + δ_{-eⱼ})`. It is
  the image of the uniform law on the pairs `(j, ε)` of a direction `j : Fin d` and a sign
  `ε : ℤˣ` under `(j, ε) ↦ ε eⱼ`
  (`TauCeti.Probability.uniformOn_univ_map_eq_latticeStepLaw`), and a probability measure for
  `d ≠ 0`. For `d = 0` it is the zero measure.
* `TauCeti.Probability.IsLatticeWalk d P ξ` says that the steps `ξ i` are independent under `P`,
  each with law `latticeStepLaw d`. The position at time `n` is `partialSum ξ n`.

A path event of the first `n` steps has probability equal to the number of sequences of `n`
direction–sign pairs realising it, divided by `(2 d)ⁿ`
(`TauCeti.Probability.IsLatticeWalk.measure_steps_mem_eq_card`). A closed path takes as many steps
`+eⱼ` as steps `-eⱼ` along each axis `j`, so it has even length; if it takes `mⱼ` steps each way
along the axis `j`, where `∑ⱼ mⱼ = n`, then there are `(2n)! / ∏ⱼ (mⱼ!)²` such paths of length
`2n`, which is `centralBinom n * multinomial(m)²`
(`TauCeti.Probability.card_filter_sum_single_eq_zero_two_mul_eq_centralBinom_mul_sum`). Hence
the return probabilities are `P(S₂ₙ₊₁ = 0) = 0` and
`P(S₂ₙ = 0) = (2 d)⁻²ⁿ centralBinom n ∑_{m₁ + ⋯ + m_d = n} multinomial(m)²`, by
`TauCeti.Probability.IsLatticeWalk.measure_partialSum_two_mul_eq_zero_eq_centralBinom_mul_sum_div`;
these are the terms of the Green sum `∑ₙ P(Sₙ = 0)`, whose finiteness decides whether the walk is
recurrent. For `d = 1` the coordinate of the walk is a simple random walk on `ℤ`
(`TauCeti.Probability.IsLatticeWalk.isSimpleRandomWalk_eval_zero`).

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, proof of Theorem 5.4.4, pp. 289–290.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace TauCeti.Probability

section StepLaw

/-- The step law of the simple random walk on `ℤ^d`: mass `(2 d)⁻¹` at each of the `2 d` unit
vectors `± eⱼ`, where `eⱼ = Pi.single j 1`. For `d = 0` it is the zero measure. -/
noncomputable def latticeStepLaw (d : ℕ) : Measure (Fin d → ℤ) :=
  (2 * d : ℝ≥0∞)⁻¹ • ∑ j, (Measure.dirac (Pi.single j 1) + Measure.dirac (-Pi.single j 1))

/-- The defining formula `(2 d)⁻¹ ∑ⱼ (δ_{eⱼ} + δ_{-eⱼ})` of the lattice step law. -/
theorem latticeStepLaw_def (d : ℕ) :
    latticeStepLaw d =
      (2 * d : ℝ≥0∞)⁻¹ • ∑ j, (Measure.dirac (Pi.single j 1) + Measure.dirac (-Pi.single j 1)) :=
  (rfl)

/-- In dimension zero the lattice step law is the zero measure: the factor `0⁻¹ = ∞` multiplies
an empty sum. -/
@[simp] theorem latticeStepLaw_zero : latticeStepLaw 0 = 0 := by
  simp [latticeStepLaw]

/-- The lattice step law is the image of the uniform law on the pairs `(j, ε)` of a direction
`j : Fin d` and a sign `ε : ℤˣ` under `(j, ε) ↦ ε eⱼ`. -/
theorem uniformOn_univ_map_eq_latticeStepLaw (d : ℕ) :
    (uniformOn (Set.univ : Set (Fin d × ℤˣ))).map (fun c ↦ Pi.single c.1 (c.2 : ℤ)) =
      latticeStepLaw d := by
  -- Write the uniform law on the finite type `Fin d × ℤˣ` as a sum of Dirac masses.
  conv_lhs => rw [← Measure.sum_smul_dirac (uniformOn _),
    Measure.map_sum Measurable.of_discrete.aemeasurable]
  simp only [Measure.sum_fintype, uniformOn_univ, Measure.count_singleton,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_dirac' Measurable.of_discrete]
  rw [← Finset.smul_sum, Fintype.sum_prod_type, latticeStepLaw]
  congr 1
  · simp [Fintype.card_units_int, mul_comm]
  · simp [UnitsInt.univ, Pi.single_neg]

/-- A point has mass `(2 d)⁻¹` under the lattice step law if it is one of the unit vectors
`± eⱼ`, and mass zero otherwise. -/
@[simp] theorem latticeStepLaw_singleton {d : ℕ} (x : Fin d → ℤ) :
    latticeStepLaw d {x} =
      if ∃ j, x = Pi.single j 1 ∨ x = -Pi.single j 1 then (2 * d : ℝ≥0∞)⁻¹ else 0 := by
  rw [← uniformOn_univ_map_eq_latticeStepLaw, Measure.map_apply Measurable.of_discrete
    (MeasurableSet.singleton x), uniformOn_univ, Fintype.card_prod, Fintype.card_units_int]
  split_ifs with hx
  · obtain ⟨c, rfl⟩ : ∃ c : Fin d × ℤˣ, Pi.single c.1 (c.2 : ℤ) = x := by
      obtain ⟨j, rfl | rfl⟩ := hx
      · exact ⟨(j, 1), by simp⟩
      · exact ⟨(j, -1), by simp [Pi.single_neg]⟩
    have hpre : (fun c : Fin d × ℤˣ ↦ (Pi.single c.1 (c.2 : ℤ) : Fin d → ℤ)) ⁻¹'
        {Pi.single c.1 (c.2 : ℤ)} = {c} := by
      ext c'
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Pi.single_eq_single_iff, Units.ne_zero,
        false_and, or_false, Prod.ext_iff, Units.ext_iff]
    rw [hpre, Measure.count_singleton]
    simp [mul_comm]
  · rw [Set.preimage_singleton_eq_empty.2 ?_, measure_empty, ENNReal.zero_div]
    rintro ⟨⟨j, ε⟩, rfl⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact hx ⟨j, Or.inl rfl⟩
    · exact hx ⟨j, Or.inr (by simp [Pi.single_neg])⟩

/-- For `d ≠ 0` the lattice step law is a probability measure. -/
instance isProbabilityMeasure_latticeStepLaw (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (latticeStepLaw d) := by
  have : Nonempty (Fin d × ℤˣ) := ⟨(0, 1)⟩
  rw [← uniformOn_univ_map_eq_latticeStepLaw]
  infer_instance

/-- A product of copies of the lattice step law is the image of the uniform law on the families
of direction–sign pairs. -/
theorem pi_latticeStepLaw {ι : Type*} [Fintype ι] (d : ℕ) :
    Measure.pi (fun _ : ι ↦ latticeStepLaw d) =
      (uniformOn (Set.univ : Set (ι → Fin d × ℤˣ))).map
        (fun w i ↦ Pi.single (w i).1 ((w i).2 : ℤ)) := by
  rw [uniformOn_univ_pi (Ω := fun _ : ι ↦ Fin d × ℤˣ), ← uniformOn_univ_map_eq_latticeStepLaw,
    ← Measure.pi_map_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)]

/-- In dimension one the coordinate of a lattice step has the fair-sign law. -/
theorem latticeStepLaw_one_map_eval_zero :
    (latticeStepLaw 1).map (fun x ↦ x 0) = signLaw := by
  refine Measure.ext_iff_singleton.2 fun k ↦ ?_
  -- The only point of `ℤ¹` with coordinate `k` is `k e₀`.
  have hpre : (fun x : Fin 1 → ℤ ↦ x 0) ⁻¹' {k} = {Pi.single 0 k} := by
    ext x
    simp [funext_iff, Fin.forall_fin_one]
  rw [Measure.map_apply Measurable.of_discrete (.singleton k), hpre, latticeStepLaw_singleton]
  simp [Fin.exists_fin_one, ← Pi.single_neg, Pi.single_eq_single_iff]

end StepLaw

section ClosedPaths

variable {d N : ℕ}

/-- Coordinate `j` of the step `ε eₖ` is `1` if it is the step `+eⱼ`, `-1` if it is the step
`-eⱼ`, and `0` otherwise. -/
private theorem single_apply_eq (c : Fin d × ℤˣ) (j : Fin d) :
    (Pi.single c.1 (c.2 : ℤ) : Fin d → ℤ) j =
      (if c = (j, 1) then 1 else 0) - (if c = (j, -1) then 1 else 0) := by
  obtain ⟨k, ε⟩ := c
  rcases Int.units_eq_one_or ε with rfl | rfl <;> obtain rfl | hk := eq_or_ne k j <;>
    simp [*, Ne.symm]

/-- A lattice path is closed if and only if along each axis it takes as many steps forward as
backward. -/
private theorem sum_single_eq_zero_iff (w : Fin N → Fin d × ℤˣ) :
    ∑ i, (Pi.single (w i).1 ((w i).2 : ℤ) : Fin d → ℤ) = 0 ↔
      ∀ j, #{i | w i = (j, 1)} = #{i | w i = (j, -1)} := by
  simp only [funext_iff, Finset.sum_apply, single_apply_eq, Finset.sum_sub_distrib,
    Finset.sum_boole, Pi.zero_apply, sub_eq_zero, Nat.cast_inj]

/-- A path taking as many steps forward as backward along each axis has twice as many steps as
it takes forward. -/
private theorem eq_two_mul_sum_card (w : Fin N → Fin d × ℤˣ)
    (hw : ∀ j, #{i | w i = (j, 1)} = #{i | w i = (j, -1)}) :
    N = 2 * ∑ j, #{i | w i = (j, 1)} := by
  have hN := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N)))
    (t := (univ : Finset (Fin d × ℤˣ))) (f := w) fun _ _ ↦ mem_univ _
  rw [card_univ, Fintype.card_fin, Fintype.sum_prod_type] at hN
  refine hN.trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [UnitsInt.univ, sum_pair (by decide), ← hw j, two_mul]

/-- **Closed lattice paths.** The number of closed paths of length `2 n` in `ℤ^d`, encoded as
sequences of direction–sign pairs, is `centralBinom n * ∑ₘ multinomial(m)²` over the
`m : Fin d → ℕ` with `∑ⱼ mⱼ = n`. The term of `m` counts the paths taking `mⱼ` steps each way
along the axis `j`; by `Nat.multinomial_spec` it is `(2 n)! / ∏ⱼ (mⱼ!)²`. -/
theorem card_filter_sum_single_eq_zero_two_mul_eq_centralBinom_mul_sum (n : ℕ) :
    #{w : Fin (2 * n) → Fin d × ℤˣ | ∑ i, (Pi.single (w i).1 ((w i).2 : ℤ) : Fin d → ℤ) = 0} =
      n.centralBinom * ∑ m ∈ (univ : Finset (Fin d)).piAntidiag n, Nat.multinomial univ m ^ 2 := by
  simp only [sum_single_eq_zero_iff]
  -- Group the closed paths by their numbers `m j` of forward steps along each axis.
  rw [card_eq_sum_card_fiberwise (f := fun w j ↦ #{i | w i = (j, 1)})
    (t := (univ : Finset (Fin d)).piAntidiag n) fun w hw ↦ by
      have := eq_two_mul_sum_card w (mem_filter.1 hw).2
      exact mem_piAntidiag.2 ⟨by dsimp only; omega, fun _ _ ↦ mem_univ _⟩, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hsum : ∑ j, m j = n := by simpa using (mem_piAntidiag.1 hm).1
  -- A path in the fibre of `m` is a word in which each letter `(j, ε)` occurs `m j` times.
  have hiff (w : Fin (2 * n) → Fin d × ℤˣ) :
      ((∀ j, #{i | w i = (j, 1)} = #{i | w i = (j, -1)}) ∧
        (fun j ↦ #{i | w i = (j, 1)}) = m) ↔ ∀ c, #{i | w i = c} = m c.1 := by
    rw [funext_iff]
    constructor
    · rintro ⟨hw, hm⟩ ⟨j, ε⟩
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact hm j
      · exact (hw j).symm.trans (hm j)
    · intro hw
      exact ⟨fun j ↦ (hw (j, 1)).trans (hw (j, -1)).symm, fun j ↦ hw (j, 1)⟩
  have htot : ∑ c : Fin d × ℤˣ, m c.1 = 2 * n := by
    simp [Fintype.sum_prod_type, ← hsum, sum_mul, mul_comm]
  have hc : Nat.multinomial {1, -1} (fun _ : ℤˣ ↦ n) = n.centralBinom := by
    rw [Nat.binomial_eq_choose (by decide), Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [filter_filter, filter_congr fun w _ ↦ hiff w, card_filter_forall_card_filter_eq,
    Nat.multinomial_univ_comp_fst]
  simp [htot, hsum, hc, Fintype.card_units_int]

/-- A closed lattice path has even length: there are no closed paths of length `2 n + 1`. -/
theorem card_filter_sum_single_eq_zero_two_mul_add_one (n : ℕ) :
    #{w : Fin (2 * n + 1) → Fin d × ℤˣ |
      ∑ i, (Pi.single (w i).1 ((w i).2 : ℤ) : Fin d → ℤ) = 0} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro w _ hw
  have := eq_two_mul_sum_card w ((sum_single_eq_zero_iff w).1 hw)
  omega

end ClosedPaths

/-- The steps `ξ` in `ℤ^d` drive a simple random walk on the lattice under `P` if they are
mutually independent and each has law `latticeStepLaw d`. -/
structure IsLatticeWalk (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → Ω → Fin d → ℤ) : Prop where
  hasLaw : ∀ i, HasLaw (ξ i) (latticeStepLaw d) P
  indep : iIndepFun ξ P

namespace IsLatticeWalk

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → Fin d → ℤ}

/-- Under `P`, the first `n` steps of a lattice walk form an almost everywhere measurable vector
with law `Measure.pi (fun _ : Fin n ↦ latticeStepLaw d)`. -/
theorem hasLaw_steps_fin (h : IsLatticeWalk d P ξ) (n : ℕ) :
    HasLaw (fun ω (i : Fin n) ↦ ξ i ω) (Measure.pi (fun _ : Fin n ↦ latticeStepLaw d)) P :=
  (h.indep.precomp Fin.val_injective).hasLaw_pi fun i ↦ h.hasLaw i

/-- Each position of a lattice walk is almost everywhere measurable. -/
theorem aemeasurable_partialSum (h : IsLatticeWalk d P ξ) (n : ℕ) :
    AEMeasurable (partialSum ξ n) P :=
  (aestronglyMeasurable_partialSum fun i _ ↦
    (h.hasLaw i).aemeasurable.aestronglyMeasurable).aemeasurable

/-- Every event of the first `n` steps of a lattice walk has probability equal to the number of
sequences of `n` direction–sign pairs `(j, ε)` whose steps `ε eⱼ` realise it, divided by
`(2 d)ⁿ`. -/
theorem measure_steps_mem_eq_card (h : IsLatticeWalk d P ξ) (n : ℕ)
    (s : Set (Fin n → Fin d → ℤ))
    [DecidablePred fun w : Fin n → Fin d × ℤˣ ↦ (fun i ↦ Pi.single (w i).1 ((w i).2 : ℤ)) ∈ s] :
    P {ω | (fun i : Fin n ↦ ξ i ω) ∈ s} =
      #{w : Fin n → Fin d × ℤˣ | (fun i ↦ Pi.single (w i).1 ((w i).2 : ℤ)) ∈ s} /
        (2 * d : ℝ≥0∞) ^ n := by
  rw [(h.hasLaw_steps_fin n).measure_eq MeasurableSet.of_discrete, pi_latticeStepLaw,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, uniformOn_univ,
    Measure.count_apply_finite _ (Set.toFinite _)]
  simp [Fintype.card_units_int, mul_comm]

/-- The probability that a lattice walk is at `x` at time `n` is the number of sequences of `n`
direction–sign pairs whose steps add up to `x`, divided by `(2 d)ⁿ`. -/
theorem measure_partialSum_eq_card (h : IsLatticeWalk d P ξ) (n : ℕ) (x : Fin d → ℤ) :
    P {ω | partialSum ξ n ω = x} =
      #{w : Fin n → Fin d × ℤˣ | ∑ i, (Pi.single (w i).1 ((w i).2 : ℤ) : Fin d → ℤ) = x} /
        (2 * d : ℝ≥0∞) ^ n := by
  classical
  have hprob := h.measure_steps_mem_eq_card n {s | ∑ i, s i = x}
  convert hprob using 3
  ext ω
  simp only [Set.mem_ofPred_eq, partialSum_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ξ i ω) n]

/-- **Return probabilities of the lattice walk.** At time `2 n` the walk on `ℤ^d` is at the
origin with probability `(2 d)⁻²ⁿ centralBinom n ∑ₘ multinomial(m)²`, the sum over the
`m : Fin d → ℕ` with `∑ⱼ mⱼ = n`: the number of closed paths of length `2 n` counted by
`TauCeti.Probability.card_filter_sum_single_eq_zero_two_mul_eq_centralBinom_mul_sum`, divided by
`(2 d)²ⁿ`. -/
theorem measure_partialSum_two_mul_eq_zero_eq_centralBinom_mul_sum_div (h : IsLatticeWalk d P ξ)
    (n : ℕ) :
    P {ω | partialSum ξ (2 * n) ω = 0} =
      (n.centralBinom * ∑ m ∈ (univ : Finset (Fin d)).piAntidiag n,
        Nat.multinomial univ m ^ 2 : ℕ) / (2 * d : ℝ≥0∞) ^ (2 * n) := by
  rw [h.measure_partialSum_eq_card, card_filter_sum_single_eq_zero_two_mul_eq_centralBinom_mul_sum]

/-- At odd times a lattice walk is not at the origin. -/
@[simp] theorem measure_partialSum_two_mul_add_one_eq_zero (h : IsLatticeWalk d P ξ) (n : ℕ) :
    P {ω | partialSum ξ (2 * n + 1) ω = 0} = 0 := by
  rw [h.measure_partialSum_eq_card, card_filter_sum_single_eq_zero_two_mul_add_one,
    Nat.cast_zero, ENNReal.zero_div]

/-- There is no lattice walk in dimension zero, where the step law is the zero measure. -/
theorem dim_ne_zero (h : IsLatticeWalk d P ξ) : d ≠ 0 := by
  rintro rfl
  have := h.indep.isProbabilityMeasure
  have := (h.hasLaw 0).isProbabilityMeasure_iff.1 this
  exact IsProbabilityMeasure.ne_zero (latticeStepLaw 0) latticeStepLaw_zero

/-- The Green sum of a lattice walk is the sum of its return probabilities at even times. -/
theorem tsum_measure_partialSum_eq_zero_eq_tsum_two_mul (h : IsLatticeWalk d P ξ) :
    ∑' n, P {ω | partialSum ξ n ω = 0} = ∑' n, P {ω | partialSum ξ (2 * n) ω = 0} := by
  rw [← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable]
  simp [h.measure_partialSum_two_mul_add_one_eq_zero]

/-- In dimension one the coordinate of a lattice walk is a simple random walk on `ℤ`. -/
theorem isSimpleRandomWalk_eval_zero {ξ : ℕ → Ω → Fin 1 → ℤ} (h : IsLatticeWalk 1 P ξ) :
    IsSimpleRandomWalk P fun i ω ↦ ξ i ω 0 where
  hasLaw i := HasLaw.comp ⟨Measurable.of_discrete.aemeasurable, latticeStepLaw_one_map_eval_zero⟩
    (h.hasLaw i)
  indep := h.indep.comp (fun _ x ↦ x 0) fun _ ↦ measurable_pi_apply 0

end IsLatticeWalk

end TauCeti.Probability
