/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gibbs.Basic
public import TauCeti.Probability.Kernel.Glauber
import TauCeti.Data.Set.Pi
import TauCeti.Probability.ConditionalProbability

/-!
# The Glauber dynamics of a Gibbs law

Let `U` be an energy on the configurations `V → A`, with `V` and `A` finite. Given that a
configuration agrees with `x` off a site `v`, the Gibbs law `TauCeti.gibbs U β` gives the value
`a` at `v` the probability `exp (-(β * U x[v ↦ a])) / ∑ b, exp (-(β * U x[v ↦ b]))`, where
`x[v ↦ a]` is `Function.update x v a`: the partition function cancels. Since every
configuration has positive mass, the conditioning event is never null, and each row of the
Glauber dynamics is the average over the sites of these conditional laws.

## Main statements

* `TauCeti.gibbs_pos_of_mem`: every set that contains a point has positive mass, for every
  σ-algebra.
* `TauCeti.cond_gibbs_pi_compl_singleton`: the conditional law of the Gibbs law given agreement
  with `x` off a site `v`.
* `TauCeti.glauber_gibbs_apply`: the rows of the Glauber dynamics of a Gibbs law.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov chains and mixing times*,
  second edition, American Mathematical Society, 2017, Section 3.3.2.
-/

public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace TauCeti

/-- The Gibbs law gives positive mass to every set that contains a point, for every σ-algebra:
the atom at the point alone has positive mass. -/
theorem gibbs_pos_of_mem {S : Type*} [Finite S] [MeasurableSpace S] (U : S → ℝ) (β : ℝ) {s : Set S}
    {x : S} (hx : x ∈ s) : 0 < gibbs U β s := by
  cases nonempty_fintype S
  rw [gibbs_eq_sum_smul_dirac, FunLike.coe_sum, Finset.sum_apply]
  refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ ↦ zero_le) (mem_univ x))
  rw [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hx, mul_one]
  exact ENNReal.ofReal_pos.2 (div_pos (exp_pos _) (sum_pos (fun _ _ ↦ exp_pos _) ⟨x, mem_univ x⟩))

variable {V A : Type*} [DecidableEq V] [Fintype A] [MeasurableSpace (V → A)]
  [MeasurableSingletonClass (V → A)]

/-- **The conditional law of a Gibbs law at a site**: given agreement with `x` off `v`, the Gibbs
law of `U` is the law of `Function.update x v a` with `a` drawn with the weights
`exp (-(β * U (Function.update x v a)))`. -/
theorem cond_gibbs_pi_compl_singleton [Finite V] (U : (V → A) → ℝ) (β : ℝ) (x : V → A) (v : V) :
    (gibbs U β)[|({v}ᶜ : Set V).pi fun w ↦ {x w}] =
      ∑ a, ENNReal.ofReal (exp (-(β * U (Function.update x v a))) /
        ∑ b, exp (-(β * U (Function.update x v b)))) • Measure.dirac (Function.update x v a) := by
  classical
  cases nonempty_fintype V
  set u := Function.update x v
  have hu : Function.Injective u := Function.update_injective x v
  set Z := ∑ y, exp (-(β * U y))
  have hZ : 0 < Z := sum_pos (fun _ _ ↦ exp_pos _) ⟨x, mem_univ x⟩
  have hg (y : V → A) : gibbs U β {y} = ENNReal.ofReal (exp (-(β * U y)) / Z) :=
    gibbs_singleton U β y
  set W := ∑ b, exp (-(β * U (u b)))
  have hW : 0 < W := sum_pos (fun _ _ ↦ exp_pos _) ⟨x v, mem_univ _⟩
  have hF : (({v}ᶜ : Set V).pi fun w ↦ {x w}) = ↑(univ.image u) := by
    rw [Set.pi_compl_singleton_eq_range_update, coe_image, coe_univ, Set.image_univ]
  -- the conditioning event has mass `W / Z`
  have hμF : gibbs U β ↑(univ.image u) = ENNReal.ofReal (W / Z) := by
    rw [← sum_measure_singleton, sum_image fun a _ b _ h ↦ hu h]
    simp only [hg]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (div_pos (exp_pos _) hZ).le, ← sum_div]
  rw [hF]
  refine Measure.ext_iff_singleton.2 fun y ↦ ?_
  rw [cond_apply_singleton]
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul]
  split_ifs with hy
  · obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    rw [sum_eq_single a (fun b _ hb ↦ by simp [hu.ne hb])
      (by simp), Measure.dirac_apply_of_mem rfl, mul_one, hμF, hg,
      ← ENNReal.ofReal_inv_of_pos (div_pos hW hZ),
      ← ENNReal.ofReal_mul (inv_nonneg.2 (div_pos hW hZ).le), inv_div, div_mul_div_cancel₀' hZ.ne']
  · refine (sum_eq_zero fun b _ ↦ ?_).symm
    have hb : u b ≠ y := fun h ↦ hy (mem_coe.2 (mem_image.2 ⟨b, mem_univ b, h⟩))
    simp [hb]

/-- **The rows of the Glauber dynamics of a Gibbs law**: from `x`, a uniform site `v` gets the
value `a` with probability proportional to `exp (-(β * U (Function.update x v a)))`. -/
theorem glauber_gibbs_apply [Fintype V] (U : (V → A) → ℝ) (β : ℝ) (x : V → A) :
    (gibbs U β).glauber x = (Fintype.card V : ℝ≥0∞)⁻¹ • ∑ v, ∑ a,
      ENNReal.ofReal (exp (-(β * U (Function.update x v a))) /
        ∑ b, exp (-(β * U (Function.update x v b)))) • Measure.dirac (Function.update x v a) := by
  rw [Measure.glauber_apply]
  congr 1
  refine sum_congr rfl fun v _ ↦ ?_
  have hx : x ∈ ({v}ᶜ : Set V).pi fun w ↦ {x w} := Set.mem_pi.2 fun w _ ↦ rfl
  split_ifs with h
  · exact absurd h (gibbs_pos_of_mem U β hx).ne'
  · exact cond_gibbs_pi_compl_singleton U β x v

end TauCeti
