/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauCeti.Combinatorics.Optimization.Hopfield.Energy
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Examples: energy descent in small Hopfield networks

For symmetric weights `W` with nonnegative self-couplings, every single-unit update that changes
a configuration strictly lowers the Hopfield energy
(`Matrix.IsSymm.hopfieldEnergy_asyncUpdate_lt`). Networks with one and two units compute the
energy and the update explicitly, and show that neither hypothesis can be dropped. Recall that
the spin of a unit is `1` when its bit is `false` and `-1` when it is `true`.

* *One unit.* With weight `w` and threshold `t` the energy is `-w / 2 - t s`, so it does not
  depend on the state when `t = 0`. The energy difference of a flip,
  `2 s (w s + t) - 2 w` (`Matrix.IsSymm.hopfieldEnergy_bitFlip_sub`), is `2 t s`.
* *Two ferromagnetically coupled units.* With off-diagonal weights `1`, zero diagonal and zero
  thresholds, the energy is `-s₀ s₁`: it is `-1` on the two aligned configurations and `1` on
  the two others.
  From spins `(1, -1)`, updating the first unit gives spins `(-1, -1)`, lowering the energy from
  `1` to `-1`, and no single-unit update changes spins `(-1, -1)`.
* *The diagonal sign is needed.* One unit with weight `-1` and zero threshold has field `-s`, so
  every update flips it, while the energy stays `1 / 2`.
* *Symmetry is needed.* Two units with `W 0 1 = 1`, `W 1 0 = -1`, zero diagonal and zero
  thresholds have energy `0` on every configuration. Yet the round-robin schedule that updates
  the second unit and then the first changes the configuration at every step, passing from spins
  `(1, 1)` through `(1, -1)`, `(-1, -1)` and `(-1, 1)` back to `(1, 1)`.

## References

* D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
  University Press, 2003, Chapter 42; the skew-symmetric network is the solution to
  Exercise 42.3.
-/

public section

open Matrix TauCeti

namespace TauCeti.Examples.HopfieldEnergy

/-! ### One unit -/

/-- With one unit of weight `w`, the energy is `-w / 2 - θ₀ s₀`. -/
theorem hopfieldEnergy_fin_one (w : ℝ) (θ : Fin 1 → ℝ) (x : Fin 1 → Bool) :
    hopfieldEnergy !![w] θ x = -w / 2 - θ 0 * spin x 0 := by
  simp [hopfieldEnergy_def, ising_def]
  linear_combination (-w / 2) * spin_sq x 0

/-- With one unit, flipping it changes the energy by `2 θ₀ s₀`, whatever its weight. -/
theorem hopfieldEnergy_bitFlip_sub_fin_one (w : ℝ) (θ : Fin 1 → ℝ) (x : Fin 1 → Bool) :
    hopfieldEnergy !![w] θ (bitFlip 0 x) - hopfieldEnergy !![w] θ x = 2 * θ 0 * spin x 0 := by
  rw [IsSymm.hopfieldEnergy_bitFlip_sub (isDiag_of_subsingleton _).isSymm]
  simp only [localField_def, mulVec, dotProduct, Fin.sum_univ_one, of_apply, cons_val',
    cons_val_fin_one]
  linear_combination 2 * w * spin_mul_spin x 0

/-- A single unit with weight `-1` and zero threshold is flipped by every update. -/
theorem asyncUpdate_neg_one_fin_one (x : Fin 1 → Bool) :
    asyncUpdate !![-1] 0 0 x = bitFlip 0 x :=
  asyncUpdate_eq_bitFlip_of_mul_localField_neg _ _ _ _ <| by
    simp [localField_def, mulVec, dotProduct]

/-- Energy descent fails for some one-unit network with symmetric weights when the self-coupling
may be negative, so `0 ≤ W i i` cannot be dropped from
`Matrix.IsSymm.hopfieldEnergy_asyncUpdate_lt`. The witness is the weight `-1` with zero
threshold: every update changes the configuration (`asyncUpdate_neg_one_fin_one`), while the
energy stays `1 / 2` (`hopfieldEnergy_fin_one`). -/
theorem not_forall_isSymm_hopfieldEnergy_asyncUpdate_lt :
    ¬ ∀ (W : Matrix (Fin 1) (Fin 1) ℝ) (θ : Fin 1 → ℝ) (i : Fin 1) (x : Fin 1 → Bool),
      W.IsSymm → W.asyncUpdate θ i x ≠ x →
        W.hopfieldEnergy θ (W.asyncUpdate θ i x) < W.hopfieldEnergy θ x := by
  intro h
  have hlt := h !![-1] 0 0 ![false] (isDiag_of_subsingleton _).isSymm <| by
    rw [asyncUpdate_neg_one_fin_one]
    exact fun hx ↦ by simpa using congrFun hx 0
  rw [hopfieldEnergy_fin_one, hopfieldEnergy_fin_one] at hlt
  simp at hlt

/-! ### Two ferromagnetically coupled units -/

/-- With off-diagonal weights `1`, zero diagonal and zero thresholds, the energy is `-s₀ s₁`. -/
theorem hopfieldEnergy_ferromagnetic (x : Fin 2 → Bool) :
    hopfieldEnergy !![0, 1; 1, 0] 0 x = -(spin x 0 * spin x 1) := by
  simp [hopfieldEnergy_def, ising_def, Fin.sum_univ_two]
  ring

/-- With off-diagonal weights `1`, zero diagonal and zero thresholds, the energy is `-1` on the
aligned configurations and `1` on the others. -/
theorem hopfieldEnergy_ferromagnetic_eq_ite (x : Fin 2 → Bool) :
    hopfieldEnergy !![0, 1; 1, 0] 0 x = if x 0 = x 1 then -1 else 1 := by
  rw [hopfieldEnergy_ferromagnetic, spin_def, spin_def]
  cases x 0 <;> cases x 1 <;> norm_num

/-- From spins `(1, -1)`, updating the first unit aligns it with the second. -/
theorem asyncUpdate_ferromagnetic_zero_false_true :
    asyncUpdate !![0, 1; 1, 0] 0 0 ![false, true] = ![true, true] := by
  funext j
  fin_cases j <;> simp [localField_def, mulVec, dotProduct, Fin.sum_univ_two, spin_def]

/-- No single-unit update changes the aligned configuration with spins `(-1, -1)`. -/
theorem asyncUpdate_ferromagnetic_true_true (i : Fin 2) :
    asyncUpdate !![0, 1; 1, 0] 0 i ![true, true] = ![true, true] := by
  rw [asyncUpdate_eq_self_iff]
  fin_cases i <;> norm_num [localField_def, mulVec, dotProduct, Fin.sum_univ_two, spin_def]

/-! ### Two skew-coupled units -/

/-- With the skew-symmetric weights `W 0 1 = 1`, `W 1 0 = -1` and zero thresholds, every
configuration has energy `0`. -/
theorem hopfieldEnergy_skew (x : Fin 2 → Bool) : hopfieldEnergy !![0, 1; -1, 0] 0 x = 0 := by
  simp [hopfieldEnergy_def, ising_def, Fin.sum_univ_two]
  ring

/-- With skew-symmetric weights, updating the second unit at spins `(1, 1)` flips it. -/
theorem asyncUpdate_skew_one_false_false :
    asyncUpdate !![0, 1; -1, 0] 0 1 ![false, false] = ![false, true] := by
  funext j
  fin_cases j <;> simp [localField_def, mulVec, dotProduct, Fin.sum_univ_two, spin_def]

/-- With skew-symmetric weights, updating the first unit at spins `(1, -1)` flips it. -/
theorem asyncUpdate_skew_zero_false_true :
    asyncUpdate !![0, 1; -1, 0] 0 0 ![false, true] = ![true, true] := by
  funext j
  fin_cases j <;> simp [localField_def, mulVec, dotProduct, Fin.sum_univ_two, spin_def]

/-- With skew-symmetric weights, updating the second unit at spins `(-1, -1)` flips it. -/
theorem asyncUpdate_skew_one_true_true :
    asyncUpdate !![0, 1; -1, 0] 0 1 ![true, true] = ![true, false] := by
  funext j
  fin_cases j <;> simp [localField_def, mulVec, dotProduct, Fin.sum_univ_two, spin_def]

/-- With skew-symmetric weights, updating the first unit at spins `(-1, 1)` flips it. -/
theorem asyncUpdate_skew_zero_true_false :
    asyncUpdate !![0, 1; -1, 0] 0 0 ![true, false] = ![false, false] := by
  funext j
  fin_cases j <;> simp [localField_def, mulVec, dotProduct, Fin.sum_univ_two, spin_def]

/-- With skew-symmetric weights, two rounds of updating the second unit and then the first
return spins `(1, 1)` to themselves. The intermediate configurations are given by the four
`asyncUpdate_skew_*` lemmas. -/
theorem isPeriodicPt_skew :
    Function.IsPeriodicPt
      (asyncUpdate !![0, 1; -1, 0] 0 0 ∘ asyncUpdate !![0, 1; -1, 0] 0 1) 2 ![false, false] := by
  simp [Function.IsPeriodicPt, Function.IsFixedPt, asyncUpdate_skew_one_false_false,
    asyncUpdate_skew_zero_false_true, asyncUpdate_skew_one_true_true,
    asyncUpdate_skew_zero_true_false]

/-- Energy descent fails for some two-unit network with nonnegative diagonal when the weights
need not be symmetric, so the symmetry of the weights cannot be dropped from
`Matrix.IsSymm.hopfieldEnergy_asyncUpdate_lt`. The witness is the skew-symmetric network with
zero diagonal and zero thresholds: updating the second unit at spins `(1, 1)` changes the
configuration (`asyncUpdate_skew_one_false_false`), while the energy stays `0`
(`hopfieldEnergy_skew`). -/
theorem not_forall_diag_nonneg_hopfieldEnergy_asyncUpdate_lt :
    ¬ ∀ (W : Matrix (Fin 2) (Fin 2) ℝ) (θ : Fin 2 → ℝ) (i : Fin 2) (x : Fin 2 → Bool),
      (∀ j, 0 ≤ W j j) → W.asyncUpdate θ i x ≠ x →
        W.hopfieldEnergy θ (W.asyncUpdate θ i x) < W.hopfieldEnergy θ x := by
  intro h
  have hlt := h !![0, 1; -1, 0] 0 1 ![false, false] (fun j ↦ by fin_cases j <;> simp) <| by
    rw [asyncUpdate_skew_one_false_false]
    decide
  rw [hopfieldEnergy_skew, hopfieldEnergy_skew] at hlt
  exact lt_irrefl 0 hlt

end TauCeti.Examples.HopfieldEnergy
