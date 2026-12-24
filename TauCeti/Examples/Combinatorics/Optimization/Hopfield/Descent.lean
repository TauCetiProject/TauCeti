/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.Hopfield.Energy

/-!
# Examples: the tie rule and integer weights in Hopfield energy descent

For symmetric weights `W` with nonnegative self-couplings, every single-unit update that changes
a configuration strictly lowers the Hopfield energy
(`Matrix.IsSymm.hopfieldEnergy_asyncUpdate_lt`). This file checks two features of that theorem.
Recall that the spin of a unit is `1` when its bit is `false` and `-1` when it is `true`.

* *The tie rule.* `Matrix.asyncUpdate` keeps the state of a unit whose local field vanishes.
  The other common rule sends a vanishing field to spin `1`, so a unit is set to `true` exactly
  when its field is negative. For one unit with zero weight and zero threshold, the field is
  always `0` and the energy is always `0`. The update of Tau Ceti changes nothing, but the other
  rule flips spin `-1` to spin `1` without lowering the energy, so descent fails for it
  (`not_forall_hopfieldEnergy_update_decide_lt`).
* *Integer weights.* If the weights and thresholds are integers, then the spin times the field
  of a unit is an integer, so an update that changes a configuration, which happens exactly
  when that product is negative, lowers the energy by at least `2`
  (`hopfieldEnergy_asyncUpdate_add_two_le`). The energy change of such an update is
  `2 sᵢ hᵢ - 2 Wᵢᵢ` (`Matrix.IsSymm.hopfieldEnergy_bitFlip_sub`). For every number of units,
  this gives the outcome of an exhaustive search over networks with small integer weights and
  thresholds.

## References

* D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
  University Press, 2003, §42.2, eq. (42.2), for the rule sending a vanishing field to `1`.
-/

public section

open Matrix TauCeti

namespace TauCeti.Examples.HopfieldDescent

/-! ### The tie rule -/

-- With zero weights and thresholds every local field vanishes, so no single-unit update
-- changes a configuration.
example {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → Bool) :
    asyncUpdate 0 0 i x = x := by
  simp

/-- Energy descent fails for the tie rule that sends a vanishing field to spin `1`, which sets a
unit to `true` exactly when its field is negative, even for symmetric weights with nonnegative
self-couplings. The witness is one unit with zero weight and zero threshold in the state with
spin `-1`: the rule flips it, while the energy stays `0`. -/
theorem not_forall_hopfieldEnergy_update_decide_lt :
    ¬ ∀ (W : Matrix (Fin 1) (Fin 1) ℝ) (θ : Fin 1 → ℝ) (i : Fin 1) (x : Fin 1 → Bool),
      W.IsSymm → (∀ j, 0 ≤ W j j) →
        Function.update x i (decide (W.localField θ x i < 0)) ≠ x →
          W.hopfieldEnergy θ (Function.update x i (decide (W.localField θ x i < 0))) <
            W.hopfieldEnergy θ x := by
  intro h
  have hlt := h 0 0 0 ![true] isSymm_zero (fun _ ↦ le_rfl) <| by
    intro hx
    simpa using congrFun hx 0
  simp at hlt

/-! ### Integer weights -/

variable {ι : Type*} [Fintype ι]

/-- With integer weights and thresholds, the spin of a unit times its local field is an
integer. -/
theorem exists_spin_mul_localField_eq_intCast (W : Matrix ι ι ℤ) (θ : ι → ℤ)
    (x : ι → Bool) (i : ι) :
    ∃ n : ℤ, spin x i * (W.map ((↑) : ℤ → ℝ)).localField (fun j ↦ (θ j : ℝ)) x i = n := by
  have hs (j : ι) : spin x j = ((if x j then -1 else 1 : ℤ) : ℝ) := by
    rw [spin_def]
    split <;> simp
  refine ⟨(if x i then -1 else 1) *
    (∑ j, W i j * (if x j then -1 else 1) + θ i), ?_⟩
  simp only [localField_def, mulVec, dotProduct, map_apply, hs]
  norm_cast

variable [DecidableEq ι]

/-- With integer weights and thresholds, symmetric weights and a nonnegative self-coupling at
`i`, an update of unit `i` that changes the configuration lowers the energy by at least `2`. -/
theorem hopfieldEnergy_asyncUpdate_add_two_le {W : Matrix ι ι ℤ} (hW : W.IsSymm) (θ : ι → ℤ)
    (i : ι) (hdiag : 0 ≤ W i i) (x : ι → Bool)
    (hx : (W.map ((↑) : ℤ → ℝ)).asyncUpdate (fun j ↦ (θ j : ℝ)) i x ≠ x) :
    (W.map ((↑) : ℤ → ℝ)).hopfieldEnergy (fun j ↦ (θ j : ℝ))
        ((W.map ((↑) : ℤ → ℝ)).asyncUpdate (fun j ↦ (θ j : ℝ)) i x) + 2 ≤
      (W.map ((↑) : ℤ → ℝ)).hopfieldEnergy (fun j ↦ (θ j : ℝ)) x := by
  have hneg := lt_of_not_ge (mt (asyncUpdate_eq_self_iff _ _ i x).mpr hx)
  have hflip := (hW.map ((↑) : ℤ → ℝ)).hopfieldEnergy_bitFlip_sub (fun j ↦ (θ j : ℝ)) i x
  rw [asyncUpdate_eq_bitFlip_of_mul_localField_neg _ _ i x hneg]
  obtain ⟨n, hn⟩ := exists_spin_mul_localField_eq_intCast W θ x i
  rw [hn] at hneg
  have hn1 : (n : ℝ) ≤ -1 := by
    have : n < 0 := by exact_mod_cast hneg
    exact_mod_cast (by omega : n ≤ -1)
  have hdiag' : (0 : ℝ) ≤ W i i := by exact_mod_cast hdiag
  rw [mul_assoc, hn, map_apply] at hflip
  linarith

end TauCeti.Examples.HopfieldDescent
