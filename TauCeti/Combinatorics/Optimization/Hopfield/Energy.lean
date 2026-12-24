/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Optimization.QuadraticBinary.Parity
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Energy descent in a binary Hopfield network

A configuration assigns a Boolean to each unit. Its spin is `1` for `false` and `-1` for
`true`, as in `TauCeti.spin`. The weights `W` and thresholds `θ` determine the local fields
(`Matrix.localField`) and an Ising energy (`Matrix.hopfieldEnergy`). The single-unit update
`Matrix.asyncUpdate` aligns the spin with its local field, keeping it when the field vanishes.
With zero weights the field equals the threshold (`Matrix.localField_zero`). If the thresholds
also vanish, the energy is zero (`Matrix.hopfieldEnergy_zero`) and every single-unit update
leaves the configuration unchanged.

For symmetric weights, flipping unit `i` changes the energy by `2 sᵢ hᵢ - 2 Wᵢᵢ`, where
`sᵢ` and `hᵢ` are the spin and local field before the flip
(`Matrix.IsSymm.hopfieldEnergy_bitFlip_sub`). The correction removes the self-coupling,
which contributes a constant to the energy. An update preserves the configuration when
`sᵢ hᵢ ≥ 0` (`Matrix.asyncUpdate_eq_self_iff`) and flips the bit at `i` when `sᵢ hᵢ < 0`
(`Matrix.asyncUpdate_eq_bitFlip_of_mul_localField_neg`).
Thus for symmetric weights with nonnegative self-coupling at the updated unit, every update
that changes the configuration strictly lowers the energy
(`Matrix.IsSymm.hopfieldEnergy_asyncUpdate_lt`).

On `n ≥ 3` units, a sequence of `m` such updates, each changing the configuration, satisfies
`m + 2 ≤ 2 ^ n` (`Matrix.IsSymm.add_two_le_two_pow_card_of_asyncUpdate_ne`). The energy is
orthogonal to the parity `∏ i, sᵢ`, which alternates along the sequence, so the strictly
decreasing energies forbid a visit to all `2 ^ n` configurations.

## References

* J. J. Hopfield, *Neural networks and physical systems with emergent collective computational
  abilities*, PNAS 79 (1982), 2554–2558, for the energy argument.
* The graph case with zero thresholds is `SimpleGraph.ising_update_true_sub_ising_update_false`
  in `TauCeti.Combinatorics.Optimization.QuadraticBinary.NeighborSum`.
* Earlier Lean results for zero diagonal include the energy difference in M. Cipollina,
  M. Karatarakis and F. Wiedijk, *Formalized Hopfield Networks and Boltzmann Machines*
  (HNBM, `energy_diff_formula`), strict descent at zero thresholds in M. Cipollina's
  NeuralNetworks (`energy_strict_decrease`) and strict descent with subtracted thresholds
  in B. Cassie's hopfield-lean (`energy_strict_descent`).
-/

noncomputable section

public section

open TauCeti

namespace Matrix

variable {ι : Type*} [Fintype ι]

section

variable (W : Matrix ι ι ℝ) (θ : ι → ℝ)

/-- The local field at a unit includes its self-coupling and adds its threshold. -/
def localField (x : ι → Bool) (i : ι) : ℝ :=
  (W *ᵥ spin x) i + θ i

theorem localField_def (x : ι → Bool) (i : ι) :
    W.localField θ x i = (W *ᵥ spin x) i + θ i :=
  (rfl)

/-- With zero weights, the local field at each unit equals its threshold. -/
@[simp]
theorem localField_zero (x : ι → Bool) (i : ι) : localField 0 θ x i = θ i := by
  simp [localField_def]

/-- The Hopfield energy counts ordered pairs with a factor of `-1/2` and subtracts the
thresholds paired with the spins. -/
def hopfieldEnergy (x : ι → Bool) : ℝ :=
  ising (-(1 / 2 : ℝ) • W) (-θ) x

theorem hopfieldEnergy_def (x : ι → Bool) :
    W.hopfieldEnergy θ x = ising (-(1 / 2 : ℝ) • W) (-θ) x :=
  (rfl)

/-- With zero weights and thresholds, every configuration has zero energy. -/
@[simp]
theorem hopfieldEnergy_zero (x : ι → Bool) : hopfieldEnergy 0 0 x = 0 := by
  simp [hopfieldEnergy_def]

variable [DecidableEq ι]

/-- Update unit `i` by flipping it exactly when its spin opposes its local field. -/
def asyncUpdate (i : ι) (x : ι → Bool) : ι → Bool :=
  if spin x i * W.localField θ x i < 0 then bitFlip i x else x

theorem asyncUpdate_def (i : ι) (x : ι → Bool) :
    W.asyncUpdate θ i x = if spin x i * W.localField θ x i < 0 then bitFlip i x else x :=
  (rfl)

/-- An update leaves the configuration unchanged exactly when the local field vanishes
or has the same sign as the spin. -/
@[simp]
theorem asyncUpdate_eq_self_iff (i : ι) (x : ι → Bool) :
    W.asyncUpdate θ i x = x ↔ 0 ≤ spin x i * W.localField θ x i := by
  rw [asyncUpdate_def, Ne.ite_eq_right_iff, not_lt]
  rw [bitFlip_apply, Function.update_ne_self_iff]
  exact (x i).not_ne_self

/-- An update flips bit `i` when the spin and local field have opposite signs. -/
theorem asyncUpdate_eq_bitFlip_of_mul_localField_neg (i : ι) (x : ι → Bool)
    (h : spin x i * W.localField θ x i < 0) : W.asyncUpdate θ i x = bitFlip i x := by
  rw [asyncUpdate_def, ite_eq_left h]

/-- A positive field sets the bit to `false`, a negative field to `true`, and a tie keeps it. -/
@[simp]
theorem asyncUpdate_apply_self (i : ι) (x : ι → Bool) :
    W.asyncUpdate θ i x i =
      if 0 < W.localField θ x i then false else if W.localField θ x i < 0 then true else x i := by
  rw [asyncUpdate_def, ite_apply, bitFlip_apply_self, spin_def]
  cases x i <;> grind

/-- A single-unit update preserves every other bit. -/
@[simp]
theorem asyncUpdate_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) :
    W.asyncUpdate θ i x j = x j := by
  simp [asyncUpdate_def, ite_apply, h]

end

variable [DecidableEq ι] {W : Matrix ι ι ℝ}

/-- For symmetric weights, the energy difference for a flip uses the field before the flip,
with the contribution of the diagonal removed. -/
theorem IsSymm.hopfieldEnergy_bitFlip_sub (hW : W.IsSymm) (θ : ι → ℝ)
    (i : ι) (x : ι → Bool) :
    W.hopfieldEnergy θ (bitFlip i x) - W.hopfieldEnergy θ x =
      2 * spin x i * W.localField θ x i - 2 * W i i := by
  simp only [hopfieldEnergy_def, TauCeti.ising_eq_dotProduct_mulVec_add_dotProduct, smul_mulVec,
    dotProduct_smul, smul_eq_mul, spin_bitFlip_eq_sub_single, localField_def]
  rw [hW.sub_dotProduct_mulVec_sub, hW.dotProduct_mulVec_comm (x := spin x) (y := Pi.single i _)]
  simp only [dotProduct_sub, single_dotProduct, mulVec_apply, dotProduct_single, row_apply,
    Pi.neg_apply]
  linear_combination -2 * W i i * spin_sq x i

/-- For symmetric weights with nonnegative self-coupling at `i`, updating `i` strictly
lowers the energy whenever the configuration changes. -/
theorem IsSymm.hopfieldEnergy_asyncUpdate_lt (hW : W.IsSymm) (θ : ι → ℝ)
    (i : ι) (hdiag : 0 ≤ W i i) (x : ι → Bool) (hx : W.asyncUpdate θ i x ≠ x) :
    W.hopfieldEnergy θ (W.asyncUpdate θ i x) < W.hopfieldEnergy θ x := by
  have h := lt_of_not_ge (mt (W.asyncUpdate_eq_self_iff θ i x).mpr hx)
  rw [W.asyncUpdate_eq_bitFlip_of_mul_localField_neg θ i x h, ← sub_neg,
    hW.hopfieldEnergy_bitFlip_sub θ, sub_neg, mul_assoc]
  exact mul_lt_mul_of_pos_left (h.trans_le hdiag) zero_lt_two

/-- For symmetric weights on at least three units, a sequence `y 0, …, y m` of single-unit
updates that each change the configuration, all at units with nonnegative self-coupling,
satisfies `m + 2 ≤ 2 ^ card ι`: it does not pass through every configuration. -/
theorem IsSymm.add_two_le_two_pow_card_of_asyncUpdate_ne (hW : W.IsSymm) (θ : ι → ℝ)
    (hι : 2 < Fintype.card ι) {u : ℕ → ι} {y : ℕ → ι → Bool} {m : ℕ}
    (hdiag : ∀ k < m, 0 ≤ W (u k) (u k)) (hy : ∀ k < m, y (k + 1) = W.asyncUpdate θ (u k) (y k))
    (hne : ∀ k < m, y (k + 1) ≠ y k) : m + 2 ≤ 2 ^ Fintype.card ι := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hch (k : ℕ) (hk : k < m) : W.asyncUpdate θ (u k) (y k) ≠ y k := by
    rw [← hy k hk]
    exact hne k hk
  refine add_two_le_two_pow_card_of_bitFlip (E := W.hopfieldEnergy θ) (y := y)
    (by simpa only [hopfieldEnergy_def] using sum_prod_spin_mul_ising_eq_zero hι _ _)
    (fun k hk ↦ ⟨u k, ?_⟩) fun k hk ↦ ?_
  · rw [hy k hk, W.asyncUpdate_eq_bitFlip_of_mul_localField_neg θ _ _
      (lt_of_not_ge (mt (W.asyncUpdate_eq_self_iff θ (u k) (y k)).mpr (hch k hk)))]
  · rw [hy k hk]
    exact hW.hopfieldEnergy_asyncUpdate_lt θ _ (hdiag k hk) _ (hch k hk)

end Matrix
