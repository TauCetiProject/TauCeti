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
leaves the configuration unchanged. Setting unit `i` to a bit `b` changes the field at `j` by
`W j i` times the change of the spin at `i` (`Matrix.localField_update`). The update gives unit
`i` the bit `b` exactly when the field has the sign of `b`, or vanishes while the unit already
holds `b` (`Matrix.asyncUpdate_apply_self_eq_iff`), and it changes no other unit
(`Matrix.asyncUpdate_eq_update`).

For symmetric weights, flipping unit `i` changes the energy by `2 sᵢ hᵢ - 2 Wᵢᵢ`, where
`sᵢ` and `hᵢ` are the spin and local field before the flip
(`Matrix.IsSymm.hopfieldEnergy_bitFlip_sub`). The correction removes the self-coupling,
which contributes a constant to the energy. An update preserves the configuration when
`sᵢ hᵢ ≥ 0` (`Matrix.asyncUpdate_eq_self_iff`) and flips the bit at `i` when `sᵢ hᵢ < 0`
(`Matrix.asyncUpdate_eq_bitFlip_of_mul_localField_neg`).
Thus for symmetric weights with nonnegative self-coupling at the updated unit, every update
that changes the configuration strictly lowers the energy
(`Matrix.IsSymm.hopfieldEnergy_asyncUpdate_lt`), and no update raises it
(`Matrix.IsSymm.hopfieldEnergy_asyncUpdate_le`). If the weights and thresholds
are integers, then `sᵢ hᵢ` is an integer, so an update that changes the configuration lowers
the energy by at least `2` (`Matrix.IsSymm.hopfieldEnergy_asyncUpdate_add_two_le`).

A configuration is *stable* (`Matrix.IsStableState`) when no single-unit update changes it;
equivalently, at every unit the local field vanishes or has the sign of the spin
(`Matrix.isStableState_iff_forall_spin_mul_localField_nonneg`). For symmetric weights with
nonnegative diagonal, a configuration of least energy is stable
(`Matrix.IsSymm.isStableState_of_forall_hopfieldEnergy_le`), so a stable configuration exists
(`Matrix.IsSymm.exists_isStableState`).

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
* M. Cipollina's NeuralNetworks has the same stability predicate (`isFixedPoint`) for this tie
  rule.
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

/-- Setting unit `i` to the bit `b` changes the local field at `j` by the coupling `W j i` times
the change of the spin at `i`. -/
theorem localField_update (x : ι → Bool) (i : ι) (b : Bool) (j : ι) :
    W.localField θ (Function.update x i b) j =
      W.localField θ x j + W j i * (boolSign b - spin x i) := by
  have h : spin (Function.update x i b) = spin x + Pi.single i (boolSign b - spin x i) := by
    funext k
    rcases eq_or_ne k i with rfl | hk
    · simp [spin_eq_boolSign]
    · simp [spin_eq_boolSign, hk]
  simp [localField_def, h, mulVec_add]
  ring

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

/-- An update sets unit `i` to the bit `b` exactly when the local field is nonzero with the sign
of `b`, or vanishes while the unit already holds `b`. -/
theorem asyncUpdate_apply_self_eq_iff (i : ι) (x : ι → Bool) (b : Bool) :
    W.asyncUpdate θ i x i = b ↔
      0 < boolSign b * W.localField θ x i ∨ W.localField θ x i = 0 ∧ x i = b := by
  rw [asyncUpdate_apply_self]
  cases b <;> cases x i <;> simp only [boolSign_true, boolSign_false] <;> grind

/-- A single-unit update preserves every other bit. -/
@[simp]
theorem asyncUpdate_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) :
    W.asyncUpdate θ i x j = x j := by
  simp [asyncUpdate_def, ite_apply, h]

/-- A configuration is stable when no single-unit update changes it. -/
def IsStableState (x : ι → Bool) : Prop :=
  ∀ i, W.asyncUpdate θ i x = x

theorem isStableState_def (x : ι → Bool) :
    W.IsStableState θ x ↔ ∀ i, W.asyncUpdate θ i x = x :=
  Iff.rfl

/-- A configuration is stable exactly when, at every unit, the local field vanishes or has the
sign of the spin. -/
theorem isStableState_iff_forall_spin_mul_localField_nonneg (x : ι → Bool) :
    W.IsStableState θ x ↔ ∀ i, 0 ≤ spin x i * W.localField θ x i := by
  simp only [isStableState_def, asyncUpdate_eq_self_iff]

/-- A single-unit update at `i` changes at most the bit at `i`. -/
theorem asyncUpdate_eq_update (i : ι) (x : ι → Bool) :
    W.asyncUpdate θ i x = Function.update x i (W.asyncUpdate θ i x i) :=
  Function.eq_update_iff.2 ⟨rfl, fun _ hj ↦ W.asyncUpdate_apply_of_ne θ hj x⟩

end

/-- With integer weights and thresholds, the spin of a unit times its local field is an
integer. -/
private theorem exists_spin_mul_localField_eq_intCast (W : Matrix ι ι ℤ) (θ : ι → ℤ)
    (x : ι → Bool) (i : ι) :
    ∃ n : ℤ, spin x i * (W.map ((↑) : ℤ → ℝ)).localField (fun j ↦ (θ j : ℝ)) x i = n := by
  have hs (j : ι) : spin x j = ((if x j then -1 else 1 : ℤ) : ℝ) := by
    rw [spin_def]
    split <;> simp
  refine ⟨(if x i then -1 else 1) *
    (∑ j, W i j * (if x j then -1 else 1) + θ i), ?_⟩
  simp only [localField_def, mulVec, dotProduct, map_apply, hs]
  norm_cast

variable [DecidableEq ι] {W : Matrix ι ι ℝ}

/-- A stable configuration is fixed by every single-unit update. -/
theorem IsStableState.asyncUpdate_eq {θ : ι → ℝ} {x : ι → Bool} (hx : W.IsStableState θ x)
    (i : ι) : W.asyncUpdate θ i x = x :=
  hx i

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

/-- For symmetric weights with nonnegative self-coupling at `i`, updating `i` never raises
the energy. -/
theorem IsSymm.hopfieldEnergy_asyncUpdate_le (hW : W.IsSymm) (θ : ι → ℝ)
    (i : ι) (hdiag : 0 ≤ W i i) (x : ι → Bool) :
    W.hopfieldEnergy θ (W.asyncUpdate θ i x) ≤ W.hopfieldEnergy θ x := by
  by_cases hx : W.asyncUpdate θ i x = x
  · rw [hx]
  · exact (hW.hopfieldEnergy_asyncUpdate_lt θ i hdiag x hx).le

/-- For symmetric weights with nonnegative diagonal, a configuration of least energy is
stable. -/
theorem IsSymm.isStableState_of_forall_hopfieldEnergy_le (hW : W.IsSymm) (θ : ι → ℝ)
    (hdiag : ∀ i, 0 ≤ W i i) {x : ι → Bool}
    (hx : ∀ y, W.hopfieldEnergy θ x ≤ W.hopfieldEnergy θ y) : W.IsStableState θ x := fun i ↦
  of_not_not fun h ↦ (hx _).not_gt (hW.hopfieldEnergy_asyncUpdate_lt θ i (hdiag i) x h)

/-- For symmetric weights with nonnegative diagonal, a stable configuration exists. -/
theorem IsSymm.exists_isStableState (hW : W.IsSymm) (θ : ι → ℝ) (hdiag : ∀ i, 0 ≤ W i i) :
    ∃ x, W.IsStableState θ x :=
  (Finite.exists_min (W.hopfieldEnergy θ)).imp fun _ ↦
    hW.isStableState_of_forall_hopfieldEnergy_le θ hdiag

/-- With integer weights and thresholds, symmetric weights and a nonnegative self-coupling at
`i`, an update of unit `i` that changes the configuration lowers the energy by at least `2`. -/
theorem IsSymm.hopfieldEnergy_asyncUpdate_add_two_le {W : Matrix ι ι ℤ} (hW : W.IsSymm)
    (θ : ι → ℤ) (i : ι) (hdiag : 0 ≤ W i i) (x : ι → Bool)
    (hx : (W.map ((↑) : ℤ → ℝ)).asyncUpdate (fun j ↦ (θ j : ℝ)) i x ≠ x) :
    (W.map ((↑) : ℤ → ℝ)).hopfieldEnergy (fun j ↦ (θ j : ℝ))
        ((W.map ((↑) : ℤ → ℝ)).asyncUpdate (fun j ↦ (θ j : ℝ)) i x) + 2 ≤
      (W.map ((↑) : ℤ → ℝ)).hopfieldEnergy (fun j ↦ (θ j : ℝ)) x := by
  have hneg := lt_of_not_ge (mt (asyncUpdate_eq_self_iff _ _ i x).mpr hx)
  have hflip := (hW.map ((↑) : ℤ → ℝ)).hopfieldEnergy_bitFlip_sub (fun j ↦ (θ j : ℝ)) i x
  rw [asyncUpdate_eq_bitFlip_of_mul_localField_neg _ _ i x hneg]
  obtain ⟨n, hn⟩ := exists_spin_mul_localField_eq_intCast W θ x i
  rw [hn] at hneg
  have hn1 : (n : ℝ) ≤ -1 := Int.cast_le_neg_one_of_neg (Int.cast_lt_zero.mp hneg)
  have hdiag' : (0 : ℝ) ≤ W i i := by exact_mod_cast hdiag
  rw [mul_assoc, hn, map_apply] at hflip
  linarith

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
