/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-!
# Height induction for a Cartan matrix of finite type

Let `M` be a Cartan matrix of finite type with rows and columns indexed by `ι`, and let
`β : ι →₀ ℤ` have a positive coefficient. Then for some `i` both the coefficient `β i` and the sum
`∑ j, β j * M i j` are positive. For such an `i`, subtracting a positive multiple of
`Finsupp.single i 1` from `β` lowers the sum of the positive coefficients. So a statement about all
`β : ι →₀ ℤ` can be proved by induction, starting from the `β ≤ 0`.

If `M i j = ⟨αⱼ, hᵢ⟩` for the simple roots `αⱼ` and the simple coroots `hᵢ` of a root system, then
`β` stands for the element `∑ j, β j αⱼ` of the root lattice, and `∑ j, β j * M i j` is its pairing
with `hᵢ`. If `β` has no negative coefficient, the sum of the positive coefficients is its height.

## Main results

* `Matrix.IsFiniteCartan.exists_pos_and_pos_linearCombination`: the positive pairing.
* `Matrix.IsFiniteCartan.height_induction`: the induction principle.
-/

public section

namespace Matrix.IsFiniteCartan

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}

/-- For a Cartan matrix `M` of finite type and `β` with a positive coefficient, the coefficient
`β i` and the sum `∑ j, β j * M i j` are both positive for some `i`. -/
theorem exists_pos_and_pos_linearCombination (hM : M.IsFiniteCartan) {β : ι →₀ ℤ}
    (hβ : ¬ β ≤ 0) : ∃ i, 0 < β i ∧ 0 < Finsupp.linearCombination ℤ (M i) β := by
  -- the positive part of `β`
  let x : ι → ℤ := fun j => max (β j) 0
  have hx : x ≠ 0 := fun h => hβ fun j => max_eq_right_iff.1 (congrFun h j)
  obtain ⟨i, hi⟩ := hM.exists_mul_mulVec_pos hx
  have hi0 : 0 < β i := by
    by_contra! h
    simp [x, max_eq_right h] at hi
  refine ⟨i, hi0, (pos_of_mul_pos_right hi (le_max_right _ _)).trans_le ?_⟩
  -- the negative part of `β` only adds to the pairing with the `i`-th row
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), Matrix.mulVec_eq_sum,
    Finset.sum_apply]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Pi.smul_apply, op_smul_eq_mul, transpose_apply, smul_eq_mul, mul_comm (β j)]
  rcases eq_or_ne i j with rfl | hij
  · exact (congrArg _ (max_eq_left hi0.le)).le
  · exact mul_le_mul_of_nonpos_left (le_max_left _ _) (hM.offDiag_nonpos i j hij)

/-- **Height induction for a Cartan matrix of finite type.** To prove `P β` for all `β : ι →₀ ℤ`, it
is enough to prove it for `β ≤ 0`, and for `β` with `β i > 0` and `∑ j, β j * M i j > 0` when it is
known for all `β - c • Finsupp.single i 1` with `c > 0`. -/
@[elab_as_elim]
theorem height_induction (hM : M.IsFiniteCartan) {P : (ι →₀ ℤ) → Prop}
    (hnonpos : ∀ β ≤ 0, P β)
    (hstep : ∀ β i, 0 < β i → 0 < Finsupp.linearCombination ℤ (M i) β →
      (∀ c : ℤ, 0 < c → P (β - c • Finsupp.single i 1)) → P β) (β : ι →₀ ℤ) : P β := by
  induction hn : ∑ j, (β j).toNat using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  by_cases hβ : β ≤ 0
  · exact hnonpos β hβ
  obtain ⟨i, hi0, hi⟩ := hM.exists_pos_and_pos_linearCombination hβ
  refine hstep β i hi0 hi fun c hc => ih _ ?_ _ rfl
  rw [← hn]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · simp only [sub_apply, smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      lia
    · simp [Finsupp.single_eq_of_ne' hij]
  · simp only [sub_apply, smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    lia

end Matrix.IsFiniteCartan
