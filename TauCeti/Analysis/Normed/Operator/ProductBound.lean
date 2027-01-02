/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Norm bounds for powers and products of operators

An operator with `‖S‖ ≤ c` satisfies `‖S ^ n‖ ≤ c ^ n` for every `n`, also on the trivial space,
where Mathlib's `norm_pow_le` does not apply (`ContinuousLinearMap.norm_pow_le_pow`).

Let `D i`, `i ∈ ι`, be operators, and let each operator in a list `Ks` commute with every `D i` and
satisfy `‖K w‖ ≤ c b` whenever `‖D i w‖ ≤ b` for all `i ∈ s`. Then `‖Ks.prod u‖ ≤ c ^ n B`, where
`n` is the length of `Ks` and `B` bounds every product of `n` operators `D i` with `i ∈ s` at `u`
(`ContinuousLinearMap.norm_list_prod_apply_le`). For instance, operators controlled by first
differences have products controlled by mixed differences.
-/

public section

namespace ContinuousLinearMap

variable {E : Type*} [SeminormedAddCommGroup E]

/-- An operator with `‖S‖ ≤ c` satisfies `‖S ^ n‖ ≤ c ^ n` for every `n`, also on the trivial space,
where Mathlib's `norm_pow_le` does not apply. -/
theorem norm_pow_le_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    {S : E →L[𝕜] E} {c : ℝ} (hS : ‖S‖ ≤ c) (n : ℕ) : ‖S ^ n‖ ≤ c ^ n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · rw [pow_zero, pow_zero, one_def]
    exact norm_id_le
  · exact (norm_pow_le' S hn).trans (pow_le_pow_left₀ (norm_nonneg S) hS n)

/-- **Products of operators controlled by a commuting family.** If each operator `K` in the list
`Ks` commutes with every `D i` and satisfies `‖K w‖ ≤ c b` whenever `‖D i w‖ ≤ b` for all `i ∈ s`,
then `‖Ks.prod u‖ ≤ c ^ n B`, where `n` is the length of `Ks` and `B` bounds `‖(D i₁ ⋯ D iₙ) u‖`
for all `i₁, …, iₙ ∈ s`. -/
theorem norm_list_prod_apply_le {R ι : Type*} [Semiring R] [Module R E] {D : ι → E →L[R] E}
    {s : Set ι} {c : ℝ} {Ks : List (E →L[R] E)} (hcomm : ∀ K ∈ Ks, ∀ i, Commute K (D i))
    (hKs : ∀ K ∈ Ks, ∀ (w : E) (b : ℝ), (∀ i ∈ s, ‖D i w‖ ≤ b) → ‖K w‖ ≤ c * b) {u : E} {B : ℝ}
    (hB : ∀ l : List ι, l.length = Ks.length → (∀ i ∈ l, i ∈ s) → ‖(l.map D).prod u‖ ≤ B) :
    ‖Ks.prod u‖ ≤ c ^ Ks.length * B := by
  induction Ks generalizing u with
  | nil => simpa using hB [] rfl (by simp)
  | cons K Ks ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hcomm hKs
    rw [List.prod_cons, mul_apply_eq_comp, List.length_cons, pow_succ', mul_assoc]
    refine hKs.1 _ _ fun i hi ↦ ?_
    rw [← mul_apply_eq_comp, ← (Commute.list_prod_left _ _ fun K hK ↦ hcomm.2 K hK i).eq,
      mul_apply_eq_comp]
    refine ih hcomm.2 hKs.2 fun l hl hls ↦ ?_
    have := hB (l ++ [i]) (by simp [hl]) (by
      simpa [or_imp, forall_and] using ⟨hls, hi⟩)
    simpa using this

end ContinuousLinearMap
