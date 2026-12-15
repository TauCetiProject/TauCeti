/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Logic.Function.Extend

/-!
# Extension by zero as an isometry of sequence spaces

An injection of index types embeds one ℓᵖ space into the other by filling the unused
coordinates with zero. This permits finite coordinate spaces to be used as subspaces
of a fixed infinite sequence space. The exponent may be infinity, and the index types
may be empty or belong to different universes.
-/

public noncomputable section

open scoped ENNReal

namespace lp

variable {α β E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- Extension by zero along an injection preserves the ℓᵖ norm, at every exponent. -/
theorem norm_extend_zero (x : lp (fun _ : α ↦ E) p) (e : α ↪ β) :
    ‖(⟨Function.extend e x 0, (lp.memℓp x).extend_zero⟩ : lp (fun _ : β ↦ E) p)‖ = ‖x‖ := by
  classical
  let y : lp (fun _ : β ↦ E) p := ⟨Function.extend e x 0, (lp.memℓp x).extend_zero⟩
  have hnorm : ‖y‖ = ‖x‖ := by
    apply le_antisymm ?_ (lp.norm_le_of_forall_eq_comp e.injective fun i ↦ by
      exact (e.injective.extend_apply _ _ i).symm)
    rcases isEmpty_or_nonempty α with hα | hα
    · have hy : y = 0 := by
        ext j
        exact Function.extend_apply' _ _ _ (by simp)
      simp [hy, Subsingleton.elim x 0]
    · apply lp.norm_le_of_forall_eq_indicator_comp
        (s := Set.range e) (g := Function.invFun e)
        (fun j hj k hk heq ↦ by
          rw [← Function.invFun_eq (Set.mem_range.1 hj),
            ← Function.invFun_eq (Set.mem_range.1 hk), heq])
      intro j
      by_cases hj : j ∈ Set.range e
      · simp [y, hj, Function.extend_apply_of_mem_range e x 0 hj]
      · simp [y, hj, Function.extend_apply' _ _ _ hj]
  exact hnorm

end lp

namespace LinearIsometry

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 : Type*) [NormedField 𝕜]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] {α β : Type*}

/-- Extension by zero along an injection as a linear isometric embedding of ℓᵖ spaces. -/
def lpExtendByZero (e : α ↪ β) : lp (fun _ : α ↦ E) p →ₗᵢ[𝕜] lp (fun _ : β ↦ E) p where
  toFun x := ⟨Function.extend e x 0, (lp.memℓp x).extend_zero⟩
  map_add' x y := by
    ext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp only [lp.coeFn_add, Pi.add_apply, e.injective.extend_apply]
    · simp only [lp.coeFn_add, Pi.add_apply, Function.extend_apply' _ _ _ hj,
        Pi.zero_apply, add_zero]
  map_smul' c x := by
    ext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp only [lp.coeFn_smul, Pi.smul_apply, e.injective.extend_apply, RingHom.id_apply]
    · simp only [lp.coeFn_smul, Pi.smul_apply, Function.extend_apply' _ _ _ hj,
        Pi.zero_apply, smul_zero]
  norm_map' x := lp.norm_extend_zero x e

/-- Extension by zero retains the original coordinates. -/
@[simp] theorem lpExtendByZero_apply (e : α ↪ β) (x : lp (fun _ : α ↦ E) p) (i : α) :
    lpExtendByZero p 𝕜 E e x (e i) = x i := by
  exact e.injective.extend_apply _ _ i

/-- Every coordinate outside the range of the injection vanishes. -/
@[simp] theorem lpExtendByZero_apply_eq_zero (e : α ↪ β) (x : lp (fun _ : α ↦ E) p)
    {j : β} (hj : j ∉ Set.range e) : lpExtendByZero p 𝕜 E e x j = 0 := by
  exact Function.extend_apply' _ _ _ hj

end LinearIsometry
