/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Frame.Plucker
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Heights for a family of additive groups

A set of vectors can fail to be closed under addition but still be
additive on each of a family of subspaces. Use only the frames contained
in the set. Suppose all frame Plücker norms at one transformation are at least one.
Then a single frame has norm at most twice the norm of any other frame after
each linear transformation.

## References

The choice of heights controls the lengths of vectors that commute with all short vectors.
This is an auxiliary step for the nondivergence argument in N. A. Shah's thesis,
Theorem 1.12, pp. 8–9, and S. G. Dani and G. A. Margulis (1993), Theorem 6.1.
-/

public section

open Set Module Submodule

namespace TauCeti.LocalLattice

open TauCeti (plucker norm_plucker_singleton_le norm_plucker_cons_le)

variable {ι : Type*} {D : Set (ι → ℝ)}
  {W : Submodule ℝ (ι → ℝ)} {x : ι → ℝ}

variable [Fintype ι] [LinearOrder ι] {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}

/-- A height function for the subspace. Its values come from a single
frame. They are at most `C` times the values from any other frame. -/
structure IsHeight (C : ℝ) (D : Set (ι → ℝ)) (W : Submodule ℝ (ι → ℝ))
    (F : ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) → ℝ) : Prop where
  /-- One frame represents the height at every transformation. -/
  exists_frame : ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsFrame D W v ∧ ∀ T, F T = ‖plucker (T ∘ v)‖
  /-- Comparison with every other frame. -/
  le_mul : ∀ {n : ℕ} (w : Fin n → ι → ℝ), IsFrame D W w → ∀ T, F T ≤ C * ‖plucker (T ∘ w)‖

/-- A lower bound on all determinants at one transformation gives a height. -/
theorem exists_height (hW : ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsFrame D W v)
    (h : ∀ {n : ℕ} (w : Fin n → ι → ℝ), IsFrame D W w → 1 ≤ ‖plucker (T ∘ w)‖) :
    ∃ F, IsHeight 2 D W F := by
  classical
  let P (m : ℕ) := ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsFrame D W v ∧ ‖plucker (T ∘ v)‖ ≤ m
  have hex : ∃ m, P m := by
    obtain ⟨k, v, hv⟩ := hW
    obtain ⟨m, hm⟩ := exists_nat_gt ‖plucker (T ∘ v)‖
    exact ⟨m, k, v, hv, hm.le⟩
  obtain ⟨k, v, hv, he⟩ := Nat.find_spec hex
  refine ⟨fun U ↦ ‖plucker (U ∘ v)‖, ⟨k, v, hv, fun _ ↦ rfl⟩, ?_⟩
  intro n w hw
  apply hv.le_mul hw (zero_lt_one.trans_le (h v hv))
  have hb : P ⌈‖plucker (T ∘ w)‖⌉₊ := ⟨n, w, hw, Nat.le_ceil _⟩
  have hmin := Nat.find_min' hex hb
  apply he.trans
  apply (Nat.cast_le.mpr hmin).trans
  linarith [Nat.ceil_lt_add_one (norm_nonneg (plucker (T ∘ w))), h w hw]

variable {C : ℝ} {F F' : ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) → ℝ}

/-- The height at `T` is at most `C * ‖T x‖` for each nonzero generator `x` in `D`. -/
theorem IsHeight.span_singleton_le (h : IsHeight C D (ℝ ∙ x) F) (hC : 0 ≤ C)
    (hx : x ∈ D) (hne : x ≠ 0) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    F T ≤ C * ‖T x‖ := by
  exact (h.le_mul _ (.singleton hx hne) T).trans
    (mul_le_mul_of_nonneg_left (norm_plucker_singleton_le _) hC)

/-- Adjoining a new vector gives a height bound in the larger subspace. -/
theorem IsHeight.sup_span_singleton_le (hF : IsHeight C D W F)
    (hF' : IsHeight C D (W ⊔ ℝ ∙ x) F') (hC : 0 ≤ C)
    (hx : x ∈ D) (hne : ¬ℝ ∙ x ≤ W) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    F' T ≤ C * ((Fintype.card ι + 1 : ℝ) * (‖T x‖ * F T)) := by
  obtain ⟨k, v, hv, he⟩ := hF.exists_frame
  apply (hF'.le_mul _ (hv.cons hx hne) T).trans
  rw [Fin.comp_cons, he]
  apply mul_le_mul_of_nonneg_left _ hC
  apply (norm_plucker_cons_le _ _).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hv.le_card 1)
    (by positivity)

end TauCeti.LocalLattice
