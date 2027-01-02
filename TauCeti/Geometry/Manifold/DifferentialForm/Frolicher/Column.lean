/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType.Vanishing

/-!
# The column filtration on smooth complex-valued forms

The Hodge filtration keeps the summands of holomorphic degree at least the filtration
index. We describe it by vanishing of the complementary projections, so that its terms
are submodules of forms in the original total degree. Projection to the first remaining
type turns the exterior derivative into the Dolbeault differential.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, IV, (11.3)–(11.5).
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open Submodule Module

namespace TauCeti.Frolicher

open SmoothAlmostComplexStructure

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "J" => ofComplexManifold E M
local notation "A" => SmoothForm 𝓘(ℝ, E) M ℂ

/-- The subspace of smooth complex-valued `k`-forms with holomorphic degree at least `s`. -/
def column (s : ℤ) (k : ℕ) : Submodule ℂ (A k) where
  carrier := {x | ∀ i j : ℕ, (i : ℤ) < s → (J).typeProjection i j x = 0}
  add_mem' := by
    intro x y hx hy i j hi
    rw [map_add, hx i j hi, hy i j hi, add_zero]
  zero_mem' := fun i j _ ↦ map_zero _
  smul_mem' := by
    intro c x hx i j hi
    rw [map_smul, hx i j hi, smul_zero]

variable {E M} {s : ℤ} {k p q : ℕ}

/-- Membership in the column filtration is tested one type at a time. -/
theorem mem_column_iff {x : A k} :
    x ∈ column E M s k ↔ ∀ i j : ℕ, (i : ℤ) < s → (J).typeProjection i j x = 0 :=
  Iff.rfl

/-- A form of pure type belongs to the column indexed by its holomorphic degree. -/
theorem mem_column_of_isOfType {x : A k} (hx : x.IsOfType J p q) : x ∈ column E M p k :=
  fun i _ hi ↦ hx.typeProjection_of_ne (fun h ↦ (by omega : i ≠ p) (congrArg Prod.fst h))

/-- On a complex manifold the exterior derivative respects the column filtration. -/
theorem mextDerivₗ_mem_column {x : A k} (hx : x ∈ column E M s k) :
    mextDerivₗ 𝓘(ℝ, E) k x ∈ column E M s (k + 1) := by
  intro i j hi
  rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, map_add]
  refine add_eq_zero_iff_eq_neg.mpr ?_
  have h : (J).typeProjection i j ((J).delBar x) = 0 := by
    cases j with
    | zero => rw [typeProjection_zero_right_delBar_eq_zero]
    | succ j => rw [typeProjection_delBar, hx i j hi, map_zero]
  rw [h, neg_zero]
  cases i with
  | zero => rw [typeProjection_zero_left_del_eq_zero]
  | succ i => rw [typeProjection_del, hx i j (by omega), map_zero]

/-- Passing to the next column means killing the leading component. -/
theorem mem_column_succ_iff {x : A (p + q)} (hx : x ∈ column E M p (p + q)) :
    x ∈ column E M (p + 1) (p + q) ↔ (J).typeProjection p q x = 0 := by
  refine ⟨fun h ↦ h p q (by omega), fun h i j hi ↦ ?_⟩
  by_cases hp : i < p
  · exact hx i j (by omega)
  obtain rfl : p = i := by omega
  by_cases hj : j = q
  · rwa [hj]
  rw [(J).typeProjection_eq_zero (by omega : p + j ≠ p + q), LinearMap.zero_apply]

/-- On the leading type, the exterior derivative acts by `delBar`. -/
theorem typeProjection_mextDerivₗ_of_mem_column {x : A k} (hx : x ∈ column E M p k) (q : ℕ) :
    (J).typeProjection p (q + 1) (mextDerivₗ 𝓘(ℝ, E) k x) =
      (J).delBar ((J).typeProjection p q x) := by
  rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, map_add, typeProjection_delBar]
  cases p with
  | zero => rw [typeProjection_zero_left_del_eq_zero, zero_add]
  | succ p => rw [typeProjection_del, hx p (q + 1) (by omega), map_zero, zero_add]

variable (E M)

/-- The filtration is decreasing in every degree. -/
theorem antitone_column (k : ℕ) : Antitone fun s ↦ column E M s k :=
  fun _ _ h _ hx i j hi ↦ hx i j (hi.trans_le h)

/-- The nonpositive steps contain all forms. -/
theorem column_eq_top (hs : s ≤ 0) (k : ℕ) : column E M s k = ⊤ := by
  apply top_unique
  intro x _ i j hi
  omega

/-- No component has holomorphic degree greater than the total degree. -/
theorem column_eq_bot_of_degree_lt (h : (k : ℤ) < s) : column E M s k = ⊥ := by
  apply bot_unique
  intro x hx
  rw [mem_bot, ← (J).sum_typeProjection x]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  have he : i + j = k := Finset.mem_antidiagonal.mp hij
  exact hx i j (by omega)

variable [FiniteDimensional ℂ E]

/-- All columns beyond the complex dimension vanish, uniformly in total degree. -/
theorem column_eq_bot_of_finrank_lt (hs : (finrank ℂ E : ℤ) < s) (k : ℕ) :
    column E M s k = ⊥ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  apply bot_unique
  intro x hx
  rw [mem_bot, ← (J).sum_typeProjection x]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  by_cases hi : (i : ℤ) < s
  · exact hx i j hi
  have he : i + j = k := Finset.mem_antidiagonal.mp hij
  exact ((J).isOfType_typeProjection he x).eq_zero_of_finrank_lt_two_mul_left
    (by rw [finrank_real_of_complex]; omega)

end TauCeti.Frolicher
