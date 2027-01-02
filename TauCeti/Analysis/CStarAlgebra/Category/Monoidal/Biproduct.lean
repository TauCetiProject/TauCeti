/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.Analysis.CStarAlgebra.Category.Basic
public import TauCeti.CategoryTheory.Dagger.Biproduct
public import TauCeti.CategoryTheory.Dagger.Monoidal.Basic

/-!
# Tensor products of orthogonal sums in C*-categories

Orthogonality eliminates the cross terms in a closed loop through tensor products of inclusions.
The C*-identity and the triangle inequality then bound the squared norm of such a sum by the sum
of the squared norms of its terms.

## Main declarations

* `CategoryTheory.Limits.Bicone.IsOrthogonal.norm_sum_comp_tensorHom_sq_le`: the squared-norm
  bound for morphisms followed by tensor products of orthogonal inclusions.
-/

public section

open CategoryTheory MonoidalCategory Limits TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [DaggerMonoidalCategory C]

variable {ι : Type*} [Fintype ι] {X Y : ι → C} {c : Bicone X} {c' : Bicone Y}

/-- The squared norm of a sum through orthogonal inclusions is at most the sum of the squared
norms of its terms. -/
theorem CategoryTheory.Limits.Bicone.IsOrthogonal.norm_sum_comp_tensorHom_sq_le
    (ho : c.IsOrthogonal) (ho' : c'.IsOrthogonal) {W : C} (f : ∀ i, W ⟶ X i ⊗ Y i) :
    ‖∑ i, f i ≫ (c.ι i ⊗ₘ c'.ι i)‖ ^ 2 ≤ ∑ i, ‖f i‖ ^ 2 := by
  refine (CStarCategory.norm_sum_sq_le_of_pairwise (g := fun i ↦
    f i ≫ (c.ι i ⊗ₘ c'.ι i)) (s := Finset.univ) fun i _ j _ hij ↦ ?_).trans_eq ?_
  · simp [ho.ι_comp_dagger_ι_of_ne hij]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [CStarCategory.norm_comp_of_comp_dagger_id (by
      simp [ho.ι_comp_dagger_ι, ho'.ι_comp_dagger_ι])]
