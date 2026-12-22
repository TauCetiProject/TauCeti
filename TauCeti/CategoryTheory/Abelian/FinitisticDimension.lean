/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.GlobalDimension

import TauCeti.Algebra.Homology.Ext.Equivalence

/-!
# Small finitistic dimension of an abelian category

The small finitistic dimension `CategoryTheory.Abelian.finitisticDimension C` is the supremum of
`projectiveDimension X` over objects `X` of `C` with `projectiveDimension X < ⊤`. It is bounded
above by `CategoryTheory.Abelian.globalDimension C`, agrees with it whenever
`globalDimension C < ⊤`, is invariant under equivalences of abelian categories, and satisfies
`finitisticDimension Cᵒᵖ = ⨆ X, ...` over objects of finite injective dimension.

For the subcategories `𝒫_{≤ n}` and `𝒫_{< ∞}` themselves, see
`TauCeti.CategoryTheory.Abelian.Projective.Dimension.Class`.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Abelian

variable (C : Type*) [Category* C] [Abelian C]

/-- The small finitistic dimension of an abelian category is the supremum of the projective
dimensions of its objects of finite projective dimension. -/
noncomputable def finitisticDimension : WithBot ℕ∞ :=
  ⨆ (X : C) (_ : projectiveDimension X < ⊤), projectiveDimension X

/-- The supremum formula for small finitistic dimension. -/
theorem finitisticDimension_def :
    finitisticDimension C = ⨆ (X : C) (_ : projectiveDimension X < ⊤), projectiveDimension X :=
  (rfl)

/-- The finitistic dimension is at most `d` iff every object of finite projective dimension has
projective dimension at most `d`. -/
theorem finitisticDimension_le_iff (d : WithBot ℕ∞) :
    finitisticDimension C ≤ d ↔ ∀ X : C, projectiveDimension X < ⊤ → projectiveDimension X ≤ d := by
  simp only [finitisticDimension_def, iSup_le_iff]

variable {C} in
/-- The projective dimension of an object of finite projective dimension is bounded by the
finitistic dimension. -/
theorem projectiveDimension_le_finitisticDimension_of_lt_top {X : C}
    (hX : projectiveDimension X < ⊤) : projectiveDimension X ≤ finitisticDimension C := by
  rw [finitisticDimension_def]
  exact le_iSup₂ (f := fun X (_ : projectiveDimension X < ⊤) ↦ projectiveDimension X) X hX

/-- The finitistic dimension is bounded above by the global dimension. -/
theorem finitisticDimension_le_globalDimension :
    finitisticDimension C ≤ globalDimension C :=
  (finitisticDimension_le_iff C _).2 fun X _ ↦ projectiveDimension_le_globalDimension X

/-- When the global dimension is finite, it equals the finitistic dimension. -/
theorem finitisticDimension_eq_globalDimension_of_lt_top (h : globalDimension C < ⊤) :
    finitisticDimension C = globalDimension C :=
  le_antisymm (finitisticDimension_le_globalDimension C) <|
    (globalDimension_le_iff C _).2 fun X ↦
      projectiveDimension_le_finitisticDimension_of_lt_top
        ((projectiveDimension_le_globalDimension X).trans_lt h)

/-- The finitistic dimension is at most `n` iff every object of finite projective dimension has
projective dimension at most `n`. -/
theorem finitisticDimension_le_natCast_iff (n : ℕ) :
    finitisticDimension C ≤ n ↔
      ∀ X : C, projectiveDimension X < ⊤ → HasProjectiveDimensionLE X n := by
  simp only [finitisticDimension_le_iff, projectiveDimension_le_iff]

/-- The finitistic dimension is `⊥` iff every object of finite projective dimension is zero. -/
theorem finitisticDimension_eq_bot_iff :
    finitisticDimension C = ⊥ ↔ ∀ X : C, projectiveDimension X < ⊤ → IsZero X := by
  simp only [finitisticDimension_def, iSup_eq_bot, projectiveDimension_eq_bot_iff]

/-- In an abelian category with enough projectives, the finitistic dimension is `⊥` iff every
object is zero. -/
theorem finitisticDimension_eq_bot_iff_of_enoughProjectives [EnoughProjectives C] :
    finitisticDimension C = ⊥ ↔ ∀ X : C, IsZero X := by
  rw [finitisticDimension_eq_bot_iff]
  refine ⟨fun h X ↦ ?_, fun h X _ ↦ h X⟩
  have hP : projectiveDimension (Projective.over X) < ⊤ :=
    (Projective.projectiveDimension_le_zero _).trans_lt (by decide)
  exact (h (Projective.over X) hP).of_epi (Projective.π X)

variable {C} in
/-- A nonzero object of finite projective dimension witnesses `0 ≤ finitisticDimension C`. -/
theorem zero_le_finitisticDimension_of_lt_top {X : C} (hX : projectiveDimension X < ⊤)
    (h0 : ¬ IsZero X) : 0 ≤ finitisticDimension C :=
  ((projectiveDimension_ge_zero_iff X).2 h0).trans
    (projectiveDimension_le_finitisticDimension_of_lt_top hX)

/-- The finitistic dimension of the opposite category is the supremum of injective dimensions of
objects of finite injective dimension. -/
theorem finitisticDimension_op :
    finitisticDimension Cᵒᵖ =
      ⨆ (X : C) (_ : injectiveDimension X < ⊤), injectiveDimension X := by
  rw [finitisticDimension_def]
  calc
    (⨆ (X : Cᵒᵖ) (_ : projectiveDimension X < ⊤), projectiveDimension X) =
        ⨆ (X : C) (_ : projectiveDimension (op X) < ⊤), projectiveDimension (op X) :=
      (op_surjective.iSup_comp _).symm
    _ = ⨆ (X : C) (_ : injectiveDimension X < ⊤), injectiveDimension X := by
      simp only [projectiveDimension_op]

end CategoryTheory.Abelian

namespace CategoryTheory.Equivalence

/-- An equivalence of abelian categories preserves small finitistic dimension. -/
theorem finitisticDimension_eq {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (e : C ≌ D) : Abelian.finitisticDimension C = Abelian.finitisticDimension D := by
  refine le_antisymm ((Abelian.finitisticDimension_le_iff C _).2 fun X hX ↦ ?_)
    ((Abelian.finitisticDimension_le_iff D _).2 fun Y hY ↦ ?_)
  · rw [← e.projectiveDimension_functor_obj X] at hX ⊢
    exact Abelian.projectiveDimension_le_finitisticDimension_of_lt_top hX
  · rw [← e.symm.projectiveDimension_functor_obj Y] at hY ⊢
    exact Abelian.projectiveDimension_le_finitisticDimension_of_lt_top hY

end CategoryTheory.Equivalence
