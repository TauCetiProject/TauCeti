/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Homology.MixedComplex.Basic

/-!
# Examples of mixed complexes

Examples of mixed complexes (`TauCeti.MixedComplex`):

* `k` in degree `0` with `b = B = 0` is a mixed complex;
* `k` in degree `-1` with zero operators is a mixed complex with `H_{-1} = k`; a mixed complex
  graded by `ℕ`, extended by zero, cannot model it;
* for nonzero `k`, `k` in degrees `0` and `1` with `b : M₁ ⟶ M₀` and `B : M₀ ⟶ M₁` both the
  identity satisfies `b² = 0` and `B² = 0`, but `bB + Bb = id ≠ 0`, so it is not a mixed complex.

## References

* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, p. 5.
-/

public section

open CategoryTheory Limits

namespace TauCeti.Examples.MixedComplex

variable (k : Type) [Ring k]

/-- `k` in degree `0`, with `b = B = 0`, as a mixed complex. -/
noncomputable def unitMixedComplex : TauCeti.MixedComplex (ModuleCat.{0} k) :=
  (TauCeti.MixedComplex.ofComplex _).obj
    ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj (ModuleCat.of k k))

lemma unitMixedComplex_eq : unitMixedComplex k = (TauCeti.MixedComplex.ofComplex _).obj
    ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj (ModuleCat.of k k)) := (rfl)

example : (unitMixedComplex k).complex.X 0 = ModuleCat.of k k :=
  HomologicalComplex.single_obj_X_self _ _ _

example (i j : ℤ) : (unitMixedComplex k).B i j = 0 := rfl

/-- `k` in degree `-1`, with zero operators, as a mixed complex. -/
noncomputable def negOneMixedComplex : TauCeti.MixedComplex (ModuleCat.{0} k) :=
  (TauCeti.MixedComplex.ofComplex _).obj
    ((HomologicalComplex.single _ (ComplexShape.down ℤ) (-1)).obj (ModuleCat.of k k))

/-- Its `b`-homology in degree `-1` is `k`. -/
noncomputable example : (negOneMixedComplex k).complex.homology (-1) ≅ ModuleCat.of k k :=
  HomologicalComplex.singleObjHomologySelfIso _ _ _

section TwoTerm

variable (b : ModuleCat.of k k ⟶ ModuleCat.of k k)

/-- `k` in degrees `1` and `0`, with a given map `b : M₁ ⟶ M₀`. -/
noncomputable abbrev twoTermComplex : ChainComplex (ModuleCat.{0} k) ℤ :=
  HomologicalComplex.double b (show (ComplexShape.down ℤ).Rel 1 0 by simp)

lemma isZero_twoTermComplex_X {i : ℤ} (h₀ : i ≠ 0) (h₁ : i ≠ 1) :
    IsZero ((twoTermComplex k b).X i) :=
  HomologicalComplex.isZero_double_X _ _ _ h₁ h₀

lemma not_isZero_twoTermComplex_X_zero [Nontrivial k] : ¬ IsZero ((twoTermComplex k b).X 0) :=
  fun h ↦ not_subsingleton k (ModuleCat.isZero_iff_subsingleton.1
    (h.of_iso (HomologicalComplex.doubleXIso₁ _ _ (by simp)).symm))

lemma twoTermComplex_zero_d (i j : ℤ) : (twoTermComplex k 0).d i j = 0 := by
  by_cases h : i = 1 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [HomologicalComplex.double_d]
  · obtain h | h := not_and_or.1 h
    · exact HomologicalComplex.double_d_eq_zero₀ _ _ _ _ h
    · exact HomologicalComplex.double_d_eq_zero₁ _ _ _ _ h

/-- The identity `M₀ ⟶ M₁` of the two-term complex. -/
noncomputable def twoTermB : (twoTermComplex k b).X 0 ⟶ (twoTermComplex k b).X 1 :=
  (HomologicalComplex.doubleXIso₁ _ _ (by simp)).hom ≫ (HomologicalComplex.doubleXIso₀ _ _).inv

instance : IsIso (twoTermB k b) := by
  unfold twoTermB
  infer_instance

/-- The candidate operator `B`: the identity `M₀ ⟶ M₁` and zero elsewhere. -/
noncomputable def twoTermBFamily (i j : ℤ) : (twoTermComplex k b).X i ⟶ (twoTermComplex k b).X j :=
  if h : i = 0 ∧ j = 1 then
    ((twoTermComplex k b).XIsoOfEq h.1).hom ≫ twoTermB k b ≫
      ((twoTermComplex k b).XIsoOfEq h.2).inv
  else 0

lemma twoTermBFamily_zero_one : twoTermBFamily k b 0 1 = twoTermB k b := by
  simp [twoTermBFamily]

lemma twoTermBFamily_eq_zero_of_not {i j : ℤ} (h : ¬ (i = 0 ∧ j = 1)) :
    twoTermBFamily k b i j = 0 := by
  simp [twoTermBFamily, h]

lemma isIso_twoTermBFamily {i j : ℤ} (hi : i = 0) (hj : j = 1) :
    IsIso (twoTermBFamily k b i j) := by
  subst hi hj
  rw [twoTermBFamily_zero_one]
  infer_instance

/-- `b² = 0` holds, as in every chain complex. -/
example (i j l : ℤ) : (twoTermComplex k b).d i j ≫ (twoTermComplex k b).d j l = 0 :=
  HomologicalComplex.d_comp_d _ _ _ _

/-- `B` raises degree by one. -/
lemma twoTermBFamily_shape (i j : ℤ) (h : i + 1 ≠ j) : twoTermBFamily k b i j = 0 :=
  twoTermBFamily_eq_zero_of_not k b (by omega)

/-- `B² = 0`. -/
lemma twoTermBFamily_comp_twoTermBFamily (i j l : ℤ) :
    twoTermBFamily k b i j ≫ twoTermBFamily k b j l = 0 := by
  by_cases h : i = 0 ∧ j = 1
  · rw [twoTermBFamily_eq_zero_of_not k b (i := j) (j := l) (by omega), comp_zero]
  · rw [twoTermBFamily_eq_zero_of_not k b h, zero_comp]

end TwoTerm

/-- If `b` is the identity, `bB + Bb` is the identity in degree `0`. -/
lemma twoTerm_d_B_add_B_d_zero_eq_id :
    (twoTermComplex k (𝟙 _)).d 0 (0 - 1) ≫ twoTermBFamily k (𝟙 _) (0 - 1) 0 +
      twoTermBFamily k (𝟙 _) 0 (0 + 1) ≫ (twoTermComplex k (𝟙 _)).d (0 + 1) 0 = 𝟙 _ := by
  simp [twoTermBFamily_eq_zero_of_not, twoTermBFamily_zero_one, HomologicalComplex.double_d,
    twoTermB]

/-- For nonzero `k`, the relation `bB + Bb = 0` fails in degree `0`, so the two-term complex with
`b` and `B` the identity is not a mixed complex. -/
theorem not_d_B_add_B_d [Nontrivial k] :
    ¬ ∀ i : ℤ, (twoTermComplex k (𝟙 _)).d i (i - 1) ≫ twoTermBFamily k (𝟙 _) (i - 1) i +
      twoTermBFamily k (𝟙 _) i (i + 1) ≫ (twoTermComplex k (𝟙 _)).d (i + 1) i = 0 := by
  intro h
  have h0 := h 0
  rw [twoTerm_d_B_add_B_d_zero_eq_id] at h0
  exact not_isZero_twoTermComplex_X_zero k (𝟙 _) ((IsZero.iff_id_eq_zero _).2 h0)

end TauCeti.Examples.MixedComplex
