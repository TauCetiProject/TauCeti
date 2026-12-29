/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant
public import TauCeti.CategoryTheory.Triangulated.TStructure.PostnikovTower
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Cohomology of compatible truncation towers

In the derived category of an abelian category, suppose stage `n` lies in degrees at least
`-n` and the transition from stage `n + 1` induces an isomorphism after truncating its source
at `-n`. Then the cohomology tower in degree `m` is eventually constant at `(-m).toNat`.

For a family of objects satisfying the Ext vanishing hypothesis of
`DerivedCategory.isIso_shift_map_postnikovTower_obj_map_of_cohomologyBound`,
`TauCeti.DerivedCategory.truncationCohomologyBound` gives a uniform stage for two adjacent degrees.

## References

* Stacks Project, Lemma 21.23.7 (Tag 0D6M).

* Bhatt and Scholze, *The pro-étale topology for schemes*, Proposition 3.3.3.
-/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Functor

universe w w' v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

open DerivedCategory TStructure

/-- For a compatible truncation tower, all transitions in degree `m` to stages
`n ≥ max(0, -m)` are isomorphisms. -/
theorem isEventuallyConstantTo_comp_homologyFunctor_of_isIso_descTruncGE
    (F : ℕᵒᵖ ⥤ DerivedCategory C) [∀ n : ℕ, t.IsGE (F.obj (op n)) (-(n : ℤ))]
    (h : ∀ n : ℕ, IsIso (t.descTruncGE (F.map (homOfLE (Order.le_succ n)).op) (-(n : ℤ))))
    (m : ℤ) : (F ⋙ homologyFunctor C m).IsEventuallyConstantTo (op (-m).toNat) := by
  apply Functor.isEventuallyConstantTo_of_isIso_map_succ
  intro n hn
  have hnm : -(n : ℤ) ≤ m := by omega
  have := isIso_homologyFunctor_map_truncGEπ_app (F.obj (op (Order.succ n))) hnm
  have := h n
  rw [Functor.comp_map, ← t.π_descTruncGE (F.map (homOfLE (Order.le_succ n)).op) (-(n : ℤ)),
    Functor.map_comp]
  infer_instance

end CategoryTheory.Functor

namespace TauCeti.DerivedCategory

/-- A common stage for stabilization in degrees `m - 1` and `m`. The bound `b t`
controls the vanishing of the groups of total degree `t`. -/
def truncationCohomologyBound (b : ℤ → ℤ) (m : ℤ) : ℕ :=
  (1 + max (-m) (max (b (m - 1) - m) (max (b m - m - 1) (b (m + 1) - m - 2)))).toNat

-- Keep the explicit maximum folded until a comparison is needed.
/-- The uniform bound is the nonnegative part of one plus the maximum of four thresholds. -/
lemma truncationCohomologyBound_def (b : ℤ → ℤ) (m : ℤ) :
    truncationCohomologyBound b m =
      (1 + max (-m) (max (b (m - 1) - m) (max (b m - m - 1) (b (m + 1) - m - 2)))).toNat :=
  (rfl)

/-- The four inequalities giving nonnegative Ext degrees and the three vanishings. -/
@[simp]
lemma truncationCohomologyBound_le_iff (b : ℤ → ℤ) (m : ℤ) (n : ℕ) :
    truncationCohomologyBound b m ≤ n ↔
      1 - m ≤ (n : ℤ) ∧ b (m - 1) < (n : ℤ) + m ∧ b m < (n : ℤ) + m + 1 ∧
        b (m + 1) < (n : ℤ) + m + 2 := by
  rw [truncationCohomologyBound_def]
  omega

example : truncationCohomologyBound (fun _ ↦ 0) 0 = 1 := by decide

example : truncationCohomologyBound (fun _ ↦ 0) (-3) = 4 := by decide

end TauCeti.DerivedCategory

namespace DerivedCategory

open CategoryTheory Limits TStructure TauCeti.DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w'} A] [HasExt.{w} A]

/-- Suppose Ext from `Z` to each `Hʲ(E)` vanishes in degrees `p > b (p + j)`.
For every `n ≥ TauCeti.DerivedCategory.truncationCohomologyBound b m`, the Postnikov tower
transition from stage `n + 1` to stage `n`
induces isomorphisms in degrees `m - 1` and `m` after applying coyoneda at `Z`
placed in degree zero. The bound is independent of `Z`. -/
theorem isIso_shift_map_postnikovTower_obj_map_of_cohomologyBound
    (Z : A) (E : DerivedCategory A) (b : ℤ → ℤ) (m : ℤ)
    (hvan : ∀ (p : ℕ) (j : ℤ), b (p + j) < p →
      IsZero (AddCommGrpCat.of (Abelian.Ext.{w} Z ((homologyFunctor A j).obj E) p)))
    (n : ℕ) (hn : truncationCohomologyBound b m ≤ n) :
    let F := preadditiveCoyoneda.obj (Opposite.op ((singleFunctor _ 0).obj Z))
    let f := (t.postnikovTower.obj E).map (homOfLE (Order.le_succ n)).op
    IsIso ((F.shift (m - 1)).map f) ∧ IsIso ((F.shift m).map f) := by
  intro F f
  rw [truncationCohomologyBound_le_iff] at hn
  let q := -((Order.succ n : ℕ) : ℤ)
  have hq : q = -((n + 1 : ℕ) : ℤ) := by
    dsimp only [q]
    rw [Nat.succ_eq_succ, Nat.succ_eq_add_one]
  let H := (homologyFunctor _ q).obj E
  have hz (k : ℤ) (hk : m - 1 ≤ k) (ht : b k < (n : ℤ) + 1 + k) :
      IsZero ((F.shift k).obj ((singleFunctor _ q).obj H)) := by
    let p := ((n : ℤ) + 1 + k).toNat
    have hp : (n : ℤ) + 1 + k = p := by omega
    -- The total degree in the bound is k since p + q = k.
    have hv := hvan p q (by
      have htotal : (p : ℤ) + q = k := by rw [hq]; omega
      rw [htotal, ← hp]
      exact ht)
    let e := ((singleFunctors _).shiftIso ((n : ℤ) + 1) q 0 (by rw [hq]; omega)).symm.app H
    refine IsZero.of_iso ?_ ((F.shift k).mapIso e ≪≫ (F.shiftIso _ _ _ hp).app _)
    rw [AddCommGrpCat.isZero_iff_subsingleton] at hv ⊢
    -- The tautological shift evaluates coyoneda at H[0][p]. Forgetting the
    -- module structure leaves the shifted Hom type used by Ext.homEquiv.
    exact (Abelian.Ext.homEquiv (X := Z) (Y := H) (n := p)).subsingleton_congr.mp hv
  have step (k : ℤ) (h₀ : m - 1 ≤ k) (h₁ : b k < (n : ℤ) + 1 + k)
      (h₂ : b (k + 1) < (n : ℤ) + 1 + (k + 1)) : IsIso ((F.shift k).map f) := by
    dsimp only [f]
    rw [t.postnikovTower_obj_map]
    exact isIso_shift_map_natTransTruncGEOfLE_app_of_isZero E F q (-(n : ℤ)) k (by rw [hq]; omega)
      (hz k h₀ h₁) (hz (k + 1) (by omega) h₂)
  exact ⟨step (m - 1) le_rfl (by omega) (by rw [sub_add_cancel]; omega),
    step m (by omega) (by omega) (by omega)⟩

end DerivedCategory
