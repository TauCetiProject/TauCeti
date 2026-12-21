/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Ext.Comparison
public import TauCeti.Algebra.Category.FGModuleCat.Projective
public import TauCeti.CategoryTheory.Triangulated.Resolution
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Projective
import TauCeti.Algebra.Category.FGModuleCat.Generator.Basic

/-!
# Orthogonality and generation of stalks of finitely generated modules

Over a left Noetherian ring, vanishing of positive extensions between two finite modules
can be tested on all nonzero shifts of their stalks in the unbounded derived category of
all modules. A finite projective resolution also bounds the level of a stalk relative
to the regular module.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Abelian DerivedCategory

universe u v w

attribute [local instance] hasExt_of_enoughProjectives

variable {A : Type u} [Ring A] [IsNoetherianRing A]

/-- Positive Ext vanishing in finite modules is equivalent to orthogonality of the stalks
in every nonzero degree. Negative degrees vanish by the standard t-structure. -/
theorem subsingleton_singleFunctor_shift_iff [Small.{w} A]
    [HasDerivedCategory.{v} (ModuleCat.{w} A)] (M N : FGModuleCat.{w} A) :
    (∀ n : ℤ, n ≠ 0 → Subsingleton ((singleFunctor (ModuleCat.{w} A) 0).obj M.obj ⟶
      ((singleFunctor (ModuleCat.{w} A) 0).obj N.obj)⟦n⟧)) ↔
    ∀ i : ℕ, Subsingleton (Ext.{w} M N (i + 1)) := by
  have cmp (i : ℕ) := ((extLinearEquiv ℤ M N (i + 1)).toEquiv.trans
    Ext.homEquiv.{v, w}).subsingleton_congr
  constructor
  · intro h i
    exact (cmp i).mpr (h ((i + 1 : ℕ) : ℤ) (by lia))
  · intro h n hn
    obtain hneg | hpos := lt_or_ge n 0
    · have := TStructure.t.isGE_shift ((singleFunctor (ModuleCat.{w} A) 0).obj N.obj) 0 n (-n)
      exact ⟨fun f g ↦ (TStructure.t.zero f 0 (-n)).trans (TStructure.t.zero g 0 (-n)).symm⟩
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by lia)
      exact (cmp i).mp (h i)

open CategoryTheory.ObjectProperty TauCeti

variable [HasDerivedCategory.{v} (ModuleCat.{u} A)] {M : FGModuleCat.{u} A} {n : ℕ}

local notation "stalk" => singleFunctor (ModuleCat A) 0

/-- A projective dimension bound gives a level bound relative to the regular stalk. -/
theorem mem_triangEnvelopeIter_regular_of_hasProjectiveDimensionLE
    (h : HasProjectiveDimensionLE M n) :
    (singleton ((stalk).obj (ModuleCat.of A A))).triangEnvelopeIter n ((stalk).obj M.obj) := by
  let ι := forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)
  let F := ι ⋙ stalk
  have hP : isProjective (FGModuleCat.{u} A) ≤ additiveClosure (of A A) :=
    fun X hX ↦ additiveClosure_of_isGenerator_of_projective _ X
  exact F.triangEnvelopeIter_of_hasFiniteResolutionOfLength
    (fun _ hS ↦ ⟨_, (hS.map_of_exact ι).singleTriangle_distinguished⟩)
    (hP.trans (F.additiveClosure_le_inverseImage_triangEnvelopeIter_zero (of A A)))
    (hasFiniteResolutionOfLength.iff_hasProjectiveDimensionLE.mpr h)

end FGModuleCat
