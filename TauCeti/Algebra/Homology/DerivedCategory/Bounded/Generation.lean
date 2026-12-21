/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Generation by cohomology objects

A cohomologically bounded complex is an iterated extension of its cohomology objects
placed in the corresponding degrees. In particular, degree-zero stalks generate the
bounded part of the unbounded derived category under shifts and extensions.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

variable (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms]
  [P.IsTriangulatedClosed₂]

/-- A class closed under extensions and isomorphisms contains an object supported in a
finite interval if it contains the shifted cohomology objects in that interval. -/
lemma _root_.CategoryTheory.ObjectProperty.prop_of_homology_interval
    (X : DerivedCategory C) (a : ℤ) (d : ℕ)
    [X.IsGE a] [X.IsLE (a + d)]
    (h : ∀ i : ℤ, a ≤ i → i ≤ a + d →
      P ((singleFunctor C i).obj ((homologyFunctor C i).obj X))) : P X := by
  induction d generalizing X with
  | zero =>
    have : X.IsLE a := TStructure.t.isLE_of_le X (a + (0 : ℕ)) a (by simp)
    let e := X.isoSingleFunctorHomology a
    exact P.prop_of_iso e.symm (h a le_rfl (by simp))
  | succ d ih =>
    let n : ℤ := a + (d + 1 : ℕ)
    let L := (TStructure.t.truncLT n).obj X
    let U := (TStructure.t.truncGE n).obj X
    apply P.ext_of_isTriangulatedClosed₂ _ (TStructure.t.triangleLTGE_distinguished n X)
    · have : L.IsLE (a + d) := TStructure.t.isLE_truncLT_obj X n _ (by dsimp [n]; lia)
      apply ih L
      intro i hai hi
      have := isIso_homologyFunctor_map_truncLTι_app X (show i < n by dsimp [n]; lia)
      exact P.prop_of_iso ((singleFunctor C i).mapIso
        (asIso ((homologyFunctor C i).map ((TStructure.t.truncLTι n).app X)))).symm
          (h i hai (by lia))
    · have : U.IsLE n := by unfold U n; infer_instance
      let e := U.isoSingleFunctorHomology n
      have := isIso_homologyFunctor_map_truncGEπ_app X (le_refl n)
      exact P.prop_of_iso ((singleFunctor C n).mapIso
        (asIso ((homologyFunctor C n).map ((TStructure.t.truncGEπ n).app X))) ≪≫ e.symm)
          (h n (by dsimp [n]; lia) le_rfl)

/-- If all cohomology objects, placed in their degrees, belong to a class closed under
extensions and isomorphisms, then so does the bounded complex. -/
lemma _root_.CategoryTheory.ObjectProperty.prop_of_bounded_of_homology
    {X : DerivedCategory C} (hX : TStructure.t.bounded X)
    (h : ∀ i : ℤ, P ((singleFunctor C i).obj ((homologyFunctor C i).obj X))) : P X := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hX
  have := TStructure.t.isLE_of_le X b (a + (b - a).toNat) (by lia)
  exact P.prop_of_homology_interval X a (b - a).toNat fun i _ _ ↦ h i

/-- The thick closure of the degree-zero stalks contains every bounded object. -/
lemma _root_.TauCeti.DerivedCategory.bounded_le_triangEnvelope_singleFunctor :
    (TStructure.t (C := C)).bounded ≤ (singleFunctor C 0).essImage.triangEnvelope := by
  intro X hX
  let P := (singleFunctor C 0).essImage
  apply P.triangEnvelope.prop_of_bounded_of_homology hX
  intro i
  let Y := (homologyFunctor C i).obj X
  exact P.triangEnvelope.prop_of_iso (((singleFunctors C).shiftIso (-i) i 0 (by simp)).app Y)
    (P.triangEnvelope.le_shift _ _ (P.le_triangEnvelope _ ⟨Y, ⟨Iso.refl _⟩⟩))

end DerivedCategory
