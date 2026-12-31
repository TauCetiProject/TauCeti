/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.EquivariantlyExact.Basic
public import TauCeti.CategoryTheory.Action.TrivialOn.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Map
import TauCeti.CategoryTheory.Action.TrivialOn.Extension

/-!
# Trivial actions on the values of an equivariantly exact functor

Let `F` be an equivariantly exact functor from the finite projective comodules over a coalgebra to
the objects of a triangulated category with an action of a monoid `G`. Let `S` be a subset of `G`
whose elements act on the values of `F` with finite orders which are invertible in the
endomorphisms. The comodules `V` such that `S` acts trivially on `F V` form a thick class: the class
is closed under extensions, kernels and cokernels, and not only under direct summands.

## Main results

* `TauCeti.FGComoduleCat.IsEquivariantlyExact.isLinearlySplitThick_trivialOnSet`: the thick class.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section IX.5](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory Limits Pretriangulated

namespace TauCeti.FGComoduleCat

universe u v w

variable {R : Type u} [CommRing R] {D : Type v} [AddCommMonoid D] [Module R D] [Coalgebra R D]
  {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {G : Type*} [Monoid G]
  {F : (isProjective.{u, v, w} R D).FullSubcategory ⥤ Action C G} {S : Set G}

/-- **The class of the comodules with trivial action is thick.** Let `F` be equivariantly exact, and
let each element of `S` act on each value of `F` with a finite order dividing an integer which is
invertible in the endomorphisms. The finite projective comodules `V` such that `S` acts trivially on
`F V` form a thick class. -/
theorem IsEquivariantlyExact.isLinearlySplitThick_trivialOnSet (hF : IsEquivariantlyExact F)
    (hfin : ∀ V, ∀ g ∈ S, ∃ n : ℕ, IsUnit (n : End (F.obj V).V) ∧ (F.obj V).ρ g ^ n = 1) :
    (((Action.trivialOnSet C S).inverseImage F).map (isProjective R D).ι).IsLinearlySplitThick where
  prop_of_extension {X Y Z f g} h hX hZ := by
    rw [ObjectProperty.prop_map_ι_iff] at hX hZ ⊢
    obtain ⟨hX, hX'⟩ := hX
    obtain ⟨hZ, hZ'⟩ := hZ
    have hY := ObjectProperty.IsLinearlySplitThick.prop_of_extension h hX hZ
    obtain ⟨δ, hT⟩ := isEquivariantlyExact_iff.mp hF (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (Z := ⟨Z, hZ⟩)
      (ObjectProperty.homMk f) (ObjectProperty.homMk g) h
    exact ⟨hY, Action.trivialOnSet_of_distTriang _ _ hT (hfin _) hX' hZ'⟩
  prop_of_kernel {X Y Z f g} h hY hZ := by
    rw [ObjectProperty.prop_map_ι_iff] at hY hZ ⊢
    obtain ⟨hY, hY'⟩ := hY
    obtain ⟨hZ, hZ'⟩ := hZ
    have hX := ObjectProperty.IsLinearlySplitThick.prop_of_kernel h hY hZ
    obtain ⟨δ, hT⟩ := isEquivariantlyExact_iff.mp hF (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (Z := ⟨Z, hZ⟩)
      (ObjectProperty.homMk f) (ObjectProperty.homMk g) h
    exact ⟨hX, Action.trivialOnSet_of_distTriang_left _ _ δ hT (hfin _) hY' hZ'⟩
  prop_of_cokernel {X Y Z f g} h hX hY := by
    rw [ObjectProperty.prop_map_ι_iff] at hX hY ⊢
    obtain ⟨hX, hX'⟩ := hX
    obtain ⟨hY, hY'⟩ := hY
    have hZ := ObjectProperty.IsLinearlySplitThick.prop_of_cokernel h hX hY
    obtain ⟨δ, hT⟩ := isEquivariantlyExact_iff.mp hF (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (Z := ⟨Z, hZ⟩)
      (ObjectProperty.homMk f) (ObjectProperty.homMk g) h
    exact ⟨hZ, Action.trivialOnSet_of_distTriang_right _ _ δ hT (hfin _) hX' hY'⟩

end TauCeti.FGComoduleCat
