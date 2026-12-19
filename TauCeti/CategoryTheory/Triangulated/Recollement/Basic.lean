/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Vanishing statements for a recollement

In a recollement of triangulated categories `Z`, `D`, `U` one has functors
`i* ⊣ i_* ⊣ i!` between `Z` and `D`, functors `j_! ⊣ j* ⊣ j_*` between `U` and `D`, and
`j* i_* = 0`. This file proves two consequences, with plain arguments and without bundling the
recollement.

If the composite of a right adjoint of the first adjunction with a right adjoint of the second
adjunction is zero on a suitable object, then the composite of the two left adjoints (or the two
right adjoints) is zero on the corresponding object. For a recollement this gives
`i* j_! = 0` and `i! j_* = 0`.

For a distinguished triangle `j_! j* X → X → i_* i* X` of a pretriangulated category, the object
`X` is killed by `j*` exactly when `X` is isomorphic to an object `i_* Y`, that is, `ker j*` is
the essential image of `i_*`.

## Main results

* `CategoryTheory.Adjunction.isZero_left_comp_obj`: for adjunctions `L ⊣ R` and `F ⊣ G`, the
  object `L (F a)` is zero as soon as `G (R (L (F a)))` is zero (`i* j_! = 0`).
* `CategoryTheory.Adjunction.isZero_right_comp_obj`: for adjunctions `L ⊣ R` and `F ⊣ G`, the
  object `R (G u)` is zero as soon as `F (L (R (G u)))` is zero (`i! j_* = 0`).
* `CategoryTheory.Pretriangulated.Triangle.nonempty_iso_of_isZero_obj`: in a distinguished
  triangle `F (G X) → X → R Y`, an object `X` with `G X` zero is isomorphic to `R Y`.
* `CategoryTheory.Pretriangulated.Triangle.isZero_obj_iff_exists_nonempty_iso`: the kernel of
  `G` is the essential image of `R` (`ker j* = im i_*`).

## References

* A. A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
  Section 1.4.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Adjunction

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]

/-- Let `L ⊣ R` and `F ⊣ G` be adjunctions with `F : A ⥤ B`, `L : B ⥤ C`. If `G (R c)` is zero
for `c = L (F a)`, then `L (F a)` is zero. -/
theorem isZero_left_comp_obj [HasZeroMorphisms C] {F : A ⥤ B} {G : B ⥤ A} {L : B ⥤ C}
    {R : C ⥤ B} (adj₁ : L ⊣ R) (adj₂ : F ⊣ G) (a : A)
    (h : IsZero (G.obj (R.obj (L.obj (F.obj a))))) : IsZero (L.obj (F.obj a)) := by
  rw [IsZero.iff_id_eq_zero]
  -- `Hom (L (F a), c) ≃ Hom (F a, R c) ≃ Hom (a, G (R c))`, and the last type is a subsingleton.
  exact ((adj₁.homEquiv (F.obj a) (L.obj (F.obj a))).trans
    (adj₂.homEquiv a (R.obj (L.obj (F.obj a))))).injective (h.eq_of_tgt _ _)

/-- Let `L ⊣ R` and `F ⊣ G` be adjunctions with `L : A ⥤ B`, `F : B ⥤ C`. If `F (L (R (G c)))`
is zero for the object `R (G c)`, then `R (G c)` is zero. -/
theorem isZero_right_comp_obj [HasZeroMorphisms A] {L : A ⥤ B} {R : B ⥤ A} {F : B ⥤ C}
    {G : C ⥤ B} (adj₁ : L ⊣ R) (adj₂ : F ⊣ G) (c : C)
    (h : IsZero (F.obj (L.obj (R.obj (G.obj c))))) : IsZero (R.obj (G.obj c)) := by
  rw [IsZero.iff_id_eq_zero]
  -- `Hom (a, R (G c)) ≃ Hom (L a, G c) ≃ Hom (F (L a), c)`, and the last type is a subsingleton.
  exact ((adj₁.homEquiv (R.obj (G.obj c)) (G.obj c)).symm.trans
    (adj₂.homEquiv (L.obj (R.obj (G.obj c))) c).symm).injective (h.eq_of_src _ _)

end CategoryTheory.Adjunction

namespace CategoryTheory.Pretriangulated.Triangle

variable {D : Type u₂} {U : Type u₁} {Z : Type u₃}
  [Category.{v₂} D] [Category.{v₁} U] [Category.{v₃} Z]
  [HasZeroMorphisms U] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  (T : Triangle D) {F : U ⥤ D} {G : D ⥤ U} {R : Z ⥤ D}

/-- Let `T` be a distinguished triangle whose first object is `F (G X)` and whose third object
is `R Y`, where `X` is the second object and `F` preserves zero morphisms. If `G X` is zero, then
`X` is isomorphic to `R Y`. -/
theorem nonempty_iso_of_isZero_obj (hT : T ∈ distTriang D) [F.PreservesZeroMorphisms] {Y : Z}
    (e₁ : T.obj₁ ≅ F.obj (G.obj T.obj₂)) (e₃ : T.obj₃ ≅ R.obj Y)
    (h : IsZero (G.obj T.obj₂)) : Nonempty (T.obj₂ ≅ R.obj Y) := by
  have : IsIso T.mor₂ := (T.isZero₁_iff_isIso₂ hT).1 ((F.map_isZero h).of_iso e₁)
  exact ⟨asIso T.mor₂ ≪≫ e₃⟩

/-- **Kernel of `G` is the image of `R`.** Let `T` be a distinguished triangle with first object
`F (G X)` and third object `R Y`, where `X` is the second object and `F` preserves zero
morphisms. If `G (R W)` is zero for every `W`, then `G X` is zero if and only if `X` is
isomorphic to `R W` for some `W`. -/
theorem isZero_obj_iff_exists_nonempty_iso (hT : T ∈ distTriang D) [F.PreservesZeroMorphisms]
    {Y : Z} (e₁ : T.obj₁ ≅ F.obj (G.obj T.obj₂)) (e₃ : T.obj₃ ≅ R.obj Y)
    (hGR : ∀ W : Z, IsZero (G.obj (R.obj W))) :
    IsZero (G.obj T.obj₂) ↔ ∃ W : Z, Nonempty (T.obj₂ ≅ R.obj W) :=
  ⟨fun h ↦ ⟨Y, T.nonempty_iso_of_isZero_obj hT e₁ e₃ h⟩,
    fun ⟨W, ⟨e⟩⟩ ↦ (hGR W).of_iso (G.mapIso e)⟩

end CategoryTheory.Pretriangulated.Triangle
