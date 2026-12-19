/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import TauCeti.CategoryTheory.Adjunction.IsZero

/-!
# Vanishing statements for a recollement

In a recollement of triangulated categories `Z`, `D`, `U` one has functors `i* ⊣ i_* ⊣ i!` between
`Z` and `D`, functors `j_! ⊣ j* ⊣ j_*` between `U` and `D`, and `j* i_* = 0`. This file proves
consequences of these data with plain arguments, without bundling the recollement.

By adjunction, `j* i_* = 0` gives `i* j_! = 0` and `i! j_* = 0`.

If an object `X` is the middle object of a distinguished triangle `j_! j* X → X → i_* Y → `, then
`j* X` is zero if and only if `X` is in the essential image of `i_*`. If each object of `D` has such
a triangle, the kernel of `j*` is the essential image of `i_*`.

In the statements, `F ⊣ G ⊣ H` stand for `j_! ⊣ j* ⊣ j_*`, and `L ⊣ R ⊣ S` stand for
`i* ⊣ i_* ⊣ i!`.

## Main results

* `TauCeti.CategoryTheory.Recollement.isZero_comp_left_obj`: `i* j_! = 0`, from `j* i_* = 0`.
* `TauCeti.CategoryTheory.Recollement.isZero_comp_right_obj`: `i! j_* = 0`, from `j* i_* = 0`.
* `CategoryTheory.Pretriangulated.Triangle.isZero_obj_iff_mem_essImage`: for an object `X` in a
  distinguished triangle as above, `G X` is zero if and only if `X` is in the essential image of
  `R`.
* `TauCeti.CategoryTheory.Recollement.kernel_eq_essImage`: if each object has such a triangle, the
  kernel of `G` is the essential image of `R`.

## References

* A. A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
  Section 1.4.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {D U Z : Type*} [Category* D] [Category* U] [Category* Z]

namespace TauCeti.CategoryTheory.Recollement

/-- **`i* j_! = 0`.** Let `F ⊣ G` and `L ⊣ R` with `G (R z)` zero for each `z`. Then `L (F u)` is
zero for each `u`. -/
theorem isZero_comp_left_obj [HasZeroMorphisms Z] {F : U ⥤ D} {G : D ⥤ U} {L : D ⥤ Z}
    {R : Z ⥤ D}
    (adj₁ : F ⊣ G) (adj₂ : L ⊣ R) (hGR : ∀ z, IsZero (G.obj (R.obj z))) (u : U) :
    IsZero (L.obj (F.obj u)) :=
  (adj₁.comp adj₂).isZero_left_obj u (hGR _)

/-- **`i! j_* = 0`.** Let `G ⊣ H` and `R ⊣ S` with `G (R z)` zero for each `z`. Then `S (H u)` is
zero for each `u`. -/
theorem isZero_comp_right_obj [HasZeroMorphisms Z] {G : D ⥤ U} {H : U ⥤ D} {R : Z ⥤ D}
    {S : D ⥤ Z}
    (adj₁ : G ⊣ H) (adj₂ : R ⊣ S) (hGR : ∀ z, IsZero (G.obj (R.obj z))) (u : U) :
    IsZero (S.obj (H.obj u)) :=
  (adj₂.comp adj₁).isZero_right_obj u (hGR _)

end TauCeti.CategoryTheory.Recollement

variable [HasZeroMorphisms U] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  {F : U ⥤ D} {G : D ⥤ U} {R : Z ⥤ D}

/-- Let `T` be a distinguished triangle with middle object `X`, whose first object is `F (G X)` and
whose third object is in the essential image of `R`. Suppose that `F` preserves zero morphisms and
that `G (R z)` is zero for each `z`. Then `G X` is zero if and only if `X` is in the essential
image of `R`. -/
theorem CategoryTheory.Pretriangulated.Triangle.isZero_obj_iff_mem_essImage (T : Triangle D)
    (hT : T ∈ distTriang D) [F.PreservesZeroMorphisms] (e : T.obj₁ ≅ F.obj (G.obj T.obj₂))
    (h₃ : R.essImage T.obj₃) (hGR : ∀ z, IsZero (G.obj (R.obj z))) :
    IsZero (G.obj T.obj₂) ↔ R.essImage T.obj₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨z, ⟨i⟩⟩ ↦ (hGR z).of_iso (G.mapIso i.symm)⟩
  have : IsIso T.mor₂ := (T.isZero₁_iff_isIso₂ hT).1 ((F.map_isZero h).of_iso e)
  exact Functor.essImage.ofIso (asIso T.mor₂).symm h₃

/-- **The kernel of `j*` is the essential image of `i_*`.** Suppose that `F` preserves zero
morphisms, that `G (R z)` is zero for each `z`, and that each object `X` of `D` is in a
distinguished triangle `F (G X) → X → R z → `. Then the kernel of `G` is the essential image of
`R`. -/
theorem TauCeti.CategoryTheory.Recollement.kernel_eq_essImage [F.PreservesZeroMorphisms]
    (hGR : ∀ z, IsZero (G.obj (R.obj z)))
    (h : ∀ X : D, ∃ (z : Z) (f : F.obj (G.obj X) ⟶ X) (g : X ⟶ R.obj z)
      (δ : R.obj z ⟶ (F.obj (G.obj X))⟦(1 : ℤ)⟧), Triangle.mk f g δ ∈ distTriang D) :
    G.kernel = R.essImage := by
  ext X
  obtain ⟨z, f, g, δ, hT⟩ := h X
  refine (ObjectProperty.prop_inverseImage_iff IsZero G X).trans ?_
  exact (Triangle.mk f g δ).isZero_obj_iff_mem_essImage hT (Iso.refl _) (R.obj_mem_essImage z) hGR
