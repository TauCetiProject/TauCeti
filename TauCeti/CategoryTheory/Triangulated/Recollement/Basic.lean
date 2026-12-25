/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# The kernel of the restriction functor of a recollement

In a recollement of triangulated categories `Z`, `D`, `U` one has functors `i* ⊣ i_* ⊣ i!` between
`Z` and `D`, functors `j_! ⊣ j* ⊣ j_*` between `U` and `D`, and `j* i_* = 0`. This file proves
consequences of these data with plain arguments, without bundling the recollement. The bundled
data are in `TauCeti.CategoryTheory.Recollement`, whose triangles are constructed in
`TauCeti.CategoryTheory.Triangulated.Recollement.Triangle`.

The vanishing `i* j_! = 0` and `i! j_* = 0`, which holds for adjunctions in general, is in
`CategoryTheory.Adjunction.isZero_comp_left_obj` and
`CategoryTheory.Adjunction.isZero_comp_right_obj`.

If an object `X` is the middle object of a distinguished triangle `j_! j* X → X → i_* Y → `, then
`j* X` is zero if and only if `X` is in the essential image of `i_*`. If each object of `D` has such
a triangle, the kernel of `j*` is the essential image of `i_*`.

In the statements, `F`, `G` and `R` stand for `j_!`, `j*` and `i_*`.

## Main results

* `CategoryTheory.Pretriangulated.Triangle.isZero_obj_iff_mem_essImage`: for an object `X` in a
  distinguished triangle as above, `G X` is zero if and only if `X` is in the essential image of
  `R`.
* `CategoryTheory.Pretriangulated.kernel_eq_essImage_of_distTriang`: if each object has such a
  triangle, the kernel of `G` is the essential image of `R`.

## References

* A. A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
  Section 1.4.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {D U Z : Type*} [Category* D] [Category* U] [Category* Z]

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
theorem CategoryTheory.Pretriangulated.kernel_eq_essImage_of_distTriang
    [F.PreservesZeroMorphisms]
    (hGR : ∀ z, IsZero (G.obj (R.obj z)))
    (h : ∀ X : D, ∃ (z : Z) (f : F.obj (G.obj X) ⟶ X) (g : X ⟶ R.obj z)
      (δ : R.obj z ⟶ (F.obj (G.obj X))⟦(1 : ℤ)⟧), Triangle.mk f g δ ∈ distTriang D) :
    G.kernel = R.essImage := by
  ext X
  obtain ⟨z, f, g, δ, hT⟩ := h X
  refine (ObjectProperty.prop_inverseImage_iff IsZero G X).trans ?_
  exact (Triangle.mk f g δ).isZero_obj_iff_mem_essImage hT (Iso.refl _) (R.obj_mem_essImage z) hGR
