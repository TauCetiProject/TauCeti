/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus

import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Cohomology of the truncations of the canonical t-structure on `DerivedCategory.Plus`

This file records truncation-cohomology compatibility for the induced canonical t-structure
`DerivedCategory.Plus.TStructure.t` on the bounded-below derived category `DerivedCategory.Plus C`:

* `DerivedCategory.Plus.isIso_homologyFunctor_map_truncLEι_app`: for `m ≤ n`, the truncation
  inclusion `τ≤n X ⟶ X` induces an isomorphism on `Hᵐ`.

## References

* `TauCeti/Algebra/Homology/DerivedCategory/TStructure.lean`, which proves the unbounded
  counterpart `DerivedCategory.isIso_homologyFunctor_map_truncLTι_app`.
-/

public section

open CategoryTheory Triangulated

universe w v u

namespace DerivedCategory.Plus

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- For every `m ≤ n`, the truncation inclusion `τ≤n X ⟶ X` in `DerivedCategory.Plus C` induces
an isomorphism on cohomology in degree `m`. -/
lemma isIso_homologyFunctor_map_truncLEι_app (X : DerivedCategory.Plus C) {m n : ℤ}
    (hm : m ≤ n) :
    IsIso ((DerivedCategory.Plus.homologyFunctor C m).map
      ((DerivedCategory.Plus.TStructure.t.truncLEι n).app X)) := by
  let T := DerivedCategory.Plus.ι.mapTriangle.obj
    ((DerivedCategory.Plus.TStructure.t.triangleLEGT n).obj X)
  have hT := DerivedCategory.Plus.ι.map_distinguished _
    (DerivedCategory.Plus.TStructure.t.triangleLEGT_distinguished n X)
  have h₃ : DerivedCategory.TStructure.t.IsGE T.obj₃ (n + 1) := by
    simp only [T, Functor.mapTriangle_obj, Pretriangulated.Triangle.mk_obj₃,
      Triangulated.TStructure.triangleLEGT_obj_obj₃]
    infer_instance
  have : IsIso ((DerivedCategory.TStructure.t.truncLT (n + 1)).map T.mor₁) :=
    DerivedCategory.TStructure.t.isIso₁_truncLT_map_of_isGE T hT (n + 1) h₃
  have hnat := congrArg (DerivedCategory.homologyFunctor C m).map
    ((DerivedCategory.TStructure.t.truncLTι (n + 1)).naturality T.mor₁)
  simp only [Functor.map_comp, Functor.id_map] at hnat
  have : IsIso ((DerivedCategory.homologyFunctor C m).map
      ((DerivedCategory.TStructure.t.truncLTι (n + 1)).app T.obj₁)) :=
    DerivedCategory.isIso_homologyFunctor_map_truncLTι_app T.obj₁ (by lia)
  have : IsIso ((DerivedCategory.homologyFunctor C m).map
      ((DerivedCategory.TStructure.t.truncLTι (n + 1)).app T.obj₂)) :=
    DerivedCategory.isIso_homologyFunctor_map_truncLTι_app T.obj₂ (by lia)
  have : IsIso ((DerivedCategory.homologyFunctor C m).map
      ((DerivedCategory.TStructure.t.truncLTι (n + 1)).app T.obj₁) ≫
      (DerivedCategory.homologyFunctor C m).map T.mor₁) := by
    rw [← hnat]
    infer_instance
  have hiso : IsIso ((DerivedCategory.homologyFunctor C m).map T.mor₁) :=
    IsIso.of_isIso_comp_left
      ((DerivedCategory.homologyFunctor C m).map
        ((DerivedCategory.TStructure.t.truncLTι (n + 1)).app T.obj₁)) _
  simpa only [T, DerivedCategory.Plus.homologyFunctor, Functor.comp_obj, Functor.comp_map,
    Functor.id_obj, Functor.mapTriangle_obj, Pretriangulated.Triangle.mk_obj₁,
    Pretriangulated.Triangle.mk_obj₂, Pretriangulated.Triangle.mk_mor₁,
    Triangulated.TStructure.triangleLEGT_obj_obj₁,
    Triangulated.TStructure.triangleLEGT_obj_obj₂,
    Triangulated.TStructure.triangleLEGT_obj_mor₁] using hiso

end DerivedCategory.Plus
