/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ProjectionMorphism

/-!
# Restriction to a closed subscheme and pullback of sections

Let `Z = V(I)` be a closed subscheme of a scheme `X` and `f : Y ⟶ X` a morphism. The inverse image
`f⁻¹ Z` is the closed subscheme of the ideal `I 𝒪_Y`. Pulling back functions along `f` gives a
morphism from the sequence `I ⟶ 𝒪_X ⟶ 𝒪_Z` of modules on `X` to the direct image of the sequence
`I 𝒪_Y ⟶ 𝒪_Y ⟶ 𝒪_{f⁻¹ Z}` on `Y`
(`AlgebraicGeometry.Scheme.IdealSheafData.shortComplexToPushforward`). Let `M` be a module on `X`,
`E` one on `Y` and `c : f^* M ⟶ E` a morphism, for instance the identity of `f^* M`. Applied to `c`
and this morphism, `AlgebraicGeometry.Scheme.Hom.tensorShortComplexToPushforward` is a morphism from

`M ⊗ I ⟶ M ⊗ 𝒪_X ⟶ M ⊗ 𝒪_Z` to `f_* (E ⊗ I 𝒪_Y ⟶ E ⊗ 𝒪_Y ⟶ E ⊗ 𝒪_{f⁻¹ Z})`.

This file computes its third component `M ⊗ 𝒪_Z ⟶ f_* (E ⊗ 𝒪_{f⁻¹ Z})` on the restriction to `Z`
of a section of `M`. No hypothesis on `f`, `M` or `E` is needed.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.toPushforwardSubscheme_tensorToPushforward`: restricting
  a section of `M` to `Z` and pulling it back is pulling it back and restricting it to `f⁻¹ Z`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition II.5.9,
  for the sequence of a closed subscheme, and Exercise II.5.1(d), for the
  projection morphism.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} (I : X.IdealSheafData) {f : Y ⟶ X} {M : X.Modules} {E : Y.Modules}
  (c : (Modules.pullback f).obj M ⟶ E)

/-- **Restriction and pullback of sections.** Let `Z = V(I)` be a closed subscheme of `X`,
`f : Y ⟶ X` a morphism and `c : f^* M ⟶ E` a map of modules on `Y`. Restricting a section of `M` to
`Z`, as a section of `M ⊗ 𝒪_Z`, and applying `M ⊗ 𝒪_Z ⟶ f_* (E ⊗ 𝒪_{f⁻¹ Z})` is pulling it back to
a section of `f^* M`, applying `c` and restricting to `f⁻¹ Z`. -/
@[reassoc (attr := simp)]
lemma toPushforwardSubscheme_tensorToPushforward :
    (ρ_ M).inv ≫ M ◁ I.toPushforwardSubscheme ≫
        f.tensorToPushforward c (I.pushforwardSubschemeComap f) =
      (Modules.pullbackPushforwardAdjunction f).unit.app M ≫ (Modules.pushforward f).map c ≫
        (Modules.pushforward f).map ((ρ_ E).inv ≫ E ◁ (I.comap f).toPushforwardSubscheme) := by
  rw [← f.tensorToPushforward_comp_map c
    (I.toPushforwardSubscheme_pushforwardSubschemeComap f).symm, CategoryTheory.Functor.map_comp,
    Modules.pushforward_ε, f.rightUnitor_inv_tensorToPushforward_unitToPushforwardObjUnit_assoc]

end AlgebraicGeometry.Scheme.IdealSheafData
