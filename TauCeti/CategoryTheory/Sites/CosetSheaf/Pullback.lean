/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Monoidal
public import TauCeti.CategoryTheory.Sites.CosetSheaf.Basic

/-!
# The kernel pair of the projection to a coset sheaf

Let `i : N ⟶ G` be a morphism of presheaves of groups on a site `(C, J)`, with coset sheaf
`G/N = TauCeti.CategoryTheory.cosetSheaf J i` and projection `π : G ⟶ G/N`. Right multiplication
`G × N ⟶ G, (g, n) ↦ g i(n)` and the first projection `G × N ⟶ G` have the same composite with
`π`. When `i` is injective and the presheaf of left cosets is separated, which by
`TauCeti.CategoryTheory.cosetPresheaf.isSeparated_iff` means that membership in the image of `N`
is a local property, the resulting square is a pullback:

```text
G × N ──(g, n) ↦ g i(n)──▶ G
  │                         │
 fst                        π
  ▼                         ▼
  G ────────── π ────────▶ G/N
```

that is, `G × N ≅ G ×_{G/N} G`: `N` acts freely on `G` on the right, and its orbits are the fibres
of `π`, which is moreover locally surjective
(`TauCeti.CategoryTheory.cosetSheaf.isLocallySurjective_π`). No normality of the image of `N` is
needed.

## Main declarations

* `TauCeti.CategoryTheory.cosetPresheaf.mulRight`: right multiplication `G × N ⟶ G`.
* `TauCeti.CategoryTheory.cosetSheaf.isPullback_π`: the square above is a pullback.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c, homogeneous spaces and quotient sheaves.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace TauCeti.CategoryTheory

universe w' w v u

noncomputable section

section Presheaf

variable {D : Type u} [Category.{v} D] {N G : D ⥤ GrpCat.{w}} (i : N ⟶ G)

/-- Right multiplication `G × N ⟶ G, (g, n) ↦ g i(n)`, on the universe-lifted presheaves of
types underlying `G` and `N`. -/
def cosetPresheaf.mulRight :
    ((G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'}) ⊗ ((N ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'}) ⟶
      (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} where
  app X := ↾fun p ↦ ULift.up (HMul.hMul (α := G.obj X) p.1.down (i.app X p.2.down))
  naturality X Y f := by
    ext ⟨⟨(g : G.obj X)⟩, ⟨(n : N.obj X)⟩⟩
    -- Both sides are `G.map f g * i(N.map f n)`, the restriction maps acting componentwise.
    exact congrArg ULift.up ((congrArg (G.map f g * ·) (NatTrans.naturality_apply i f n)).trans
      ((G.map f).hom.map_mul g (i.app X n)).symm)

/-- Right multiplication multiplies a section of `G` by the image of a section of `N`. -/
@[simp]
theorem cosetPresheaf.mulRight_app (X : D) (g : G.obj X) (n : N.obj X) :
    dsimp% (cosetPresheaf.mulRight.{w'} i).app X (ULift.up g, ULift.up n) =
      ULift.up (g * i.app X n) :=
  (rfl)

end Presheaf

namespace cosetSheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {N G : Cᵒᵖ ⥤ GrpCat.{w}} (i : N ⟶ G) [HasWeakSheafify J (Type (max w w'))]
  [J.WEqualsLocallyBijective (Type (max w w'))]

omit [J.WEqualsLocallyBijective (Type (max w w'))] in
/-- Right multiplication by the image of `N` and the first projection have the same composite with
the projection to `G/N`. -/
@[reassoc]
theorem fst_π_eq_mulRight_π :
    fst _ _ ≫ π.{w'} J i = cosetPresheaf.mulRight.{w'} i ≫ π J i := by
  ext X ⟨⟨g⟩, ⟨n⟩⟩
  exact (π_app_mul_of_mem J i g ⟨n, rfl⟩).symm

/-- **The kernel pair of the projection to `G/N`.** If `i` is injective and the presheaf of left
cosets is separated, then `G × N ≅ G ×_{G/N} G` through `(g, n) ↦ (g, g i(n))`. -/
theorem isPullback_π (hi : Presieve.IsSeparated J (cosetPresheaf.{w'} i))
    (hinj : ∀ X, Function.Injective (i.app X)) :
    IsPullback (fst _ _) (cosetPresheaf.mulRight.{w'} i) (π.{w'} J i) (π J i) := by
  refine IsPullback.of_forall_isPullback_app fun X ↦ ?_
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩
  · exact congrArg (fun α ↦ α.app X) (fst_π_eq_mulRight_π J i)
  · -- Equal first components and equal products force equal second components.
    rintro ⟨⟨(g : G.obj X)⟩, ⟨n⟩⟩ ⟨⟨(g' : G.obj X)⟩, ⟨n'⟩⟩ ⟨h₁, h₂⟩
    obtain rfl : g = g' := congrArg ULift.down h₁
    have h₂ : g * i.app X n = g * i.app X n' := congrArg ULift.down h₂
    rw [hinj X (mul_left_cancel h₂)]
  · -- Two sections with the same class differ on the right by the image of a section of `N`.
    rintro ⟨(g : G.obj X)⟩ ⟨(g' : G.obj X)⟩ h
    obtain ⟨n, hn⟩ := (π_app_eq_iff J i hi X g g').mp h
    refine ⟨(ULift.up g, ULift.up n), rfl, congrArg ULift.up ?_⟩
    simp [hn]

end cosetSheaf

end

end TauCeti.CategoryTheory
