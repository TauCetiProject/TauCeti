/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Algebraic
public import TauCeti.AlgebraicGeometry.Stack.Quotient.Basic
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal
import TauCeti.AlgebraicGeometry.Stack.Algebraic.OfSmoothAtlas
import TauCeti.AlgebraicGeometry.Stack.Representable.Descent.IsAffineHom
import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Comp

/-!
# Algebraicity of quotient stacks of groupoids

Let `𝒢 = (X, R, s, t, e, c, i)` be a groupoid object in presheaves of sets on schemes whose
pseudofunctor `T ↦ (X(T), R(T))` is a prestack for the fppf topology, with `X` an fppf sheaf, and
let `[X/R]` be its quotient stack `TauCeti.AlgebraicGeometry.StackInGroupoids.quotient 𝒢`.

If `R` is affine over `X` through the source `s`, with a further property `Q` which satisfies fppf
descent, then `X ⟶ [X/R]` is representable by affine morphisms of schemes with `Q`: it is so after
base change along itself, because `X ×_[X/R] X` is `R`, and `X ⟶ [X/R]` has sections locally for the
fppf topology. If moreover `X` is an algebraic space and `s` is smooth, then `X ⟶ [X/R]` is smooth
and surjective and the composite of an étale atlas `U ⟶ X` with it is a smooth atlas, so that
`[X/R]` is an algebraic stack.

That `s` is affine is used for the effectivity of descent. For a groupoid in algebraic spaces with
`s` and `t` only smooth, or only flat and locally of finite presentation, the quotient stack is
algebraic too (Stacks, Theorem 97.17.2 (06FI)), but the proof needs that fppf sheaves which are fppf
locally algebraic spaces are algebraic spaces; that case is not treated here.

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.quotient.representableProperty_presheaf_π`:
  properties of affine morphisms pass from `s` to `X ⟶ [X/R]`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.quotient.smoothAtlas_comp_π`: étale atlases of `X`
  give smooth atlases of `[X/R]`.
* `TauCeti.AlgebraicGeometry.IsAlgebraicStack.quotient`: the quotient stack is algebraic.

## References

* [Stacks Project, Theorem 94.17.3](https://stacks.math.columbia.edu/tag/04TK)
-/

public section

open CategoryTheory Limits Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory (GroupoidObject)
open TauCeti.CategoryTheory.GroupoidObject (toPseudofunctor)

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

namespace StackInGroupoids.quotient

variable {𝒢 : GroupoidObject.{u} Scheme.{u}}
  [(toPseudofunctor.{u + 1} 𝒢).IsPrestack Scheme.fppfTopology]
  (hX : Presheaf.IsSheaf Scheme.fppfTopology 𝒢.X)

/-- **Properties of affine morphisms pass from the source map to the quotient.** Let `Q` be a
property of affine morphisms of schemes which is stable under base change, local on the target and
satisfies fppf descent. If `s : R ⟶ X` is representable by morphisms of schemes with `Q`, so is the
projection `X ⟶ [X/R]`. -/
theorem representableProperty_presheaf_π {Q : MorphismProperty Scheme.{u}}
    [Q.IsStableUnderBaseChange] [IsZariskiLocalAtTarget Q]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)] (hQ : Q ≤ @IsAffineHom)
    (hs : Q.presheaf 𝒢.s) :
    RepresentableProperty Q.presheaf (π 𝒢 hX) :=
  twoFiberProduct.representableProperty_presheaf_of_fst_of_le_isAffineHom hQ (π 𝒢 hX) (π 𝒢 hX)
    ((representableProperty_fst_π_iff hX _).2
      ((representableProperty_presheaf_ofSheafMap_iff _).2 hs))

/-- **Smooth atlases of quotient stacks.** Let `𝒢 = (X, R, s, t, e, c, i)` be a groupoid of fppf
sheaves whose source map `s` is representable by smooth affine morphisms of schemes, and let
`a : U ⟶ X` be an étale atlas. The composite `U ⟶ X ⟶ [X/R]` is a smooth atlas. -/
theorem smoothAtlas_comp_π
    (hs : (@Smooth ⊓ @IsAffineHom : MorphismProperty Scheme.{u}).presheaf 𝒢.s) {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ 𝒢.X} (ha : Spaces.EtaleAtlas a) :
    SmoothAtlas ((ofSheafMap (F := Scheme.fppfTopology.yoneda.obj U) (G := ⟨𝒢.X, hX⟩) ⟨a⟩ :
      (ofScheme U).toSchPseudofunctor ⟶ (ofSheaf ⟨𝒢.X, hX⟩).toSchPseudofunctor) ≫ π 𝒢 hX) := by
  -- Instance search does not find the stability properties of intersections of properties, nor
  -- apply Mathlib's locality instances to these properties, so both are supplied by name.
  let P : MorphismProperty Scheme.{u} := @Smooth ⊓ @Surjective
  let Q : MorphismProperty Scheme.{u} := P ⊓ @IsAffineHom
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} := ⟨fun _ _ _ _ ↦ inferInstance⟩
  have : IsZariskiLocalAtTarget @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth) (Q := @RingHom.Smooth)
  have : P.IsStableUnderBaseChange := .inf
  have : P.IsStableUnderComposition := .inf
  have : IsZariskiLocalAtTarget P := .inf _ _
  have : P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := .inf
  have : Q.IsStableUnderBaseChange := .inf
  have : IsZariskiLocalAtTarget Q := .inf _ _
  have : Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := .inf
  -- The base changes of `s` are surjective because the identities `e : X ⟶ R` are a section of `s`.
  have hs' : Q.presheaf 𝒢.s := MorphismProperty.relative.of_exists fun _ g ↦
    have := hs.rep.isSplitEpi_snd g
    have : Surjective (section_ (hs.rep.snd g) ≫ hs.rep.snd g) := by
      rw [IsSplitEpi.id]; infer_instance
    ⟨_, _, _, hs.rep.isPullback g, ⟨(hs.property_snd g).1, .of_comp (section_ (hs.rep.snd g)) _⟩,
      (hs.property_snd g).2⟩
  have hπ := (representableProperty_presheaf_π hX (Q := Q) inf_le_right hs').of_le
    (MorphismProperty.relative_monotone inf_le_left)
  have ha' : P.presheaf a :=
    ⟨ha.relativelyRepresentable, fun _ _ g _ snd h ↦
      have : Etale snd := ha.etale.property _ _ _ h
      ⟨inferInstance, ha.surjective.property _ _ _ h⟩⟩
  exact .of_presheaf (((representableProperty_presheaf_ofSheafMap_iff _).2 ha').comp hπ)

end StackInGroupoids.quotient

/-- **Quotient stacks are algebraic.** Let `𝒢 = (X, R, s, t, e, c, i)` be a groupoid in fppf sheaves
on schemes for which `X` is an algebraic space, for instance a scheme, and `s : R ⟶ X` is
representable by smooth affine morphisms of schemes. Then the quotient stack `[X/R]` is an algebraic
stack (the case of an affine source map of Stacks, Theorem 94.17.3 (04TK)). -/
theorem IsAlgebraicStack.quotient (𝒢 : GroupoidObject.{u} Scheme.{u})
    [(toPseudofunctor.{u + 1} 𝒢).IsPrestack Scheme.fppfTopology]
    (hX : Spaces.IsAlgebraicSpace 𝒢.X)
    (hs : (@Smooth ⊓ @IsAffineHom : MorphismProperty Scheme.{u}).presheaf 𝒢.s) :
    IsAlgebraicStack (StackInGroupoids.quotient 𝒢) := by
  obtain ⟨U, a, ha⟩ := hX.exists_etaleAtlas
  exact .of_smoothAtlas (StackInGroupoids.quotient.smoothAtlas_comp_π hX.isSheaf hs ha)

end TauCeti.AlgebraicGeometry
