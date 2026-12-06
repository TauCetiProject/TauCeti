/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

import Mathlib.AlgebraicGeometry.SpreadingOut
import TauCeti.Algebra.Ring.Hom

/-!
# Lifting valuative squares over a separated target

Let `f : X ⟶ Y` be a morphism to a separated scheme, for instance an affine one, and let `R` be a
valuation ring with fraction field `K`. To verify the existence part of the valuative criterion
for `f`, one extends `K`-points of `X` to `R`-points. When the `K`-point comes from a ring map
`φ : A → K` through some morphism `Spec A ⟶ X`, for instance an affine chart of `X`, it extends as
soon as `φ` takes values in `R`: compose `Spec R ⟶ Spec A` with the chart. The resulting `R`-point
lies over the given `R`-point of `Y` automatically, because both are morphisms `Spec R ⟶ Y` that
agree on `Spec K`, and such morphisms are equal when `Y` is separated (the uniqueness part of the
valuative criterion).

This reduces the valuative criterion for a scheme covered by affine charts to a statement about
ring maps out of the chart rings, as in the proof that the projective line is universally closed.

In the other direction, let `f : X ⟶ Y` be universally closed and locally of finite type, with `Y`
integral. A dominant section over the generic point gives a dominant section over an open
neighbourhood of each point `y` whose local ring is a valuation ring. The proof uses the existence
part of the criterion over `Spec 𝒪_{Y,y}` and then spreads out the lift. For a modification with
reduced source and integral target, this gives an isomorphism near every such point, including
every codimension-one point when the target is normal and locally Noetherian.

## Main results

* `AlgebraicGeometry.ValuativeCommSq.hasLift_of_specMap_comp`: a valuative square over a morphism
  to a separated scheme has a lift as soon as its `K`-point factors through some `Spec A` by a
  ring map `A → K` with image in `R`.
* `AlgebraicGeometry.Scheme.Hom.exists_isDominant_section_of_valuationRing`: if a universally closed
  morphism locally of finite type has a dominant section over the generic point of its integral
  target, it has a dominant section near every point whose local ring is a valuation ring.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem II.4.7.
* The Stacks Project, Tag 01KF, the valuative criterion for universal closedness.
* `AlgebraicGeometry.Scheme.Hom.exists_isDominant_section_of_valuationRing` adapts
  `QPainleve/AlgebraicGeometry/SpreadingOut.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.ValuativeCommSq

universe u

/-- **A valuative square over a morphism to a separated scheme lifts once its `K`-point factors
through `R`**: if the `K`-point `S.i₁` of `X` is `Spec φ` followed by a morphism `Spec A ⟶ X`, and
`φ : A ⟶ K` takes values in the valuation ring `R`, then the square has a lift. -/
theorem hasLift_of_specMap_comp {X Y : Scheme.{u}} [Y.IsSeparated] {f : X ⟶ Y}
    (S : ValuativeCommSq f) {A : CommRingCat.{u}} (c : Spec A ⟶ X) (φ : A ⟶ .of S.K)
    (hφ : Spec.map φ ≫ c = S.i₁) (hR : ∀ a, IsLocalization.IsInteger S.R (φ a)) :
    S.commSq.HasLift := by
  -- `φ` factors through `R`, as `σ : A ⟶ R`.
  let σ : A ⟶ .of S.R := CommRingCat.ofHom
    (φ.hom.codRestrictOfInjective (algebraMap S.R S.K) (IsFractionRing.injective S.R S.K) hR)
  have h₁ : Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ Spec.map σ ≫ c = S.i₁ := by
    rw [← Spec.map_comp_assoc, ← hφ]
    congr 2
    ext a
    exact φ.hom.codRestrictOfInjective_comp_apply (algebraMap S.R S.K)
      (IsFractionRing.injective S.R S.K) hR a
  refine ⟨⟨⟨Spec.map σ ≫ c, h₁, ?_⟩⟩⟩
  -- Both morphisms `Spec R ⟶ Y` lift the same valuative square over `Y ⟶ ⊤_`, and such lifts
  -- are unique because `Y` is separated.
  let S' : ValuativeCommSq (terminal.from Y) :=
    ⟨S.R, S.K, S.i₁ ≫ f, terminal.from _, ⟨terminal.hom_ext _ _⟩⟩
  have := IsSeparated.valuativeCriterion (terminal.from Y) S'
  exact congrArg CommSq.LiftStruct.l (Subsingleton.elim (α := S'.commSq.LiftStruct)
    ⟨(Spec.map σ ≫ c) ≫ f, by simpa using h₁ =≫ f, terminal.hom_ext _ _⟩
    ⟨S.i₂, S.commSq.w.symm, terminal.hom_ext _ _⟩)

end AlgebraicGeometry.ValuativeCommSq

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- **Dominant sections near valuation-ring points.** Let `f : X ⟶ Y` be universally closed and
locally of finite type with `Y` integral, and let `s` be a dominant section of `f` over the generic
point of `Y`. At each point `y` of `Y` whose local ring is a valuation ring, `f` has a dominant
section over an open neighbourhood of `y`. -/
theorem exists_isDominant_section_of_valuationRing {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral Y]
    [UniversallyClosed f] [LocallyOfFiniteType f] (y : Y) [ValuationRing (Y.presheaf.stalk y)]
    (s : Spec Y.functionField ⟶ X) [IsDominant s]
    (hs : s ≫ f = Y.fromSpecStalk (genericPoint Y)) :
    ∃ (U : Y.Opens) (_ : y ∈ U) (g : U.toScheme ⟶ X), g ≫ f = U.ι ∧ IsDominant g := by
  have hsq : s ≫ f = Spec.map (CommRingCat.ofHom
      (algebraMap (Y.presheaf.stalk y) Y.functionField)) ≫ Y.fromSpecStalk y := by
    rw [hs, ← SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes y),
      RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  -- The valuative criterion extends `s` over `Spec 𝒪_{Y,y}`.
  let sq : ValuativeCommSq f :=
    { R := Y.presheaf.stalk y
      domain := inferInstanceAs (IsDomain (Y.presheaf.stalk y))
      valuationRing := ‹ValuationRing (Y.presheaf.stalk y)›
      K := Y.functionField
      i₁ := s
      i₂ := Y.fromSpecStalk y
      commSq := ⟨hsq⟩ }
  let l := ((UniversallyClosed.eq_valuativeCriterion.le _ _ f inferInstance).1 sq).exists_lift.some
  -- Since `f` is locally of finite type, the extension spreads out over a neighbourhood of `y`.
  obtain ⟨U, hy, g, hl, hg⟩ :=
    spread_out_of_isGermInjective' (𝟙 Y) f (x := y) l.l (by simpa using l.fac_right)
  let i := Spec.map (CommRingCat.ofHom
    (algebraMap (Y.presheaf.stalk y) Y.functionField)) ≫ U.fromSpecStalkOfMem y hy
  have he : i ≫ g = s := by
    rw [Category.assoc, ← hl]
    exact l.fac_left
  have : IsDominant (i ≫ g) := he ▸ ‹IsDominant s›
  exact ⟨U, hy, g, by simpa using hg, IsDominant.of_comp i g⟩

end AlgebraicGeometry.Scheme.Hom
