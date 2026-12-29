/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Locus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Subgroup
public import TauCeti.AlgebraicGeometry.IdealSheaf.IncidenceLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# The scheme of generators of a finite locally free closed subscheme

Let `E` be an elliptic curve over a scheme `S`, let `G ⊆ E` be a closed subscheme which is finite
locally free over `S`, cut out by the ideal sheaf `I`, and let `N` be a natural number. An
`S`-point `P` of `E` **generates** `G` at level `N` when the divisor `[P] + [2P] + ⋯ + [NP]` is `G`,
that is, `E.multiplesDivisor P N = I`. If `G` is a subgroup scheme, then `P` has exact order `N`,
and `G` is the cyclic subgroup which it generates
(`EllipticCurveGeom.isOfExactOrder_iff_of_multiplesDivisor_eq`).

Generating `G` is a closed condition on `P`: there is a closed subscheme of `E`, the locus
`E.generatorLocus I N`, through which a point of a base change of `E` factors exactly when it
generates the base change of `G` (`EllipticCurveGeom.multiplesDivisor_eq_comap_iff`). Regarded as a
scheme over `S` it is the **generator scheme** `E.generatorScheme I N`, and it represents the
generators of `G` on base changes of `E` (`EllipticCurveGeom.generatorPointsEquivOfIsPullback`).
For `N ≠ 0` a generator of `G` lies in `G`, so the generator scheme is a closed subscheme of `G`
(`EllipticCurveGeom.le_generatorLocus`) and is finite over `S`
(`EllipticCurveGeom.isFinite_generatorScheme_hom`). It need not be flat. No hypothesis is placed on
`S`, and `N` need not be invertible on it.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.generatorLocus E I N`: the ideal sheaf on `E` of the
  locus of points `P` with `[P] + ⋯ + [NP] = V(I)`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.generatorScheme E I N`: its closed subscheme, as a
  scheme over `S`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.generatorPointsEquivOfIsPullback`: the points of the
  generator scheme are the generators on base changes.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.multiplesDivisor_eq_comap_iff`: the universal
  property of the generator locus.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isFinite_generatorScheme_hom`: for `N ≠ 0` the
  generator scheme is finite over `S`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 1.3.7 and 1.6.2 (closed conditions on finite locally free
  closed subschemes) and §1.10 (the closed subscheme of generators).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (I : E.carrier.IdealSheafData) (N : ℕ)

/-- The ideal sheaf of the **generator locus** in `E` of a closed subscheme `V(I)`: the closed
subscheme of `E` over which the universal point `P` satisfies `[P] + ⋯ + [NP] = V(I)`. If `V(I)` is
finite locally free over `S`, then a point of a base change of `E` generates the base change of
`V(I)` exactly when the corresponding morphism to `E` factors through it
(`EllipticCurveGeom.multiplesDivisor_eq_comap_iff`). -/
noncomputable def generatorLocus : E.carrier.IdealSheafData :=
  equalityLocus (E.baseChange E.structureMap).structureMap
    ((E.baseChange E.structureMap).multiplesDivisor E.universalPoint N)
    (I.comap ((E.baseChangeIso E.structureMap).hom ≫ pullback.fst _ _))

/-- The **generator scheme** of a closed subscheme `V(I)` of `E`: the closed subscheme of `E` cut
out by the generator locus, as a scheme over `S`. If `V(I)` is finite locally free over `S`, its
points with values in a scheme `T` over `S` are the generators of the base change of `V(I)` to `T`
(`EllipticCurveGeom.generatorPointsEquivOfIsPullback`). -/
noncomputable abbrev generatorScheme : Over S :=
  Over.mk ((E.generatorLocus I N).subschemeι ≫ E.structureMap)

/-- The inclusion of the generator scheme in `E`, a closed immersion. -/
noncomputable def generatorSchemeι : E.generatorScheme I N ⟶ Over.mk E.structureMap :=
  Over.homMk (E.generatorLocus I N).subschemeι

/-- The inclusion of the generator scheme in `E` is the inclusion of the closed subscheme of the
generator locus. -/
@[simp]
theorem generatorSchemeι_left :
    (E.generatorSchemeι I N).left = (E.generatorLocus I N).subschemeι :=
  (rfl)

/-- The inclusion of the generator scheme in `E` is a closed immersion. -/
instance isClosedImmersion_generatorSchemeι_left :
    IsClosedImmersion (E.generatorSchemeι I N).left := by
  rw [generatorSchemeι_left]
  infer_instance

/-- The inclusion of the generator scheme in `E` is a monomorphism. -/
instance mono_generatorSchemeι : Mono (E.generatorSchemeι I N) :=
  Over.mono_of_mono_left _

section FiniteLocallyFree

variable {E I N} [IsFinite (I.subschemeι ≫ E.structureMap)] [Flat (I.subschemeι ≫ E.structureMap)]
  [LocallyOfFinitePresentation (I.subschemeι ≫ E.structureMap)]

/-- **The universal property of the generator locus** (Katz–Mazur, 1.6.2 and §1.10). Let `V(I)` be
finite locally free over `S`. For a pullback square of elliptic curves `g : E' ⟶ E` over
`f : S' ⟶ S`, an `S'`-point `P'` of `E'` generates the inverse image of `V(I)`, in the sense that
`[P'] + ⋯ + [NP']` is this inverse image, exactly when the morphism `S' ⟶ E` given by `P'` factors
through the generator locus. -/
theorem multiplesDivisor_eq_comap_iff {S' : Scheme.{u}} {E' : EllipticCurveGeom S'}
    {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
    (hg : IsPullback g E'.structureMap E.structureMap f) (h0 : E'.zero ≫ g = f ≫ E.zero)
    (P' : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :
    E'.multiplesDivisor P' N = I.comap g ↔ E.generatorLocus I N ≤ (P'.left ≫ g).ker := by
  -- the base change of `V(I)` to `E` is finite locally free over `E`
  have hI := I.isPullback_subschemeMap_comap _ (E.isPullback_baseChange E.structureMap)
  have := MorphismProperty.of_isPullback (P := @IsFinite) hI ‹_›
  have := MorphismProperty.of_isPullback (P := @Flat) hI ‹_›
  have := MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hI ‹_›
  -- `P'` is the base change of the universal point along `toBaseChangeSelf`
  rw [generatorLocus,
    equalityLocus_le_ker_iff_of_isPullback _ _ (isPullback_toBaseChangeSelf hg P'),
    ← multiplesDivisor_pointsPullback (isPullback_toBaseChangeSelf hg P')
      (zero_toBaseChangeSelf hg h0 P'), pointsPullback_universalPoint hg h0 P', ← comap_comp,
    toBaseChangeSelf_fst]

section BaseChange

variable {T : Over S} {E' : EllipticCurveGeom T.left} {g : E'.carrier ⟶ E.carrier}
  (hg : IsPullback g E'.structureMap E.structureMap T.hom) (h0 : E'.zero ≫ g = T.hom ≫ E.zero)

variable (I N) in
/-- **The generator scheme represents generators** (Katz–Mazur, §1.10). Let `T` be a scheme over `S`
and `g : E' ⟶ E` a morphism of elliptic curves lying over `T ⟶ S`, forming a pullback square with
the structure morphisms and carrying the zero section of `E'` to that of `E`; for instance `E'` is
the base change `E_T`. Then the `T`-points `P` of `E'` for which `[P] + ⋯ + [NP]` is the inverse
image of `V(I)` are the morphisms `T ⟶ E.generatorScheme I N` over `S`: a point `P` corresponds to
the morphism whose image in `E` is `P ≫ g`
(`generatorPointsEquivOfIsPullback_apply_left_comp`). -/
noncomputable def generatorPointsEquivOfIsPullback :
    {P : 𝟙_ (Over T.left) ⟶ Over.mk E'.structureMap // E'.multiplesDivisor P N = I.comap g} ≃
      (T ⟶ E.generatorScheme I N) :=
  closedSubschemePointsEquiv hg h0 (E.generatorLocus I N) (multiplesDivisor_eq_comap_iff hg h0)

/-- The morphism to the generator scheme of a generator `P`, followed by the inclusion in `E`, is
`P ≫ g`. -/
@[reassoc (attr := simp)]
theorem generatorPointsEquivOfIsPullback_apply_left_comp
    (P : {P : 𝟙_ (Over T.left) ⟶ Over.mk E'.structureMap //
      E'.multiplesDivisor P N = I.comap g}) :
    (generatorPointsEquivOfIsPullback I N hg h0 P).left ≫ (E.generatorLocus I N).subschemeι =
      P.val.left ≫ g :=
  closedSubschemePointsEquiv_apply_left_comp hg h0 _ _ P

/-- The generator attached to a morphism `y` from `T` to the generator scheme lies over the image of
`y` in `E`. -/
@[reassoc (attr := simp)]
theorem generatorPointsEquivOfIsPullback_symm_apply_left_comp (y : T ⟶ E.generatorScheme I N) :
    ((generatorPointsEquivOfIsPullback I N hg h0).symm y).val.left ≫ g =
      (y ≫ E.generatorSchemeι I N).left := by
  rw [Over.comp_left, generatorSchemeι_left]
  exact closedSubschemePointsEquiv_symm_apply_left_comp hg h0 _ _ y

end BaseChange

end FiniteLocallyFree

/-! ### The generator scheme lies in the subscheme -/

/-- For `N ≠ 0`, the generator locus of `V(I)` is a closed subscheme of `V(I)`, for every closed
subscheme `V(I)` of `E`: a generator of `V(I)` lies on `V(I)`. The order on ideal sheaves reverses
containment of the closed subschemes. -/
theorem le_generatorLocus [NeZero N] : I ≤ E.generatorLocus I N := by
  -- the inclusion of the generator scheme is the image in `E` of a point `P` over the generator
  -- scheme itself, whose divisor `[P] + ⋯ + [NP]` lies in the inverse image of `V(I)`
  have hg := E.isPullback_baseChange (E.generatorScheme I N).hom
  let P := (pointsBaseChangeEquiv hg (by simp)).symm (E.generatorSchemeι I N)
  have hP : P.left ≫ (E.baseChangeIso (E.generatorScheme I N).hom).hom ≫ pullback.fst _ _ =
      (E.generatorLocus I N).subschemeι := pointsBaseChangeEquiv_symm_apply_left_comp hg _ _
  have h : incidenceLocus (E.baseChange E.structureMap).structureMap
      (I.comap ((E.baseChangeIso E.structureMap).hom ≫ pullback.fst _ _))
      ((E.baseChange E.structureMap).multiplesDivisor E.universalPoint N) ≤
        (P.left ≫ (E.baseChangeIso (E.generatorScheme I N).hom).hom ≫ pullback.fst _ _).ker := by
    rw [hP, ker_subschemeι, generatorLocus, equalityLocus_eq_sup]
    exact le_sup_right
  rw [incidenceLocus_le_ker_iff_of_isPullback _ _ (isPullback_toBaseChangeSelf hg P),
    ← multiplesDivisor_pointsPullback (isPullback_toBaseChangeSelf hg P)
      (zero_toBaseChangeSelf hg (by simp) P), pointsPullback_universalPoint hg (by simp) P,
    ← comap_comp, toBaseChangeSelf_fst] at h
  -- and `P` lies on its divisor
  have h' := h.trans (multiplesDivisor_le_ker (a := 0) (NeZero.pos N))
  rwa [zero_add, pow_one, ← le_map_iff_comap_le, map_ker, hP, ker_subschemeι] at h'

/-- **The generator scheme is finite** over `S` for `N ≠ 0` and `V(I)` finite over `S`: it is a
closed subscheme of `V(I)`. -/
instance isFinite_generatorScheme_hom [IsFinite (I.subschemeι ≫ E.structureMap)] [NeZero N] :
    IsFinite (E.generatorScheme I N).hom := by
  dsimp only [generatorScheme, Over.mk_hom]
  rw [← inclusion_subschemeι (E.le_generatorLocus I N), Category.assoc]
  infer_instance

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
