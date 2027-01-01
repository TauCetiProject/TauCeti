/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.ProjectionTorsor
import TauCeti.AlgebraicGeometry.Descent.Fppf.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent

/-!
# Geometry of a scheme that represents a homogeneous quotient

Let `G = Spec H` be an affine group scheme over a commutative ring `R` and `N` the closed subgroup
defined by a Hopf ideal `I`. Suppose that the fppf quotient `G / N` is a scheme `X`. Then `X` is
quasi-compact and separated over `R`, and smooth if `G` and `N` are smooth. For the first two, `N`
need not be flat, because `G ⟶ X` generates an fppf covering sieve in any case.

## Main results

* `CommHopfAlgCat.quasiCompact_overHom_of_fppfHomogeneousQuotient_iso`: `X` is quasi-compact over
  `R`.
* `CommHopfAlgCat.isSeparated_overHom_of_fppfHomogeneousQuotient_iso`: `X` is separated over `R`.
* `CommHopfAlgCat.smooth_overHom_of_smooth_of_fppfHomogeneousQuotient_iso`: `X` is smooth over `R`
  if `G` and `N` are.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé VI_B, 9.2, parts (x) and
  (xii).
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory TauCeti
open scoped CategoryTheory.Obj MonObj

universe u

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

variable {R : Type u} [CommRing R] (H : CommHopfAlgCat.{u} R) (I : HopfIdeal R H)
  {X : Over (Spec (CommRingCat.of R))}
  (e : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)

include H I e

/-- A scheme that represents the quotient of an affine group by a closed subgroup is quasi-compact
over the base. The subgroup need not be flat. -/
theorem quasiCompact_overHom_of_fppfHomogeneousQuotient_iso : QuasiCompact X.hom := by
  let q := representedQuotientProjection H I e
  have : QuasiCompact (q.left ≫ X.hom) := by
    simp only [Over.w q, OverClass.asOver_hom, specOverSpec_over]
    -- The source is still written `((Spec H).asOver (Spec R)).left`, which is `Spec H` by
    -- `OverClass.asOver_left`. This can't be rewritten, because the type of the morphism depends on
    -- it, so the last step is closed by `exact`.
    exact inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R H))))
  exact QuasiCompact.of_comp_surjective q.left X.hom

/-- A scheme that represents the quotient of an affine group by a closed subgroup is separated over
the base. The subgroup need not be flat. -/
theorem isSeparated_overHom_of_fppfHomogeneousQuotient_iso : IsSeparated X.hom := by
  let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))
  let q : G ⟶ X := representedQuotientProjection H I e
  let i := (Spec.map (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
    (Spec (CommRingCat.of R))
  have hi : IsClosedImmersion i.left := by
    rw [show i = (quotientSpecι H I).hom.hom from (quotientSpecι_hom_hom H I).symm]
    exact isClosedImmersion_quotientSpecι H I
  have hG : IsKernelPair (q.left ≫ X.hom) (fst G G).left (snd G G).left := by
    simpa only [Over.w, Over.fst_left, Over.snd_left] using IsPullback.of_hasPullback G.hom G.hom
  -- The kernel pair of `q` is `(g, n) ↦ (g, g * n)`, which is a base change of `N ⟶ G`.
  have hq := (isPullback_representedQuotientTorsor H I e).map (Over.forget _)
  have hshift := (GrpObj.isPullback_universalShift i).map (Over.forget _)
  simp only [Over.forget_map] at hq hshift
  refine (isSeparated_iff_of_isKernelPair (k := (GrpObj.universalShift i).left)
    (generate_singleton_representedQuotientProjection_left_mem_fppfTopology H I e) hq hG ?_ ?_).2
    (MorphismProperty.of_isPullback hshift.flip hi)
  · rw [← Over.comp_left, GrpObj.universalShift_fst]
  · rw [← Over.comp_left, GrpObj.universalShift_snd]

/-- A scheme that represents the quotient of a smooth affine group by a smooth closed subgroup is
smooth over the base. The hypothesis on `N` is about `(quotientSpec H I).X.hom`, the form in which
the projection `G ⟶ X` inherits it. The one on `G` is about `Spec H ⟶ Spec R` itself, since no
group structure on `G` enters. -/
theorem smooth_overHom_of_smooth_of_fppfHomogeneousQuotient_iso [Smooth (quotientSpec H I).X.hom]
    [Smooth (Spec.map (CommRingCat.ofHom (algebraMap R H)))] : Smooth X.hom := by
  let q := representedQuotientProjection H I e
  have : Smooth (q.left ≫ X.hom) := by
    simp only [Over.w q, OverClass.asOver_hom, specOverSpec_over]
    -- Again `OverClass.asOver_left` identifies the source with `Spec H`.
    exact inferInstanceAs (Smooth (Spec.map (CommRingCat.ofHom (algebraMap R H))))
  have := LocallyOfFinitePresentation.of_comp_surjective q.left X.hom
  exact Smooth.of_comp_surjective q.left X.hom

end CommHopfAlgCat
