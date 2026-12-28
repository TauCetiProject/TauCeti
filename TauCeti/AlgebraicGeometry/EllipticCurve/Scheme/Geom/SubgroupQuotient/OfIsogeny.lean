/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.EllipticCurve
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Pointed
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair

/-!
# Isogenies of elliptic curves are quotients by their kernels

Let `f : E ⟶ E'` be an isogeny of elliptic curves over a scheme `S`. Then `f` is a quotient of `E`
by translations along its kernel (`EllipticCurveGeom.quotientOfIsogeny`). Hence `f` factors as the
projection of `E` onto any quotient `E/ker f` followed by an isomorphism `E/ker f ≅ E'` of elliptic
curves (`EllipticCurveGeom.SubgroupQuotient.existsUnique_iso_ellipticProjectionHom_comp_eq`).

Conversely the projection onto a quotient `E/C` followed by an isomorphism is an isogeny with kernel
`C`. So, for a closed subscheme `C` of `E`, an isogeny `E ⟶ E'` with kernel `C` exists exactly when
there is a quotient of `E` by `C` isomorphic to `E'` as an elliptic curve over `S`
(`EllipticCurveGeom.exists_isIsogeny_kernelIdeal_eq_iff`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.4 and §3.4.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Corollary III.4.11 and Proposition III.4.12.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} {E E' : EllipticCurveGeom S}

/-- The kernel pair of a homomorphism of elliptic curves is translation along its kernel. -/
theorem isKernelPair_subschemeTranslation_kernelIdeal (f : E.toCommGrp ⟶ E'.toCommGrp) :
    IsKernelPair f.hom.hom.hom.left
      (pullback.fst E.structureMap ((kernelIdeal f).subschemeι ≫ E.structureMap))
      (E.subschemeTranslation (kernelIdeal f)) := by
  let i : Over.mk ((kernelIdeal f).subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap :=
    Over.homMk (kernelIdeal f).subschemeι
  have h1 : IsPullback i (toUnit _) f.hom.hom.hom η[Over.mk E'.structureMap] := by
    apply IsPullback.of_map_of_faithful (Over.forget S)
    simpa [i] using isPullback_subschemeι_kernelIdeal f
  simpa only [Over.forget_map, Over.fst_left, Over.mk_hom, subschemeTranslation_def, i] using
    (isKernelPair_rightTranslationAlong_of_isPullback_one _ i h1).map (Over.forget S)

/-- **An isogeny is a quotient by its kernel**: the target of an isogeny `f : E ⟶ E'` of elliptic
curves is a quotient of `E` by translations along the kernel of `f`, with projection `f`. -/
@[expose, simps]
noncomputable def quotientOfIsogeny (f : E.toCommGrp ⟶ E'.toCommGrp) [IsIsogeny f] :
    E.SubgroupQuotient (kernelIdeal f) where
  carrier := E'.carrier
  π := f.hom.hom.hom.left
  structureMap := E'.structureMap
  π_structureMap := hom_hom_hom_left_comp_structureMap f
  isKernelPair := isKernelPair_subschemeTranslation_kernelIdeal f
  isFinite := inferInstance
  flat := inferInstance
  surjective := inferInstance
  locallyOfFinitePresentation := inferInstance

namespace SubgroupQuotient

variable {I : E.carrier.IdealSheafData}

/-- **The kernel of the projection onto a quotient by `C` is `C`.** -/
@[simp]
theorem kernelIdeal_ellipticProjectionHom (Q : E.SubgroupQuotient I) :
    kernelIdeal Q.ellipticProjectionHom = I :=
  kernelIdeal_eq_of_isPullback _ Q.isPullback_subschemeι_ellipticProjectionHom

/-- **An isogeny factors through the quotient by its kernel**: if `Q` is a quotient of `E` by the
kernel of an isogeny `f : E ⟶ E'`, there is a unique isomorphism of elliptic curves `Q ≅ E'` whose
composite with the projection is `f`. -/
theorem existsUnique_iso_ellipticProjectionHom_comp_eq (Q : E.SubgroupQuotient I)
    (f : E.toCommGrp ⟶ E'.toCommGrp) [IsIsogeny f] (hf : kernelIdeal f = I) :
    ∃! e : Q.toEllipticCurveGeom.toCommGrp ≅ E'.toCommGrp, Q.ellipticProjectionHom ≫ e.hom = f := by
  subst hf
  obtain ⟨e, he⟩ : ∃ e : Q.toEllipticCurveGeom.carrier ≅ E'.carrier,
      Q.ellipticProjectionHom.hom.hom.hom.left ≫ e.hom = f.hom.hom.hom.left := by
    rw [ellipticProjectionHom_left]
    exact (Q.existsUnique_iso (quotientOfIsogeny f)).exists
  have : Epi Q.ellipticProjectionHom.hom.hom.hom.left := Flat.epi_of_flat_of_surjective _
  have hs : e.hom ≫ E'.structureMap = Q.toEllipticCurveGeom.structureMap := by
    rw [← cancel_epi Q.ellipticProjectionHom.hom.hom.hom.left, reassoc_of% he,
      hom_hom_hom_left_comp_structureMap, hom_hom_hom_left_comp_structureMap]
  have hz : Q.toEllipticCurveGeom.zero ≫ e.hom = E'.zero := by
    rw [← zero_comp_hom_hom_hom_left Q.ellipticProjectionHom, Category.assoc, he,
      zero_comp_hom_hom_hom_left]
  refine ⟨isoOfPointedIso e hs hz, hom_ext_left _ (by simpa using he), fun e' he' ↦ ?_⟩
  refine Iso.ext (hom_ext_left _ ?_)
  rw [← cancel_epi Q.ellipticProjectionHom.hom.hom.hom.left, isoOfPointedIso_hom_hom_hom_hom_left,
    he]
  exact congrArg (fun k ↦ k.hom.hom.hom.left) he'

end SubgroupQuotient

/-- **Isogenies with a given kernel.** For a closed subscheme `C` of an elliptic curve `E` over `S`,
there is an isogeny `E ⟶ E'` with kernel `C` exactly when some quotient of `E` by `C` is isomorphic
to `E'` as an elliptic curve over `S`. -/
theorem exists_isIsogeny_kernelIdeal_eq_iff {I : E.carrier.IdealSheafData} :
    (∃ f : E.toCommGrp ⟶ E'.toCommGrp, IsIsogeny f ∧ kernelIdeal f = I) ↔
      ∃ Q : E.SubgroupQuotient I, Nonempty (Q.toEllipticCurveGeom.toCommGrp ≅ E'.toCommGrp) := by
  constructor
  · rintro ⟨f, _, rfl⟩
    exact ⟨quotientOfIsogeny f,
      ⟨((quotientOfIsogeny f).existsUnique_iso_ellipticProjectionHom_comp_eq f rfl).choose⟩⟩
  · rintro ⟨Q, ⟨e⟩⟩
    have : Mono e.hom.hom.hom.hom.left :=
      have := isIso_iff_isIso_hom_hom_hom_left.mp (inferInstance : IsIso e.hom)
      inferInstance
    exact ⟨Q.ellipticProjectionHom ≫ e.hom, inferInstance, by simp⟩

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
