/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.Hom
import TauCeti.RingTheory.Ideal.Quotient.KerEquiv

/-!
# Affine analytic closed inclusions

Adding polynomial equations to an affine analytic model gives a map of the local models over
`ℂ`. On stalks it is the quotient factor map for the two extended germ ideals, retaining the
actual ideals and their nilpotents.

## Main results

* `TauCeti.affineClosedInclusion` is the analytic inclusion for nested polynomial ideals.
* `TauCeti.affineClosedInclusion_stalkMap_surjective` gives surjectivity on stalks.
* `TauCeti.affineClosedInclusion_hom_left_comp_toSpecQuotient` identifies the map on comparisons
  with the morphism of spectra of the quotient factor.
* `AlgHom.exists_toComplexAnalyticSpaceMap_eq_comp_affineClosedInclusion` describes the map
  induced by a surjection of polynomial quotient algebras.

## References

* SGA 1, Exposé XII, §3.
* Axiom Math, `MMP`,
  [`exists_stalk_ringEquiv_quotient_of_isClosedImmersion`](https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/MMP/AlgebraicGeometry/AnalytificationClosedImmersion.lean#L166-L187)
  (statement reference for the local comparison).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopCat.Presheaf TopologicalSpace
open scoped Manifold

universe u

namespace TauCeti

variable {n : ℕ}
local notation "𝒫" => MvPolynomial (Fin n) ℂ
local notation "𝒰" => (⊤ : Opens (Fin n → ℂ))
local notation "𝒪" => TopCat.Sheaf.presheaf (C := CommRingCat)
  (holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) 𝒰)

/-- The inclusion of the affine complex analytic space of `J` into that of `I`, for nested
polynomial ideals in the same ambient affine space. -/
def affineClosedInclusion {I J : Ideal 𝒫} (h : I ≤ J) :
    J.toComplexAnalyticSpace.{u} ⟶ I.toComplexAnalyticSpace.{u} :=
  ObjectProperty.homMk (eqToHom (Ideal.toComplexAnalyticSpace_obj.{u} J) ≫
    closedAnalyticSubspace.inclusion (Ideal.toHolomorphic_mono h) ≫
    eqToHom (Ideal.toComplexAnalyticSpace_obj.{u} I).symm)

/-- The morphism over the complex base, expressed in the closed analytic local models. -/
theorem affineClosedInclusion_hom {I J : Ideal 𝒫} (h : I ≤ J) :
    (affineClosedInclusion.{u} h).hom = eqToHom (Ideal.toComplexAnalyticSpace_obj.{u} J) ≫
      closedAnalyticSubspace.inclusion (Ideal.toHolomorphic_mono h) ≫
      eqToHom (Ideal.toComplexAnalyticSpace_obj.{u} I).symm := (rfl)

/-- The affine closed inclusion for equal defining ideals is the identity. -/
@[simp]
theorem affineClosedInclusion_refl (I : Ideal 𝒫) :
    affineClosedInclusion.{u} (le_rfl : I ≤ I) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  simp [affineClosedInclusion_hom]

/-- Composing affine closed inclusions gives the inclusion for transitive containment. -/
@[simp, reassoc (attr := simp)]
theorem affineClosedInclusion_comp {I J K : Ideal 𝒫} (hIJ : I ≤ J) (hJK : J ≤ K) :
    affineClosedInclusion.{u} hJK ≫ affineClosedInclusion.{u} hIJ =
      affineClosedInclusion.{u} (hIJ.trans hJK) := by
  apply ObjectProperty.hom_ext
  simp [affineClosedInclusion_hom, Category.assoc]

/-- The underlying morphism of locally ringed spaces is the inclusion of the local models
transported along the canonical identifications. -/
theorem affineClosedInclusion_hom_left {I J : Ideal 𝒫} (h : I ≤ J) :
    (affineClosedInclusion.{u} h).hom.left =
      (J.toComplexAnalyticSpaceLeftIso.{u}).hom ≫
        (closedAnalyticSubspace.inclusion (Ideal.toHolomorphic_mono h)).left ≫
        (I.toComplexAnalyticSpaceLeftIso.{u}).inv := by
  simp only [affineClosedInclusion_hom, Over.comp_left, Over.eqToHom_left,
    Ideal.toComplexAnalyticSpaceLeftIso_hom, Ideal.toComplexAnalyticSpaceLeftIso_inv]
  -- The transports use equalities of the same locally ringed spaces by proof irrelevance.
  rfl

private theorem affineClosedInclusion_comp_modelIso_hom {I J : Ideal 𝒫} (h : I ≤ J) :
    (affineClosedInclusion.{u} h).hom.left ≫ (I.toComplexAnalyticSpaceLeftIso.{u}).hom =
      (J.toComplexAnalyticSpaceLeftIso.{u}).hom ≫
        (closedAnalyticSubspace.inclusion (Ideal.toHolomorphic_mono h)).left := by
  rw [affineClosedInclusion_hom_left]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem toComplexAnalyticSpaceLeftIso_hom_base_affineClosedInclusion
    {I J : Ideal 𝒫} (h : I ≤ J)
    (x : (J.toComplexAnalyticSpace.{u}).obj.left) :
    I.toComplexAnalyticSpaceLeftIso.hom.base ((affineClosedInclusion h).hom.left.base x) =
      ULift.up (Set.inclusion (closedAnalyticSubspace.zeroLocus_anti_mono
        (Ideal.toHolomorphic_mono h)) (J.toComplexAnalyticSpaceLeftIso.hom.base x).down) :=
  (congrArg (fun m ↦ m.base x) (affineClosedInclusion_comp_modelIso_hom h)).trans
    (closedAnalyticSubspace.inclusion_base _ _)

/-- In zero-locus coordinates the affine closed inclusion acts by subset inclusion. -/
@[simp]
theorem toComplexAnalyticSpaceHomeomorph_affineClosedInclusion {I J : Ideal 𝒫} (h : I ≤ J)
    (x : (J.toComplexAnalyticSpace.{u}).obj.left) :
    Ideal.toComplexAnalyticSpaceHomeomorph I ((affineClosedInclusion h).hom.left.base x) =
      ULift.up (Set.inclusion (closedAnalyticSubspace.zeroLocus_anti_mono
        (Ideal.toHolomorphic_mono h)) (Ideal.toComplexAnalyticSpaceHomeomorph J x).down) := by
  rw [Ideal.toComplexAnalyticSpaceHomeomorph_apply, Ideal.toComplexAnalyticSpaceHomeomorph_apply]
  have hbase := toComplexAnalyticSpaceLeftIso_hom_base_affineClosedInclusion h x
  simp only [Ideal.toComplexAnalyticSpaceLeftIso_hom] at hbase
  exact hbase

/-- Source and image of the affine closed inclusion have the same ambient point for taking
holomorphic germs. -/
theorem toComplexAnalyticSpaceLeftIso_hom_base_affineClosedInclusion_val
    {I J : Ideal 𝒫} (h : I ≤ J)
    (x : (J.toComplexAnalyticSpace.{u}).obj.left) :
    (I.toComplexAnalyticSpaceLeftIso.hom.base
      ((affineClosedInclusion h).hom.left.base x)).down.val =
      (J.toComplexAnalyticSpaceLeftIso.hom.base x).down.val :=
  congrArg (fun z ↦ z.down.val) (toComplexAnalyticSpaceLeftIso_hom_base_affineClosedInclusion h x)

/-- The affine closed inclusion is a closed embedding on points. -/
theorem isClosedEmbedding_affineClosedInclusion_base {I J : Ideal 𝒫} (h : I ≤ J) :
    Topology.IsClosedEmbedding ((affineClosedInclusion.{u} h).hom.left.base : _ → _) := by
  rw [affineClosedInclusion_hom_left]
  simp only [LocallyRingedSpace.comp_base, TopCat.coe_comp]
  let eJ := LocallyRingedSpace.forgetToTop.mapIso J.toComplexAnalyticSpaceLeftIso.{u}
  let eI := LocallyRingedSpace.forgetToTop.mapIso I.toComplexAnalyticSpaceLeftIso.{u}
  exact ((TopCat.homeoOfIso eI).symm.isClosedEmbedding.comp
    (closedAnalyticSubspace.isClosedEmbedding_inclusion_base (Ideal.toHolomorphic_mono h))).comp
      (TopCat.homeoOfIso eJ).isClosedEmbedding

/-- In affine stalk coordinates, the inclusion sends a germ class to its class modulo the larger
extended ideal. The point formula identifies the ambient germs at the two points. -/
theorem toComplexAnalyticSpaceStalkEquiv_stalkMap_affineClosedInclusion
    {I J : Ideal 𝒫} (h : I ≤ J) (x : (J.toComplexAnalyticSpace.{u}).obj.left)
    (s : (I.toComplexAnalyticSpace.{u}).obj.left.presheaf.stalk
      ((affineClosedInclusion h).hom.left.base x)) :
    J.toComplexAnalyticSpaceStalkEquiv x ((affineClosedInclusion h).hom.left.stalkMap x s) =
      Ideal.Quotient.factor ((𝒪).stalkIdeal_mono (Ideal.toHolomorphic_mono h)
        (J.toComplexAnalyticSpaceLeftIso.hom.base x).down.val)
        (cast (congrArg (fun p : 𝒰 ↦ (𝒪).stalk p ⧸ (𝒪).stalkIdeal I.toHolomorphic p)
          (toComplexAnalyticSpaceLeftIso_hom_base_affineClosedInclusion_val h x))
          (I.toComplexAnalyticSpaceStalkEquiv _ s)) := by
  let eI := I.toComplexAnalyticSpaceLeftIso.{u}
  let eJ := J.toComplexAnalyticSpaceLeftIso.{u}
  let f := (affineClosedInclusion h).hom.left
  let hIJ := Ideal.toHolomorphic_mono h
  let g := (closedAnalyticSubspace.inclusion.{u} hIJ).left
  let z := (eJ.hom.base x).down
  let P := (closedAnalyticSubspace.toOver.{u} I.toHolomorphic).left.presheaf
  let t := (asIso (eI.hom.stalkMap (f.base x))).inv s
  have heq : f ≫ eI.hom = eJ.hom ≫ g := affineClosedInclusion_comp_modelIso_hom h
  have ht : eI.hom.stalkMap (f.base x) t = s :=
    CommRingCat.hom_inv_apply (asIso (eI.hom.stalkMap (f.base x))) s
  have hstalk := LocallyRingedSpace.stalkMap_congr_hom _ _ heq x
  simp only [LocallyRingedSpace.stalkMap_comp] at hstalk
  have hbase : g.base (eJ.hom.base x) = eI.hom.base (f.base x) :=
    congrArg (fun m ↦ m.base x) heq.symm
  have hs : f.stalkMap x s = eJ.hom.stalkMap x
      (g.stalkMap (eJ.hom.base x) (P.stalkSpecializes (specializes_of_eq hbase) t)) :=
    (congrArg (f.stalkMap x) ht).symm.trans (ConcreteCategory.congr_hom hstalk t)
  have hcoord (a b : ULift.{u} (closedAnalyticSubspace.zeroLocus I.toHolomorphic))
      (hab : a = b) (v : P.stalk a) :
      cast (congrArg (fun p : 𝒰 ↦ (𝒪).stalk p ⧸ (𝒪).stalkIdeal I.toHolomorphic p)
        (congrArg (fun w ↦ w.down.val) hab))
        (closedAnalyticSubspace.toOverStalkEquiv I.toHolomorphic a.down v) =
      closedAnalyticSubspace.toOverStalkEquiv I.toHolomorphic b.down
        (P.stalkSpecializes (specializes_of_eq hab.symm) v) := by
    subst b
    exact congrArg (closedAnalyticSubspace.toOverStalkEquiv I.toHolomorphic a.down)
      (ConcreteCategory.congr_hom (P.stalkSpecializes_refl a) v).symm
  let v := P.stalkSpecializes (specializes_of_eq hbase) t
  let w := Set.inclusion (closedAnalyticSubspace.zeroLocus_anti_mono hIJ) z
  let factor := Ideal.Quotient.factor ((𝒪).stalkIdeal_mono hIJ z.val)
  have halign := toComplexAnalyticSpaceLeftIso_hom_base_affineClosedInclusion h x
  simp only [Ideal.toComplexAnalyticSpaceStalkEquiv_apply]
  calc
    _ = closedAnalyticSubspace.toOverStalkEquiv J.toHolomorphic z
        (g.stalkMap (eJ.hom.base x) v) :=
      congrArg (closedAnalyticSubspace.toOverStalkEquiv J.toHolomorphic z)
        ((congrArg ((asIso (eJ.hom.stalkMap x)).inv) hs).trans
          (CommRingCat.inv_hom_apply (asIso (eJ.hom.stalkMap x)) _))
    _ = factor (closedAnalyticSubspace.toOverStalkEquiv I.toHolomorphic w
        (P.stalkSpecializes (specializes_of_eq halign.symm) t)) := by
      refine (closedAnalyticSubspace.toOverStalkEquiv_stalkMap_inclusion hIJ z v).trans ?_
      exact congrArg (fun s ↦ factor (closedAnalyticSubspace.toOverStalkEquiv I.toHolomorphic w s))
        (ConcreteCategory.congr_hom (P.stalkSpecializes_comp
          (specializes_of_eq (closedAnalyticSubspace.inclusion_base hIJ z).symm)
          (specializes_of_eq hbase)) t)
    _ = _ := congrArg factor (hcoord _ _ halign t).symm

/-- The stalk maps of the affine closed inclusion are surjective at every point. -/
theorem affineClosedInclusion_stalkMap_surjective {I J : Ideal 𝒫} (h : I ≤ J)
    (x : (J.toComplexAnalyticSpace.{u}).obj.left) :
    Function.Surjective (((affineClosedInclusion.{u} h).hom.left.stalkMap x).hom) := by
  rw [affineClosedInclusion_hom_left, LocallyRingedSpace.stalkMap_comp,
    LocallyRingedSpace.stalkMap_comp]
  exact (ConcreteCategory.bijective_of_isIso
    (J.toComplexAnalyticSpaceLeftIso.hom.stalkMap x)).2.comp
    ((closedAnalyticSubspace.inclusion_stalkMap_surjective (Ideal.toHolomorphic_mono h) _).comp
      (ConcreteCategory.bijective_of_isIso (I.toComplexAnalyticSpaceLeftIso.inv.stalkMap _)).2)

end TauCeti

open Ideal

namespace TauCeti

/-- The affine closed inclusion commutes with polynomial evaluation and the quotient map
of coordinate rings. -/
theorem affineClosedInclusion_hom_left_comp_toSpecQuotient {I J : Ideal (MvPolynomial (Fin n) ℂ)}
    (h : I ≤ J) :
    (affineClosedInclusion.{u} h).hom.left ≫ (toSpecQuotient.{u} I).left =
      (toSpecQuotient.{u} J).left ≫ Spec.locallyRingedSpaceMap
        (CommRingCat.ofHom (Ideal.Quotient.factor h).ulift) := by
  let h' := toHolomorphic_mono h
  let g := closedAnalyticSubspace.map contMDiff_id (closedAnalyticSubspace.map_precompTop_id_le h')
  have hg : CommRingCat.ofHom (polynomialQuotientToSections I) ≫
      LocallyRingedSpace.Γ.map g.op =
      CommRingCat.ofHom (Ideal.Quotient.factor h) ≫
        CommRingCat.ofHom (polynomialQuotientToSections J) := by
    exact ComplexAnalyticSpace.polynomialQuotientToSections_comp_Γ_map_map
      contMDiff_id _ (RingHom.id _) (fun q => by simp) _
      (fun q => Ideal.Quotient.factor_mk h q)
  rw [affineClosedInclusion_hom_left, closedAnalyticSubspace.inclusion_left]
  simp only [toComplexAnalyticSpaceLeftIso_hom, toComplexAnalyticSpaceLeftIso_inv]
  exact ComplexAnalyticSpace.uliftMap_comp_toSpecQuotient g (Ideal.Quotient.factor h) hg

end TauCeti

open Ideal

namespace TauCeti

variable {m n : ℕ} {I : Ideal (MvPolynomial (Fin m) ℂ)}
  {J : Ideal (MvPolynomial (Fin n) ℂ)}
  (φ : (MvPolynomial (Fin m) ℂ ⧸ I) →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ J))

/-- The map of analytic models of a surjective polynomial quotient homomorphism is a
closed inclusion after an isomorphism of the source. -/
theorem _root_.AlgHom.exists_toComplexAnalyticSpaceMap_eq_comp_affineClosedInclusion
    (hφ : Function.Surjective φ) :
    ∃ (K : Ideal (MvPolynomial (Fin m) ℂ)) (h : I ≤ K)
      (e : J.toComplexAnalyticSpace.{u} ≅ K.toComplexAnalyticSpace.{u}),
      φ.toComplexAnalyticSpaceMap.{u} = e.hom ≫ affineClosedInclusion h := by
  obtain ⟨K, h, e, he⟩ := φ.exists_eq_comp_factorₐ hφ
  have hmap : affineClosedInclusion.{u} h =
      (Ideal.Quotient.factorₐ ℂ h).toComplexAnalyticSpaceMap := by
    apply (Ideal.Quotient.factorₐ ℂ h).eq_toComplexAnalyticSpaceMap
    rw [show (Ideal.Quotient.factorₐ ℂ h).toRingHom = Ideal.Quotient.factor h from
      Ideal.Quotient.coe_factorₐ ℂ h]
    exact affineClosedInclusion_hom_left_comp_toSpecQuotient h
  refine ⟨K, h, e.toComplexAnalyticSpaceIso, ?_⟩
  rw [he, AlgHom.toComplexAnalyticSpaceMap_comp, ← hmap,
    ← AlgEquiv.toComplexAnalyticSpaceIso_hom]

/-- A surjection of polynomial quotient algebras factors through the closed inclusion
defined by the kernel of the lifted map, up to an isomorphism of analytic models. -/
theorem _root_.AlgHom.toComplexAnalyticSpaceMap_stalkMap_surjective_of_surjective
    (hφ : Function.Surjective φ)
    (z : (J.toComplexAnalyticSpace.{u}).obj.left) :
    Function.Surjective ((φ.toComplexAnalyticSpaceMap.hom.left.stalkMap z).hom) := by
  obtain ⟨K, h, e, heq⟩ := φ.exists_toComplexAnalyticSpaceMap_eq_comp_affineClosedInclusion hφ
  rw [heq, ObjectProperty.FullSubcategory.comp_hom, Over.comp_left,
    LocallyRingedSpace.stalkMap_comp]
  let w := e.hom.hom.left.base z
  have h₂ : Function.Surjective ((e.hom.hom.left.stalkMap z).hom) :=
    (ConcreteCategory.bijective_of_isIso (e.hom.hom.left.stalkMap z)).2
  have h₃ : Function.Surjective (((affineClosedInclusion.{u} h).hom.left.stalkMap w).hom) :=
    affineClosedInclusion_stalkMap_surjective h w
  exact h₂.comp h₃

end TauCeti
