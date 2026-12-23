/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Point
public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.Scheme
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

import TauCeti.Topology.Algebra.PointTopology.Scheme.SectionValue
import TauCeti.Topology.Algebra.PointTopology.Scheme.Separation
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Topology.Algebra.PointTopology.Scheme.FiniteType
import TauCeti.FieldTheory.IsAlgClosed.ULift
import TauCeti.Algebra.Algebra.ULift
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex analytic spaces over a scheme and its complex points

Let `X` be a scheme over `Spec ℂ` and `φ : A ⟶ X` a morphism, over `Spec ℂ`, from a complex
analytic space to `X` seen as a locally ringed space. Every point `a` of `A` is the image of a
unique morphism from `Spec ℂ` (`TauCeti.ComplexAnalyticSpace.pointHomEquiv`), so `φ` sends `a` to a
complex point of `X`, that is a section of `X ⟶ Spec ℂ`. The resulting map `A → X(ℂ)`,
`TauCeti.ComplexAnalyticSpace.complexPoint φ`, is continuous for the classical topology on `X(ℂ)`,
which is `TauCeti.SchemePointTopology.topology`: on an affine open subset, a regular function pulls
back to an analytic one, whose values vary continuously.

An analytification of `X` is a complex analytic space `B` with a morphism `φ : B ⟶ X` through which
every morphism from a complex analytic space to `X` factors uniquely. This universal property is
the hypothesis of the results below; it is written as bijectivity of composition with `φ`. It says
that `B` represents `A ↦ Hom_ℂ(A, X)`
(`TauCeti.ComplexAnalyticSpace.bijective_comp_homEquiv_of_representableBy`). Testing it on `Spec ℂ`
shows that `B → X(ℂ)` is bijective. If `X` is locally of finite type over `ℂ`, it is a
homeomorphism. For the continuity of the inverse, cover `X` by open subschemes `Spec (ℂ[X] ⧸ I)`.
The affine analytic model of `I`, whose points are known to be those of `Spec (ℂ[X] ⧸ I)` with the
classical topology (`Ideal.toComplexAnalyticSpacePointHomeomorph`), maps to `B` by the universal
property, and this map is the inverse over the chart.

## Main definitions

* `TauCeti.ComplexAnalyticSpace.complexPoint φ`: the map from the points of `A` to the complex
  points of `X` induced by `φ : A ⟶ X`.
* `TauCeti.ComplexAnalyticSpace.complexPointHomeomorph`: the homeomorphism from an analytification
  of `X` to `X(ℂ)`.

## Main results

* `TauCeti.ComplexAnalyticSpace.range_base_subset_closedPoints`: `φ` takes values in the closed
  points of `X`.
* `TauCeti.ComplexAnalyticSpace.continuous_complexPoint`: `complexPoint φ` is continuous.
* `TauCeti.ComplexAnalyticSpace.complexPoint_bijective`: the points of an analytification are the
  complex points.
* `TauCeti.ComplexAnalyticSpace.isHomeomorph_complexPoint`: for `X` locally of finite type, this
  bijection is a homeomorphism.
* `TauCeti.ComplexAnalyticSpace.base_injective_of_bijective_comp`: `φ` is injective on points.
* `TauCeti.ComplexAnalyticSpace.range_base_eq_closedPoints`: for `X` locally of finite type, the
  image of `φ` is the set of closed points of `X`.
* `TauCeti.ComplexAnalyticSpace.t2Space_of_isSeparated`: the analytification of a separated scheme
  is Hausdorff.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé XII, Theorem and
  Definition 1.1.
-/

public noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology
open AlgebraicGeometry.LocallyRingedSpace AlgebraicGeometry.LocallyRingedSpace.Hom
open TauCeti.SchemePointTopology
open scoped Manifold ContDiff TauCeti.PointTopology TauCeti.SchemePointTopology

namespace TauCeti.ComplexAnalyticSpace

variable {X Y : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (ULift.{u} ℂ))}
  {g : Y ⟶ Spec (CommRingCat.of (ULift.{u} ℂ))}

/-- A complex point of `X`, as a morphism over `Spec ℂ` from the analytic space `Spec ℂ`. -/
private def pointHom (x : Points (R := ULift.{u} ℂ) f) :
    point.{u}.obj ⟶ Over.mk f.toLRSHom :=
  Over.homMk x.val.toLRSHom <|
    (Scheme.Hom.comp_toLRSHom x.val f).symm.trans <|
      (congrArg Scheme.Hom.toLRSHom (x.property.trans (Spec.algebraMap_self _))).trans
        point_obj_hom.symm

private theorem pointHom_left (x : Points (R := ULift.{u} ℂ) f) :
    (pointHom x).left = x.val.toLRSHom :=
  Over.homMk_left _ _

/-! ### Values of regular functions along a morphism from a local model -/

section LocalModel

variable {n : ℕ} {U' : Opens (Fin n → ℂ)}
  {J : Ideal ((holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) U').presheaf.obj (op ⊤))}

/-- Along a morphism from a local model, the values of a regular function are continuous. -/
private theorem continuousAt_sectionValue_toOver
    (ψ : closedAnalyticSubspace.toOver.{u} J ⟶ Over.mk f.toLRSHom)
    (x : (closedAnalyticSubspace.toOver.{u} J).left → Points (R := ULift.{u} ℂ) f)
    (hx : ∀ w, (x w).val (IsLocalRing.closedPoint (ULift.{u} ℂ)) = ψ.left.base w)
    (z : (closedAnalyticSubspace.toOver.{u} J).left) {U : X.Opens} (hz : ψ.left.base z ∈ U)
    (s : Γ(X, U)) : ContinuousAt (fun w ↦ (x w).val.sectionValue s) z := by
  let W : Opens (closedAnalyticSubspace.toOver.{u} J).left := (Opens.map ψ.left.base).obj U
  let t : (closedAnalyticSubspace.toOver.{u} J).left.presheaf.obj (op W) :=
    ψ.left.c.app (op U) s
  -- Near `z`, the pullback of `s` is the class of a holomorphic function `h`.
  obtain ⟨V, hzV, i, O, hO, h, hh⟩ :=
    TopCat.Presheaf.quotientIdealSheaf.isLocallyRestriction_pred_iff.mp
      (TopCat.Presheaf.quotientIdealSheaf.mem_sectionsSubring_iff.mp
        (TopCat.Presheaf.quotientIdealSheaf.sectionsEquiv _ J
          (closedAnalyticSubspace.zeroLocus J)
          ((closedAnalyticSubspace J).uliftOpensEquiv.{u}.functor.obj W) t.down).property)
      ⟨z.down, hz⟩
  have hval (w : V) : (x (ULift.up w.val)).val.sectionValue s = ULift.up (h ⟨w.val.val, hO w⟩) := by
    have hwU : ψ.left.base (ULift.up w.val) ∈ U := i.le w.property
    -- Otherwise the germ of `s` differs from the constant by a unit, and so does its pullback.
    by_contra hne
    have hu := ((x _).isUnit_germ_sub_germ_app_iff (hx _) hwU s _).mpr (sub_ne_zero.mpr hne).isUnit
    rw [← Scheme.Hom.constantGerm_toLRSHom] at hu
    have hu' := hu.map (ψ.left.stalkMap (ULift.up w.val)).hom
    have ht : ψ.left.stalkMap (ULift.up w.val) (X.presheaf.germ U _ hwU s) =
        (closedAnalyticSubspace.toOver.{u} J).left.presheaf.germ W (ULift.up w.val) hwU t :=
      LocallyRingedSpace.stalkMap_germ_apply ψ.left U _ hwU s
    have hc := stalkMap_constantGerm ψ.left f.toLRSHom (ULift.up w.val)
      (ULift.up (h ⟨w.val.val, hO w⟩))
    rw [show ψ.left ≫ f.toLRSHom = (closedAnalyticSubspace.toOver.{u} J).hom from Over.w ψ] at hc
    rw [map_sub, ht, hc] at hu'
    refine (closedAnalyticSubspace.isUnit_sub_constantGerm_iff
      ((closedAnalyticSubspace.toOverStalkEquiv_germ (z := w.val) hwU t).trans (hh w)) _).mp
      hu' ?_
    exact holomorphicStructureSheaf.eval_germ _ _ O _ (hO w) h
  let V' : Set (ULift.{u} (closedAnalyticSubspace.zeroLocus J)) := {w | w.down ∈ V}
  have hV' : ContinuousOn (fun w : ULift.{u} (closedAnalyticSubspace.zeroLocus J) ↦
      (x w).val.sectionValue s) V' := by
    refine continuousOn_iff_continuous_domRestrict.mpr (Continuous.congr (f := fun w : V' ↦
      ULift.up (h ⟨w.val.down.val, hO ⟨w.val.down, w.property⟩⟩)) ?_
      fun w ↦ (hval ⟨w.val.down, w.property⟩).symm)
    exact continuous_uliftUp.comp ((holomorphicStructureSheaf.contMDiff h).continuous.comp
      ((continuous_subtypeVal.comp
        (continuous_uliftDown.comp continuous_subtypeVal)).subtype_mk _))
  exact hV'.continuousAt ((V.isOpen.preimage continuous_uliftDown).mem_nhds hzV)

end LocalModel

/-! ### The complex point of a point of an analytic space -/

variable {A B : ComplexAnalyticSpace.{u}}

/-- The complex point of `X` over which a point `a` of a complex analytic space lies, along a
morphism `φ` over `Spec ℂ`: the composite of `φ` with the morphism from `Spec ℂ` with image `a`. -/
def complexPoint (φ : A.obj ⟶ Over.mk f.toLRSHom) (a : A.obj.left) :
    Points (R := ULift.{u} ℂ) f :=
  ⟨⟨((A.pointHomEquiv.symm a).hom ≫ φ).left⟩, by
    refine Scheme.Hom.ext' ?_
    rw [Scheme.Hom.comp_toLRSHom, Spec.algebraMap_self]
    exact (Over.w ((A.pointHomEquiv.symm a).hom ≫ φ)).trans point_obj_hom⟩

/-- The underlying morphism of `complexPoint φ a` is the composite of `φ` with the morphism from
`Spec ℂ` with image `a`. -/
theorem complexPoint_val_toLRSHom (φ : A.obj ⟶ Over.mk f.toLRSHom) (a : A.obj.left) :
    (complexPoint φ a).val.toLRSHom = ((A.pointHomEquiv.symm a).hom ≫ φ).left :=
  (rfl)

/-- The image of `complexPoint φ a` is the image of `a` under `φ`. -/
@[simp]
theorem complexPoint_val_closedPoint (φ : A.obj ⟶ Over.mk f.toLRSHom) (a : A.obj.left) :
    (complexPoint φ a).val (IsLocalRing.closedPoint (ULift.{u} ℂ)) = φ.left.base a := by
  -- On points, a morphism of schemes is by definition the base map of the underlying morphism of
  -- locally ringed spaces.
  change (complexPoint φ a).val.toLRSHom.base (IsLocalRing.closedPoint (ULift.{u} ℂ)) = _
  rw [complexPoint_val_toLRSHom, Over.comp_left, LocallyRingedSpace.comp_base]
  exact (TopCat.comp_app _ _ _).trans (congrArg φ.left.base (pointHomEquiv_symm_base a))

/-- The complex point of `a` along `l ≫ φ` is that of the image of `a` under `l` along `φ`. -/
@[simp]
theorem complexPoint_comp (l : A ⟶ B) (φ : B.obj ⟶ Over.mk f.toLRSHom) (a : A.obj.left) :
    complexPoint (l.hom ≫ φ) a = complexPoint φ (l.hom.left.base a) := by
  refine Subtype.ext (Scheme.Hom.ext' ?_)
  rw [complexPoint_val_toLRSHom, complexPoint_val_toLRSHom, pointHomEquiv_symm_map,
    ObjectProperty.FullSubcategory.comp_hom, Category.assoc]

/-- Following `φ : A ⟶ X` by a morphism of schemes `j : X ⟶ Y` over `Spec ℂ` applies `j` to the
complex points. -/
theorem complexPoint_map (φ : A.obj ⟶ Over.mk f.toLRSHom) (j : X ⟶ Y) (hj : j ≫ g = f)
    (ψ : A.obj ⟶ Over.mk g.toLRSHom) (hψ : ψ.left = φ.left ≫ j.toLRSHom) (a : A.obj.left) :
    complexPoint ψ a = SchemePointTopology.map j hj (complexPoint φ a) := by
  refine Subtype.ext (Scheme.Hom.ext' ?_)
  rw [map_val, Scheme.Hom.comp_toLRSHom, complexPoint_val_toLRSHom, complexPoint_val_toLRSHom,
    Over.comp_left, Over.comp_left, hψ]
  exact (Category.assoc _ _ _).symm

/-- A morphism from a complex analytic space to a scheme `X` over `Spec ℂ` takes values in the
closed points of `X`. The scheme `X` is arbitrary. -/
theorem range_base_subset_closedPoints (φ : A.obj ⟶ Over.mk f.toLRSHom) :
    Set.range φ.left.base ⊆ (closedPoints X : Set X) := by
  rintro _ ⟨a, rfl⟩
  have := isClosedImmersion_of_comp_eq_id f (complexPoint φ a).val
    ((complexPoint φ a).property.trans (Spec.algebraMap_self _))
  rw [← complexPoint_val_closedPoint]
  exact mem_closedPoints_iff.mpr <| Set.image_singleton ▸
    (complexPoint φ a).val.isClosedEmbedding.isClosedMap _ (isClosed_discrete _)

/-- **Continuity for the classical topology.** A morphism from a complex analytic space to a scheme
`X` over `Spec ℂ` induces a continuous map to the complex points of `X`. The scheme `X` is
arbitrary. -/
@[fun_prop]
theorem continuous_complexPoint (φ : A.obj ⟶ Over.mk f.toLRSHom) :
    Continuous (complexPoint φ) := by
  refine continuous_iff_continuousAt.mpr fun a ↦ ?_
  obtain ⟨U, hU, haU, -⟩ := exists_isAffineOpen_mem_and_subset (x := φ.left.base a)
    (U := (⊤ : X.Opens)) trivial
  refine (continuousAt_iff_of_isAffineOpen hU
    (by rwa [complexPoint_val_closedPoint])).mpr fun s ↦ ?_
  obtain ⟨n, U', J, -, c, hc, ⟨z, rfl⟩⟩ :=
    (isComplexAnalyticSpace_iff_exists_isOpenImmersion A.obj).mp A.property a
  refine hc.base_open.continuousAt_iff.mp ?_
  have hbase (w) : (c ≫ φ).left.base w = φ.left.base (c.left.base w) := by
    rw [Over.comp_left, LocallyRingedSpace.comp_base, TopCat.comp_app]
  exact continuousAt_sectionValue_toOver (c ≫ φ) (complexPoint φ ∘ c.left.base)
    (fun w ↦ (complexPoint_val_closedPoint φ _).trans (hbase w).symm) z (by rwa [hbase]) s

section Analytification

variable (φ : B.obj ⟶ Over.mk f.toLRSHom)
  (hφ : ∀ A : ComplexAnalyticSpace.{u}, Function.Bijective fun l : A ⟶ B ↦ l.hom ≫ φ)

include hφ in
/-- **The points of the analytification are the complex points.** If composition with `φ` is
bijective on morphisms from complex analytic spaces, then every complex point of `X` lies under
exactly one point of `B`. -/
theorem complexPoint_bijective : Function.Bijective (complexPoint φ) := by
  refine ⟨fun a b hab ↦ ?_, fun x ↦ ?_⟩
  · refine B.pointHomEquiv.symm.injective ((hφ _).injective (Over.OverMorphism.ext ?_))
    rw [← complexPoint_val_toLRSHom, ← complexPoint_val_toLRSHom, hab]
  · obtain ⟨l, hl⟩ := (hφ _).surjective (pointHom x)
    refine ⟨B.pointHomEquiv l, Subtype.ext (Scheme.Hom.ext' ?_)⟩
    rw [complexPoint_val_toLRSHom, Equiv.symm_apply_apply, ← pointHom_left]
    exact congrArg CommaMorphism.left hl

include hφ in
/-- The comparison of the analytification of a scheme with the scheme is injective on points. -/
theorem base_injective_of_bijective_comp : Function.Injective φ.left.base := fun a b hab ↦
  (complexPoint_bijective φ hφ).injective <| Points.ext_of_apply_closedPoint_eq <| by
    rw [complexPoint_val_closedPoint, complexPoint_val_closedPoint, hab]

include hφ in
/-- The analytification of a separated scheme is Hausdorff. -/
theorem t2Space_of_isSeparated [IsSeparated f] : T2Space B.obj.left :=
  have := SchemePointTopology.t2Space_of_isSeparated (R := ULift.{u} ℂ) f
  .of_injective_continuous (complexPoint_bijective φ hφ).injective (continuous_complexPoint φ)

/-! ### Affine schemes -/

section Affine

variable {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))

attribute [local instance] ULift.algebra'

/-- The structure morphism of `Spec (ℂ[X] ⧸ I)` given by the algebra structure over `ULift ℂ` is the
one in `Ideal.toSpecQuotient`. -/
private theorem specAlgebraMap_toLRSHom :
    (Spec.algebraMap (ULift.{u} ℂ) (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I))).toLRSHom =
      Spec.locallyRingedSpaceMap
        (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift) := by
  rw [Spec.algebraMap, ULift.algebraMap_ulift]
  -- `Spec.map g` is by definition the morphism of schemes with underlying morphism
  -- `Spec.locallyRingedSpaceMap g`.
  rfl

/-- The comparison of the affine analytic model of `I` with `Spec (ℂ[X] ⧸ I)`, with the structure
morphism of the target written through the algebra structure over `ULift ℂ`. -/
private def affineComparison : (I.toComplexAnalyticSpace.{u}).obj ⟶
    Over.mk (Spec.algebraMap (ULift.{u} ℂ) (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I))).toLRSHom :=
  Over.homMk (I.toSpecQuotient).left
    ((congrArg ((I.toSpecQuotient).left ≫ ·) (specAlgebraMap_toLRSHom I)).trans
      (Over.w I.toSpecQuotient))

private theorem affineComparison_left :
    (affineComparison.{u} I).left = (I.toSpecQuotient.{u}).left :=
  Over.homMk_left _ _

private theorem complexPoint_affineComparison (a : (I.toComplexAnalyticSpace.{u}).obj.left) :
    complexPoint (affineComparison I) a = I.toComplexAnalyticSpacePointHomeomorph a := by
  refine Points.ext_of_apply_closedPoint_eq ?_
  rw [complexPoint_val_closedPoint, Ideal.toComplexAnalyticSpacePointHomeomorph_apply_val,
    Ideal.toComplexAnalyticSpacePointEquiv_apply_closedPoint]
  exact congrArg (fun m ↦ m.base a) (affineComparison_left I)

variable [LocallyOfFiniteType f]

include hφ in
/-- **The analytification is the space of complex points.** If `X` is locally of finite type and
composition with `φ : B ⟶ X` is bijective on morphisms from complex analytic spaces, then `B` is
homeomorphic to `X(ℂ)` with its classical topology. -/
theorem isHomeomorph_complexPoint : IsHomeomorph (complexPoint φ) := by
  let E := Equiv.ofBijective _ (complexPoint_bijective φ hφ)
  suffices h : Continuous E.symm from
    (Homeomorph.mk E (continuous_complexPoint φ) h).isHomeomorph
  refine (continuous_iff_of_locallyOfFiniteType (S := ℂ) f _).mpr fun n I j hj _ ↦ ?_
  let ψ : (I.toComplexAnalyticSpace.{u}).obj ⟶ Over.mk f.toLRSHom :=
    affineComparison I ≫ Over.homMk j.toLRSHom
      ((Scheme.Hom.comp_toLRSHom j f).symm.trans (congrArg Scheme.Hom.toLRSHom hj))
  obtain ⟨l, hl⟩ := (hφ _).surjective ψ
  let H := I.toComplexAnalyticSpacePointHomeomorph.{u}
  let α := SchemePointTopology.affineHomeomorph (k := ULift.{u} ℂ) (R := ULift.{u} ℂ)
    (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I))
  -- On the chart `j`, the inverse is the lift `l` of the affine comparison.
  refine (l.hom.left.base.hom.continuous.comp (H.symm.continuous.comp α.continuous)).congr
    fun a ↦ (E.symm_apply_eq.mpr ?_).symm
  have h1 : complexPoint φ (l.hom.left.base (H.symm (α a))) = complexPoint ψ (H.symm (α a)) := by
    rw [← complexPoint_comp, ← hl]
  have hψ : ψ.left = (affineComparison I).left ≫ j.toLRSHom :=
    (Over.comp_left _ _).trans (congrArg _ (Over.homMk_left _ _))
  have h2 : complexPoint ψ (H.symm (α a)) = SchemePointTopology.map j hj (α a) := by
    rw [complexPoint_map (affineComparison I) j hj ψ hψ,
      complexPoint_affineComparison, Homeomorph.apply_symm_apply]
  refine Eq.trans ?_ (h1.trans h2).symm
  rw [chartPoint_eq_map_comp_homEquivAlgHom_symm]
  exact congrArg (SchemePointTopology.map j hj)
    (SchemePointTopology.affineHomeomorph_apply _ a).symm

end Affine

variable [LocallyOfFiniteType f]

/-- **The homeomorphism from the analytification to the space of complex points.** -/
def complexPointHomeomorph : B.obj.left ≃ₜ Points (R := ULift.{u} ℂ) f :=
  (isHomeomorph_complexPoint φ hφ).homeomorph _

/-- The homeomorphism is given by the complex points along `φ`. -/
@[simp]
theorem complexPointHomeomorph_apply (b : B.obj.left) :
    complexPointHomeomorph φ hφ b = complexPoint φ b :=
  (rfl)

include hφ in
/-- The image of the comparison of the analytification of a scheme locally of finite type with the
scheme is the set of closed points. -/
theorem range_base_eq_closedPoints :
    Set.range φ.left.base = (closedPoints X : Set X) := by
  refine (range_base_subset_closedPoints φ).antisymm fun x hx ↦ ?_
  obtain ⟨b, hb⟩ := (complexPoint_bijective φ hφ).surjective
    ⟨pointOfClosedPoint f x hx,
      (pointOfClosedPoint_comp f x hx).trans (Spec.algebraMap_self _).symm⟩
  refine ⟨b, ?_⟩
  rw [← complexPoint_val_closedPoint, hb]
  exact pointOfClosedPoint_apply f x hx _

end Analytification

/-- If `B` represents the morphisms from complex analytic spaces to `S`, then composition with the
universal morphism `B ⟶ S` is bijective. This is the hypothesis of the results above. -/
theorem bijective_comp_homEquiv_of_representableBy
    {S : Over (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace}
    (r : (IsComplexAnalyticSpace.{u}.ι.op ⋙ yoneda.obj S).RepresentableBy B)
    (A : ComplexAnalyticSpace.{u}) :
    Function.Bijective fun l : A ⟶ B ↦ l.hom ≫ (r.homEquiv (𝟙 B) : B.obj ⟶ S) := by
  have h : (fun l : A ⟶ B ↦ l.hom ≫ (r.homEquiv (𝟙 B) : B.obj ⟶ S)) = r.homEquiv :=
    funext fun l ↦ (r.homEquiv_eq l).symm
  rw [h]
  exact r.homEquiv.bijective

end TauCeti.ComplexAnalyticSpace
