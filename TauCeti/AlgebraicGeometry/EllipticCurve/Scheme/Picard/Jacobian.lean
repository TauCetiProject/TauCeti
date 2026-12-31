/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Picard.AbelJacobiBaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety.Points
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ConstantExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.GroupLaw
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Picard.Basic
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Displacement
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.GenusOne.Represented
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.RationalPoint
public import TauCeti.AlgebraicGeometry.PicardFunctor.FinitePresentation
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints

/-!
# The Jacobian of a Weierstrass elliptic curve

Let `W` be an elliptic Weierstrass curve over a field `K`. Its projective model `projModel W` is a
smooth proper geometrically connected curve of genus one, pointed at the origin `O`. The
Abel–Jacobi morphism `a : projModel W ⟶ Jac (projModel W)`, `P ↦ 𝒪(P − O)`, is therefore an
isomorphism of schemes. Transporting the identity of the abelian variety `W.toAbelianVariety`
along this isomorphism produces a unique isomorphism of abelian varieties
`Jac (projModel W) ≅ W.toAbelianVariety`.

The file also identifies the group of `K`-points of `Jac (projModel W)` with
`Pic⁰ (projModel W)`, by reading a Jacobian point as a line-bundle class on the fibre over
`Spec K` and transporting that class back to the curve.

## Main declarations

* `WeierstrassCurve.projModelAbelJacobi`: the Abel–Jacobi morphism of `projModel W` pointed at
  the origin;
* `WeierstrassCurve.isIso_projModelAbelJacobi`: this morphism is an isomorphism;
* `WeierstrassCurve.jacobianIsoToAbelianVariety`: the isomorphism of abelian varieties
  `Jac (projModel W) ≅ W.toAbelianVariety`;
* `WeierstrassCurve.projModelAbelJacobi_comp_jacobianIsoToAbelianVariety`: the isomorphism
  carries Abel–Jacobi to the identity of the elliptic curve;
* `WeierstrassCurve.jacobianPointsPicZeroAddEquiv`: the additive equivalence between the
  `K`-points of the Jacobian and `Pic⁰ (projModel W)`.

## References

* J. S. Milne, *Abelian varieties* (2008), Part III, Propositions 2.1 and 2.3.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Chapter III, Proposition 3.4.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K]

/-- A `K`-point `P` of an abelian variety `A` over `K`, viewed as a morphism out of `Spec K` over
itself. The two source objects differ only in their structure morphisms,
`Spec (algebraMap K K)` and the identity `Spec K ⟶ Spec K`. -/
@[expose] noncomputable def pointsAsOverMkId {A : TauCeti.AlgebraicGeometry.AbelianVariety K}
    (P : A.Points K) : Over.mk (𝟙 (Spec (.of K))) ⟶ A.toOver :=
  eqToHom (congrArg Over.mk (AlgebraicGeometry.Spec.map_algebraMap_self K).symm) ≫ P.toMul

/-- The sum of two `K`-points `P` and `Q` of an abelian variety `A` over `K` becomes the product
of the corresponding morphisms out of `Spec K` over itself. -/
@[simp]
theorem pointsAsOverMkId_add {A : TauCeti.AlgebraicGeometry.AbelianVariety K} (P Q : A.Points K) :
    pointsAsOverMkId (P + Q) = pointsAsOverMkId P * pointsAsOverMkId Q := by
  simp [pointsAsOverMkId, MonObj.comp_mul]

end TauCeti.AlgebraicGeometry.AbelianVariety

namespace WeierstrassCurve

open TauCeti TauCeti.AlgebraicGeometry AbelianVariety AbelianVariety.Hom

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

omit [W.IsElliptic] in
/-- The origin of the projective model of a Weierstrass curve `W` over `K` is a section of its
structure morphism to `Spec K`. This does not require `W` to be elliptic. -/
theorem projModelZero_over : W.projModelZero ≫ (W.projModel ↘ Spec (.of K)) = 𝟙 _ := by
  rw [over_projModel, projModelZero_projModelOver]

private theorem finrank_cohomology_one_projModel :
    Module.finrank K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial W.projModel).obj 1) = 1 := by
  rw [← Scheme.genus_def]
  exact W.genus_projModel

/-- **The Abel–Jacobi morphism of a Weierstrass elliptic curve.** The morphism
`projModel W ⟶ Jac (projModel W)` sending a point `P` to the class of `𝒪(P − O)`. -/
@[expose] def projModelAbelJacobi :
    Over.mk (W.projModel ↘ Spec (.of K)) ⟶
      (jacobian (W.projModel ↘ Spec (.of K))).toOver :=
  abelJacobi (W.projModel ↘ Spec (.of K)) W.projModelZero_over
    (jacobianRepresentableBy (W.projModel ↘ Spec (.of K)))

/-- For an elliptic Weierstrass curve `W` over a field `K`, the Abel–Jacobi morphism pointed at
the origin is an isomorphism of schemes over `Spec K`, since `projModel W` has genus one. -/
instance isIso_projModelAbelJacobi : IsIso W.projModelAbelJacobi := by
  have : LocallyOfFiniteType
      (jacobian (W.projModel ↘ Spec (.of K))).toOver.hom := by
    rw [jacobian_toOver]
    infer_instance
  have : IsIso W.projModelAbelJacobi.left :=
    isIso_abelJacobi_of_genus_eq_one_of_locallyOfFiniteType W.projModel W.projModelZero_over
      (jacobianRepresentableBy (W.projModel ↘ Spec (.of K))) W.finrank_cohomology_one_projModel
  exact Over.isIso_of_isIso_left W.projModelAbelJacobi

/-- The identity morphism on the projective model of the elliptic curve `W`, viewed as an
identification over `Spec K` with the scheme underlying `W.toAbelianVariety`. -/
@[expose] def projModelOverIsoToAbelianVariety :
    Over.mk (W.projModel ↘ Spec (.of K)) ≅ W.toAbelianVariety.toOver :=
  eqToIso <| by
    rw [W.toAbelianVariety_toOver]
    exact congrArg Over.mk W.over_projModel.symm

/-- For an elliptic Weierstrass curve `W` over a field `K`, the origin of the projective model is
sent to the identity of `W.toAbelianVariety`. -/
theorem basePoint_comp_projModelOverIsoToAbelianVariety :
    basePoint W.projModelZero_over (𝟙_ (Over (Spec (.of K)))) ≫
        W.projModelOverIsoToAbelianVariety.hom =
      η[W.toAbelianVariety.toOver] := by
  apply Over.OverMorphism.ext
  have hleft : (W.projModelOverIsoToAbelianVariety.hom).left =
      eqToHom (congrArg Over.left (congrArg Over.mk W.over_projModel.symm) |>.trans
        W.toAbelianVariety_toScheme.symm) := by
    simp [projModelOverIsoToAbelianVariety, Over.eqToHom_left]
  rw [Over.comp_left, hleft, basePoint_left, Over.tensorUnit_hom, Category.assoc]
  erw [Category.id_comp]
  have hone := congrArg Over.Hom.left W.toAbelianVariety_one
  simp only [Over.comp_left, Over.eqToHom_left] at hone
  rw [one_projModelOver_left] at hone
  rw [← hone, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- For an elliptic Weierstrass curve `W` over a field `K`, the pointed identification of the
projective model with `W.toAbelianVariety` has the Albanese property. -/
theorem isAlbanese_projModelOverIsoToAbelianVariety :
    IsAlbanese (basePoint W.projModelZero_over (𝟙_ (Over (Spec (.of K)))))
      W.projModelOverIsoToAbelianVariety.hom :=
  isAlbanese_of_isIso _ W.basePoint_comp_projModelOverIsoToAbelianVariety

/-- **The Jacobian of a Weierstrass elliptic curve is the elliptic curve.** The unique
isomorphism of abelian varieties `Jac (projModel W) ≅ W.toAbelianVariety` carrying the
Abel–Jacobi morphism pointed at the origin to the identity of the elliptic curve. -/
@[expose] def jacobianIsoToAbelianVariety :
    jacobian (W.projModel ↘ Spec (.of K)) ≅ W.toAbelianVariety :=
  (isAlbanese_abelJacobi_jacobian (W.projModel ↘ Spec (.of K)) W.projModelZero_over).uniqueUpToIso
    W.isAlbanese_projModelOverIsoToAbelianVariety

/-- For an elliptic Weierstrass curve `W` over a field `K`, the comparison isomorphism carries
Abel–Jacobi to the identity of the elliptic curve. -/
@[reassoc (attr := simp)]
theorem projModelAbelJacobi_comp_jacobianIsoToAbelianVariety :
    W.projModelAbelJacobi ≫ toOverHom W.jacobianIsoToAbelianVariety.hom =
      W.projModelOverIsoToAbelianVariety.hom :=
  (isAlbanese_abelJacobi_jacobian (W.projModel ↘ Spec (.of K))
      W.projModelZero_over).comp_uniqueUpToIso_hom
    W.isAlbanese_projModelOverIsoToAbelianVariety

/-- For an elliptic Weierstrass curve `W` over a field `K`, the inverse comparison carries the
identity of the elliptic curve to Abel–Jacobi. -/
@[reassoc (attr := simp)]
theorem projModelOverIsoToAbelianVariety_comp_jacobianIsoToAbelianVariety_inv :
    W.projModelOverIsoToAbelianVariety.hom ≫ toOverHom W.jacobianIsoToAbelianVariety.inv =
      W.projModelAbelJacobi :=
  (isAlbanese_abelJacobi_jacobian (W.projModel ↘ Spec (.of K))
      W.projModelZero_over).comp_uniqueUpToIso_inv
    W.isAlbanese_projModelOverIsoToAbelianVariety

/-- For an elliptic Weierstrass curve `W` over a field `K`, if a homomorphism `φ` of abelian
varieties carries Abel–Jacobi to the identity of the elliptic curve (`hφ`), then `φ` is the
comparison isomorphism `jacobianIsoToAbelianVariety`. -/
theorem eq_jacobianIsoToAbelianVariety_hom
    {φ : jacobian (W.projModel ↘ Spec (.of K)) ⟶ W.toAbelianVariety}
    (hφ : W.projModelAbelJacobi ≫ toOverHom φ = W.projModelOverIsoToAbelianVariety.hom) :
    φ = W.jacobianIsoToAbelianVariety.hom :=
  (isAlbanese_abelJacobi_jacobian (W.projModel ↘ Spec (.of K))
      W.projModelZero_over).eq_uniqueUpToIso_hom
    W.isAlbanese_projModelOverIsoToAbelianVariety hφ

/-! ### `K`-points -/

/-- The fibre of the projective model over `Spec K` is regarded as a scheme over `Spec K`
through the first projection. -/
local instance : (pullback (𝟙 (Spec (.of K))) (W.projModel ↘ Spec (.of K))).Over
    (Spec (.of K)) :=
  ⟨pullback.fst _ _⟩

/-- For an elliptic Weierstrass curve `W` over `K`, the fibre of its projective model over `Spec K`
is integral, being isomorphic to the projective model. -/
local instance : IsIntegral
    (pullback (𝟙 (Spec (.of K))) (W.projModel ↘ Spec (.of K))) :=
  isIntegral_of_isOpenImmersion
    (pullback.snd (𝟙 (Spec (.of K))) (W.projModel ↘ Spec (.of K)))

/-- The origin of the elliptic curve `W`, as a rational point of the fibre of `projModel W` over
`Spec K`. It is the rational point used to read Picard classes on this fibre. -/
@[expose] noncomputable def projModelFibreZero :
    Spec (.of K) ⟶
      pullback (𝟙 (Spec (.of K))) (W.projModel ↘ Spec (.of K)) :=
  pullback.lift (𝟙 _) W.projModelZero <| by
    rw [Category.id_comp, W.projModelZero_over]

omit [W.IsElliptic] in
/-- The origin of the fibre is a section of the projection to `Spec K`. -/
@[simp]
theorem projModelFibreZero_fst :
    W.projModelFibreZero ≫
        pullback.fst (𝟙 (Spec (.of K))) (W.projModel ↘ Spec (.of K)) = 𝟙 _ :=
  pullback.lift_fst _ _ _

/-- A `K`-point `φ` of the Jacobian of the elliptic curve `W`, viewed as a point of the degree-zero
Picard component through `jacobian_toOver`. -/
@[expose] noncomputable def jacobianPointAsPicardComponent
    (φ : Over.mk (𝟙 (Spec (.of K))) ⟶
      (jacobian (W.projModel ↘ Spec (.of K))).toOver) :
    Over.mk (𝟙 (Spec (.of K))) ⟶
      picardComponent (W.projModel ↘ Spec (.of K)) 0 :=
  φ ≫ eqToHom (jacobian_toOver _)

/-- For an elliptic Weierstrass curve `W` over a field `K`, the Abel–Jacobi morphism sends the
origin to the identity element of the degree-zero Picard component representing the Jacobian. -/
@[simp]
theorem jacobianPointAsPicardComponent_basePoint :
    W.jacobianPointAsPicardComponent
      (basePoint W.projModelZero_over (𝟙_ (Over (Spec (.of K)))) ≫ W.projModelAbelJacobi) = 1 := by
  apply (picardComponentZeroHomMulEquiv (W.projModel ↘ Spec (.of K)) _).injective
  rw [map_one]
  apply Multiplicative.toAdd.injective
  rw [picardComponentZeroHomMulEquiv_toAdd, jacobianPointAsPicardComponent,
    ← jacobianRepresentableBy_homEquiv]
  exact homEquiv_basePoint_comp_abelJacobi (W.projModel ↘ Spec (.of K)) W.projModelZero_over _ _

/-- The line-bundle class on the fibre of `projModel W` over `Spec K` represented by a `K`-point `φ`
of the Jacobian of the elliptic curve `W`. -/
@[expose] noncomputable def jacobianPointFibreClass
    (φ : Over.mk (𝟙 (Spec (.of K))) ⟶
      (jacobian (W.projModel ↘ Spec (.of K))).toOver) :
    LineBundleClass
      (pullback (𝟙 (Spec (.of K))) (W.projModel ↘ Spec (.of K))) :=
  picardComponentZeroToLineBundleClassOfSection
    (W.projModel ↘ Spec (.of K)) (𝟙 _) W.projModelFibreZero W.projModelFibreZero_fst
    (W.jacobianPointAsPicardComponent φ)

/-- The second projection identifies the fibre of `projModel W` over `Spec K` with `projModel W`,
for an elliptic Weierstrass curve `W` over `K`. -/
@[expose] noncomputable def projModelFibreIso :
    pullback (𝟙 (Spec (.of K))) (W.projModel ↘ Spec (.of K)) ≅ W.projModel :=
  asIso (pullback.snd (𝟙 (Spec (.of K))) (W.projModel ↘ Spec (.of K)))

omit [W.IsElliptic] in
private theorem projModelFibre_over_eq_fst :
    pullback (𝟙 (Spec (.of K))) (W.projModel ↘ Spec (.of K)) ↘ Spec (.of K) =
      pullback.fst (𝟙 (Spec (.of K))) (W.projModel ↘ Spec (.of K)) :=
  (rfl) -- Definitional unfolding.

omit [W.IsElliptic] in
/-- The identification of the fibre with the projective model is a morphism over `Spec K`. -/
theorem projModelFibreIso_hom_comp :
    W.projModelFibreIso.hom ≫ (W.projModel ↘ Spec (.of K)) =
      pullback (𝟙 (Spec (.of K))) (W.projModel ↘ Spec (.of K)) ↘ Spec (.of K) := by
  rw [W.projModelFibre_over_eq_fst, projModelFibreIso, asIso_hom]
  exact (pullback.condition (f := 𝟙 _) (g := W.projModel ↘ Spec (.of K))).symm.trans
    (Category.comp_id _)

omit [W.IsElliptic] in
/-- The inverse identification of the projective model with its fibre is a morphism over
`Spec K`. -/
theorem projModelFibreIso_inv_comp :
    W.projModelFibreIso.inv ≫
        (pullback (𝟙 (Spec (.of K))) (W.projModel ↘ Spec (.of K)) ↘ Spec (.of K)) =
      W.projModel ↘ Spec (.of K) := by
  rw [W.projModelFibre_over_eq_fst]
  exact (IsIso.inv_comp_eq _).2 <|
    ((pullback.condition (f := 𝟙 _) (g := W.projModel ↘ Spec (.of K))).symm.trans
      (Category.comp_id _)).symm

/-- For an elliptic Weierstrass curve `W` over a field `K`, the fibre class of a Jacobian point has
degree zero, because a Jacobian point lies in the degree-zero Picard component. -/
theorem eulerDegree_jacobianPointFibreClass
    (φ : Over.mk (𝟙 (Spec (.of K))) ⟶
      (jacobian (W.projModel ↘ Spec (.of K))).toOver) :
    (W.jacobianPointFibreClass φ).eulerDegree K = 0 :=
  (mem_range_picardComponentZeroToLineBundleClassOfSection_iff
    (W.projModel ↘ Spec (.of K)) (𝟙 _) W.projModelFibreZero W.projModelFibreZero_fst
    (W.jacobianPointFibreClass φ)).1 ⟨W.jacobianPointAsPicardComponent φ, rfl⟩

/-- **The class in `Pic⁰` of a `K`-point of the Jacobian.** For an elliptic Weierstrass curve `W`,
a `K`-point `φ` of its Jacobian determines a degree-zero line bundle on the fibre over `Spec K`,
which is transported back to `projModel W`. -/
@[expose] noncomputable def jacobianPointPicZero
    (φ : Over.mk (𝟙 (Spec (.of K))) ⟶
      (jacobian (W.projModel ↘ Spec (.of K))).toOver) :
    LineBundleClass.picZero K W.projModel :=
  ⟨Additive.ofMul (LineBundleClass.pullback W.projModelFibreIso.inv
      (W.jacobianPointFibreClass φ)),
    (LineBundleClass.mem_picZero_iff (k := K)).2 <| by
      rw [toMul_ofMul]
      exact (LineBundleClass.eulerDegree_pullback_of_isIso W.projModelFibreIso.inv
      W.projModelFibreIso_inv_comp _).trans (W.eulerDegree_jacobianPointFibreClass φ)⟩

/-- For an elliptic Weierstrass curve `W` over a field `K`, the underlying line-bundle class of
`jacobianPointPicZero` is the pullback of the fibre class along the inverse fibre identification. -/
@[simp]
theorem coe_jacobianPointPicZero
    (φ : Over.mk (𝟙 (Spec (.of K))) ⟶
      (jacobian (W.projModel ↘ Spec (.of K))).toOver) :
    (W.jacobianPointPicZero φ : Additive (LineBundleClass W.projModel)) =
      Additive.ofMul (LineBundleClass.pullback W.projModelFibreIso.inv
        (W.jacobianPointFibreClass φ)) :=
  (rfl) -- Definitional unfolding.

/-- For an elliptic Weierstrass curve `W` over a field `K`, the fibre class of a product of Jacobian
points is the product of the fibre classes. -/
theorem jacobianPointFibreClass_mul
    (φ ψ : Over.mk (𝟙 (Spec (.of K))) ⟶
      (jacobian (W.projModel ↘ Spec (.of K))).toOver) :
    W.jacobianPointFibreClass (φ * ψ) =
      W.jacobianPointFibreClass φ * W.jacobianPointFibreClass ψ := by
  have hmul : W.jacobianPointAsPicardComponent (φ * ψ) =
      W.jacobianPointAsPicardComponent φ * W.jacobianPointAsPicardComponent ψ := by
    apply (picardComponentZeroRepresentableBy (W.projModel ↘ Spec (.of K))).homEquiv.injective
    simp only [jacobianPointAsPicardComponent]
    rw [← jacobianRepresentableBy_homEquiv, jacobianRepresentableBy_homEquiv_mul,
      jacobianRepresentableBy_homEquiv, jacobianRepresentableBy_homEquiv,
      picardComponentZeroRepresentableBy_homEquiv_mul]
  simp only [jacobianPointFibreClass]
  rw [hmul, map_mul]

/-- The `K`-point of the degree-zero Picard component of the elliptic curve `W` recovering a
line-bundle class `a` on its fibre over `Spec K`; `ha` says that `a` has Euler degree zero. -/
@[expose] noncomputable def picardComponentOfFibreClass
    (a : LineBundleClass
      (pullback (𝟙 (Spec (.of K))) (W.projModel ↘ Spec (.of K))))
    (ha : a.eulerDegree K = 0) :
    Over.mk (𝟙 (Spec (.of K))) ⟶ picardComponent (W.projModel ↘ Spec (.of K)) 0 :=
  (picardComponentEquivOfSection (W.projModel ↘ Spec (.of K)) (𝟙 _)
    W.projModelFibreZero W.projModelFibreZero_fst 0).symm ⟨a, ha⟩

private theorem jacobianPointAsPicardComponent_picardComponentOfFibreClass
    (φ : Over.mk (𝟙 (Spec (.of K))) ⟶
      (jacobian (W.projModel ↘ Spec (.of K))).toOver) :
    W.picardComponentOfFibreClass (W.jacobianPointFibreClass φ)
        (W.eulerDegree_jacobianPointFibreClass φ) =
      W.jacobianPointAsPicardComponent φ := by
  apply (picardComponentEquivOfSection (W.projModel ↘ Spec (.of K)) (𝟙 _)
    W.projModelFibreZero W.projModelFibreZero_fst 0).injective
  rw [picardComponentOfFibreClass, Equiv.apply_symm_apply]
  refine Subtype.ext ?_
  simp [jacobianPointFibreClass, picardComponentZeroToLineBundleClassOfSection_apply]

/-- For an elliptic Weierstrass curve `W` over a field `K`, if the line-bundle class `a` has Euler
degree zero (`ha`), the fibre class of the Picard-component point recovered from `a` is `a`. -/
theorem jacobianPointFibreClass_picardComponentOfFibreClass
    (a : LineBundleClass
      (pullback (𝟙 (Spec (.of K))) (W.projModel ↘ Spec (.of K))))
    (ha : a.eulerDegree K = 0) :
    W.jacobianPointFibreClass
        (W.picardComponentOfFibreClass a ha ≫
          eqToHom (jacobian_toOver (W.projModel ↘ Spec (.of K))).symm) = a := by
  simp only [jacobianPointFibreClass, jacobianPointAsPicardComponent, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id, picardComponentOfFibreClass]
  exact (picardComponentZeroToLineBundleClassOfSection_apply _ _ _ _ _).trans
    (congrArg Subtype.val (Equiv.apply_symm_apply _ _))

omit [W.IsElliptic] in
/-- Pullback of a degree-zero class along the fibre identification has degree zero. -/
theorem eulerDegree_pullback_projModelFibreIso_hom (a : LineBundleClass.picZero K W.projModel) :
    (LineBundleClass.pullback W.projModelFibreIso.hom
      (a : Additive (LineBundleClass W.projModel)).toMul).eulerDegree K = 0 := by
  rw [LineBundleClass.eulerDegree_pullback_of_isIso W.projModelFibreIso.hom
    W.projModelFibreIso_hom_comp]
  exact (LineBundleClass.mem_picZero_iff (k := K)).mp a.property

/-- For an elliptic Weierstrass curve `W` over `K`, the `K`-point of its Jacobian corresponding to
a class `a` in `Pic⁰ (projModel W)`, obtained by pulling `a` back to the fibre over `Spec K`. -/
@[expose] noncomputable def jacobianPointOfPicZero (a : LineBundleClass.picZero K W.projModel) :
    (jacobian (W.projModel ↘ Spec (.of K))).Points K :=
  Additive.ofMul (eqToHom (congrArg Over.mk (AlgebraicGeometry.Spec.map_algebraMap_self K)) ≫
    W.picardComponentOfFibreClass
      (LineBundleClass.pullback W.projModelFibreIso.hom
        (a : Additive (LineBundleClass W.projModel)).toMul)
      (W.eulerDegree_pullback_projModelFibreIso_hom a) ≫
    eqToHom (jacobian_toOver (W.projModel ↘ Spec (.of K))).symm)

/-- For an elliptic Weierstrass curve `W` over a field `K`, the underlying morphism of a Jacobian
point reconstructed from a degree-zero class is obtained by pulling the class back to the fibre and
recovering the corresponding Picard-component point. -/
theorem toMul_jacobianPointOfPicZero (a : LineBundleClass.picZero K W.projModel) :
    (W.jacobianPointOfPicZero a).toMul =
      eqToHom (congrArg Over.mk (AlgebraicGeometry.Spec.map_algebraMap_self K)) ≫
        W.picardComponentOfFibreClass
          (LineBundleClass.pullback W.projModelFibreIso.hom
            (a : Additive (LineBundleClass W.projModel)).toMul)
          (W.eulerDegree_pullback_projModelFibreIso_hom a) ≫
        eqToHom (jacobian_toOver (W.projModel ↘ Spec (.of K))).symm := by
  unfold jacobianPointOfPicZero
  exact toMul_ofMul _

private theorem pointsAsOverMkId_jacobianPointOfPicZero
    (a : LineBundleClass.picZero K W.projModel) :
    pointsAsOverMkId (W.jacobianPointOfPicZero a) =
      W.picardComponentOfFibreClass
          (LineBundleClass.pullback W.projModelFibreIso.hom
            (a : Additive (LineBundleClass W.projModel)).toMul)
          (W.eulerDegree_pullback_projModelFibreIso_hom a) ≫
        eqToHom (jacobian_toOver (W.projModel ↘ Spec (.of K))).symm := by
  unfold pointsAsOverMkId
  rw [W.toMul_jacobianPointOfPicZero, ← Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp]

private theorem jacobianPointPicZero_pointsAsOverMkId_jacobianPointOfPicZero
    (a : LineBundleClass.picZero K W.projModel) :
    W.jacobianPointPicZero (pointsAsOverMkId (W.jacobianPointOfPicZero a)) = a := by
  apply Subtype.ext
  rw [W.pointsAsOverMkId_jacobianPointOfPicZero, W.coe_jacobianPointPicZero,
    W.jacobianPointFibreClass_picardComponentOfFibreClass, LineBundleClass.pullback_comp,
    Iso.inv_hom_id, LineBundleClass.pullback_id]
  rfl -- Equality of the underlying degree-zero classes by definition.

private theorem pullback_hom_coe_jacobianPointPicZero
    (φ : Over.mk (𝟙 (Spec (.of K))) ⟶
      (jacobian (W.projModel ↘ Spec (.of K))).toOver) :
    LineBundleClass.pullback W.projModelFibreIso.hom
        (W.jacobianPointPicZero φ : Additive (LineBundleClass W.projModel)).toMul =
      W.jacobianPointFibreClass φ := by
  rw [W.coe_jacobianPointPicZero, toMul_ofMul, LineBundleClass.pullback_comp, Iso.hom_inv_id,
    LineBundleClass.pullback_id]

private theorem comp_eqToHom_jacobian_toOver_symm
    {T : Over (Spec (.of K))}
    (f : T ⟶ (jacobian (W.projModel ↘ Spec (.of K))).toOver) :
    f ≫ eqToHom (jacobian_toOver (W.projModel ↘ Spec (.of K))) ≫
        eqToHom (jacobian_toOver (W.projModel ↘ Spec (.of K))).symm = f := by
  apply Over.OverMorphism.ext
  simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem jacobianPointOfPicZero_jacobianPointPicZero
    (P : (jacobian (W.projModel ↘ Spec (.of K))).Points K) :
    W.jacobianPointOfPicZero (W.jacobianPointPicZero (pointsAsOverMkId P)) = P := by
  apply Additive.toMul.injective
  let φ := pointsAsOverMkId (A := jacobian (W.projModel ↘ Spec (.of K))) P
  rw [W.toMul_jacobianPointOfPicZero]
  -- The pulled-back class is the fibre class of `φ`.
  have hdeg := W.eulerDegree_pullback_projModelFibreIso_hom (W.jacobianPointPicZero φ)
  have hφ0 : W.picardComponentOfFibreClass
      (LineBundleClass.pullback W.projModelFibreIso.hom
        (W.jacobianPointPicZero φ : Additive (LineBundleClass W.projModel)).toMul) hdeg =
      W.jacobianPointAsPicardComponent φ := by
    convert W.jacobianPointAsPicardComponent_picardComponentOfFibreClass φ
    exact W.pullback_hom_coe_jacobianPointPicZero φ
  rw [hφ0, jacobianPointAsPicardComponent]
  dsimp [φ]
  unfold pointsAsOverMkId
  rw [Category.assoc, Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
    Category.id_comp]
  exact W.comp_eqToHom_jacobian_toOver_symm _

/-- **`K`-points of the Jacobian of an elliptic curve are `Pic⁰` of the projective model.** For an
elliptic Weierstrass curve `W` over `K`, this sends a `K`-point of the Jacobian to its line-bundle
class; addition of points becomes tensor product of line bundles. -/
@[expose] noncomputable def jacobianPointsPicZeroAddEquiv :
    (jacobian (W.projModel ↘ Spec (.of K))).Points K ≃+
      LineBundleClass.picZero K W.projModel where
  toFun P := W.jacobianPointPicZero (pointsAsOverMkId P)
  invFun := W.jacobianPointOfPicZero
  left_inv := W.jacobianPointOfPicZero_jacobianPointPicZero
  right_inv := W.jacobianPointPicZero_pointsAsOverMkId_jacobianPointOfPicZero
  map_add' P Q := by
    apply Subtype.ext
    dsimp [jacobianPointPicZero]
    rw [pointsAsOverMkId_add, W.jacobianPointFibreClass_mul, LineBundleClass.pullback_mul]
    -- Both sides are the same underlying multiplicative classes.
    rfl

/-- For an elliptic Weierstrass curve `W` over `K`, the equivalence assigns to a `K`-point `P`
of the Jacobian the Picard class of the corresponding morphism out of `Spec K`. -/
@[simp]
theorem jacobianPointsPicZeroAddEquiv_apply
    (P : (jacobian (W.projModel ↘ Spec (.of K))).Points K) :
    W.jacobianPointsPicZeroAddEquiv P = W.jacobianPointPicZero (pointsAsOverMkId P) :=
  (rfl) -- Definitional unfolding.

/-- For an elliptic Weierstrass curve `W` over `K`, the inverse equivalence sends a degree-zero
class `a` on `projModel W` to the corresponding Jacobian point. -/
@[simp]
theorem jacobianPointsPicZeroAddEquiv_symm_apply (a : LineBundleClass.picZero K W.projModel) :
    W.jacobianPointsPicZeroAddEquiv.symm a = W.jacobianPointOfPicZero a :=
  (rfl) -- Definitional unfolding.

end WeierstrassCurve
