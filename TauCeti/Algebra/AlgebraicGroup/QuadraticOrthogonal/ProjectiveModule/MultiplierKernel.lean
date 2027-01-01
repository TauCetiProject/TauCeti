/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.ProjectiveModule.Basic
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.ProjectiveModule.Similitude
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.QuotientIso
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel
import TauCeti.LinearAlgebra.End.ScalarExtension.Equiv

/-!
# The orthogonal group scheme of a quadratic module is the kernel of the multiplier

Let `q` be a quadratic form on a finite free module `V` over a commutative ring `R`. The orthogonal
group scheme `O(q)` (`TauCeti.QuadraticOrthogonal.ProjectiveModule.groupScheme`) is the kernel of
the multiplier character `GO(q) → 𝔾_m` of the orthogonal similitude group scheme
(`TauCeti.QuadraticSimilitude.ProjectiveModule.multiplier`), as group schemes and not only on
points: the quotient of the coordinate Hopf algebra of `GO(q)` by the kernel Hopf ideal of the
multiplier is the coordinate Hopf algebra of `O(q)`. On points the inclusion `O(q) → GO(q)` is
`g ↦ (g, 1)`. Nothing is assumed of `q` or of `2`.

## Main declarations

* `TauCeti.QuadraticSimilitude.ProjectiveModule.multiplierKernelHopfIdeal`: the Hopf ideal of the
  kernel of the multiplier, and its points `multiplierKernelPointsMulEquiv`.
* `TauCeti.QuadraticSimilitude.ProjectiveModule.multiplierKernelIso` and
  `TauCeti.QuadraticSimilitude.ProjectiveModule.multiplierKernelGroupSchemeIso`: `O(q)` is the
  kernel.
* `TauCeti.QuadraticSimilitude.ProjectiveModule.orthogonalCoordinateMap` and
  `TauCeti.QuadraticSimilitude.ProjectiveModule.orthogonalInclusion`: the inclusion `O(q) → GO(q)`,
  which is `g ↦ (g, 1)` on points and is compatible with the inclusions into `GL(V)` and
  `GL(V) × 𝔾_m`.
* `TauCeti.QuadraticSimilitude.ProjectiveModule.orthogonalCoordinateMap_surjective` and
  `TauCeti.QuadraticSimilitude.ProjectiveModule.isClosedImmersion_orthogonalInclusion`: the
  inclusion `O(q) → GO(q)` is a closed immersion.
* `TauCeti.QuadraticSimilitude.ProjectiveModule.isPullback_orthogonalInclusion`: the kernel square
  of the multiplier, which is the universal property of `O(q)` as its kernel.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.1, for the orthogonal and orthogonal
  similitude groups of a quadratic space over a ring.
-/

public section

open CategoryTheory TensorProduct WithConv
open scoped LaurentPolynomial

namespace TauCeti.QuadraticSimilitude.ProjectiveModule

universe u v w

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V] (q : QuadraticForm R V)

/-- The Hopf ideal of the kernel of the multiplier `GO(q) → 𝔾_m`. -/
noncomputable def multiplierKernelHopfIdeal : HopfIdeal R (coordinateHopfAlgebra q) :=
  CommHopfAlgCat.kernelHopfIdeal (multiplierCoordinateMap q)

/-- `multiplierKernelHopfIdeal` is the kernel Hopf ideal of the multiplier coordinate morphism. -/
theorem multiplierKernelHopfIdeal_def :
    multiplierKernelHopfIdeal q = CommHopfAlgCat.kernelHopfIdeal (multiplierCoordinateMap q) :=
  (rfl)

/-- **A point of `GO(q)` lies in the kernel of the multiplier exactly when its multiplier is
`1`.** -/
@[simp↓]
theorem mem_quotientPointsSubgroup_multiplierKernelHopfIdeal_iff {A : Type w} [CommRing A]
    [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra q)
        (multiplierKernelHopfIdeal q) (CommAlgCat.of R A) ↔
      pointsMulEquiv q A p ∈
        ((q.scalarExtension A).similitudeMultiplier).ker := by
  rw [multiplierKernelHopfIdeal_def, ← CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff,
    MonoidHom.mem_ker, ← multiplicativeGroupPointsMulEquiv_comp_multiplierCoordinateMap,
    EmbeddingLike.map_eq_one_iff]

/-- **The points of the kernel of the multiplier are the orthogonal group of `q_A`**: the
similitudes `(g, 1)`, identified with `g`. -/
noncomputable def multiplierKernelPointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra q)
        (multiplierKernelHopfIdeal q)) (CommAlgCat.of R A) ≃*
      QuadraticMap.orthogonalGroup (q.scalarExtension A) :=
  (CommHopfAlgCat.quotientPointsMulEquivOfMemIff _ (multiplierKernelHopfIdeal q)
    (pointsMulEquiv q A) _ (mem_quotientPointsSubgroup_multiplierKernelHopfIdeal_iff q)).trans
    ((q.scalarExtension A).kerSimilitudeMultiplierMulEquiv)

/-- The point of `GO(q)` underlying a point of the kernel of the multiplier is `(g, 1)` for its
orthogonal automorphism `g`. -/
theorem coe_pointsMulEquiv_quotientPointsHom_multiplierKernelHopfIdeal (A : Type w) [CommRing A]
    [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra q)
        (multiplierKernelHopfIdeal q)) (CommAlgCat.of R A)) :
    (pointsMulEquiv q A (CommHopfAlgCat.quotientPointsHom _ (multiplierKernelHopfIdeal q)
        (CommAlgCat.of R A) p) : ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) × Aˣ) =
      ((multiplierKernelPointsMulEquiv q A p : (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)), 1) := by
  rw [← QuadraticMap.coe_kerSimilitudeMultiplierMulEquiv_symm, multiplierKernelPointsMulEquiv,
    MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    CommHopfAlgCat.coe_quotientPointsMulEquivOfMemIff]

/-- **The points of the kernel of the multiplier are natural in the value algebra.** -/
theorem multiplierKernelPointsMulEquiv_mapValue_rTensor {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra q)
        (multiplierKernelHopfIdeal q)) (CommAlgCat.of R A)) (x : A ⊗[R] V) :
    (multiplierKernelPointsMulEquiv q B (AlgHom.mapValue (H := CommHopfAlgCat.quotient
        (coordinateHopfAlgebra q) (multiplierKernelHopfIdeal q)) φ p) :
          (B ⊗[R] V) ≃ₗ[B] (B ⊗[R] V)) (φ.toLinearMap.rTensor V x) =
      φ.toLinearMap.rTensor V
        ((multiplierKernelPointsMulEquiv q A p : (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) x) := by
  have h := (pointsMulEquiv_mapValue q φ (CommHopfAlgCat.quotientPointsHom _
    (multiplierKernelHopfIdeal q) (CommAlgCat.of R A) p)).1 x
  rwa [CommHopfAlgCat.mapValue_quotientPointsHom,
    coe_pointsMulEquiv_quotientPointsHom_multiplierKernelHopfIdeal,
    coe_pointsMulEquiv_quotientPointsHom_multiplierKernelHopfIdeal] at h

/-- Points of the kernel of the multiplier and of `O(q)` with the same automorphism still have the
same automorphism after changing the value algebra. -/
private theorem pointsMulEquiv_mapValue_congr {A B : Type*} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (x : HopfAlgebra.points (R := R) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra q)
        (multiplierKernelHopfIdeal q)) (CommAlgCat.of R A))
    (y : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.ProjectiveModule.coordinateHopfAlgebra q) (CommAlgCat.of R A))
    (h : multiplierKernelPointsMulEquiv q A x =
      QuadraticOrthogonal.ProjectiveModule.pointsMulEquiv q A y) :
    multiplierKernelPointsMulEquiv q B (AlgHom.mapValue (H := CommHopfAlgCat.quotient
        (coordinateHopfAlgebra q) (multiplierKernelHopfIdeal q)) φ x) =
      QuadraticOrthogonal.ProjectiveModule.pointsMulEquiv q B (AlgHom.mapValue
        (H := QuadraticOrthogonal.ProjectiveModule.coordinateHopfAlgebra q) φ y) := by
  refine Subtype.ext (LinearEquiv.eq_of_forall_apply_rTensor
    (multiplierKernelPointsMulEquiv_mapValue_rTensor q φ x) ?_)
  rw [h]
  exact QuadraticOrthogonal.ProjectiveModule.pointsMulEquiv_mapValue_rTensor q φ y

/-- **`O(q)` is the kernel of the multiplier `GO(q) → 𝔾_m`**: the coordinate Hopf algebra of `O(q)`
is isomorphic to the quotient of that of `GO(q)` by the kernel Hopf ideal of the multiplier. The
isomorphism matches the points with the same action on `A ⊗[R] V`
(`pointsMulEquiv_comp_multiplierKernelIso_hom`). -/
noncomputable def multiplierKernelIso :
    QuadraticOrthogonal.ProjectiveModule.coordinateHopfAlgebra q ≅
      CommHopfAlgCat.quotient (coordinateHopfAlgebra q) (multiplierKernelHopfIdeal q) :=
  CommHopfAlgCat.isoOfPoints (fun A ↦ QuadraticMap.orthogonalGroup (q.scalarExtension A))
    (fun A ↦ multiplierKernelPointsMulEquiv q A)
    (fun A ↦ QuadraticOrthogonal.ProjectiveModule.pointsMulEquiv q A)
    fun φ ↦ pointsMulEquiv_mapValue_congr q φ.hom

/-- **The identification of `O(q)` with the kernel of the multiplier preserves the action on
`A ⊗[R] V`**: the point `(g, 1)` of the kernel corresponds to the point `g` of `O(q)`. -/
@[simp]
theorem pointsMulEquiv_comp_multiplierKernelIso_hom (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra q)
        (multiplierKernelHopfIdeal q)) (CommAlgCat.of R A)) :
    QuadraticOrthogonal.ProjectiveModule.pointsMulEquiv q A (toConv (p.ofConv.comp
        ((multiplierKernelIso q).hom.hom :
          QuadraticOrthogonal.ProjectiveModule.coordinateHopfAlgebra q →ₐ[R]
            CommHopfAlgCat.quotient (coordinateHopfAlgebra q) (multiplierKernelHopfIdeal q)))) =
      multiplierKernelPointsMulEquiv q A p := by
  unfold multiplierKernelIso
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom _ _ _
    (fun φ ↦ pointsMulEquiv_mapValue_congr q φ.hom) (multiplierKernelPointsMulEquiv q A)
    (QuadraticOrthogonal.ProjectiveModule.pointsMulEquiv q A)
    (fun _ φ ↦ pointsMulEquiv_mapValue_congr q φ) p

/-- **The point of the kernel of the multiplier induced by a point of `O(q)`** has the same action
on `A ⊗[R] V`. -/
@[simp]
theorem multiplierKernelPointsMulEquiv_comp_multiplierKernelIso_inv (A : Type w) [CommRing A]
    [Algebra R A]
    (x : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.ProjectiveModule.coordinateHopfAlgebra q) (CommAlgCat.of R A)) :
    multiplierKernelPointsMulEquiv q A (toConv (x.ofConv.comp
        ((multiplierKernelIso q).inv.hom :
          CommHopfAlgCat.quotient (coordinateHopfAlgebra q) (multiplierKernelHopfIdeal q) →ₐ[R]
            QuadraticOrthogonal.ProjectiveModule.coordinateHopfAlgebra q))) =
      QuadraticOrthogonal.ProjectiveModule.pointsMulEquiv q A x :=
  (pointsMulEquiv_comp_multiplierKernelIso_hom q A _).symm.trans
    (congrArg _ (CommHopfAlgCat.toConv_comp_inv_comp_hom (multiplierKernelIso q) x))

/-- **The kernel of the multiplier, as a closed subgroup scheme of `GO(q)`, is `O(q)`.** -/
noncomputable def multiplierKernelGroupSchemeIso :
    CommHopfAlgCat.quotientSpec (coordinateHopfAlgebra q) (multiplierKernelHopfIdeal q) ≅
      QuadraticOrthogonal.ProjectiveModule.groupScheme q :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (multiplierKernelIso q).op

/-- The identification of group schemes is the spectrum of the one of coordinate algebras. -/
theorem multiplierKernelGroupSchemeIso_def :
    multiplierKernelGroupSchemeIso q =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (multiplierKernelIso q).op :=
  (rfl)

/-! ### The inclusion of `O(q)` into `GO(q)` -/

/-- **The inclusion `O(q) → GO(q)`**, `g ↦ (g, 1)`, on coordinate Hopf algebras: the quotient
morphism onto the coordinate Hopf algebra of the kernel of the multiplier, followed by the
identification of that kernel with `O(q)`. -/
noncomputable def orthogonalCoordinateMap :
    coordinateHopfAlgebra q ⟶ QuadraticOrthogonal.ProjectiveModule.coordinateHopfAlgebra q :=
  CommHopfAlgCat.mkQuotient _ (multiplierKernelHopfIdeal q) ≫ (multiplierKernelIso q).inv

/-- The inclusion `O(q) → GO(q)` factors through the kernel of the multiplier, on coordinate Hopf
algebras. -/
theorem orthogonalCoordinateMap_def :
    orthogonalCoordinateMap q =
      CommHopfAlgCat.mkQuotient _ (multiplierKernelHopfIdeal q) ≫ (multiplierKernelIso q).inv :=
  (rfl)

/-- **The coordinate morphism of `O(q) → GO(q)` is surjective.** -/
theorem orthogonalCoordinateMap_surjective :
    Function.Surjective (orthogonalCoordinateMap q).hom :=
  CommHopfAlgCat.mkQuotient_comp_hom_surjective (multiplierKernelIso q).symm

/-- **The inclusion `O(q) → GO(q)` is `g ↦ (g, 1)` on points.** -/
@[simp↓]
theorem coe_pointsMulEquiv_comp_orthogonalCoordinateMap (A : Type w) [CommRing A] [Algebra R A]
    (x : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.ProjectiveModule.coordinateHopfAlgebra q) (CommAlgCat.of R A)) :
    (pointsMulEquiv q A (toConv (x.ofConv.comp ((orthogonalCoordinateMap q).hom :
        coordinateHopfAlgebra q →ₐ[R]
          QuadraticOrthogonal.ProjectiveModule.coordinateHopfAlgebra q))) :
        ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) × Aˣ) =
      ((QuadraticOrthogonal.ProjectiveModule.pointsMulEquiv q A x : (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)),
        1) := by
  rw [orthogonalCoordinateMap_def, CommHopfAlgCat.toConv_comp_comp_hom,
    ← CommHopfAlgCat.quotientPointsHom_apply,
    coe_pointsMulEquiv_quotientPointsHom_multiplierKernelHopfIdeal,
    multiplierKernelPointsMulEquiv_comp_multiplierKernelIso_inv]

/-- **The inclusion `O(q) → GO(q)` is compatible with the inclusions into `GL(V)` and
`GL(V) × 𝔾_m`**, on coordinate Hopf algebras: the coordinate morphism of `O(q) → GL(V)` is that of
the composite `O(q) → GO(q) → GL(V) × 𝔾_m → GL(V)`. -/
@[reassoc (attr := simp)]
theorem inl_comp_mkQuotient_comp_orthogonalCoordinateMap :
    GeneralLinear.ProjectiveModule.ProdGm.inl R V ≫
        CommHopfAlgCat.mkQuotient _ (definingHopfIdeal q) ≫ orthogonalCoordinateMap q =
      CommHopfAlgCat.mkQuotient _ (QuadraticOrthogonal.ProjectiveModule.definingHopfIdeal q) :=
  CommHopfAlgCat.hom_ext_of_apply_points
    (fun A ↦ GeneralLinear.ProjectiveModule.pointsMulEquiv R V A)
    (fun A ↦ (GeneralLinear.ProjectiveModule.pointsMulEquiv R V A).injective) fun A p ↦ by
      have h := congrArg Prod.fst (coe_pointsMulEquiv_comp_orthogonalCoordinateMap q A p)
      rw [coe_pointsMulEquiv, GeneralLinear.ProjectiveModule.ProdGm.pointsMulEquiv_fst,
        QuadraticOrthogonal.ProjectiveModule.coe_pointsMulEquiv,
        CommHopfAlgCat.quotientPointsHom_apply, CommHopfAlgCat.quotientPointsHom_apply] at h
      rw [CommHopfAlgCat.toConv_comp_comp_hom, CommHopfAlgCat.toConv_comp_comp_hom]
      exact h

/-- **The inclusion `O(q) → GO(q)`** of group schemes. On points it is `g ↦ (g, 1)`
(`coe_pointsMulEquiv_comp_orthogonalCoordinateMap`). -/
noncomputable def orthogonalInclusion :
    QuadraticOrthogonal.ProjectiveModule.groupScheme q ⟶ groupScheme q :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (orthogonalCoordinateMap q).op

/-- The inclusion `O(q) → GO(q)` is the spectrum of its coordinate morphism. -/
theorem orthogonalInclusion_def :
    orthogonalInclusion q =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (orthogonalCoordinateMap q).op :=
  (rfl)

/-- **`O(q)` is a closed subgroup scheme of `GO(q)`.** -/
instance isClosedImmersion_orthogonalInclusion :
    AlgebraicGeometry.IsClosedImmersion (orthogonalInclusion q).hom.hom.left := by
  rw [orthogonalInclusion_def, CommHopfAlgCat.isClosedImmersion_hopfSpec_map_iff]
  exact orthogonalCoordinateMap_surjective q

/-- **The identification of the kernel of the multiplier with `O(q)` is compatible with the
inclusions into `GO(q)`.** -/
@[reassoc (attr := simp)]
theorem multiplierKernelGroupSchemeIso_hom_comp_orthogonalInclusion :
    (multiplierKernelGroupSchemeIso q).hom ≫ orthogonalInclusion q =
      CommHopfAlgCat.quotientSpecι (coordinateHopfAlgebra q) (multiplierKernelHopfIdeal q) := by
  rw [multiplierKernelGroupSchemeIso_def, orthogonalInclusion_def, CommHopfAlgCat.quotientSpecι_def,
    Functor.mapIso_hom, Iso.op_hom, ← Functor.map_comp, ← op_comp, orthogonalCoordinateMap_def,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The kernel square of the multiplier**: `O(q)`, with its inclusion into `GO(q)`, is the fibre
of the multiplier `GO(q) → 𝔾_m` over the unit section, as a square of group schemes over
`Spec R`. -/
theorem isPullback_orthogonalInclusion :
    IsPullback (orthogonalInclusion q)
      (0 : QuadraticOrthogonal.ProjectiveModule.groupScheme q ⟶ Grp.trivial _) (multiplier q)
      (0 : Grp.trivial _ ⟶ (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of R R[T;T⁻¹]))) := by
  refine (CommHopfAlgCat.isPullback_kernelSpec (multiplierCoordinateMap q)).of_iso
    (multiplierKernelGroupSchemeIso q) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_
    ((Grp.isZero_trivial _).eq_of_tgt _ _) ?_ ((Grp.isZero_trivial _).eq_of_src _ _)
  · rw [Iso.refl_hom, Category.comp_id, CommHopfAlgCat.kernelSpecι_def]
    exact (multiplierKernelGroupSchemeIso_hom_comp_orthogonalInclusion q).symm
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp, multiplier_def]

/-- **The inclusion `O(q) → GO(q)` is compatible with the inclusions into `GL(V)` and
`GL(V) × 𝔾_m`**: followed by the inclusion of `GO(q)` and the projection to `GL(V)`, it is the
inclusion of `O(q)`. -/
@[reassoc]
theorem orthogonalInclusion_comp_inclusion_comp_map_inl :
    orthogonalInclusion q ≫ inclusion q ≫ (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
        (GeneralLinear.ProjectiveModule.ProdGm.inl R V).op =
      QuadraticOrthogonal.ProjectiveModule.inclusion q := by
  rw [orthogonalInclusion_def, inclusion_def, QuadraticOrthogonal.ProjectiveModule.inclusion_def,
    CommHopfAlgCat.quotientSpecι_def, CommHopfAlgCat.quotientSpecι_def, ← Functor.map_comp,
    ← Functor.map_comp, ← op_comp, ← op_comp, Category.assoc,
    inl_comp_mkQuotient_comp_orthogonalCoordinateMap]

end TauCeti.QuadraticSimilitude.ProjectiveModule
