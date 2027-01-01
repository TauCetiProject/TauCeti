/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.QuotientKernel
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Functor
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.QuotientIso
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.Group.Subgroup.Prod
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso

/-!
# The constant-form group scheme is the kernel of the similitude multiplier

For a commutative ring `R` and a constant matrix `C : Matrix (Fin n) (Fin n) R`, the group scheme
`G_C` of matrices preserving `C` (`TauCeti.ConstantForm`) is the kernel of the multiplier
character `ν : GSim(C) → 𝔾_m` of the similitude group scheme (`TauCeti.ConstantFormSimilitude`),
as group schemes and not only on points. The kernel of `ν` is the closed subgroup scheme of
`GSim(C)` cut out by the kernel Hopf ideal of its coordinate morphism
(`TauCeti.CommHopfAlgCat.kernelHopfIdeal`), and its coordinate Hopf algebra is isomorphic to that
of `G_C`. Nothing is assumed of `C`.

The isomorphism is built on functors of points. A point of `GSim(C)` kills the kernel Hopf ideal
exactly when its similitude `(h, r)` has `r = 1`
(`TauCeti.CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff`), and `(h, 1) ↦ h` identifies these
with the matrices preserving `C` (`TauCeti.ConstantFormSimilitude.kerMultiplierPointsMulEquiv`),
naturally in the value algebra. By Yoneda (`TauCeti.CommHopfAlgCat.pointsFunctor` is fully
faithful) the natural isomorphism of functors of points comes from an isomorphism of coordinate
Hopf algebras; this form-independent step is `TauCeti.CommHopfAlgCat.isoQuotientOfMulEquiv`.

The resulting closed immersion `G_C → GSim(C)`, `h ↦ (h, 1)`, has coordinate morphism
`TauCeti.ConstantFormSimilitude.kernelInclusionCoordinateMap`. Together with `ν` it forms a short
exact sequence `1 → G_C → GSim(C) → 𝔾_m → 1` of affine groups exactly when `ν` is faithfully
flat (`TauCeti.ConstantFormSimilitude.isShortExact_multiplierCoordinateMap_iff`).

## Main declarations

* `TauCeti.ConstantFormSimilitude.multiplierKernelHopfIdeal`: the Hopf ideal of `ker ν` in
  `O(GSim(C))`.
* `TauCeti.ConstantFormSimilitude.mem_quotientPointsSubgroup_multiplierKernelHopfIdeal_iff`: its
  points are the similitudes with multiplier `1`.
* `TauCeti.ConstantFormSimilitude.multiplierKernelPointsIso`: the functor of points of `ker ν` is
  that of `G_C`.
* `TauCeti.ConstantFormSimilitude.multiplierKernelCoordinateIso`:
  `O(G_C) ≅ O(GSim(C)) ⧸ I_{ker ν}`; its inverse, stated for the kernel Hopf ideal of `ν`, is
  `TauCeti.ConstantFormSimilitude.quotientKernelHopfIdealMultiplierIso`.
* `TauCeti.ConstantFormSimilitude.kernelInclusionCoordinateMap`: the coordinate morphism of the
  inclusion `G_C → GSim(C)`, with `isShortExact_multiplierCoordinateMap_iff`; followed by the
  matrix projection `GSim(C) → GLₙ` it is the inclusion of `G_C` into `GLₙ`
  (`inl_comp_coordinateMap_comp_kernelInclusionCoordinateMap`).
* `TauCeti.ConstantFormSimilitude.coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap`: on
  points it is `h ↦ (h, 1)`, for value algebras in any universe.

## References

* J. S. Milne, *Algebraic Groups* (2017), 2.10, for the group-valued functors cut out of `GLₙ`
  by a constant form, and §5.c for exact sequences of algebraic groups.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.ConstantFormSimilitude

universe u

variable (R : Type u) [CommRing R] (n : ℕ) (C : Matrix (Fin n) (Fin n) R)

/-! ### The kernel of the multiplier on points -/

section KerPoints

variable {R n C} {A : Type*} [CommRing A] [Algebra R A]

/-- A similitude lies in the kernel of the multiplier exactly when its multiplier is `1`. -/
theorem mem_ker_multiplierPoints_iff (p : pointsSubgroup R n C A) :
    p ∈ (multiplierPoints R n C A).ker ↔ (p : GL (Fin n) A × Aˣ).2 = 1 := by
  rw [MonoidHom.mem_ker, multiplierPoints_apply]

/-- A pair `(h, 1)` is a similitude of `C` exactly when `h` preserves `C`. -/
theorem mk_one_mem_pointsSubgroup_iff (h : GL (Fin n) A) :
    (h, (1 : Aˣ)) ∈ pointsSubgroup R n C A ↔
      h ∈ ConstantForm.pointsSubgroup (C.map (algebraMap R A)) := by
  rw [mem_pointsSubgroup_iff, ConstantForm.mem_pointsSubgroup_iff, Units.val_one, one_smul]

variable (R n C A) in
/-- **The kernel of the multiplier on points**: a similitude `(h, 1)` with multiplier `1` is the
matrix `h` preserving `C`. -/
def kerMultiplierPointsMulEquiv :
    (multiplierPoints R n C A).ker ≃* ConstantForm.pointsSubgroup (C.map (algebraMap R A)) :=
  Subgroup.kerSndEquiv (multiplierPoints_apply R n C) mk_one_mem_pointsSubgroup_iff

/-- The matrix attached to a similitude with multiplier `1` is its first component. -/
@[simp]
theorem coe_kerMultiplierPointsMulEquiv (p : (multiplierPoints R n C A).ker) :
    (kerMultiplierPointsMulEquiv R n C A p : GL (Fin n) A) =
      ((p : pointsSubgroup R n C A) : GL (Fin n) A × Aˣ).1 := by
  rw [kerMultiplierPointsMulEquiv, Subgroup.coe_kerSndEquiv_apply]

/-- The similitude attached to a matrix `h` preserving `C` is `(h, 1)`. -/
@[simp]
theorem coe_kerMultiplierPointsMulEquiv_symm
    (g : ConstantForm.pointsSubgroup (C.map (algebraMap R A))) :
    (((kerMultiplierPointsMulEquiv R n C A).symm g : pointsSubgroup R n C A) :
        GL (Fin n) A × Aˣ) = ((g : GL (Fin n) A), 1) := by
  rw [kerMultiplierPointsMulEquiv, Subgroup.coe_kerSndEquiv_symm_apply]

end KerPoints

/-! ### The kernel Hopf ideal of the multiplier -/

/-- The Hopf ideal of `GSim(C)` cutting out the kernel of the multiplier `ν : GSim(C) → 𝔾_m`: the
kernel Hopf ideal of the multiplier coordinate morphism. -/
noncomputable def multiplierKernelHopfIdeal : HopfIdeal R (coordinateHopfAlgebra R n C) :=
  CommHopfAlgCat.kernelHopfIdeal (multiplierCoordinateMap R n C)

/-- `multiplierKernelHopfIdeal` is the kernel Hopf ideal of the multiplier coordinate morphism. -/
theorem multiplierKernelHopfIdeal_def :
    multiplierKernelHopfIdeal R n C =
      CommHopfAlgCat.kernelHopfIdeal (multiplierCoordinateMap R n C) :=
  (rfl)

/-- `multiplierKernelHopfIdeal` is the instance of `quotientMultiplierKernelHopfIdeal` for the
defining Hopf ideal of `GSim(C)`. -/
theorem multiplierKernelHopfIdeal_eq_quotientMultiplierKernelHopfIdeal :
    multiplierKernelHopfIdeal R n C =
      quotientMultiplierKernelHopfIdeal R n (definingHopfIdeal R n C) := by
  rw [multiplierKernelHopfIdeal_def, quotientMultiplierKernelHopfIdeal_def,
    multiplierCoordinateMap_def, coordinateMap_def]

/-- A point of `GSim(C)` lies in the kernel of the multiplier, as cut out by
`multiplierKernelHopfIdeal`, exactly when its similitude has multiplier `1`. -/
@[simp]
theorem mem_quotientPointsSubgroup_multiplierKernelHopfIdeal_iff {A : Type*} [CommRing A]
    [Algebra R A]
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C) (CommAlgCat.of R A)) :
    f ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R n C)
        (multiplierKernelHopfIdeal R n C) (CommAlgCat.of R A) ↔
      pointsMulEquiv R n C (A := A) f ∈ (multiplierPoints R n C A).ker := by
  rw [multiplierKernelHopfIdeal_eq_quotientMultiplierKernelHopfIdeal,
    mem_quotientPointsSubgroup_quotientMultiplierKernelHopfIdeal_iff, pointsMulEquiv_coe,
    mem_ker_multiplierPoints_iff]

/-! ### The functor of points of the kernel -/

/-- The points of `GSim(C)` whose similitude has multiplier `1`. -/
noncomputable def multiplierKernelPoints (A : CommAlgCat.{u} R) :
    Subgroup (HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C) A) :=
  (multiplierPoints R n C A).ker.comap (pointsMulEquiv R n C (A := A)).toMonoidHom

/-- Membership in `multiplierKernelPoints` means having multiplier `1`. -/
@[simp]
theorem mem_multiplierKernelPoints_iff (A : CommAlgCat.{u} R)
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C) A) :
    f ∈ multiplierKernelPoints R n C A ↔
      pointsMulEquiv R n C (A := A) f ∈ (multiplierPoints R n C A).ker :=
  Iff.rfl

/-- The points of `G_C` attached to the points of `GSim(C)` with multiplier `1`. -/
noncomputable def multiplierKernelPointsMulEquiv (A : CommAlgCat.{u} R) :
    multiplierKernelPoints R n C A ≃*
      HopfAlgebra.points (R := R) (H := ConstantForm.coordinateHopfAlgebra R n C) A :=
  (((pointsMulEquiv R n C (A := A)).subgroupMap (multiplierKernelPoints R n C A)).trans
    -- The `show` gives the congruence proof the folded type that `subgroupMap` produces, so
    -- that `simp` can rewrite with `MulEquiv.subgroupCongr_apply` in the lemmas below.
    (MulEquiv.subgroupCongr (show (multiplierKernelPoints R n C A).map
        (pointsMulEquiv R n C (A := A) : _ →* _) = (multiplierPoints R n C A).ker from
      Subgroup.map_comap_eq_self_of_surjective (pointsMulEquiv R n C (A := A)).surjective _))).trans
    ((kerMultiplierPointsMulEquiv R n C A).trans
      ((MulEquiv.subgroupCongr
          (ConstantForm.hopfIdealPointsSubgroup_definingHopfIdeal R n C A).symm).trans
        (GeneralLinear.hopfIdealPointsSubgroupMulEquiv n (ConstantForm.definingHopfIdeal R n C)
          A).symm))

/-- The matrix of the point of `G_C` attached to a point of `GSim(C)` with multiplier `1` is the
matrix of its similitude. -/
-- Not `@[simp]`: `GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply` rewrites the left-hand
-- side first.
theorem coe_hopfIdealPointsSubgroupMulEquiv_multiplierKernelPointsMulEquiv
    (A : CommAlgCat.{u} R) (f : multiplierKernelPoints R n C A) :
    (GeneralLinear.hopfIdealPointsSubgroupMulEquiv n (ConstantForm.definingHopfIdeal R n C) A
        (multiplierKernelPointsMulEquiv R n C A f) : GL (Fin n) A) =
      ((pointsMulEquiv R n C (A := A) f : pointsSubgroup R n C A) : GL (Fin n) A × Aˣ).1 := by
  simp only [multiplierKernelPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    MulEquiv.subgroupCongr_apply, coe_kerMultiplierPointsMulEquiv,
    MulEquiv.coe_subgroupMap_apply]

/-- The point of `GSim(C)` attached to a point `g` of `G_C` is the similitude `(g, 1)`. -/
@[simp]
theorem coe_pointsMulEquiv_multiplierKernelPointsMulEquiv_symm (A : CommAlgCat.{u} R)
    (g : HopfAlgebra.points (R := R) (H := ConstantForm.coordinateHopfAlgebra R n C) A) :
    ((pointsMulEquiv R n C (A := A) ((multiplierKernelPointsMulEquiv R n C A).symm g :
        HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C) A) :
          pointsSubgroup R n C A) : GL (Fin n) A × Aˣ) =
      ((GeneralLinear.hopfIdealPointsSubgroupMulEquiv n (ConstantForm.definingHopfIdeal R n C) A
        g : GL (Fin n) A), 1) := by
  have h := coe_hopfIdealPointsSubgroupMulEquiv_multiplierKernelPointsMulEquiv R n C A
    ((multiplierKernelPointsMulEquiv R n C A).symm g)
  rw [MulEquiv.apply_symm_apply] at h
  exact Prod.ext h.symm
    ((mem_ker_multiplierPoints_iff _).mp ((multiplierKernelPointsMulEquiv R n C A).symm g).property)

/-- Change of value algebra preserves the points with multiplier `1`. -/
theorem mapValue_mem_multiplierKernelPoints {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (f : multiplierKernelPoints R n C A) :
    AlgHom.mapValue φ.hom (f : HopfAlgebra.points (R := R)
      (H := coordinateHopfAlgebra R n C) A) ∈ multiplierKernelPoints R n C B :=
  CommHopfAlgCat.le_comap_mapValue_of_forall_mem_iff _ _ (multiplierKernelPoints R n C)
    (fun _ f ↦ mem_quotientPointsSubgroup_multiplierKernelHopfIdeal_iff R n C f) φ f.property

/-- `multiplierKernelPointsMulEquiv` commutes with change of value algebra. -/
theorem multiplierKernelPointsMulEquiv_mapValue {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (f : multiplierKernelPoints R n C A) :
    multiplierKernelPointsMulEquiv R n C B ⟨_, mapValue_mem_multiplierKernelPoints R n C φ f⟩ =
      HopfAlgebra.mapPoints φ (multiplierKernelPointsMulEquiv R n C A f) := by
  apply (GeneralLinear.hopfIdealPointsSubgroupMulEquiv n
    (ConstantForm.definingHopfIdeal R n C) B).injective
  apply Subtype.ext
  rw [coe_hopfIdealPointsSubgroupMulEquiv_multiplierKernelPointsMulEquiv,
    GeneralLinear.hopfIdealPointsSubgroupMulEquiv_mapPoints,
    GeneralLinear.coe_mapHopfIdealPointsSubgroup,
    coe_hopfIdealPointsSubgroupMulEquiv_multiplierKernelPointsMulEquiv]
  have h := congrArg (fun p : pointsSubgroup R n C B ↦ (p : GL (Fin n) B × Bˣ).1)
    (pointsMulEquiv_mapValue R n C φ.hom (f : multiplierKernelPoints R n C A).val)
  rw [coe_pointsSubgroupMap] at h
  exact h

/-- **`G_C` represents the kernel of the multiplier on `GSim(C)`**: the functor of points of the
quotient of `O(GSim(C))` by `multiplierKernelHopfIdeal` is naturally isomorphic to that of
`G_C`, through `multiplierKernelPointsMulEquiv`. -/
noncomputable def multiplierKernelPointsIso :
    HopfAlgebra.pointsFunctor (R := R) (H := CommHopfAlgCat.quotient
        (coordinateHopfAlgebra R n C) (multiplierKernelHopfIdeal R n C)) ≅
      HopfAlgebra.pointsFunctor (R := R) (H := ConstantForm.coordinateHopfAlgebra R n C) :=
  CommHopfAlgCat.quotientPointsIsoOfMulEquiv _ _ (multiplierKernelPoints R n C)
    (fun A f ↦ (mem_quotientPointsSubgroup_multiplierKernelHopfIdeal_iff R n C f).trans
      (mem_multiplierKernelPoints_iff R n C A f).symm) _
    (multiplierKernelPointsMulEquiv R n C) (multiplierKernelPointsMulEquiv_mapValue R n C)

/-- The matrix of the point of `G_C` attached to a point of the quotient by
`multiplierKernelHopfIdeal` is the matrix of its image in `GSim(C)`. -/
-- Not `@[simp]`: `GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply` rewrites the left-hand
-- side first.
theorem coe_hopfIdealPointsSubgroupMulEquiv_multiplierKernelPointsIso_hom_app_apply
    (A : CommAlgCat.{u} R)
    (f : HopfAlgebra.points (R := R) (H := CommHopfAlgCat.quotient
      (coordinateHopfAlgebra R n C) (multiplierKernelHopfIdeal R n C)) A) :
    (GeneralLinear.hopfIdealPointsSubgroupMulEquiv n (ConstantForm.definingHopfIdeal R n C) A
        ((multiplierKernelPointsIso R n C).hom.app A f) : GL (Fin n) A) =
      ((pointsMulEquiv R n C (A := A) (CommHopfAlgCat.quotientPointsHom _ _ A f) :
        pointsSubgroup R n C A) : GL (Fin n) A × Aˣ).1 := by
  rw [multiplierKernelPointsIso, CommHopfAlgCat.quotientPointsIsoOfMulEquiv_hom_app_apply,
    coe_hopfIdealPointsSubgroupMulEquiv_multiplierKernelPointsMulEquiv]

/-- The point of `GSim(C)` underlying the quotient point attached to a point `g` of `G_C` is the
similitude `(g, 1)`. -/
@[simp]
theorem coe_pointsMulEquiv_quotientPointsHom_multiplierKernelPointsIso_inv_app_apply
    (A : CommAlgCat.{u} R)
    (g : HopfAlgebra.points (R := R) (H := ConstantForm.coordinateHopfAlgebra R n C) A) :
    ((pointsMulEquiv R n C (A := A) (CommHopfAlgCat.quotientPointsHom _ _ A
        ((multiplierKernelPointsIso R n C).inv.app A g)) : pointsSubgroup R n C A) :
          GL (Fin n) A × Aˣ) =
      ((GeneralLinear.hopfIdealPointsSubgroupMulEquiv n (ConstantForm.definingHopfIdeal R n C) A
        g : GL (Fin n) A), 1) := by
  rw [multiplierKernelPointsIso,
    CommHopfAlgCat.quotientPointsHom_quotientPointsIsoOfMulEquiv_inv_app_apply,
    coe_pointsMulEquiv_multiplierKernelPointsMulEquiv_symm]

/-! ### The kernel as a closed subgroup scheme -/

/-- **`G_C` is the kernel of the multiplier `ν : GSim(C) → 𝔾_m`**: the coordinate Hopf algebra of
`G_C` is isomorphic to the quotient of that of `GSim(C)` by the kernel Hopf ideal of `ν`. The
isomorphism is the Hopf morphism whose map on points is `multiplierKernelPointsIso`. -/
noncomputable def multiplierKernelCoordinateIso :
    ConstantForm.coordinateHopfAlgebra R n C ≅
      CommHopfAlgCat.quotient (coordinateHopfAlgebra R n C) (multiplierKernelHopfIdeal R n C) :=
  CommHopfAlgCat.isoQuotientOfMulEquiv _ _ (multiplierKernelPoints R n C)
    (fun A f ↦ (mem_quotientPointsSubgroup_multiplierKernelHopfIdeal_iff R n C f).trans
      (mem_multiplierKernelPoints_iff R n C A f).symm) _
    (multiplierKernelPointsMulEquiv R n C) (multiplierKernelPointsMulEquiv_mapValue R n C)

/-- On points, `multiplierKernelCoordinateIso` is `multiplierKernelPointsIso`. -/
@[simp]
theorem mapPointsFunctor_multiplierKernelCoordinateIso_hom :
    CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u} (multiplierKernelCoordinateIso R n C).hom =
      (multiplierKernelPointsIso R n C).hom :=
  CommHopfAlgCat.mapPointsFunctor_isoQuotientOfMulEquiv_hom ..

/-- On points, the inverse of `multiplierKernelCoordinateIso` is the inverse of
`multiplierKernelPointsIso`. -/
@[simp]
theorem mapPointsFunctor_multiplierKernelCoordinateIso_inv :
    CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u} (multiplierKernelCoordinateIso R n C).inv =
      (multiplierKernelPointsIso R n C).inv :=
  CommHopfAlgCat.mapPointsFunctor_isoQuotientOfMulEquiv_inv ..

/-- The coordinate morphism `O(GSim(C)) ⟶ O(G_C)` of the closed immersion `G_C → GSim(C)`,
`h ↦ (h, 1)`: the quotient map onto the kernel of the multiplier followed by the identification
of that kernel with `G_C`. -/
noncomputable def kernelInclusionCoordinateMap :
    coordinateHopfAlgebra R n C ⟶ ConstantForm.coordinateHopfAlgebra R n C :=
  CommHopfAlgCat.mkQuotient _ (multiplierKernelHopfIdeal R n C) ≫
    (multiplierKernelCoordinateIso R n C).inv

/-- The kernel inclusion is the quotient map by the kernel Hopf ideal of the multiplier followed
by `multiplierKernelCoordinateIso`. -/
theorem kernelInclusionCoordinateMap_def :
    kernelInclusionCoordinateMap R n C =
      CommHopfAlgCat.mkQuotient _ (multiplierKernelHopfIdeal R n C) ≫
        (multiplierKernelCoordinateIso R n C).inv :=
  (rfl)

/-- **The kernel of the multiplier is `G_C`**, with the kernel cut out by
`TauCeti.CommHopfAlgCat.kernelHopfIdeal`: the inverse of `multiplierKernelCoordinateIso`. -/
noncomputable def quotientKernelHopfIdealMultiplierIso :
    _root_.CommHopfAlgCat.quotient (coordinateHopfAlgebra R n C)
        (CommHopfAlgCat.kernelHopfIdeal (multiplierCoordinateMap R n C)) ≅
      ConstantForm.coordinateHopfAlgebra R n C :=
  (multiplierKernelCoordinateIso R n C).symm

/-- The identification of the kernel of the multiplier with `G_C` is compatible with the inclusions
into `GSim(C)`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_quotientKernelHopfIdealMultiplierIso_hom :
    _root_.CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R n C)
        (CommHopfAlgCat.kernelHopfIdeal (multiplierCoordinateMap R n C)) ≫
      (quotientKernelHopfIdealMultiplierIso R n C).hom = kernelInclusionCoordinateMap R n C :=
  (kernelInclusionCoordinateMap_def R n C).symm

/-- **On points the kernel inclusion is `h ↦ (h, 1)`.** -/
@[simp]
theorem coe_pointsMulEquiv_mapPointsFunctor_kernelInclusionCoordinateMap (A : CommAlgCat.{u} R)
    (g : HopfAlgebra.points (R := R) (H := ConstantForm.coordinateHopfAlgebra R n C) A) :
    ((pointsMulEquiv R n C (A := A)
        ((CommHopfAlgCat.Hom.mapPointsFunctor (kernelInclusionCoordinateMap R n C)).app A g) :
          pointsSubgroup R n C A) : GL (Fin n) A × Aˣ) =
      ((GeneralLinear.hopfIdealPointsSubgroupMulEquiv n (ConstantForm.definingHopfIdeal R n C) A
        g : GL (Fin n) A), 1) := by
  rw [kernelInclusionCoordinateMap_def, CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply,
    mapPointsFunctor_multiplierKernelCoordinateIso_inv]
  exact coe_pointsMulEquiv_quotientPointsHom_multiplierKernelPointsIso_inv_app_apply R n C A g

variable {R n C} in
/-- **On points the kernel inclusion is `h ↦ (h, 1)`**, for value algebras in any universe. -/
-- Not `@[simp]`: for the symplectic form the right-hand side should be stated with
-- `TauCeti.Symplectic.pointsMulEquiv`, as in the lemma of the same name there.
theorem coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap {A : Type*} [CommRing A]
    [Algebra R A] (q : WithConv (ConstantForm.coordinateHopfAlgebra R n C →ₐ[R] A)) :
    (pointsMulEquiv R n C (A := A)
        (BialgHom.mapDomain (kernelInclusionCoordinateMap R n C).hom q) : GL (Fin n) A × Aˣ) =
      ((GeneralLinear.hopfIdealPointsSubgroupMulEquiv n (ConstantForm.definingHopfIdeal R n C)
        (CommAlgCat.of R A) q : GL (Fin n) A), 1) := by
  -- Every point is the image of the generic point, whose value algebra is in the universe of `R`.
  let B := ConstantForm.coordinateHopfAlgebra R n C
  let q₀ : WithConv (B →ₐ[R] B) := toConv (AlgHom.id R B)
  have hq₀ : (pointsMulEquiv R n C (A := B)
        (BialgHom.mapDomain (kernelInclusionCoordinateMap R n C).hom q₀) : GL (Fin n) B × Bˣ) =
      ((GeneralLinear.hopfIdealPointsSubgroupMulEquiv n (ConstantForm.definingHopfIdeal R n C)
        (CommAlgCat.of R B) q₀ : GL (Fin n) B), 1) := by
    rw [BialgHom.mapDomain_apply]
    -- The value of `HopfAlgebra.pointsFunctor` is the group of points only by definition, so the
    -- equality of points is given with `exact`.
    exact (congrArg (fun p ↦ (pointsMulEquiv R n C (A := B) p).val)
      (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply _ _ q₀).symm).trans
        (coe_pointsMulEquiv_mapPointsFunctor_kernelInclusionCoordinateMap R n C
          (CommAlgCat.of R B) q₀)
  have hq : AlgHom.mapValue q.ofConv q₀ = q := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]
  rw [← hq, BialgHom.mapDomain_mapValue_apply, pointsMulEquiv_mapValue, coe_pointsSubgroupMap, hq₀,
    GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply,
    GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply,
    ← CommHopfAlgCat.mapValue_quotientPointsHom, GeneralLinear.pointsMulEquiv_mapValue]
  exact Prod.ext rfl (map_one _)

/-- **The matrix projection restricts to the inclusion of `G_C` into `GLₙ`**: the composite
`G_C → GSim(C) → GLₙ`, `h ↦ (h, 1) ↦ h`, is the closed immersion of `G_C`. -/
@[reassoc (attr := simp)]
theorem inl_comp_coordinateMap_comp_kernelInclusionCoordinateMap :
    inl R n ≫ coordinateMap R n C ≫ kernelInclusionCoordinateMap R n C =
      ConstantForm.coordinateMap R n C := by
  refine CommHopfAlgCat.hom_ext_of_apply_points (fun A ↦ GeneralLinear.pointsMulEquiv (A := A) n)
    (fun A ↦ (GeneralLinear.pointsMulEquiv n).injective) fun A x ↦ ?_
  have h := pointsMulEquiv_matrixProjection R n C A
    ((CommHopfAlgCat.Hom.mapPointsFunctor (kernelInclusionCoordinateMap R n C)).app A x)
  rw [coe_pointsMulEquiv_mapPointsFunctor_kernelInclusionCoordinateMap,
    GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply, CommHopfAlgCat.quotientPointsHom_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ofConv_toConv] at h
  rw [ConstantForm.coordinateMap_def]
  refine Eq.trans ?_ h
  simp only [CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom, AlgHom.comp_assoc]

/-- The kernel inclusion is surjective on coordinate rings: `G_C → GSim(C)` is a closed
immersion. -/
theorem kernelInclusionCoordinateMap_surjective :
    Function.Surjective (kernelInclusionCoordinateMap R n C).hom := by
  rw [kernelInclusionCoordinateMap_def, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso (multiplierKernelCoordinateIso R n C).inv).2.comp
    (CommHopfAlgCat.mkQuotient_surjective _ _)

/-- **`1 → G_C → GSim(C) → 𝔾_m → 1` is short exact exactly when `ν` is faithfully flat.** The
inclusion of `G_C` is always the scheme-theoretic kernel of the multiplier; what may fail is
that `ν` is a quotient map. -/
theorem isShortExact_multiplierCoordinateMap_iff :
    CommHopfAlgCat.IsShortExact (multiplierCoordinateMap R n C)
        (kernelInclusionCoordinateMap R n C) ↔
      (multiplierCoordinateMap R n C).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  rw [CommHopfAlgCat.isShortExact_iff_exists_iso, and_iff_left_iff_imp]
  exact fun _ ↦ ⟨quotientKernelHopfIdealMultiplierIso R n C,
    mkQuotient_comp_quotientKernelHopfIdealMultiplierIso_hom R n C⟩

end TauCeti.ConstantFormSimilitude
