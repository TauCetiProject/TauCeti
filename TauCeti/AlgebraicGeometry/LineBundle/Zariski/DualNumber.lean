/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Zariski.Infinitesimal
public import TauCeti.AlgebraicGeometry.TangentSpace.SplitSquareZero
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.AlgebraicGeometry.LineBundle.Zariski.Frame.Restriction

/-!
# The Picard group over a dual-number thickening

For a base change from `R` to `R[ε]`, `LineBundleClass.pushforwardUnitsH1MulEquiv`
computes line-bundle classes from the pushed-forward unit sheaf. The scalar coordinate
is pullback along the zero section, while the additive coordinate is `infinitesimalH1`.
The same comparison for the tangent test identifies the kernel of reduction on line-bundle
classes with `H¹(X, 𝒪_X)`.
Thus `LineBundleClass.dualNumberPullbackKerAddEquiv` identifies the restriction kernel
with the first cohomology of the additive structure sheaf.

## References

This is the line-bundle step in S. L. Kleiman, *The Picard scheme*, in
*Fundamental Algebraic Geometry: Grothendieck's FGA Explained*, Theorem 5.11
(arXiv:math/0504020).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits TopologicalSpace Opposite
open TrivSqZeroExt DualNumber

namespace TauCeti.AlgebraicGeometry

open NonabelianH1

universe u

variable {X Y : Scheme.{u}}

variable {R : Type u} [CommRing R] {g : Y ⟶ X}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R[ε]))]
  (H : IsPullback g (Y ↘ Spec (.of R[ε])) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))))

/-- Reducing the coefficients of a frame torsor gives the frame torsor of the restricted
line bundle. -/
theorem map_dualNumberUnitsReductionToGrp_restrict_mk_smallFrameTorsor
    (i : X ⟶ Y) (hi : i ≫ g = 𝟙 X) (L : InvertibleSheaf Y)
    (hi' : i ≫ Y ↘ Spec (.of R[ε]) = X ↘ Spec (.of R) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R))) :
    letI := isUniversalHomeomorphism_of_isPullback_dualNumber H
    NonabelianH1.map (dualNumberUnitsReductionToGrp H) (NonabelianH1.restrict
      (Opens.grothendieckTopology X) (Opens.map g.base)
        (NonabelianH1.mk (L.obj.smallFrameTorsor.map Y.restrictGmGrpIso.hom))) =
      NonabelianH1.mk (((InvertibleSheaf.pullback i).obj L).obj.smallFrameTorsor.map
        X.restrictGmGrpIso.hom) := by
  let := isUniversalHomeomorphism_of_isPullback_dualNumber H
  rw [dualNumberUnitsReductionToGrp_def, dualNumberUnitsSheafReduction_eq_unitsSectionRestriction
    H i hi hi']
  exact map_unitsSectionRestriction_restrict_mk_smallFrameTorsor i hi L

/-- The additive part of the split unit cohomology class is the native infinitesimal frame
class of the line bundle. -/
theorem LineBundleClass.dualNumberUnitsCohomologyAddEquiv_pushforwardUnitsH1MulEquiv_snd
    (q : LineBundleClass Y) :
    letI := isUniversalHomeomorphism_of_isPullback_dualNumber H
    (dualNumberUnitsCohomologyAddEquiv H 1 (pushforwardUnitsH1MulEquiv g q).toAdd).2 =
      (infinitesimalH1 H q).toAdd := by
  let := isUniversalHomeomorphism_of_isPullback_dualNumber H
  rw [dualNumberUnitsCohomologyAddEquiv_snd, infinitesimalH1_apply, mulEquivSheafH_apply,
    toAdd_ofAdd, infinitesimalUnitsProjection_def]
  exact map_pushforwardUnitsH1MulEquiv g q ((dualNumberUnitsSheafIso H).hom ≫ prod.snd)

/-- The scalar part of the split unit cohomology class is the class of the line bundle
pulled back along the zero section. -/
theorem LineBundleClass.dualNumberUnitsCohomologyAddEquiv_pushforwardUnitsH1MulEquiv_fst
    (q : LineBundleClass Y)
    (i : X ⟶ Y) (hi : i ≫ g = 𝟙 X)
    (hi' : i ≫ Y ↘ Spec (.of R[ε]) = X ↘ Spec (.of R) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R))) :
    letI := isUniversalHomeomorphism_of_isPullback_dualNumber H
    (dualNumberUnitsCohomologyAddEquiv H 1 (pushforwardUnitsH1MulEquiv g q).toAdd).1 =
      (unitsH1MulEquiv X (pullback i q)).toAdd := by
  let := isUniversalHomeomorphism_of_isPullback_dualNumber H
  obtain ⟨L, rfl⟩ := mk_surjective q
  rw [dualNumberUnitsCohomologyAddEquiv_fst, map_pushforwardUnitsH1MulEquiv,
    ← dualNumberUnitsReductionToGrp_def, pullback_mk, MulEquiv.trans_apply,
    unitsH1MulEquiv_mk, unitsH1MulEquiv_mk, mulEquivSheafH_symm_apply]
  simp only [toAdd_ofAdd, Equiv.symm_apply_apply]
  exact congrArg (equivSheafH X.regularUnitSheaf)
    (map_dualNumberUnitsReductionToGrp_restrict_mk_smallFrameTorsor H i hi L hi')

variable (i : X ⟶ Y) (hi : i ≫ g = 𝟙 X)
  (hi' : i ≫ Y ↘ Spec (.of R[ε]) = X ↘ Spec (.of R) ≫
    Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R)))

include hi hi' in
private def LineBundleClass.dualNumberUnitsReductionKerAddEquiv :
    (pullbackHom i).toAdditive.ker ≃+ (Sheaf.H.map (dualNumberUnitsSheafReduction H) 1).ker := by
  let := isUniversalHomeomorphism_of_isPullback_dualNumber H
  let e := MulEquiv.toAdditiveLeft (pushforwardUnitsH1MulEquiv g)
  let e' := MulEquiv.toAdditiveLeft (unitsH1MulEquiv X)
  let φ := (pullbackHom i).toAdditive
  let ψ := Sheaf.H.map (dualNumberUnitsSheafReduction H) 1
  have comm (q : Additive (LineBundleClass Y)) : ψ (e q) = e' (φ q) := by
    have h := dualNumberUnitsCohomologyAddEquiv_pushforwardUnitsH1MulEquiv_fst H q.toMul i hi hi'
    rw [dualNumberUnitsCohomologyAddEquiv_fst] at h
    -- Evaluate the two additive tags on the underlying multiplicative line-bundle classes.
    change Sheaf.H.map (dualNumberUnitsSheafReduction H) 1
      (pushforwardUnitsH1MulEquiv g q.toMul).toAdd =
        (unitsH1MulEquiv X (pullbackHom i q.toMul)).toAdd
    rw [pullbackHom_apply]
    exact h
  exact e.kerEquivOfComp e' comm

include H hi hi' in
/-- The kernel of restriction of line bundles along the zero section of a dual-number
thickening is first cohomology of the additive structure sheaf. -/
def LineBundleClass.dualNumberPullbackKerAddEquiv :
    (pullbackHom i).ker.toAddSubgroup ≃+ (X.additiveStructureSheaf).H 1 :=
  (AddEquiv.addSubgroupCongr (MonoidHom.coe_toAdditive_ker (pullbackHom i)).symm).trans
    ((dualNumberUnitsReductionKerAddEquiv H i hi hi').trans
      (dualNumberUnitsCohomologyReductionKerAddEquiv H 1))

/-- The kernel equivalence sends a class to its infinitesimal frame class. -/
@[simp]
theorem LineBundleClass.dualNumberPullbackKerAddEquiv_apply
    (q : (pullbackHom i).ker.toAddSubgroup) :
    dualNumberPullbackKerAddEquiv H i hi hi' q = (infinitesimalH1 H q.val.toMul).toAdd := by
  let q' := AddEquiv.addSubgroupCongr (MonoidHom.coe_toAdditive_ker (pullbackHom i)).symm q
  rw [dualNumberPullbackKerAddEquiv, AddEquiv.trans_apply, AddEquiv.trans_apply,
    dualNumberUnitsCohomologyReductionKerAddEquiv_apply]
  let := isUniversalHomeomorphism_of_isPullback_dualNumber H
  have h : (dualNumberUnitsReductionKerAddEquiv H i hi hi' q').val =
      (pushforwardUnitsH1MulEquiv g q.val.toMul).toAdd := by
    rw [dualNumberUnitsReductionKerAddEquiv, AddEquiv.coe_kerEquivOfComp_apply]
    have hq : q'.val = q.val := AddEquiv.addSubgroupCongr_apply _ _
    rw [hq]
    -- The additive equivalence is the same function on the underlying classes.
    rfl
  rw [h, dualNumberUnitsCohomologyAddEquiv_pushforwardUnitsH1MulEquiv_snd]

/-- The line-bundle class associated to a cohomology class has that infinitesimal frame class. -/
@[simp]
theorem LineBundleClass.infinitesimalH1_dualNumberPullbackKerAddEquiv_symm_apply_val
    (c : (X.additiveStructureSheaf).H 1) :
    infinitesimalH1 H ((dualNumberPullbackKerAddEquiv H i hi hi').symm c).val.toMul =
      .ofAdd c := by
  apply Multiplicative.toAdd.injective
  rw [← dualNumberPullbackKerAddEquiv_apply H i hi hi', AddEquiv.apply_symm_apply, toAdd_ofAdd]

section TangentTest

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

private theorem ker_pullbackHom_tangentTestReduction :
    (LineBundleClass.pullbackHom
      ((Over.pullback f).map (tangentTestReduction R R)).left).toAdditive.ker =
    (LineBundleClass.pullbackHom (pullbackSection (tangentTest R R).hom f _
      (comp_tangentTestReduction_left_comp_hom f))).ker.toAddSubgroup := by
  rw [← MonoidHom.coe_toAdditive_ker]
  ext q
  simp only [AddMonoidHom.mem_ker]
  rw [pullback_tangentTestReduction_left]
  let s := pullbackSection (tangentTest R R).hom f _ (comp_tangentTestReduction_left_comp_hom f)
  -- Switch from the additive tag to the line-bundle multiplication for pullback composition.
  change (LineBundleClass.pullbackHom (_ ≫ _) q.toMul = 1) ↔
    (LineBundleClass.pullbackHom s q.toMul = 1)
  simp only [LineBundleClass.pullbackHom_apply]
  rw [← LineBundleClass.pullback_comp]
  let d := pullback.snd (Over.mk (𝟙 (Spec (.of R)))).hom f
  let : IsIso d := inferInstanceAs (IsIso (pullback.snd (𝟙 (Spec (.of R))) f))
  simpa only [LineBundleClass.pullbackEquiv_apply, asIso_hom] using
    (LineBundleClass.pullbackEquiv (asIso d)).map_eq_one_iff
      (x := LineBundleClass.pullback s q.toMul)

/-- The line-bundle classes trivial under tangent-test reduction identify with `H¹(X, 𝒪_X)`. -/
def lineBundleClassDualNumberRestrictionKerAddEquiv :
    (LineBundleClass.pullbackHom
      ((Over.pullback f).map (tangentTestReduction R R)).left).toAdditive.ker ≃+
      (X.additiveStructureSheaf).H 1 :=
  letI : X.Over (Spec (.of R)) := ⟨f⟩
  letI : (pullback (tangentTest R R).hom f).Over (Spec (.of R[ε])) :=
    ⟨pullback.fst (tangentTest R R).hom f⟩
  let s := pullbackSection (tangentTest R R).hom f _ (comp_tangentTestReduction_left_comp_hom f)
  (AddEquiv.addSubgroupCongr (ker_pullbackHom_tangentTestReduction f)).trans
    (LineBundleClass.dualNumberPullbackKerAddEquiv (R := R) (X := X)
      (Y := pullback (tangentTest R R).hom f) (isPullback_tangentTest f) s
      (pullbackSection_snd _ _ _ _) (tangentTestSection_fst f))

/-- A line-bundle class in the restriction kernel maps to its infinitesimal frame class. -/
@[simp↓]
theorem lineBundleClassDualNumberRestrictionKerAddEquiv_apply
    (a : (LineBundleClass.pullbackHom
      ((Over.pullback f).map (tangentTestReduction R R)).left).toAdditive.ker) :
    letI : X.Over (Spec (.of R)) := ⟨f⟩
    letI : (pullback (tangentTest R R).hom f).Over (Spec (.of R[ε])) :=
      ⟨pullback.fst (tangentTest R R).hom f⟩
    lineBundleClassDualNumberRestrictionKerAddEquiv f a =
      (LineBundleClass.infinitesimalH1 (R := R) (X := X)
        (Y := pullback (tangentTest R R).hom f) (isPullback_tangentTest f) a.val.toMul).toAdd := by
  let _ : X.Over (Spec (.of R)) := ⟨f⟩
  let _ : (pullback (tangentTest R R).hom f).Over (Spec (.of R[ε])) :=
    ⟨pullback.fst (tangentTest R R).hom f⟩
  let s := pullbackSection (tangentTest R R).hom f _ (comp_tangentTestReduction_left_comp_hom f)
  rw [lineBundleClassDualNumberRestrictionKerAddEquiv, AddEquiv.trans_apply]
  exact LineBundleClass.dualNumberPullbackKerAddEquiv_apply (R := R) (X := X)
    (Y := pullback (tangentTest R R).hom f) (isPullback_tangentTest f) s
    (pullbackSection_snd _ _ _ _) (tangentTestSection_fst f)
    ((AddEquiv.addSubgroupCongr (ker_pullbackHom_tangentTestReduction f)) a)

/-- The inverse comparison yields a line-bundle class with the prescribed frame class. -/
@[simp↓]
theorem infinitesimalH1_lineBundleClassDualNumberRestrictionKerAddEquiv_symm_apply_val
    (c : (X.additiveStructureSheaf).H 1) :
    letI : X.Over (Spec (.of R)) := ⟨f⟩
    letI : (pullback (tangentTest R R).hom f).Over (Spec (.of R[ε])) :=
      ⟨pullback.fst (tangentTest R R).hom f⟩
    LineBundleClass.infinitesimalH1 (R := R) (X := X) (Y := pullback (tangentTest R R).hom f)
        (isPullback_tangentTest f)
        ((lineBundleClassDualNumberRestrictionKerAddEquiv f).symm c).val.toMul = .ofAdd c := by
  apply Multiplicative.toAdd.injective
  rw [← lineBundleClassDualNumberRestrictionKerAddEquiv_apply f, AddEquiv.apply_symm_apply,
    toAdd_ofAdd]

end TangentTest

end TauCeti.AlgebraicGeometry
