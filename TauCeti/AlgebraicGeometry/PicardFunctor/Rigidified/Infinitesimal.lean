/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Zariski.DualNumber
public import TauCeti.AlgebraicGeometry.PicardFunctor.Restriction
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf

/-!
# Infinitesimal points of the relative Picard sheaf

When `Spec R[ε]` has trivial Picard group, rigidified descent identifies the kernel of
restriction of fppf Picard points from `Spec R[ε]` to `Spec R` with first cohomology of the
additive structure sheaf. Triviality of the Picard group of `Spec R` follows by pulling back
along the zero section. The comparison sends a represented point to the infinitesimal frame
class of its line bundle.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite
open TrivSqZeroExt DualNumber

namespace TauCeti.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

section

variable [Subsingleton (LineBundleClass (tangentTest R R).left)]

private theorem subsingleton_lineBundleClass_of_tangentTest :
    Subsingleton (LineBundleClass (Over.mk (𝟙 (Spec (.of R)))).left) := by
  let p := (tangentTest R R).hom
  let s := (tangentTestReduction R R).left
  have hs : s ≫ p = 𝟙 _ := Over.w (tangentTestReduction R R)
  refine ⟨fun a b ↦ ?_⟩
  rw [← LineBundleClass.pullback_pullback_of_comp_eq_id hs a,
    ← LineBundleClass.pullback_pullback_of_comp_eq_id hs b,
    Subsingleton.elim (LineBundleClass.pullback p a) (LineBundleClass.pullback p b)]

/-- Under rigidified descent, the kernel of reduction of dual-number Picard points
identifies with `H¹(X, 𝒪_X)`. -/
def relativePicardFppfDualNumberRestrictionKerAddEquiv
    (x₀ : Spec (.of R) ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 _)
    (hRigid : HasTrivialRigidifiedAutomorphisms f x₀ hx₀) :
    ((relativePicardFppfSheaf f).obj.map (tangentTestReduction R R).op).hom.ker ≃+
      (X.additiveStructureSheaf).H 1 :=
  letI := subsingleton_lineBundleClass_of_tangentTest (R := R)
  let h :=
    relativePicardToFppfSheaf_app_bijective_of_hasTrivialRigidifiedAutomorphisms f x₀ hx₀ hRigid
  (lineBundleClassPicardFppfRestrictionKerAddEquiv f
    (tangentTestReduction R R) (h _) (h _)).symm.trans
    (lineBundleClassDualNumberRestrictionKerAddEquiv f)

/-- The tangent equivalence sends a represented Picard class to the infinitesimal
frame class of its line-bundle representative. -/
theorem relativePicardFppfDualNumberRestrictionKerAddEquiv_apply_of_represented
    (x₀ : Spec (.of R) ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 _)
    (hRigid : HasTrivialRigidifiedAutomorphisms f x₀ hx₀)
    (a : ((relativePicardFppfSheaf f).obj.map (tangentTestReduction R R).op).hom.ker)
    (q : LineBundleClass (pullback (tangentTest R R).hom f))
    (hq : (relativePicardToFppfSheaf f).app (op (tangentTest R R))
      (relativePicardAddPresheafMk f (op (tangentTest R R)) q) = a.val) :
    letI : X.Over (Spec (.of R)) := ⟨f⟩
    letI : (pullback (tangentTest R R).hom f).Over (Spec (.of R[ε])) :=
      ⟨pullback.fst (tangentTest R R).hom f⟩
    relativePicardFppfDualNumberRestrictionKerAddEquiv f x₀ hx₀ hRigid a =
      (LineBundleClass.infinitesimalH1 (R := R) (X := X)
        (Y := pullback (tangentTest R R).hom f) (isPullback_tangentTest f) q).toAdd := by
  let := subsingleton_lineBundleClass_of_tangentTest (R := R)
  let h :=
    relativePicardToFppfSheaf_app_bijective_of_hasTrivialRigidifiedAutomorphisms f x₀ hx₀ hRigid
  let e := lineBundleClassPicardFppfRestrictionKerAddEquiv f (tangentTestReduction R R) (h _) (h _)
  have hq' : (e.symm a).val.toMul = q := by
    dsimp only [e]
    rw [lineBundleClassPicardFppfRestrictionKerAddEquiv_symm_apply_val, ← hq,
      lineBundleClassPicardFppfAddEquivOfBijective_symm_apply_toFppfSheaf_mk]
    exact toMul_ofMul q
  rw [relativePicardFppfDualNumberRestrictionKerAddEquiv, AddEquiv.trans_apply]
  simpa only [hq'] using lineBundleClassDualNumberRestrictionKerAddEquiv_apply f (e.symm a)

/-- The inverse tangent comparison gives the section represented by the inverse image
under the line-bundle kernel equivalence. -/
@[simp↓]
theorem relativePicardFppfDualNumberRestrictionKerAddEquiv_symm_apply_val
    (x₀ : Spec (.of R) ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 _)
    (hRigid : HasTrivialRigidifiedAutomorphisms f x₀ hx₀)
    (c : (X.additiveStructureSheaf).H 1) :
    ((relativePicardFppfDualNumberRestrictionKerAddEquiv f x₀ hx₀ hRigid).symm c).val =
      (relativePicardToFppfSheaf f).app (op (tangentTest R R))
        (relativePicardAddPresheafMk f (op (tangentTest R R))
          ((lineBundleClassDualNumberRestrictionKerAddEquiv f).symm c).val.toMul) := by
  simp only [relativePicardFppfDualNumberRestrictionKerAddEquiv, AddEquiv.symm_trans_apply,
    AddEquiv.symm_symm, lineBundleClassPicardFppfRestrictionKerAddEquiv_apply_val,
    lineBundleClassPicardFppfAddEquivOfBijective_apply]

end

end TauCeti.AlgebraicGeometry
