/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ProjectiveLine
public import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints

/-!
# Distinguishing the twists on the projective line

The integer-indexed coproduct of the base maps to the relative Picard fppf sheaf of the
projective line, using the twisting sheaf of the corresponding index on each summand.
This map is injective on all test schemes because the twists have distinct degrees over
every residue field.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

noncomputable section

variable (k : Type u) [Field k]

local notation "π" => (projectiveLine k ↘ Spec (CommRingCat.of k))

private theorem twistingSheafClass_fieldValued_injective {K : Type u} [Field K]
    (g : Spec (.of K) ⟶ Spec (.of k)) :
    Function.Injective (fun n : ℤ ↦ (relativePicardToFppfSheaf π).app (op (Over.mk g))
      (relativePicardAddPresheafMk π _
        (LineBundleClass.pullback (pullback.snd _ _) (twistingSheafClass k n)))) := by
  let _ : Algebra k K := (Spec.preimage g).hom.toAlgebra
  have hg : Spec.map (CommRingCat.ofHom (algebraMap k K)) = g := Spec.map_preimage g
  have H : IsPullback (projectiveLine K ↘ Spec (.of K)) (baseChangeProjection k K) g π :=
    hg ▸ (isPullback_baseChangeProjection k K).flip
  have : IsIntegral (pullback g π) := IsIntegral.of_isIso H.isoPullback.hom
  have : Subsingleton (LineBundleClass (op (Over.mk g)).unop.left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of K))))
  intro m n h
  let a (i : ℤ) := LineBundleClass.pullback (pullback.snd g π) (twistingSheafClass k i)
  have hp := relativePicardToFppfSheaf_app_injective π g h
  have hq := (relativePicardAddPresheafMk_eq_iff π (op (Over.mk g)) (a m) (a n)).mp hp
  have ha : a m = a n :=
    (relativePicardPresheafObjMulEquiv_mk π (op (Over.mk g)) (a m)).symm.trans
      ((congrArg (relativePicardPresheafObjMulEquiv π (op (Over.mk g))) hq).trans
        (relativePicardPresheafObjMulEquiv_mk π (op (Over.mk g)) (a n)))
  have ht (i : ℤ) :
      LineBundleClass.pullback H.isoPullback.hom (a i) = twistingSheafClass K i := by
    -- Expand the representative so that the two pullbacks can be composed.
    change LineBundleClass.pullback H.isoPullback.hom
      (LineBundleClass.pullback (pullback.snd g π) (twistingSheafClass k i)) = _
    rw [LineBundleClass.pullback_comp, H.isoPullback_hom_snd]
    exact pullback_twistingSheafClass_baseChangeProjection k K i
  have hc := (ht m).symm.trans ((congrArg (LineBundleClass.pullback H.isoPullback.hom) ha).trans
    (ht n))
  simpa only [twistingSheafClass, LineBundleClass.eulerDegree_mk, eulerDegree_twistingSheaf] using
    congrArg (LineBundleClass.eulerDegree K) hc

/-- The projective-line Picard map from the degree coproduct is injective on each test scheme. -/
theorem relativePicardCoproductMap_app_injective (T : Over (Spec (.of k))) :
    Function.Injective ((relativePicardCoproductMap k).app (op T)) := by
  rw [relativePicardCoproductMap_eq_picardClassCoproductMap]
  exact picardClassCoproductMap_app_injective π (twistingSheafClass k)
    (fun _ _ g ↦ twistingSheafClass_fieldValued_injective k g) T

end

end TauCeti.AlgebraicGeometry.projectiveLine
