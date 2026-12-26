/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Fppf.Basic
public import TauCeti.AlgebraicGeometry.Pullback.FieldValued
import TauCeti.AlgebraicGeometry.Curves.Degree.RationalPoint
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Finite
import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Component
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
import TauCeti.AlgebraicGeometry.RationalPoint.IdealSheaf

/-!
# Field-valued points of the genus-one Abel–Jacobi map

A line bundle of degree one on a smooth proper geometrically connected curve of genus at most
one has a nonzero section. Its effective zero divisor has degree one, so it is a rational point.
Twisting a degree-zero class by the marked point thus gives a preimage under the Abel–Jacobi
map on field-valued points. In genus one, positive-genus point separation gives uniqueness.

## References

* J. S. Milne, *Jacobian Varieties*, Section 2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open Module (finrank)
open scoped TauCeti.AlgebraicGeometry.PullbackFirstProjection
  TauCeti.AlgebraicGeometry.FieldValuedPullback

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open InvertibleSheaf (trivial)

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)
  {K : Type u} [Field K] (ξ : Spec (.of K) ⟶ S)

private theorem exists_abelJacobiMap_app_eq_mk_of_eulerDegree_eq_zero
    (hg : finrank K (Scheme.Modules.Cohomology (trivial (pullback ξ f)).obj 1) ≤ 1)
    (a : LineBundleClass (pullback ξ f))
    (ha : LineBundleClass.eulerDegree K a = 0) :
    ∃ x : Over.mk ξ ⟶ Over.mk f,
      (abelJacobiMap f hx₀).app (op (Over.mk ξ)) (ULift.up x) = QuotientGroup.mk a := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : ConnectedSpace ↥(pullback ξ f) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.fst ξ f)
  have : GeometricallyConnected (pullback ξ f ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyConnected (pullback.fst ξ f))
  let b := basePoint hx₀ (Over.mk ξ)
  let q : Spec (.of K) ⟶ pullback ξ f := graphSection b
  have hq : q ≫ pullback.fst ξ f = 𝟙 _ := graphSection_fst b
  let hB := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    q hq).isEffectiveCartier
  let B : LineBundleClass (pullback ξ f) := (LineBundleClass.mk hB.toInvertibleSheaf)⁻¹
  have hBdeg : LineBundleClass.eulerDegree K B = 1 := by
    dsimp only [B]
    rw [LineBundleClass.inv_mk, LineBundleClass.eulerDegree_mk]
    exact Scheme.Hom.eulerDegree_dual_ker_of_smooth q hq
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (a * B)
  have hd : L.eulerDegree K = 1 := by
    rw [← LineBundleClass.eulerDegree_mk, hL, LineBundleClass.eulerDegree_mul_of_smooth,
      ha, hBdeg, zero_add]
  obtain ⟨p, hp, hclass⟩ := L.exists_point_of_eulerDegree_eq_one hg hd
  obtain ⟨x, hx⟩ := exists_graphSection_eq_of_comp_fst_eq_id (T := Over.mk ξ) p hp
  subst p
  have hclass' : (LineBundleClass.mk
      (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
        (graphSection x) (graphSection_fst x)).isEffectiveCartier.toInvertibleSheaf)⁻¹ =
      a * B := hclass.trans hL
  refine ⟨x, ?_⟩
  rw [abelJacobiMap_app_apply, abelMap_app_graphDivisor, abelMap_app_graphDivisor,
    graphDivisorIdealClass_def, graphDivisorIdealClass_def, hclass']
  let N := (LineBundleClass.pullbackHom (pullback.fst ξ f)).range
  exact ((map_div (QuotientGroup.mk' N) (a * B) B).symm).trans
    (congrArg (QuotientGroup.mk' N) (mul_div_cancel_right a B))

/-- On field-valued points, the Abel–Jacobi map to the fppf sheaf of degree-zero Picard
classes is surjective when the base-changed curve has genus at most one. -/
theorem abelJacobiMapToPicZeroFppf_app_surjective_of_genus_le_one
    (hg : finrank K (Scheme.Modules.Cohomology (trivial (pullback ξ f)).obj 1) ≤ 1) :
    Function.Surjective ((abelJacobiMapToPicZeroFppf f hx₀).app (op (Over.mk ξ))) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsIntegral (pullback ξ f) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst ξ f)
  let T := op (Over.mk ξ)
  let b := basePoint hx₀ T.unop
  let i := (relativePicardDegreeZeroFppfSheafι f).hom.app T
  intro y
  have hmem : i y ∈ (relativePicardDegreeFppfSubfunctor f 0).obj T := by
    rw [← range_relativePicardDegreeZeroFppfSheafι f]
    exact ⟨y, rfl⟩
  obtain ⟨z, hz⟩ := (relativePicardToFppfSheaf_app_bijective_of_section f ξ
    (graphSection b) (graphSection_fst b)).surjective (i y)
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f T z
  rw [← hz] at hmem
  have hdeg :=
    relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq
      f ξ (d := 0) a
  have ha := hdeg.mp hmem
  obtain ⟨x, hx⟩ := exists_abelJacobiMap_app_eq_mk_of_eulerDegree_eq_zero f hx₀ ξ hg a ha
  refine ⟨ULift.up x, (AddCommGrpCat.mono_iff_injective i).mp inferInstance ?_⟩
  rw [abelJacobiMapToPicZeroFppf_app_apply,
    relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf f]
  refine (congrArg _ (relativePicardDegreeZeroAddPresheafι_app_addEquiv_ofMul f _ a ?_)).trans hz
  rw [relativePicardDegreeZeroFunctorι_app_mk, abelJacobiMapToPicZero_app_apply_val]
  exact hx

/-- On a field-valued fibre of genus one, every degree-zero Picard class comes from a unique
point via the Abel–Jacobi map. -/
theorem abelJacobiMapToPicZeroFppf_app_bijective_of_genus_eq_one
    (hg : finrank K (Scheme.Modules.Cohomology (trivial (pullback ξ f)).obj 1) = 1) :
    Function.Bijective ((abelJacobiMapToPicZeroFppf f hx₀).app (op (Over.mk ξ))) := by
  exact ⟨abelJacobiMapToPicZeroFppf_app_injective f hx₀ ξ
    (Module.nontrivial_of_finrank_eq_succ hg),
    abelJacobiMapToPicZeroFppf_app_surjective_of_genus_le_one f hx₀ ξ hg.le⟩

end TauCeti.AlgebraicGeometry
