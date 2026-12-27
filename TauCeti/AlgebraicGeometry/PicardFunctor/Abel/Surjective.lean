/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Sum
public import TauCeti.AlgebraicGeometry.Hilbert.Curve.RelativeDivisor
import TauCeti.AlgebraicGeometry.BaseChangeSection
import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.FunctorOfPoints.GeometricPoints
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.LineBundle.Effective
import TauCeti.AlgebraicGeometry.Pullback.FieldValued

/-!
# Surjectivity of the Abel maps

Let `f : X ⟶ S` be a smooth proper family of geometrically connected curves. On a geometric
fibre of genus at most `d`, the Abel map from degree-`d` effective Cartier divisors to
degree-`d` Picard classes is surjective. Riemann–Roch supplies an effective Cartier divisor
in the class of the line bundle representing a geometric Picard point.

The normalized Abel–Jacobi map additionally requires a section of `f`. It subtracts the class
of `d` copies of the section divisor. The section ensures that each Picard point comes from
a line bundle, so the normalized map from effective Cartier divisors is surjective on any
field-valued fibre of genus at most `d`. If the genus bound holds on every geometric fibre,
geometric point lifting gives surjectivity of the represented morphisms. The ordered
Abel–Jacobi morphism also uses the section and only needs the Picard representative: on
geometric fibres, the effective Cartier divisor factors into graph divisors.

In every degree, the image of the Abel map on a field-valued fibre consists of the classes of line
bundles with a nonzero global section, among the classes of line bundles
(`mem_range_abelMapOfDegreeToPicardDegreeFppf_app_iff`).

## References

* The Stacks Project, *Picard schemes of curves*, Tag 0BA0.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]

section GeometricPoint

open scoped PullbackFirstProjection FieldValuedPullback

variable {K : Type u} [Field K] (g : Spec (.of K) ⟶ S)

private local instance fibreSmooth : Smooth ((pullback g f) ↘ Spec (.of K)) :=
  SmoothOfRelativeDimension.smooth 1 ((pullback g f) ↘ Spec (.of K))

private theorem exists_relative_divisor_of_effective_cartier [IsIntegral (pullback g f)] {d : ℕ}
    {I : (pullback g f).IdealSheafData} (hI : I.IsEffectiveCartier)
    (L : InvertibleSheaf (pullback g f))
    (hclass : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹) :
    letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
    L.eulerDegree K = d →
    ∃ E : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op (Over.mk g)),
      ((abelMapOfDegreeToPicardDegreeFppf f d).app (op (Over.mk g)) (ULift.up E)).val =
        (relativePicardToFppfSheaf f).app (op (Over.mk g))
          (relativePicardAddPresheafMk f (op (Over.mk g)) (LineBundleClass.mk L)) := by
  let Y := pullback g f
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  intro hdega
  let E := (relativeEffectiveCartierFieldEquiv f g).symm ⟨I, hI⟩
  have hEI : E.val = I := relativeEffectiveCartierFieldEquiv_symm_apply_coe f g ⟨I, hI⟩
  have hinv : (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = LineBundleClass.mk L := by
    rw [hclass, inv_inv]
  have hE : E ∈ (relativeEffectiveCartierDegreeSubfunctor f d).obj (op (Over.mk g)) := by
    apply (mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff f).mpr
    funext s
    have h := hI.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth K I s
    rw [hinv, LineBundleClass.eulerDegree_mk, hdega] at h
    exact_mod_cast (hEI ▸ h.symm)
  refine ⟨⟨E, hE⟩, ?_⟩
  rw [abelMapOfDegreeToPicardDegreeFppf_app_val, abelMap_app_apply,
    relativePicardToFppfSheafOfMul_app_mk]
  have hclass' := congrArg (·⁻¹) (LineBundleClass.mk_toInvertibleSheaf_congr
    ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp E.property).isEffectiveCartier
    hI hEI)
  exact congrArg (fun a ↦ (relativePicardToFppfSheaf f).app _
    (relativePicardAddPresheafMk f _ a)) (hclass'.trans hinv)

/-- **The image of the Abel map on a field-valued fibre.** A section of `Picᵈ_{X/S}` over
`g : Spec K ⟶ S` which is the class of a line bundle `L` on the fibre is the class of a relative
effective Cartier divisor of degree `d` exactly when `L` has a nonzero global section. -/
theorem mem_range_abelMapOfDegreeToPicardDegreeFppf_app_iff {d : ℕ}
    {σ : (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj (op (Over.mk g))}
    {L : InvertibleSheaf (pullback g f)}
    (hL : (relativePicardToFppfSheaf f).app (op (Over.mk g))
      (relativePicardAddPresheafMk f (op (Over.mk g)) (LineBundleClass.mk L)) = σ.val) :
    σ ∈ Set.range ((abelMapOfDegreeToPicardDegreeFppf f d).app (op (Over.mk g))) ↔
      Nontrivial Γ(L.obj, ⊤) := by
  have : IsIntegral (pullback g f) := GeometricallyIntegral.isIntegral_pullback f g
  rw [nontrivial_iff_exists_ne 0]
  constructor
  · rintro ⟨⟨E⟩, rfl⟩
    have hE := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
      E.val.property).isEffectiveCartier
    rw [abelMapOfDegreeToPicardDegreeFppf_app_val, abelMap_app_apply,
      relativePicardToFppfSheafOfMul_app_mk] at hL
    -- Line bundles on `Spec K` are trivial, so the quotient by `Pic(Spec K)` is injective.
    obtain ⟨c, hc⟩ := QuotientGroup.eq.mp ((relativePicardAddPresheafMk_eq_iff f _ _ _).mp
      (relativePicardToFppfSheaf_app_injective f g hL))
    rw [Subsingleton.elim (α := LineBundleClass (Spec (.of K))) c 1, map_one] at hc
    obtain ⟨s, hs, -⟩ := (L.exists_ne_zero_zeroIdealSheaf_eq_iff _).mpr
      ⟨hE, by rw [inv_mul_eq_one.mp hc.symm, inv_inv]⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    have hdeg : L.eulerDegree K = d := by
      rw [← LineBundleClass.eulerDegree_mk]
      exact (relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq
        f g _).mp (hL ▸ σ.property)
    obtain ⟨E, hE⟩ := exists_relative_divisor_of_effective_cartier f g
      (L.isEffectiveCartier_zeroIdealSheaf hs) L (L.mk_toInvertibleSheaf_zeroIdealSheaf hs) hdeg
    exact ⟨ULift.up E, Subtype.ext (hE.trans hL)⟩

/-- If every fppf Picard class of degree `d` on a field-valued fibre comes from a line bundle,
then every such class is represented by a relative effective Cartier divisor when `d` is
at least the genus of the fibre. -/
theorem abelMapOfDegreeToPicardDegreeFppf_app_surjective_of_sheafification {d : ℕ}
    (hsurj : ∀ σ : (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj (op (Over.mk g)),
      ∃ c, (relativePicardToFppfSheaf f).app (op (Over.mk g)) c = σ.val)
    (hd : letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d) :
    Function.Surjective ((abelMapOfDegreeToPicardDegreeFppf f d).app (op (Over.mk g))) := by
  let Y := pullback g f
  have : GeometricallyConnected (Y ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyConnected (pullback.fst g f))
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_pullback f g
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of K))
  intro σ
  obtain ⟨c, hc⟩ := hsurj σ
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f _ c
  -- Use the degree comparison's first projection over `g` at the wrapped presheaf point.
  have hdega :
      letI : (pullback (unop (op (Over.mk g))).hom f).Over (Spec (.of K)) :=
        PullbackFirstProjection.over g f
      LineBundleClass.eulerDegree K a = d :=
    (relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq
      f g a).mp (hc ▸ σ.property)
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.eulerDegree_mk] at hdega
  obtain ⟨D, hD, hclass⟩ := L.exists_isEffective_cartierDivisor_of_genus_le_eulerDegree_of_smooth
    (k := K) (X := Y) (by rw [hdega]; exact_mod_cast hd)
  obtain ⟨E, hE⟩ := exists_relative_divisor_of_effective_cartier f g
    hD.isEffectiveCartier_idealSheaf L (hclass ▸ hD.mk_idealSheaf_eq_inv) hdega
  exact ⟨ULift.up E, Subtype.ext (hE.trans hc)⟩

/-- Every geometric Picard class of degree `d` on a fibre of genus at most `d` is the class
of a relative effective Cartier divisor of degree `d` on that fibre. -/
theorem abelMapOfDegreeToPicardDegreeFppf_app_surjective_of_isAlgClosed [IsAlgClosed K] {d : ℕ}
    (hd : letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d) :
    Function.Surjective ((abelMapOfDegreeToPicardDegreeFppf f d).app (op (Over.mk g))) :=
  abelMapOfDegreeToPicardDegreeFppf_app_surjective_of_sheafification f g
    (fun σ ↦ (relativePicardToFppfSheaf_app_bijective_of_isAlgClosed f g).surjective σ.val) hd

end GeometricPoint

section Normalized

variable {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

/-- On a field-valued fibre of a family with a section, the normalized Abel–Jacobi map from
effective divisors is surjective in degrees at least the genus of the fibre. -/
theorem abelJacobiMapOfDegreeToPicZeroFppf_app_surjective
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S) {d : ℕ}
    (hd : letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d) :
    Function.Surjective ((abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op (Over.mk g))) := by
  have := GeometricallyIntegral.isIntegral_pullback f g
  have hsurj := (relativePicardToFppfSheaf_app_bijective_of_section f g
    (baseChangeSection f x₀ hx₀ (Over.mk g))
    (baseChangeSection_fst f x₀ hx₀ (Over.mk g))).surjective
  let T := op (Over.mk g)
  let B : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T :=
    ⟨_, graphDivisor_basePoint_pow_mem_relativeEffectiveCartierDegreeSubfunctor_obj f hx₀ d T⟩
  let b := (abelMapOfDegreeToPicardDegreeFppf f d).app T (ULift.up B)
  intro σ
  let a := relativePicardDegreeTranslateEquiv f 0 d (zero_add _) b
    ((relativePicardDegreeZeroFppfSheafIso f).hom.app T σ)
  obtain ⟨⟨D⟩, hD⟩ :=
    abelMapOfDegreeToPicardDegreeFppf_app_surjective_of_sheafification f g
      (fun σ ↦ hsurj σ.val) hd a
  exact ⟨ULift.up D, abelJacobiMapOfDegreeToPicZeroFppf_app_eq_of_translate f hx₀ D σ hD⟩

end Normalized

section Represented

variable {d : ℕ} {D P : Over S}
  (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)

section Component

variable
  (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P)

/-- The represented degree-`d` Abel morphism is surjective if the degree is at least the genus
on every geometric fibre. -/
theorem abelMorphismOfDegree_surjective
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d) :
    Surjective (abelMorphismOfDegree f rD rP).left :=
  (Functor.representableByUliftFunctorEquiv.symm rD).surjective_of_homEquiv_comp rP
    (abelMapOfDegreeToPicardDegreeFppf f d) _ (homEquiv_comp_abelMorphismOfDegree f rD rP)
    fun K _ _ g ↦
    abelMapOfDegreeToPicardDegreeFppf_app_surjective_of_isAlgClosed f g (hd K g)

end Component

section DegreeZero

variable {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)
  (rP : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy P)

/-- The represented normalized degree-`d` Abel–Jacobi morphism is surjective if the degree
is at least the genus on every geometric fibre. -/
theorem abelJacobiMorphismOfDegree_surjective
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d) :
    Surjective (abelJacobiMorphismOfDegree f hx₀ rP rD).left :=
  (Functor.representableByUliftFunctorEquiv.symm rD).surjective_of_homEquiv_comp rP
    (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d) _
    (homEquiv_comp_abelJacobiMorphismOfDegree f hx₀ rP rD) fun K _ _ g ↦
    abelJacobiMapOfDegreeToPicZeroFppf_app_surjective f hx₀ g (hd K g)

end DegreeZero

end Represented

section Ordered

variable {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)
  {J : Over S}
  (rJ : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)
  (d : ℕ)
  (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
    letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
    finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d)

include hd in
/-- The ordered Abel–Jacobi morphism from the tensor power is surjective when the degree is
at least the genus on every geometric fibre. -/
theorem lift_π_comp_orderedAbelJacobi_surjective :
    Surjective (Pi.lift (tensorPow.π (Over.mk f) d) ≫ orderedAbelJacobi f hx₀ rJ d).left := by
  apply Scheme.Hom.surjective_of_geometricPoint_lifts
  intro K _ _ p
  let g := p ≫ J.hom
  let q : Over.mk g ⟶ J := Over.homMk p rfl
  obtain ⟨⟨D⟩, hD⟩ := abelJacobiMapOfDegreeToPicZeroFppf_app_surjective f hx₀ g
    (hd K g) (rJ.homEquiv q)
  obtain ⟨x, hx⟩ := exists_prod_graphDivisor_eq f g D
  refine ⟨(tensorPow.lift d x).left, ?_⟩
  have h : tensorPow.lift d x ≫ Pi.lift (tensorPow.π (Over.mk f) d) = Pi.lift x := by
    ext i
    simp
  have hq : tensorPow.lift d x ≫
      (Pi.lift (tensorPow.π (Over.mk f) d) ≫ orderedAbelJacobi f hx₀ rJ d) = q := by
    apply rJ.homEquiv.injective
    rw [← Category.assoc, h, homEquiv_lift_comp_orderedAbelJacobi_eq_app_prod_graphDivisor]
    exact (congrArg ((abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op (Over.mk g)))
      (congrArg ULift.up (Subtype.ext hx))).trans hD
  exact congrArg (fun z : Over.mk g ⟶ J ↦ z.left) hq

include hd in
/-- The ordered Abel–Jacobi morphism is surjective when the degree is at least the genus
on every geometric fibre. -/
theorem orderedAbelJacobi_surjective : Surjective (orderedAbelJacobi f hx₀ rJ d).left := by
  have := lift_π_comp_orderedAbelJacobi_surjective f hx₀ rJ d hd
  exact Surjective.of_comp (Pi.lift (tensorPow.π (Over.mk f) d)).left _

end Ordered

section FieldBase

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))]
  {d : ℕ} {P : Over (Spec (.of k))}

/-- Over a field, the represented Abel morphism is surjective in degrees at least the genus
of the curve. -/
theorem abelMorphismOfDegree_surjective_of_field
    (rP : (relativePicardDegreeFppfSubfunctor (C ↘ Spec (.of k)) d).toFunctor.RepresentableBy P)
    (hd : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) ≤ d) :
    Surjective (abelMorphismOfDegree (C ↘ Spec (.of k))
      (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert (C ↘ Spec (.of k)) d)
      rP).left := by
  have := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  exact abelMorphismOfDegree_surjective _
    (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert _ d) rP
    fun K _ _ g ↦
    (finrank_cohomology_trivial_pullback k K g 1).le.trans hd

/-- Over a field, the represented normalized Abel–Jacobi morphism is surjective in degrees
at least the genus of the curve. -/
theorem abelJacobiMorphismOfDegree_surjective_of_field
    {x₀ : Spec (.of k) ⟶ C} (hx₀ : x₀ ≫ C ↘ Spec (.of k) = 𝟙 _)
    (rP : ((relativePicardDegreeZeroFppfSheaf (C ↘ Spec (.of k))).obj ⋙
      forget AddCommGrpCat).RepresentableBy P)
    (hd : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) ≤ d) :
    Surjective (abelJacobiMorphismOfDegree (C ↘ Spec (.of k)) hx₀ rP
      (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert
        (C ↘ Spec (.of k)) d)).left := by
  have := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  exact abelJacobiMorphismOfDegree_surjective _
    (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert _ d) hx₀ rP fun K _ _ g ↦
    (finrank_cohomology_trivial_pullback k K g 1).le.trans hd

/-- The represented ordered Abel–Jacobi morphism of a pointed smooth proper geometrically
connected curve over a field is surjective in degrees at least the genus. -/
theorem orderedAbelJacobi_surjective_of_field
    {x₀ : Spec (.of k) ⟶ C} (hx₀ : x₀ ≫ C ↘ Spec (.of k) = 𝟙 _)
    (rP : ((relativePicardDegreeZeroFppfSheaf (C ↘ Spec (.of k))).obj ⋙
      forget AddCommGrpCat).RepresentableBy P)
    (hd : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) ≤ d) :
    Surjective (orderedAbelJacobi (C ↘ Spec (.of k)) hx₀ rP d).left := by
  have := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  exact orderedAbelJacobi_surjective _ hx₀
    rP d fun K _ _ g ↦ (finrank_cohomology_trivial_pullback k K g 1).le.trans hd

end FieldBase

end

end TauCeti.AlgebraicGeometry
