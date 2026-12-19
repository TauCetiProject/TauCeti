/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
public import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.FunctorOfPoints.GeometricPoints
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.Effective
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.PicardFunctor.MultiplicativeAbel
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Surjectivity of the Abel maps

The Abel map from degree-`d` effective divisors to degree-`d` Picard classes is surjective
on geometric fibres of genus at most `d`. Riemann–Roch supplies an effective Cartier divisor
in the class of the line bundle representing a geometric Picard point.
For a family with a section, translating by the base-point divisor gives the same
surjectivity result for the normalized Abel–Jacobi map. When the degree-`d` divisor functor
and the target sheaf are represented, lifting geometric points gives surjectivity of the
corresponding morphism of schemes.

## References

* The Stacks Project, *Picard schemes of curves*, Tag 0BA0.
-/

public section

open CategoryTheory Limits Opposite
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]

section GeometricPoint

variable {K : Type u} [Field K] (g : Spec (.of K) ⟶ S)

private local instance fibreOver : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩

private local instance fibreProper : IsProper ((pullback g f) ↘ Spec (.of K)) :=
  inferInstanceAs (IsProper (pullback.fst g f))

private local instance fibreSmoothOfRelativeDimension :
    SmoothOfRelativeDimension 1 ((pullback g f) ↘ Spec (.of K)) :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst g f))

private local instance fibreSmooth : Smooth ((pullback g f) ↘ Spec (.of K)) :=
  SmoothOfRelativeDimension.smooth 1 ((pullback g f) ↘ Spec (.of K))

omit [IsProper f] in
private theorem isIntegral_fibre : IsIntegral (pullback g f) := by
  have := SmoothOfRelativeDimension.smooth 1 (pullback.fst g f)
  have := Smooth.geometricallyIntegral (pullback.fst g f)
  exact GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst g f)

private theorem exists_effective_cartier_representative_on_fibre
    [IsIntegral (pullback g f)] (L : InvertibleSheaf (pullback g f)) :
    letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
    (finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) : ℤ) ≤
        L.eulerDegree K →
    ∃ D : Scheme.CartierDivisor (pullback g f),
      D.IsEffective ∧ D.toLineBundleClass = LineBundleClass.mk L := by
  let Y := pullback g f
  intro hL
  have : GeometricallyConnected (Y ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyConnected (pullback.fst g f))
  have : GeometricallyIntegral (Y ↘ Spec (.of K)) :=
    Smooth.geometricallyIntegral (Y ↘ Spec (.of K))
  have : ∀ x : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (x : Y)) :=
    isDiscreteValuationRing_stalk_of_smooth K
  have := finiteDimensional_cohomology_one_trivial_of_smooth K Y
  exact L.exists_isEffective_cartierDivisor_of_genus_le_eulerDegree
    (coheight_le_of_relativeDimensionLE_of_field (d := 1) (Y ↘ Spec (.of K)))
    (Y.baseRingToGlobalSections_bijective_of_geometricallyIntegral K).surjective hL

private theorem exists_relative_divisor_of_effective_cartier [IsIntegral (pullback g f)] {d : ℕ}
    {D : Scheme.CartierDivisor (pullback g f)} (hD : D.IsEffective)
    (L : InvertibleSheaf (pullback g f)) (hclass : D.toLineBundleClass = LineBundleClass.mk L) :
    letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
    L.eulerDegree K = d →
    ∃ E : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op (Over.mk g)),
      ((abelMapOfDegreeToPicardDegreeFppf f d).app (op (Over.mk g)) (ULift.up E)).val =
        (relativePicardToFppfSheaf f).app (op (Over.mk g))
          (relativePicardAddPresheafMk f (op (Over.mk g)) (LineBundleClass.mk L)) := by
  let Y := pullback g f
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  intro hdega
  let I : {I : Y.IdealSheafData // I.IsEffectiveCartier} :=
    ⟨hD.idealSheaf, hD.isEffectiveCartier_idealSheaf⟩
  let E := (relativeEffectiveCartierFieldEquiv f g).symm I
  have hEI : E.val = I.val := relativeEffectiveCartierFieldEquiv_symm_apply_coe f g I
  have hinv : (LineBundleClass.mk I.property.toInvertibleSheaf)⁻¹ =
      LineBundleClass.mk L := by
    rw [LineBundleClass.mk_toInvertibleSheaf_congr I.property
      hD.isEffectiveCartier_idealSheaf rfl, hD.mk_idealSheaf_eq_inv, inv_inv, hclass]
  have hE : E ∈ (relativeEffectiveCartierDegreeSubfunctor f d).obj (op (Over.mk g)) := by
    apply (mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff f).mpr
    funext s
    have h := I.property.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth K I.val s
    rw [hinv, LineBundleClass.eulerDegree_mk, hdega] at h
    exact_mod_cast (hEI ▸ h.symm)
  refine ⟨⟨E, hE⟩, ?_⟩
  rw [abelMapOfDegreeToPicardDegreeFppf_app_val, abelMap_app_apply,
    relativePicardToFppfSheafOfMul_app_mk]
  have hclass' := congrArg (·⁻¹) (LineBundleClass.mk_toInvertibleSheaf_congr
    ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp E.property).isEffectiveCartier
    I.property hEI)
  exact congrArg (fun a ↦ (relativePicardToFppfSheaf f).app _
    (relativePicardAddPresheafMk f _ a)) (hclass'.trans hinv)

/-- Every geometric Picard class of degree `d` on a fibre of genus at most `d` is the class
of a relative effective Cartier divisor of degree `d` on that fibre. -/
theorem abelMapOfDegreeToPicardDegreeFppf_app_surjective_of_isAlgClosed [IsAlgClosed K]
    {d : ℕ}
    (hd : letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d) :
    Function.Surjective ((abelMapOfDegreeToPicardDegreeFppf f d).app (op (Over.mk g))) := by
  let Y := pullback g f
  have : IsIntegral (pullback g f) := isIntegral_fibre f g
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of K))
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (Y ↘ Spec (.of K))
  intro σ
  obtain ⟨a, ha⟩ := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed f g σ.val
  have hdega : LineBundleClass.eulerDegree K a = d :=
    (relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq
      f g a).mp (ha ▸ σ.property)
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.eulerDegree_mk] at hdega
  obtain ⟨D, hD, hclass⟩ := exists_effective_cartier_representative_on_fibre f g L
    (by rw [hdega]; exact_mod_cast hd)
  obtain ⟨E, hE⟩ := exists_relative_divisor_of_effective_cartier f g hD L hclass hdega
  exact ⟨ULift.up E, Subtype.ext (hE.trans ha)⟩

end GeometricPoint

section Normalized

variable {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

/-- The normalized Abel–Jacobi map on a geometric fibre is surjective in degrees at least
the genus of the fibre. -/
theorem abelJacobiMapOfDegreeToPicZeroFppf_app_surjective_of_isAlgClosed
    {K : Type u} [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S) {d : ℕ}
    (hd : letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d) :
    Function.Surjective ((abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op (Over.mk g))) := by
  let T := op (Over.mk g)
  let B : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T :=
    ⟨_, graphDivisor_basePoint_pow_mem_relativeEffectiveCartierDegreeSubfunctor_obj f hx₀ d T⟩
  let b := (abelMapOfDegreeToPicardDegreeFppf f d).app T (ULift.up B)
  let v : (relativePicardFppfSheaf f).obj.obj T := b.val
  let i := (relativePicardDegreeZeroFppfSheafι f).hom.app T
  intro σ
  have hσ : i σ ∈ (relativePicardDegreeFppfSubfunctor f 0).obj T := by
    rw [← relativePicardDegreeZeroFppfSheafIso_hom_app_val]
    exact ((relativePicardDegreeZeroFppfSheafIso f).hom.app T σ).property
  have hsum : i σ + v ∈ (relativePicardDegreeFppfSubfunctor f d).obj T := by
    simpa only [zero_add] using
      add_mem_relativePicardDegreeFppfSubfunctor_obj f hσ b.property
  obtain ⟨⟨D⟩, hD⟩ :=
    abelMapOfDegreeToPicardDegreeFppf_app_surjective_of_isAlgClosed f g hd ⟨_, hsum⟩
  refine ⟨ULift.up D, ?_⟩
  have hmono : Mono (relativePicardDegreeZeroFppfSheafι f).hom :=
    (sheafToPresheaf _ _).map_mono (relativePicardDegreeZeroFppfSheafι f)
  have : Mono i := (NatTrans.mono_iff_mono_app _).mp hmono T
  apply (AddCommGrpCat.mono_iff_injective i).mp inferInstance
  dsimp only [i]
  rw [relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app, hD]
  exact add_sub_cancel_right _ _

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
    abelJacobiMapOfDegreeToPicZeroFppf_app_surjective_of_isAlgClosed f hx₀ g (hd K g)

end DegreeZero

end Represented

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
      (relativeEffectiveCartierDegreeRepresentableBy (C ↘ Spec (.of k)) d) rP).left := by
  have := GeometricallyConnected.connectedSpace_of_subsingleton (f := C ↘ Spec (.of k))
  exact abelMorphismOfDegree_surjective _ (relativeEffectiveCartierDegreeRepresentableBy _ d) rP
    fun K _ _ g ↦
    (finrank_cohomology_one_trivial_pullback_of_smooth k K g).le.trans hd

/-- Over a field, the represented normalized Abel–Jacobi morphism is surjective in degrees
at least the genus of the curve. -/
theorem abelJacobiMorphismOfDegree_surjective_of_field
    {x₀ : Spec (.of k) ⟶ C} (hx₀ : x₀ ≫ C ↘ Spec (.of k) = 𝟙 _)
    (rP : ((relativePicardDegreeZeroFppfSheaf (C ↘ Spec (.of k))).obj ⋙
      forget AddCommGrpCat).RepresentableBy P)
    (hd : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) ≤ d) :
    Surjective (abelJacobiMorphismOfDegree (C ↘ Spec (.of k)) hx₀ rP
      (relativeEffectiveCartierDegreeRepresentableBy (C ↘ Spec (.of k)) d)).left := by
  have := GeometricallyConnected.connectedSpace_of_subsingleton (f := C ↘ Spec (.of k))
  exact abelJacobiMorphismOfDegree_surjective _
    (relativeEffectiveCartierDegreeRepresentableBy _ d) hx₀ rP fun K _ _ g ↦
    (finrank_cohomology_one_trivial_pullback_of_smooth k K g).le.trans hd

end FieldBase

end

end TauCeti.AlgebraicGeometry
