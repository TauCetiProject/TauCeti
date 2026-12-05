/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Fppf
public import TauCeti.AlgebraicGeometry.PicardFunctor.DegreeComponent
import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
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

universe u v

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]

section GeometricPoint

variable {K : Type u} [Field K] (g : Spec (.of K) ⟶ S)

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
  let _ : Y.Over (Spec (.of K)) := ⟨pullback.fst g f⟩
  intro hL
  have : IsProper (Y ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.fst g f))
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst g f))
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of K))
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
  let _ : Y.Over (Spec (.of K)) := ⟨pullback.fst g f⟩
  have : IsProper (Y ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.fst g f))
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst g f))
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of K))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  intro hdega
  let I : Y.IdealSheafData := hD.idealSheaf
  have hI : I.IsRelativeEffectiveCartier (pullback.fst g f) :=
    (Scheme.IdealSheafData.isRelativeEffectiveCartier_iff_isEffectiveCartier _ _).mpr
      hD.isEffectiveCartier_idealSheaf
  let E : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (op (Over.mk g)) :=
    ⟨I, (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mpr hI⟩
  have hinv : (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹ =
      LineBundleClass.mk L := by
    -- Use the same Cartier ideal with the effectivity proof supplied by the relative divisor.
    rw [show LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf = _ from
      hD.mk_idealSheaf_eq_inv, inv_inv, hclass]
  have hE : E ∈ (relativeEffectiveCartierDegreeSubfunctor f d).obj (op (Over.mk g)) := by
    apply (mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff f).mpr
    funext s
    have h := hI.isEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth K I s
    rw [hinv, LineBundleClass.eulerDegree_mk, hdega] at h
    exact_mod_cast h.symm
  refine ⟨⟨E, hE⟩, ?_⟩
  rw [abelMapOfDegreeToPicardDegreeFppf_app_val, abelMap_app_apply,
    relativePicardToFppfSheafOfMul_app_mk, hinv]

/-- Every geometric Picard class of degree `d` on a fibre of genus at most `d` is the class
of a relative effective Cartier divisor of degree `d` on that fibre. -/
theorem abelMapOfDegreeToPicardDegreeFppf_app_surjective_of_isAlgClosed [IsAlgClosed K]
    {d : ℕ}
    (hd : letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d) :
    Function.Surjective ((abelMapOfDegreeToPicardDegreeFppf f d).app (op (Over.mk g))) := by
  let Y := pullback g f
  let _ : Y.Over (Spec (.of K)) := ⟨pullback.fst g f⟩
  have : IsIntegral (pullback g f) := isIntegral_fibre f g
  have : IsProper (Y ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.fst g f))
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

/-- In the full relative Picard sheaf, the normalized Abel map is the degree-`d` Abel map
translated by the negative of the class of the degree-`d` base-point divisor. -/
theorem relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app {d : ℕ}
    {T : (Over S)ᵒᵖ} (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T) :
    (relativePicardDegreeZeroFppfSheafι f).hom.app T
        ((abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app T (ULift.up D)) =
      ((abelMapOfDegreeToPicardDegreeFppf f d).app T (ULift.up D)).val -
        ((abelMapOfDegreeToPicardDegreeFppf f d).app T (ULift.up
          ⟨_, graphDivisor_basePoint_pow_mem_relativeEffectiveCartierDegreeSubfunctor_obj
            f hx₀ d T⟩)).val := by
  let c := (abelJacobiMapOfDegreeToPicZero f hx₀ d).app T (ULift.up D)
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective c.val
  -- Compare the images of the same quotient representative under the two sheafification maps.
  rw [abelJacobiMapOfDegreeToPicZeroFppf_app_apply,
    relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf]
  have hclass : (relativePicardDegreeZeroFunctorι f).app T
      (relativePicardDegreeZeroFunctor.mk f c.val c.property) = QuotientGroup.mk a := by
    rw [relativePicardDegreeZeroFunctorι_app_mk, ha]
  rw [relativePicardDegreeZeroAddPresheafι_app_addEquiv_ofMul f _ _ hclass,
    ← relativePicardToFppfSheafOfMul_app_mk, ha]
  -- Translate the divisor class by the image of the degree-d base-point divisor.
  dsimp only [c]
  rw [abelJacobiMapOfDegreeToPicZero_app_apply_val, abelJacobiMapOfDegree_app_apply,
    relativePicardToFppfSheafOfMul_app_div]
  simp only [abelMapOfDegreeToPicardDegreeFppf_app_val, ← abelMapMonoidHom_apply, map_pow]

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
  -- Expand the abbreviation for the inclusion to apply the translation formula.
  change (relativePicardDegreeZeroFppfSheafι f).hom.app T
    ((abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app T (ULift.up D)) = i σ
  rw [relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app, hD]
  exact add_sub_cancel_right _ _

end Normalized

section Represented

private def homOfNatTrans {D P : Over S} {F : (Over S)ᵒᵖ ⥤ Type v}
    {G : (Over S)ᵒᵖ ⥤ Type v} (rD : F.RepresentableBy D) (rP : G.RepresentableBy P)
    (α : F ⟶ G) : D ⟶ P :=
  rP.homEquiv.symm (α.app (op D) (rD.homEquiv (𝟙 D)))

private theorem homEquiv_comp_homOfNatTrans {D P T : Over S}
    {F G : (Over S)ᵒᵖ ⥤ Type v}
    (rD : F.RepresentableBy D) (rP : G.RepresentableBy P) (α : F ⟶ G) (q : T ⟶ D) :
    rP.homEquiv (q ≫ homOfNatTrans rD rP α) = α.app (op T) (rD.homEquiv q) := by
  rw [rP.homEquiv_comp, homOfNatTrans, Equiv.apply_symm_apply,
    ← NatTrans.naturality_apply, ← rD.homEquiv_comp, Category.comp_id]

private theorem homOfNatTrans_surjective {D P : Over S}
    {F G : (Over S)ᵒᵖ ⥤ Type v}
    (rD : F.RepresentableBy D) (rP : G.RepresentableBy P) (α : F ⟶ G)
    (hα : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      Function.Surjective (α.app (op (Over.mk g)))) :
    Surjective (homOfNatTrans rD rP α).left := by
  apply Scheme.Hom.surjective_of_geometricPoint_lifts
  intro K _ _ p
  let q : Over.mk (p ≫ P.hom) ⟶ P := Over.homMk p rfl
  obtain ⟨a, ha⟩ := hα K (p ≫ P.hom) (rP.homEquiv q)
  let x := rD.homEquiv.symm a
  refine ⟨x.left, ?_⟩
  have h : x ≫ homOfNatTrans rD rP α = q := by
    apply rP.homEquiv.injective
    rw [homEquiv_comp_homOfNatTrans, Equiv.apply_symm_apply]
    exact ha
  exact congrArg (fun z : Over.mk (p ≫ P.hom) ⟶ P ↦ z.left) h

variable {d : ℕ} {D P : Over S}
  (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)

section Component

variable
  (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P)

/-- When the degree-`d` divisor functor and Picard component are represented, the Abel map sends
the universal divisor to its line-bundle class, defining a morphism of schemes over the base. -/
def abelMorphismOfDegree : D ⟶ P :=
  homOfNatTrans (Functor.representableByUliftFunctorEquiv.symm rD) rP
    (abelMapOfDegreeToPicardDegreeFppf f d)

/-- Composing a point with the represented Abel morphism gives the Abel class of its divisor. -/
theorem homEquiv_comp_abelMorphismOfDegree {T : Over S} (q : T ⟶ D) :
    rP.homEquiv (q ≫ abelMorphismOfDegree f rD rP) =
      (abelMapOfDegreeToPicardDegreeFppf f d).app (op T)
        ((Functor.representableByUliftFunctorEquiv.symm rD).homEquiv q) :=
  homEquiv_comp_homOfNatTrans _ _ _ q

/-- The represented degree-`d` Abel morphism is surjective if the degree is at least the genus
on every geometric fibre. -/
theorem abelMorphismOfDegree_surjective
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d) :
    Surjective (abelMorphismOfDegree f rD rP).left :=
  homOfNatTrans_surjective _ _ _ fun K _ _ g ↦
    abelMapOfDegreeToPicardDegreeFppf_app_surjective_of_isAlgClosed f g (hd K g)

end Component

section DegreeZero

variable {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)
  (rP : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy P)

/-- The normalized degree-`d` Abel–Jacobi morphism sends the universal divisor to its Picard
class translated by the negative of the degree-`d` base-point divisor. -/
def abelJacobiMorphismOfDegree : D ⟶ P :=
  homOfNatTrans (Functor.representableByUliftFunctorEquiv.symm rD) rP
    (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d)

/-- The pointwise formula of the normalized Abel–Jacobi morphism under its representations. -/
theorem homEquiv_comp_abelJacobiMorphismOfDegree {T : Over S} (q : T ⟶ D) :
    rP.homEquiv (q ≫ abelJacobiMorphismOfDegree f rD hx₀ rP) =
      (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op T)
        ((Functor.representableByUliftFunctorEquiv.symm rD).homEquiv q) :=
  homEquiv_comp_homOfNatTrans _ _ _ q

/-- The represented normalized degree-`d` Abel–Jacobi morphism is surjective if the degree
is at least the genus on every geometric fibre. -/
theorem abelJacobiMorphismOfDegree_surjective
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d) :
    Surjective (abelJacobiMorphismOfDegree f rD hx₀ rP).left :=
  homOfNatTrans_surjective _ _ _ fun K _ _ g ↦
    abelJacobiMapOfDegreeToPicZeroFppf_app_surjective_of_isAlgClosed f hx₀ g (hd K g)

end DegreeZero

end Represented

section FieldBase

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))]
  {d : ℕ} {D P : Over (Spec (.of k))}
  (rD : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of k)) d).toFunctor.RepresentableBy D)

/-- Over a field, the represented Abel morphism is surjective in degrees at least the genus
of the curve. -/
theorem abelMorphismOfDegree_surjective_of_field
    (rP : (relativePicardDegreeFppfSubfunctor (C ↘ Spec (.of k)) d).toFunctor.RepresentableBy P)
    (hd : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) ≤ d) :
    Surjective (abelMorphismOfDegree (C ↘ Spec (.of k)) rD rP).left := by
  have := GeometricallyConnected.connectedSpace_of_subsingleton (f := C ↘ Spec (.of k))
  exact abelMorphismOfDegree_surjective _ rD rP fun K _ _ g ↦
    (finrank_cohomology_one_trivial_pullback_of_smooth k K g).le.trans hd

/-- Over a field, the represented normalized Abel–Jacobi morphism is surjective in degrees
at least the genus of the curve. -/
theorem abelJacobiMorphismOfDegree_surjective_of_field
    {x₀ : Spec (.of k) ⟶ C} (hx₀ : x₀ ≫ C ↘ Spec (.of k) = 𝟙 _)
    (rP : ((relativePicardDegreeZeroFppfSheaf (C ↘ Spec (.of k))).obj ⋙
      forget AddCommGrpCat).RepresentableBy P)
    (hd : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) ≤ d) :
    Surjective (abelJacobiMorphismOfDegree (C ↘ Spec (.of k)) rD hx₀ rP).left := by
  have := GeometricallyConnected.connectedSpace_of_subsingleton (f := C ↘ Spec (.of k))
  exact abelJacobiMorphismOfDegree_surjective _ rD hx₀ rP fun K _ _ g ↦
    (finrank_cohomology_one_trivial_pullback_of_smooth k K g).le.trans hd

end FieldBase

end

end TauCeti.AlgebraicGeometry
