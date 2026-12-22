/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Fpqc descent for the degree-zero Picard sheaf

The degree-zero condition on a Picard class is local for jointly surjective
families because the degree at a geometric point can be computed over its
image's residue field. With a section and universal surjectivity on global
functions, the rigidified Picard descent theorem therefore gives the fpqc
sheaf condition for the degree-zero fppf sheaf.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {S X : Scheme.{u}} (f : X ⟶ S)

private theorem mem_relativePicardDegreeZeroSubfunctor_of_cover
    [QuasiCompact f] [QuasiSeparated f] {T : (Over S)ᵒᵖ}
    {c : (relativePicardPresheaf f).obj T}
    (h : (relativePicardDegreeZeroSubfunctor f).sieveOfSection c ∈
      Scheme.fpqcTopology.over S T.unop) :
    c ∈ (relativePicardDegreeZeroSubfunctor f).obj T := by
  rw [GrothendieckTopology.mem_over_iff] at h
  obtain ⟨R, hR, hRS⟩ := Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp h
  let ι := Σ Y : Scheme.{u}, {g : Y ⟶ T.unop.left // R g}
  let U (i : ι) := Over.mk (i.2.val ≫ T.unop.hom)
  let g (i : ι) : U i ⟶ T.unop := Over.homMk i.2.val
  apply mem_relativePicardDegreeZeroSubfunctor_of_jointlySurjective f U g
  · intro t
    obtain ⟨Y, a, ha, y, hy⟩ :=
      (Presieve.mem_comap_jointlySurjectivePrecoverage_iff _).mp hR.2.1 t
    exact ⟨⟨Y, a, ha⟩, y, hy⟩
  · intro i
    exact (Sieve.overEquiv_iff _ _).mp (hRS i.1 i.2.val i.2.property)

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- If the relative Picard presheaf of a smooth proper family of geometrically
connected curves is an fpqc sheaf, its degree-zero presheaf is an fpqc sheaf. -/
theorem isSheaf_relativePicardDegreeZeroFunctor_fpqc_of_isSheaf_relativePicardPresheaf
    (h : Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (relativePicardPresheaf f)) :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (relativePicardDegreeZeroFunctor f) := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommGrpCat)).mpr
  apply (Presheaf.isSheaf_of_iso_iff (relativePicardDegreeZeroSubfunctorIsoFunctor f)).mp
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  have h' := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommGrpCat)).mp h
  refine (Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).mp h')).mpr ?_
  exact fun _ _ hcover ↦ mem_relativePicardDegreeZeroSubfunctor_of_cover f hcover

/-- The degree-zero Picard fppf sheaf satisfies fpqc descent for a pointed
family whose global functions come from the base after all base changes. -/
theorem isSheaf_relativePicardDegreeZeroFppfSheaf_fpqc_of_surjective_appTop
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 S)
    (hΓ : ∀ T : Over S, Function.Surjective (pullback.fst T.hom f).appTop) :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (relativePicardDegreeZeroFppfSheaf f).obj := by
  have hPic := (Presheaf.isSheaf_of_iso_iff (rigidifiedPicardFunctorIso f s hs)).mp
    (isSheaf_rigidifiedPicardFunctor_fpqc_of_surjective_appTop f s hs hΓ)
  have h₀ := isSheaf_relativePicardDegreeZeroFunctor_fpqc_of_isSheaf_relativePicardPresheaf f hPic
  have hAdd : Presheaf.IsSheaf (Scheme.fpqcTopology.over S)
      (relativePicardDegreeZeroAddPresheaf f) := by
    rw [relativePicardDegreeZeroAddPresheaf_eq]
    exact Presheaf.isSheaf_comp_of_isSheaf _ _ commGroupAddCommGroupEquivalence.functor h₀
  have hfppf : Presheaf.IsSheaf (Scheme.fppfTopology.over S)
      (relativePicardDegreeZeroAddPresheaf f) := fun E ↦ Presieve.isSheaf_of_le _
        (GrothendieckTopology.over_mono Scheme.fppfTopology_le_fpqcTopology S) (hAdd E)
  have : IsIso (relativePicardDegreeZeroToFppfSheaf f) := by
    rw [relativePicardDegreeZeroToFppfSheaf_eq]
    have := isIso_toSheafify _ hfppf
    infer_instance
  exact (Presheaf.isSheaf_of_iso_iff (asIso (relativePicardDegreeZeroToFppfSheaf f))).mp hAdd

end TauCeti.AlgebraicGeometry
