/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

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
  rw [mem_relativePicardDegreeZeroSubfunctor_obj_iff]
  intro Ω _ _ ξ
  let t := ξ (IsLocalRing.closedPoint Ω)
  obtain ⟨Y, g, hg, y, hy⟩ :=
    (Presieve.mem_comap_jointlySurjectivePrecoverage_iff _).mp hR.2.1 t
  let U := Over.mk (g ≫ T.unop.hom)
  let b : U ⟶ T.unop := Over.homMk g
  have hb : (relativePicardPresheaf f).map b.op c ∈
      (relativePicardDegreeZeroSubfunctor f).obj (op U) :=
    (Sieve.overEquiv_iff _ _).mp (hRS Y g hg)
  let K : Type u := Y.residueField y
  let j : Spec (.of (AlgebraicClosure K)) ⟶ Spec (Y.residueField y) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) (AlgebraicClosure K)))
  have hd := (mem_relativePicardDegreeZeroSubfunctor_obj_iff f).mp hb
    (AlgebraicClosure K) (j ≫ Y.fromSpecResidueField y)
  have hd' := (relativePicardFiberDegree_comp f (T := op U) (Ω := AlgebraicClosure K)
    (K := Y.residueField y) j (Y.fromSpecResidueField y)
    ((relativePicardPresheaf f).map b.op c)).symm.trans hd
  have hd'' := (relativePicardFiberDegree_fromSpecResidueField_map f b.op y c).symm.trans hd'
  -- The underlying scheme map of the cover arrow is g.
  change relativePicardFiberDegree f (T.unop.left.fromSpecResidueField (g y)) c = 0 at hd''
  change g y = t at hy
  exact (relativePicardFiberDegree_eq_fromSpecResidueField f ξ _ c).trans (hy ▸ hd'')

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- If the relative Picard presheaf of a smooth proper family of geometrically
connected curves is an fpqc sheaf, its degree-zero presheaf is an fpqc sheaf. -/
theorem isSheaf_relativePicardDegreeZeroFunctor_fpqc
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
  have h₀ := isSheaf_relativePicardDegreeZeroFunctor_fpqc f hPic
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
