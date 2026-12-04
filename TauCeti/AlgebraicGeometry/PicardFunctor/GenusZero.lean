/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.DegreeComponent.FieldValued
public import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.FiniteEtale.FieldOverlap
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.GenusZero.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints.FiniteExtension
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.Subsheaf

/-!
# Ground-field points of the genus-zero Picard sheaf

Every integer labels a unique ground-field point of the relative Picard fppf sheaf
of a smooth proper geometrically connected genus-zero curve. Over a finite separable
splitting field, use the twisting sheaf of the corresponding degree. The two
restrictions agree on each field component of the overlap by injectivity of the
Euler degree on genus-zero fibres. The fppf sheaf condition descends the class.

Uniqueness is detected after a finite field extension where the class is represented
by a line bundle. The same argument detects equality by degree at any field-valued point.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

universe u

section GenusZero

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

local notation "S₀" => Spec (CommRingCat.of k)
local notation "f₀" => (X ↘ S₀)

variable [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

/-- The structural map of the smooth curve is smooth. -/
private local instance genusZeroSmooth : Smooth f₀ := SmoothOfRelativeDimension.smooth 1 f₀

/-- The Euler degree on a field-valued fibre of a smooth proper geometrically integral
genus-zero curve is injective. -/
private theorem eulerDegree_injective_of_genus_eq_zero_fieldValued
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S₀) :
    letI : (pullback g f₀).Over (Spec (.of K)) := ⟨pullback.fst g f₀⟩
    Function.Injective (LineBundleClass.eulerDegree K : LineBundleClass (pullback g f₀) → ℤ) := by
  let Y := pullback g f₀
  let _ : Y.Over (Spec (.of K)) := ⟨pullback.fst g f₀⟩
  let _ : Algebra k K := (Spec.preimage g).hom.toAlgebra
  have hg' : Spec.map (CommRingCat.ofHom (algebraMap k K)) = g := Spec.map_preimage g
  have H : IsPullback (pullback.snd g f₀) (Y ↘ Spec (.of K)) f₀
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := hg'.symm ▸
    (IsPullback.of_hasPullback g f₀).flip
  have : IsProper (Y ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.fst g f₀))
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst g f₀))
  have : GeometricallyIntegral (Y ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst g f₀))
  have := GeometricallyIntegral.isIntegral_of_subsingleton f₀
  have := GeometricallyIntegral.isIntegral_of_subsingleton (Y ↘ Spec (.of K))
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of K))
  have := Scheme.IsCurveOver.of_smooth K Y
  have := isDiscreteValuationRing_stalk_of_smooth (X := Y) K
  have := finiteDimensional_cohomology_one_trivial_of_isPullback_of_smooth H
  have hY : Y.genus K = 0 := by
    rw [Scheme.genus_def, finrank_cohomology_one_trivial_eq_of_isPullback_of_smooth H]
    exact hg
  exact LineBundleClass.eulerDegree_injective_of_genus_eq_zero
    (Scheme.IsCurveOver.coheight_le_one (k := K))
    (Y.baseRingToGlobalSections_bijective_of_geometricallyIntegral K).surjective hY

private theorem eq_zero_of_mem_zero_genusZero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    {L : Type u} [Field L] (g : Spec (.of L) ⟶ S₀)
    (s : (relativePicardFppfSheaf f₀).obj.obj (op (Over.mk g)))
    (hs : s ∈ (relativePicardDegreeFppfSubfunctor f₀ 0).obj (op (Over.mk g))) :
    s = 0 := by
  obtain ⟨K, _, e, _, a, ha⟩ := exists_isFinite_relativePicardToFppfSheaf_app_eq f₀ g s
  let j : Over.mk (e ≫ g) ⟶ Over.mk g := Over.homMk e
  let _ : (pullback (e ≫ g) f₀).Over (Spec (.of K)) := ⟨pullback.fst (e ≫ g) f₀⟩
  have hd :=
    (mem_relativePicardDegreeFppfSubfunctor_obj_iff_eulerDegree_eq_of_isFinite f₀ g e s a ha).1 hs
  have h1 : a = 1 := eulerDegree_injective_of_genus_eq_zero_fieldValued hg (e ≫ g)
    (hd.trans (LineBundleClass.eulerDegree_one K).symm)
  have heq : (relativePicardFppfSheaf f₀).obj.map j.op s = 0 := by
    rw [← ha, h1, relativePicardAddPresheafMk_one, map_zero]
  have hcover := Scheme.generate_singleton_mem_fppfTopology_over_of_isFinite (g := g) e
  have hP := (relativePicardFppfSheaf f₀).isSheaf_obj_comp (forget AddCommGrpCat)
  have hsingle := hP.isSheafFor (Presieve.singleton j) hcover
  apply (Presieve.isSeparatedFor_singleton.mp hsingle.isSeparatedFor)
  exact heq.trans (map_zero ((relativePicardFppfSheaf f₀).obj.map j.op).hom).symm

/-- Two sections of the relative Picard sheaf of a smooth proper geometrically connected
genus-zero curve over a field-valued point are equal if both have degree `d`. -/
theorem eq_of_mem_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    {L : Type u} [Field L] (g : Spec (.of L) ⟶ S₀) {d : ℤ}
    {a b : (relativePicardFppfSheaf f₀).obj.obj (op (Over.mk g))}
    (ha : a ∈ (relativePicardDegreeFppfSubfunctor f₀ d).obj (op (Over.mk g)))
    (hb : b ∈ (relativePicardDegreeFppfSubfunctor f₀ d).obj (op (Over.mk g))) : a = b := by
  apply sub_eq_zero.mp (eq_zero_of_mem_zero_genusZero hg g (a - b) ?_)
  simpa only [sub_self] using sub_mem_relativePicardDegreeFppfSubfunctor_obj f₀ ha hb

local notation "F" => ObjectProperty.FullSubcategory.obj (relativePicardFppfSheaf f₀)

private noncomputable abbrev overlapFst {K : Type u} [Field K] (g : Spec (.of K) ⟶ S₀) :
    Over.mk (pullback.fst g g ≫ g) ⟶ Over.mk g := Over.homMk (pullback.fst g g)

private noncomputable abbrev overlapSnd {K : Type u} [Field K] (g : Spec (.of K) ⟶ S₀) :
    Over.mk (pullback.fst g g ≫ g) ⟶ Over.mk g :=
  Over.homMk (pullback.snd g g) pullback.condition.symm

private theorem overlap_agree
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    {K : Type u} [Field K] [Algebra k K] [FiniteDimensional k K] [Algebra.IsSeparable k K]
    {d : ℤ} :
    let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
    ∀ a : (F).obj (op (Over.mk g)),
      a ∈ (relativePicardDegreeFppfSubfunctor f₀ d).obj (op (Over.mk g)) →
        (F).map (overlapFst g).op a = (F).map (overlapSnd g).op a := by
  intro g a ha
  let W := Over.mk (pullback.fst g g ≫ g)
  obtain ⟨ι, _, L, hL, ⟨e⟩⟩ := exists_iso_coproduct_fields_pullback k K
  let _ (i : ι) : Field (L i) := hL i
  let D (i : ι) := Spec (CommRingCat.of (L i))
  let 𝒰 : W.left.OpenCover := (sigmaOpenCover D).pushforwardIso e.hom
  let v (i : ι) : D i ⟶ W.left := 𝒰.f i
  let U (i : ι) := Over.mk (v i ≫ W.hom)
  let j (i : ι) : U i ⟶ W := Over.homMk (v i)
  have hJ : Sieve.ofArrows U j ∈ (Scheme.fppfTopology.over S₀) W := by
    apply (Scheme.fppfTopology.ofArrows_mem_over_iff U j).mpr
    exact Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage
      _ 𝒰.mem_grothendieckTopology
  have hP := (relativePicardFppfSheaf f₀).isSheaf_obj_comp (forget AddCommGrpCat)
  refine (hP.isSheafFor _ hJ).isSeparatedFor.ext fun V l hl ↦ ?_
  cases hl with
  | mk i =>
    let _ : Field (L i) := hL i
    exact eq_of_mem_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero
      (L := L i) hg (v i ≫ W.hom)
      ((relativePicardDegreeFppfSubfunctor f₀ d).map (j i).op
        ((relativePicardDegreeFppfSubfunctor f₀ d).map (overlapFst g).op ha))
      ((relativePicardDegreeFppfSubfunctor f₀ d).map (j i).op
        ((relativePicardDegreeFppfSubfunctor f₀ d).map (overlapSnd g).op ha))

omit [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))] in
private theorem exists_mem_degree_of_iso_projectiveLine {K : Type u} [Field K]
    (g : Spec (.of K) ⟶ S₀) (φ : pullback g f₀ ≅ projectiveLine K)
    (hφ : φ.hom ≫ (projectiveLine K ↘ Spec (.of K)) = pullback.fst g f₀) (d : ℤ) :
    ∃ a : (F).obj (op (Over.mk g)),
      a ∈ (relativePicardDegreeFppfSubfunctor f₀ d).obj (op (Over.mk g)) := by
  let _ : (pullback g f₀).Over (Spec (.of K)) := ⟨pullback.fst g f₀⟩
  let c := ((projectiveLine.picardDegreeEquiv K).symm d).toMul
  let b := LineBundleClass.pullback φ.hom c
  have hb : LineBundleClass.eulerDegree K b = d := by
    dsimp only [b]
    rw [LineBundleClass.eulerDegree_pullback_of_isIso φ.hom hφ]
    simpa only [c, ← projectiveLine.picardDegreeEquiv_apply] using
      (projectiveLine.picardDegreeEquiv K).apply_symm_apply d
  let a := (relativePicardToFppfSheaf f₀).app (op (Over.mk g))
    (relativePicardAddPresheafMk f₀ (op (Over.mk g)) b)
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.fst g f₀)
  have ha : a ∈ (relativePicardDegreeFppfSubfunctor f₀ d).obj (op (Over.mk g)) :=
    (relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq
      f₀ g b).2 hb
  exact ⟨a, ha⟩

private theorem exists_groundField_degree
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (d : ℤ) :
    ∃ a : picardSheafPoints f₀,
      a ∈ (relativePicardDegreeFppfSubfunctor f₀ d).obj (op (Over.mk (𝟙 S₀))) := by
  obtain ⟨K, _, _, _, -, _, e, he⟩ :=
    X.exists_finrank_le_two_and_iso_projectiveLine_of_genus_eq_zero hg
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let φ := pullbackSymmetry g f₀ ≪≫ e
  have hφ : φ.hom ≫ (projectiveLine K ↘ Spec (.of K)) = pullback.fst g f₀ := by
    rw [Iso.trans_hom, Category.assoc, he, pullbackSymmetry_hom_comp_snd]
  obtain ⟨a, ha⟩ := exists_mem_degree_of_iso_projectiveLine g φ hφ d
  let T : Over S₀ := Over.mk (𝟙 S₀)
  let j : Over.mk g ⟶ T := Over.homMk g (by simp [T])
  let p := overlapFst g
  let q := overlapSnd g
  have hpq : IsPullback p q j j := IsPullback.of_map_of_faithful (Over.forget S₀)
    (f := p) (g := q) (h := j) (i := j) (IsPullback.of_hasPullback g g)
  have : IsFinite g := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Flat j.left := (Flat.SpecMap_iff).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Surjective j.left := inferInstanceAs (Surjective g)
  have : LocallyOfFinitePresentation j.left :=
    inferInstanceAs (LocallyOfFinitePresentation g)
  have hP := (isSheaf_iff_isSheaf_of_type _ _).2
    ((relativePicardFppfSheaf f₀).isSheaf_obj_comp (forget AddCommGrpCat))
  have hcover := Scheme.generate_singleton_mem_fppfTopology_over j
  obtain ⟨s, hs, _⟩ := hP.existsUnique_restriction_of_covering_singleton j
    hcover hpq a (overlap_agree (K := K) hg a ha)
  refine ⟨s, (mem_relativePicardDegreeFppfSubfunctor_obj_iff_of_cover f₀ j hcover s).2 ?_⟩
  -- The forgetful functor acts by the same restriction function on the underlying sets.
  have hs' : (F).map j.op s = a := hs
  exact hs' ▸ ha

/-- Every integer labels a unique ground-field point of the Picard fppf sheaf of a
smooth proper geometrically connected genus-zero curve. -/
theorem existsUnique_mem_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (d : ℤ) :
    ∃! a : picardSheafPoints f₀,
      a ∈ (relativePicardDegreeFppfSubfunctor f₀ d).obj (op (Over.mk (𝟙 S₀))) := by
  obtain ⟨a, ha⟩ := exists_groundField_degree hg d
  exact ⟨a, ha, fun b hb ↦ eq_of_mem_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero
    hg (𝟙 S₀) hb ha⟩

local notation "ξ₀" => Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))

private noncomputable def groundFieldFiberDegree : picardSheafPoints f₀ →+ ℤ :=
    { toFun := relativePicardFppfSheafFiberDegree f₀ (T := op (Over.mk (𝟙 S₀))) ξ₀
      map_zero' := relativePicardFppfSheafFiberDegree_zero f₀ (T := op (Over.mk (𝟙 S₀))) ξ₀
      map_add' := relativePicardFppfSheafFiberDegree_add f₀ (T := op (Over.mk (𝟙 S₀))) ξ₀ }

private theorem groundFieldFiberDegree_injective
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    Function.Injective (groundFieldFiberDegree (k := k) (X := X)) := by
  intro a b h
  obtain ⟨m, hm⟩ := exists_mem_relativePicardDegreeFppfSubfunctor_obj_of_field f₀ (𝟙 S₀) a
  obtain ⟨n, hn⟩ := exists_mem_relativePicardDegreeFppfSubfunctor_obj_of_field f₀ (𝟙 S₀) b
  have ha : groundFieldFiberDegree a = m :=
    (mem_relativePicardDegreeFppfSubfunctor_obj_iff _ _).1 hm _ ξ₀
  have hb : groundFieldFiberDegree b = n :=
    (mem_relativePicardDegreeFppfSubfunctor_obj_iff _ _).1 hn _ ξ₀
  have hmn : m = n := ha.symm.trans (h.trans hb)
  exact eq_of_mem_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero hg (𝟙 S₀) hm
    (hmn.symm ▸ hn)

private theorem groundFieldFiberDegree_surjective
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    Function.Surjective (groundFieldFiberDegree (k := k) (X := X)) := by
  intro d
  obtain ⟨a, ha, -⟩ := existsUnique_mem_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero hg d
  exact ⟨a, (mem_relativePicardDegreeFppfSubfunctor_obj_iff _ _).1 ha _ ξ₀⟩

/-- Evaluation of the fibre degree at an algebraic closure identifies the Picard sheaf's
ground-field points with the integers. -/
noncomputable def picardSheafPointsDegreeEquivOfGenusZero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    picardSheafPoints f₀ ≃+ ℤ :=
  AddEquiv.ofBijective groundFieldFiberDegree
    ⟨groundFieldFiberDegree_injective hg, groundFieldFiberDegree_surjective hg⟩

/-- The degree equivalence evaluates the fibre degree over the algebraic closure. -/
@[simp]
theorem picardSheafPointsDegreeEquivOfGenusZero_apply
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (a : picardSheafPoints f₀) :
    picardSheafPointsDegreeEquivOfGenusZero hg a =
      relativePicardFppfSheafFiberDegree f₀ (T := op (Over.mk (𝟙 S₀)))
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) a :=
  (rfl)

/-- A point maps to `d` exactly when it lies in the degree-`d` component. -/
theorem picardSheafPointsDegreeEquivOfGenusZero_eq_iff
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (a : picardSheafPoints f₀) (d : ℤ) :
    picardSheafPointsDegreeEquivOfGenusZero hg a = d ↔
      a ∈ (relativePicardDegreeFppfSubfunctor f₀ d).obj (op (Over.mk (𝟙 S₀))) := by
  constructor
  · intro h
    obtain ⟨d', hd'⟩ := exists_mem_relativePicardDegreeFppfSubfunctor_obj_of_field f₀ (𝟙 S₀) a
    have h' : picardSheafPointsDegreeEquivOfGenusZero hg a = d' := by
      rw [picardSheafPointsDegreeEquivOfGenusZero_apply]
      exact (mem_relativePicardDegreeFppfSubfunctor_obj_iff _ _).1 hd' _ _
    exact (h'.symm.trans h) ▸ hd'
  · intro hd
    rw [picardSheafPointsDegreeEquivOfGenusZero_apply]
    exact (mem_relativePicardDegreeFppfSubfunctor_obj_iff _ _).1 hd _ _

end GenusZero

end TauCeti.AlgebraicGeometry
