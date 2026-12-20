/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.FieldValued
public import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.PicardFunctor.ProjectiveLine.DegreeComponent
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.CategoryTheory.Sites.KernelPair

/-!
# Degree components of the genus-zero Picard sheaf

Every integer labels a unique ground-field point of the relative Picard fppf sheaf
of a smooth proper geometrically connected genus-zero curve.
`picardSheafPointsDegreeEquivOfGenusZero` is the additive equivalence with `ℤ`
given by degree at the algebraic closure.
`picardSheafPointsDegreeEquivOfGenusZero_eq_iff` identifies its fibres with the
degree components.
On any test scheme, a component of prescribed fibre degree has at most one section
(`subsingleton_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero`), by fppf descent
from the projective line over a finite splitting field.
The representation `relativePicardDegreeFppfSubfunctorRepresentableByOfGenusEqZero` assigns
to each test scheme its unique section, the restriction of the corresponding ground-field class.

## Proof outline

Over a finite splitting field, use the twisting sheaf of the corresponding degree. The two
restrictions agree on the overlap by uniqueness in each degree component, and the fppf sheaf
condition descends the class. The same uniqueness theorem gives equality by degree at any
field-valued point.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

open TauCeti TauCeti.AlgebraicGeometry

universe u

section GenusZero

variable {k : Type u} [Field k]

local notation "S₀" => Spec (CommRingCat.of k)

/-- A smooth proper geometrically connected curve of genus zero has at most one class of any
prescribed fibre degree on each test scheme. -/
theorem subsingleton_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero
    (X : Scheme.{u})
    [X.Over S₀] [IsProper (X ↘ S₀)] [SmoothOfRelativeDimension 1 (X ↘ S₀)]
    [GeometricallyConnected (X ↘ S₀)]
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (d : ℤ) (T : Over S₀) :
    Subsingleton ((relativePicardDegreeFppfSubfunctor (X ↘ S₀) d).toFunctor.obj (op T)) := by
  obtain ⟨K, _, _, _, -, -, e, he⟩ :=
    X.exists_finrank_le_two_and_iso_projectiveLine_of_genus_eq_zero hg
  let p := Spec.algebraMap k K
  have : Algebra.FinitePresentation k K :=
    Algebra.FinitePresentation.of_finiteType.mp (inferInstance : Algebra.FiniteType k K)
  have : Flat p := inferInstanceAs (Flat (Spec.algebraMap k K))
  have : Surjective p := inferInstanceAs (Surjective (Spec.algebraMap k K))
  have : LocallyOfFinitePresentation p := locallyOfFinitePresentation_SpecMap_algebraMap k K
  let f := X ↘ S₀
  let Y := Over.mk (pullback.fst p f)
  let E : Y ≅ Over.mk (projectiveLine K ↘ Spec (.of K)) :=
    Over.isoMk (pullbackSymmetry p f ≪≫ e) (by simp [Y, f, p, he])
  apply subsingleton_relativePicardDegreeFppfSubfunctor_obj_of_fppf_cover f p d T
  let U := op ((Over.pullback p).obj T)
  let i := (relativePicardDegreeFppfSubfunctorPullbackIso E.symm d).app U
  exact i.toEquiv.subsingleton_congr.mpr
    (projectiveLine.subsingleton_relativePicardDegreeFppfSubfunctor_obj K d U)

end GenusZero

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

section GenusZero

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

local notation "S₀" => Spec (CommRingCat.of k)
local notation "f₀" => (X ↘ S₀)

variable [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

/-- The structural morphism of the smooth curve is smooth. -/
private local instance genusZeroSmooth : Smooth f₀ := SmoothOfRelativeDimension.smooth 1 f₀

/-- Two sections of the relative Picard sheaf of a smooth proper geometrically connected
genus-zero curve over any test scheme are equal if both have degree `d`. -/
theorem eq_of_mem_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (T : Over S₀) {d : ℤ}
    {a b : (relativePicardFppfSheaf f₀).obj.obj (op T)}
    (ha : a ∈ (relativePicardDegreeFppfSubfunctor f₀ d).obj (op T))
    (hb : b ∈ (relativePicardDegreeFppfSubfunctor f₀ d).obj (op T)) : a = b :=
  congrArg Subtype.val
    ((X.subsingleton_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero hg d T).elim
      ⟨a, ha⟩ ⟨b, hb⟩)

local notation "F" => ObjectProperty.FullSubcategory.obj (relativePicardFppfSheaf f₀)

private noncomputable abbrev overlapFst {K : Type u} [Field K] (g : Spec (.of K) ⟶ S₀) :
    Over.mk (pullback.fst g g ≫ g) ⟶ Over.mk g := Over.homMk (pullback.fst g g)

private noncomputable abbrev overlapSnd {K : Type u} [Field K] (g : Spec (.of K) ⟶ S₀) :
    Over.mk (pullback.fst g g ≫ g) ⟶ Over.mk g :=
  Over.homMk (pullback.snd g g) pullback.condition.symm

private theorem overlap_agree
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    {K : Type u} [Field K] [Algebra k K]
    {d : ℤ} :
    let g := Spec.algebraMap k K
    ∀ a : (F).obj (op (Over.mk g)),
      a ∈ (relativePicardDegreeFppfSubfunctor f₀ d).obj (op (Over.mk g)) →
        (F).map (overlapFst g).op a = (F).map (overlapSnd g).op a := by
  intro g a ha
  let P := relativePicardDegreeFppfSubfunctor f₀ d
  exact eq_of_mem_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero hg
    (Over.mk (pullback.fst g g ≫ g)) (P.map (overlapFst g).op ha) (P.map (overlapSnd g).op ha)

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
  have hP := (relativePicardFppfSheaf f₀).isSheaf_obj_comp (forget AddCommGrpCat)
  have hcover := Scheme.generate_singleton_mem_fppfTopology_over_homMk_of_isFinite g
    (Category.comp_id g)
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
    hg (Over.mk (𝟙 S₀)) hb ha⟩

private theorem groundFieldFiberDegree_injective
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    Function.Injective (groundFieldFiberDegree f₀) := by
  intro a b h
  exact eq_of_mem_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero hg (Over.mk (𝟙 S₀))
    ((groundFieldFiberDegree_eq_iff f₀ a _).mp h) ((groundFieldFiberDegree_eq_iff f₀ b _).mp rfl)

private theorem groundFieldFiberDegree_surjective
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    Function.Surjective (groundFieldFiberDegree f₀) := by
  intro d
  obtain ⟨a, ha, -⟩ := existsUnique_mem_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero hg d
  exact ⟨a, (groundFieldFiberDegree_eq_iff f₀ a d).mpr ha⟩

/-- Evaluation of the fibre degree at an algebraic closure identifies the Picard sheaf's
ground-field points with the integers. -/
noncomputable def picardSheafPointsDegreeEquivOfGenusZero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    picardSheafPoints f₀ ≃+ ℤ :=
  AddEquiv.ofBijective (groundFieldFiberDegreeHom f₀)
    (by
      rw [coe_groundFieldFiberDegreeHom]
      exact ⟨groundFieldFiberDegree_injective hg, groundFieldFiberDegree_surjective hg⟩)

/-- The degree equivalence evaluates the ground-field degree. -/
@[simp]
theorem picardSheafPointsDegreeEquivOfGenusZero_apply
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (a : picardSheafPoints f₀) :
    picardSheafPointsDegreeEquivOfGenusZero hg a = groundFieldFiberDegree f₀ a :=
  groundFieldFiberDegreeHom_apply f₀ a

/-- A point maps to `d` exactly when it lies in the degree-`d` component. -/
theorem picardSheafPointsDegreeEquivOfGenusZero_eq_iff
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (a : picardSheafPoints f₀) (d : ℤ) :
    picardSheafPointsDegreeEquivOfGenusZero hg a = d ↔
      a ∈ (relativePicardDegreeFppfSubfunctor f₀ d).obj (op (Over.mk (𝟙 S₀))) := by
  rw [picardSheafPointsDegreeEquivOfGenusZero_apply, groundFieldFiberDegree_eq_iff]

end GenusZero

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry

/-- Every degree component of the Picard fppf sheaf of a smooth proper geometrically connected
curve of genus zero is represented by the ground-field spectrum. -/
noncomputable def relativePicardDegreeFppfSubfunctorRepresentableByOfGenusEqZero
    {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (d : ℤ) :
    (relativePicardDegreeFppfSubfunctor (X ↘ Spec (.of k)) d).toFunctor.RepresentableBy
      (Over.mk (𝟙 (Spec (.of k)))) := by
  let f := X ↘ Spec (.of k)
  let F := (relativePicardDegreeFppfSubfunctor f d).toFunctor
  let h := (existsUnique_mem_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero hg d).exists
  let a : F.obj (op (Over.mk (𝟙 (Spec (.of k))))) := ⟨h.choose, h.choose_spec⟩
  letI uniqueSections (T : (Over (Spec (.of k)))ᵒᵖ) : Unique (F.obj T) :=
    { default := F.map (Over.mkIdTerminal.from T.unop).op a
      uniq := fun _ ↦
        (X.subsingleton_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero hg d T.unop).elim
          _ _ }
  exact Functor.RepresentableBy.ofIsTerminal F Over.mkIdTerminal

/-- The class represented by a map to the ground-field spectrum is the restriction of
the unique ground-field Picard class of the prescribed degree. -/
@[simp↓]
theorem relativePicardDegreeFppfSubfunctorRepresentableByOfGenusEqZero_homEquiv_val
    {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (d : ℤ) {T : Over (Spec (.of k))} (g : T ⟶ Over.mk (𝟙 (Spec (.of k)))) :
    ((X.relativePicardDegreeFppfSubfunctorRepresentableByOfGenusEqZero hg d).homEquiv g).val =
      (relativePicardFppfSheaf (X ↘ Spec (.of k))).obj.map g.op
        ((picardSheafPointsDegreeEquivOfGenusZero hg).symm d) := by
  have ha := (picardSheafPointsDegreeEquivOfGenusZero_eq_iff hg _ d).mp
    ((picardSheafPointsDegreeEquivOfGenusZero hg).apply_symm_apply d)
  let a := (relativePicardDegreeFppfSubfunctor (X ↘ Spec (.of k)) d).toFunctor.map g.op
    ⟨_, ha⟩
  exact congrArg Subtype.val
    ((X.subsingleton_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero hg d T).elim _ a)

end AlgebraicGeometry.Scheme
