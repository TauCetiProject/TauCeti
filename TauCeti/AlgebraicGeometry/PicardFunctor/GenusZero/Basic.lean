/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.FieldValued
public import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.Period
public import Mathlib.Data.ZMod.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.RationalPoint
import TauCeti.AlgebraicGeometry.LineBundle.GenusZero.Degree
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.PicardFunctor.ProjectiveLine.DegreeComponent
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.CategoryTheory.Sites.KernelPair

/-!
# Degree components of the genus-zero Picard sheaf, the period and the index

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
So every degree component `Picᵈ_{X/k}` is representable (`hasPicardComponent_of_genus_eq_zero`),
and its representing scheme `picardComponent (X ↘ Spec k) d` is `Spec k`
(`isIso_picardComponent_hom_of_genus_eq_zero`).

The line-bundle classes `Pic(X) ⊆ Pic_{X/k}(k)` are the points whose degree is the degree of a
line bundle on `X` (`picardSheafPoints.mem_range_ofLineBundleClass_iff_of_genus_eq_zero`). So
`Pic(X) → Pic_{X/k}(k)` is surjective exactly when `X` has a rational point
(`picardSheafPoints.ofLineBundleClass_surjective_iff_of_genus_eq_zero`). Without one, the
line-bundle classes are the points of even degree, and the cokernel is `ℤ/2`
(`picardSheafPointsQuotientRangeEquivZModTwoOfGenusZero`). For the pointless real conic,
`Pic(X) = 2ℤ` inside `Pic_{X/ℝ}(ℝ) = ℤ`.

The period of a genus-zero curve is one (`curvePeriod_eq_one_of_genus_eq_zero`), since `Pic¹_{X/k}`
has a `k`-point. Its index divides two (`curveIndex_dvd_two_of_genus_eq_zero`), and is two exactly
when `X` has no rational point (`curveIndex_eq_two_of_genus_eq_zero_of_no_section`,
`curveIndex_eq_one_iff_exists_section_of_genus_eq_zero`). So the period of a curve can be strictly
smaller than its index.

## Proof outline

Over a finite splitting field, use the twisting sheaf of the corresponding degree. The two
restrictions agree on the overlap by uniqueness in each degree component, and the fppf sheaf
condition descends the class. The same uniqueness theorem gives equality by degree at any
field-valued point.

The parity statements come from the degrees of line bundles on `X`: they are the even integers
when `X` has no rational point, since the canonical class has degree `-2` and a class of degree
one gives a rational point. A line bundle of degree two has a nonzero section, whose zero divisor
has degree two.

## References

* The Stacks Project, Section 53.10 (Tag 0C6L), for curves of genus zero.
* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math.
  150 (1999), Sections 2 and 8, for rational divisor classes, the period and the index.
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

/-- The inverse degree equivalence gives a section of the prescribed degree. -/
@[simp]
theorem picardSheafPointsDegreeEquivOfGenusZero_symm_mem_relativePicardDegreeFppfSubfunctor
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (d : ℤ) : (picardSheafPointsDegreeEquivOfGenusZero hg).symm d ∈
      (relativePicardDegreeFppfSubfunctor f₀ d).obj (op (Over.mk (𝟙 S₀))) :=
  (picardSheafPointsDegreeEquivOfGenusZero_eq_iff hg _ d).mp
    ((picardSheafPointsDegreeEquivOfGenusZero hg).apply_symm_apply d)

/-! ### Line-bundle classes among the ground-field points -/

/-- **The ground-field points that are line-bundle classes.** On a smooth proper geometrically
connected genus-zero curve `X` over `k`, a point of `Pic_{X/k}(k)` is the class of a line bundle on
`X` exactly when its degree is the degree of some line bundle on `X`. -/
theorem picardSheafPoints.mem_range_ofLineBundleClass_iff_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (a : picardSheafPoints f₀) :
    a ∈ (picardSheafPoints.ofLineBundleClass f₀).range ↔
      groundFieldFiberDegree f₀ a ∈
        Set.range (LineBundleClass.eulerDegree k : LineBundleClass X → ℤ) := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.toMul, (groundFieldFiberDegree_ofLineBundleClass b.toMul).symm⟩
  · rintro ⟨b, hb⟩
    refine ⟨Additive.ofMul b, (picardSheafPointsDegreeEquivOfGenusZero hg).injective ?_⟩
    rw [picardSheafPointsDegreeEquivOfGenusZero_apply,
      picardSheafPointsDegreeEquivOfGenusZero_apply, groundFieldFiberDegree_ofLineBundleClass, hb]

/-- **A genus-zero curve has a rational point exactly when every rational divisor class is the
class of a line bundle**: the homomorphism `Pic(X) → Pic_{X/k}(k)` is surjective if and only if
`X` has a `k`-rational point. -/
theorem picardSheafPoints.ofLineBundleClass_surjective_iff_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    Function.Surjective (picardSheafPoints.ofLineBundleClass f₀) ↔
      ∃ s : S₀ ⟶ X, s ≫ f₀ = 𝟙 S₀ := by
  constructor
  · intro h
    refine (LineBundleClass.exists_section_iff_exists_eulerDegree_eq_one_of_genus_eq_zero hg).2 ?_
    obtain ⟨b, hb⟩ := (mem_range_ofLineBundleClass_iff_of_genus_eq_zero hg
      ((picardSheafPointsDegreeEquivOfGenusZero hg).symm 1)).1 (h _)
    refine ⟨b, hb.trans ?_⟩
    rw [← picardSheafPointsDegreeEquivOfGenusZero_apply hg, AddEquiv.apply_symm_apply]
  · rintro ⟨s, hs⟩ a
    exact (mem_range_ofLineBundleClass_iff_of_genus_eq_zero hg a).2
      (LineBundleClass.eulerDegree_surjective_of_smooth_of_section hs _)

/-- **Without a rational point, the line-bundle classes are the points of even degree.** On a
smooth proper geometrically connected genus-zero curve `X` over `k` without a `k`-rational point,
a point of `Pic_{X/k}(k)` is the class of a line bundle on `X` exactly when its degree is even. In
particular the unique point of degree one is not the class of a line bundle. -/
theorem picardSheafPoints.mem_range_ofLineBundleClass_iff_even_of_genus_eq_zero_of_no_section
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (hs : ¬ ∃ s : S₀ ⟶ X, s ≫ f₀ = 𝟙 S₀) (a : picardSheafPoints f₀) :
    a ∈ (picardSheafPoints.ofLineBundleClass f₀).range ↔ Even (groundFieldFiberDegree f₀ a) := by
  rw [mem_range_ofLineBundleClass_iff_of_genus_eq_zero hg,
    LineBundleClass.mem_range_eulerDegree_iff_even_of_genus_eq_zero_of_no_section hg hs]

/-- The degree modulo two of the ground-field points of the Picard sheaf of a genus-zero curve. -/
private noncomputable def degreeModTwo
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    picardSheafPoints f₀ →+ ZMod 2 :=
  (Int.castAddHom (ZMod 2)).comp (picardSheafPointsDegreeEquivOfGenusZero hg).toAddMonoidHom

private theorem degreeModTwo_apply
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (a : picardSheafPoints f₀) :
    degreeModTwo hg a = (groundFieldFiberDegree f₀ a : ZMod 2) := by
  rw [degreeModTwo, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    picardSheafPointsDegreeEquivOfGenusZero_apply, Int.coe_castAddHom]

private theorem degreeModTwo_surjective
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    Function.Surjective (degreeModTwo hg) :=
  (ZMod.intCast_surjective).comp (picardSheafPointsDegreeEquivOfGenusZero hg).surjective

private theorem ker_degreeModTwo
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (hs : ¬ ∃ s : S₀ ⟶ X, s ≫ f₀ = 𝟙 S₀) :
    (degreeModTwo hg).ker = (picardSheafPoints.ofLineBundleClass f₀).range := by
  ext a
  rw [AddMonoidHom.mem_ker, degreeModTwo_apply, ZMod.intCast_zmod_eq_zero_iff_dvd,
    picardSheafPoints.mem_range_ofLineBundleClass_iff_even_of_genus_eq_zero_of_no_section hg hs,
    even_iff_two_dvd, Nat.cast_ofNat]

/-- **The cokernel of `Pic(X) → Pic_{X/k}(k)` for a genus-zero curve without a rational point is
`ℤ/2`**, the class of a point being its degree modulo two. For the pointless real conic this is
`Pic_{X/ℝ}(ℝ) / Pic(X) = ℤ / 2ℤ`. With a rational point the cokernel is trivial
(`picardSheafPoints.ofLineBundleClass_surjective_iff_of_genus_eq_zero`). -/
noncomputable def picardSheafPointsQuotientRangeEquivZModTwoOfGenusZero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (hs : ¬ ∃ s : S₀ ⟶ X, s ≫ f₀ = 𝟙 S₀) :
    picardSheafPoints f₀ ⧸ (picardSheafPoints.ofLineBundleClass f₀).range ≃+ ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_degreeModTwo hg hs).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (degreeModTwo_surjective hg))

/-- The cokernel equivalence sends the class of a point to its degree modulo two. -/
@[simp]
theorem picardSheafPointsQuotientRangeEquivZModTwoOfGenusZero_mk
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (hs : ¬ ∃ s : S₀ ⟶ X, s ≫ f₀ = 𝟙 S₀) (a : picardSheafPoints f₀) :
    picardSheafPointsQuotientRangeEquivZModTwoOfGenusZero hg hs (QuotientAddGroup.mk a) =
      (groundFieldFiberDegree f₀ a : ZMod 2) :=
  degreeModTwo_apply hg a

/-! ### The period and the index -/

/-- **A genus-zero curve has period one**: `Pic¹_{X/k}` has a `k`-point, even when `X` has no
rational point. -/
theorem curvePeriod_eq_one_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    curvePeriod f₀ = 1 := by
  obtain ⟨a, ha, -⟩ := existsUnique_mem_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero hg 1
  have h := (curvePeriod_dvd_iff f₀ (d := 1)).2 ⟨a, ha⟩
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h)

/-- **A genus-zero curve has index dividing two**: it has an effective divisor of degree two over
`k`, with or without a rational point. -/
theorem curveIndex_dvd_two_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    curveIndex f₀ ∣ 2 := by
  obtain ⟨I, hI, hd⟩ :=
    Scheme.IdealSheafData.exists_isEffectiveCartier_finrank_eq_two_of_genus_eq_zero hg
  exact hd ▸ curveIndex_dvd_finrank_of_isEffectiveCartier f₀ hI

/-- **A genus-zero curve without a rational point has index two**: every effective divisor over `k`
has even degree, and some has degree two. Its period is one
(`curvePeriod_eq_one_of_genus_eq_zero`), so the period of a curve can be strictly smaller than its
index. -/
theorem curveIndex_eq_two_of_genus_eq_zero_of_no_section
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (hs : ¬ ∃ s : S₀ ⟶ X, s ≫ f₀ = 𝟙 S₀) :
    curveIndex f₀ = 2 := by
  refine Nat.dvd_antisymm (curveIndex_dvd_two_of_genus_eq_zero hg)
    ((dvd_curveIndex_iff_forall_isEffectiveCartier f₀).2 fun I hI ↦ ?_)
  exact (Scheme.IdealSheafData.even_finrank_of_isEffectiveCartier_of_genus_eq_zero hg hs hI)
    |>.two_dvd

/-- **A genus-zero curve has index one exactly when it has a rational point**; otherwise its index
is two (`curveIndex_eq_two_of_genus_eq_zero_of_no_section`). -/
theorem curveIndex_eq_one_iff_exists_section_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    curveIndex f₀ = 1 ↔ ∃ s : S₀ ⟶ X, s ≫ f₀ = 𝟙 S₀ := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ ↦ curveIndex_eq_one_of_comp_eq_id f₀ s hs⟩
  by_contra hs
  rw [curveIndex_eq_two_of_genus_eq_zero_of_no_section hg hs] at h
  omega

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
  have ha :=
    picardSheafPointsDegreeEquivOfGenusZero_symm_mem_relativePicardDegreeFppfSubfunctor hg d
  let a := (relativePicardDegreeFppfSubfunctor (X ↘ Spec (.of k)) d).toFunctor.map g.op
    ⟨_, ha⟩
  exact congrArg Subtype.val
    ((X.subsingleton_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero hg d T).elim _ a)

/-- Every degree component `Picᵈ_{X/k}` of a smooth proper geometrically connected curve of genus
zero is representable, whether or not the curve has a rational point. -/
theorem hasPicardComponent_of_genus_eq_zero
    {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (d : ℤ) : HasPicardComponent (X ↘ Spec (.of k)) d :=
  (X.relativePicardDegreeFppfSubfunctorRepresentableByOfGenusEqZero hg d).isRepresentable

/-- **Every degree component of the Picard scheme of a genus-zero curve is a point.** For a smooth
proper geometrically connected curve `X` of genus zero over `k`, with or without a rational point,
the structure morphism of `picardComponent (X ↘ Spec k) d` to `Spec k` is an isomorphism for every
`d`. For the pointless real conic this includes `Pic¹_{X/ℝ} ≅ Spec ℝ`, although no line bundle on
`X` has degree one. -/
theorem isIso_picardComponent_hom_of_genus_eq_zero
    {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (d : ℤ) [HasPicardComponent (X ↘ Spec (.of k)) d] :
    IsIso (picardComponent (X ↘ Spec (.of k)) d).hom := by
  let e := (picardComponentRepresentableBy (X ↘ Spec (.of k)) d).uniqueUpToIso
    (X.relativePicardDegreeFppfSubfunctorRepresentableByOfGenusEqZero hg d)
  rw [← Over.w e.hom]
  -- The target of `e` is `Over.mk (𝟙 (Spec k))`, whose structure morphism is the identity.
  exact IsIso.comp_isIso' inferInstance (IsIso.id _)

end AlgebraicGeometry.Scheme
