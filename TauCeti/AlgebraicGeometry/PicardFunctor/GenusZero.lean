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
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.RationalPoint
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.LineBundle.GenusZero.Degree
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.FiniteSeparableFibers
import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.CategoryTheory.Sites.KernelPair
import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# Ground-field points of the genus-zero Picard sheaf, the period and the index

Every integer labels a unique ground-field point of the relative Picard fppf sheaf
of a smooth proper geometrically connected genus-zero curve.
`picardSheafPointsDegreeEquivOfGenusZero` is the additive equivalence with `ℤ`
given by degree at the algebraic closure.
`picardSheafPointsDegreeEquivOfGenusZero_eq_iff` identifies its fibres with the
degree components.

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

Over a finite separable splitting field, use the twisting sheaf of the corresponding degree. The two
restrictions agree on each field component of the overlap by injectivity of the
Euler degree on genus-zero fibres. The fppf sheaf condition descends the class.

Uniqueness is detected after a finite field extension where the class is represented
by a line bundle. The same argument detects equality by degree at any field-valued point.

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
  have h1 : a = 1 :=
    LineBundleClass.eulerDegree_fieldValuedBaseChange_injective_of_smooth_of_genus_eq_zero hg
      (e ≫ g) (hd.trans (LineBundleClass.eulerDegree_one K).symm)
  have heq : (relativePicardFppfSheaf f₀).obj.map j.op s = 0 := by
    rw [← ha, h1, relativePicardAddPresheafMk_one, map_zero]
  have hcover := Scheme.generate_singleton_mem_fppfTopology_over_homMk_of_isFinite e (b := g) rfl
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
    let g := Spec.algebraMap k K
    ∀ a : (F).obj (op (Over.mk g)),
      a ∈ (relativePicardDegreeFppfSubfunctor f₀ d).obj (op (Over.mk g)) →
        (F).map (overlapFst g).op a = (F).map (overlapSnd g).op a := by
  intro g a ha
  let W := Over.mk (pullback.fst g g ≫ g)
  have h := (Spec.locallyOfFiniteType_and_formallyUnramified_algebraMap_iff k K).mpr
    ⟨inferInstance, inferInstance⟩
  have : LocallyOfFiniteType g := h.1
  have : FormallyUnramified (pullback.fst g g) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback g g).flip h.2
  obtain ⟨ι, L, hL, -, -, -, e, -⟩ := (isCoproductOfFiniteSeparableSpectra_def _).mp
    (pullback.fst g g).isCoproductOfFiniteSeparableSpectra_of_formallyUnramified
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
    hg (𝟙 S₀) hb ha⟩

private theorem groundFieldFiberDegree_injective
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    Function.Injective (groundFieldFiberDegree f₀) := by
  intro a b h
  exact eq_of_mem_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero hg (𝟙 S₀)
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

/-- A smooth proper geometrically connected genus-zero curve has an effective Cartier divisor of
degree two. -/
private theorem exists_isEffectiveCartier_finrank_eq_two_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    ∃ I : X.IdealSheafData, I.IsEffectiveCartier ∧ (I.subschemeι ≫ f₀).finrank default = 2 := by
  refine InvertibleSheaf.smoothCurveInstancesElim (k := k) (X := X) ?_
  intro _ _ _ _ _ _ _ _ _
  -- A line-bundle class of degree two exists with or without a rational point.
  obtain ⟨c, hc⟩ : ∃ c : LineBundleClass X, c.eulerDegree k = 2 := by
    by_cases hs : ∃ s : S₀ ⟶ X, s ≫ f₀ = 𝟙 S₀
    · obtain ⟨s, hs⟩ := hs
      exact LineBundleClass.eulerDegree_surjective_of_smooth_of_section hs 2
    · exact (LineBundleClass.mem_range_eulerDegree_iff_even_of_genus_eq_zero_of_no_section
        hg hs 2).2 even_two
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  rw [LineBundleClass.eulerDegree_mk] at hc
  -- By Riemann–Roch it has a nonzero section, whose zero divisor has degree two.
  have hpos : 0 < Module.finrank k (Scheme.Modules.Cohomology L.obj 0) := by
    have hdegree := L.eulerDegree_eq_finrank_sub k
    have htrivial := Scheme.Modules.finrank_cohomology_zero_trivial_pos k (X := X)
    omega
  obtain ⟨s, hs⟩ := (Scheme.Modules.finrank_cohomology_zero_pos_iff_of_isProper k L.obj).mp hpos
  obtain ⟨I, hI, -, hd⟩ := L.exists_isEffectiveCartier_eulerDegree_eq_of_ne_zero k s hs
  exact ⟨I, hI, by omega⟩

/-- On a smooth proper geometrically connected genus-zero curve without a rational point, every
effective Cartier divisor has even degree. -/
private theorem even_finrank_of_isEffectiveCartier_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (hs : ¬ ∃ s : S₀ ⟶ X, s ≫ f₀ = 𝟙 S₀) {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    Even ((I.subschemeι ≫ f₀).finrank default : ℤ) := by
  refine InvertibleSheaf.smoothCurveInstancesElim (k := k) (X := X) ?_
  intro _ _ _ _ _ _ _ _ _
  have := hI.isFinite_subschemeι_comp (f := f₀)
  rw [← hI.eulerDegree_inv_mk_toInvertibleSheaf k I default]
  exact (LineBundleClass.mem_range_eulerDegree_iff_even_of_genus_eq_zero_of_no_section
    hg hs _).1 ⟨_, rfl⟩

/-! The `k`-rational divisors of `Div_{X/k}(k)` are divisors on the base change
`Spec k ×_k X` of `X` along the identity, a smooth proper geometrically connected curve over `k`
of the same genus. -/

section BaseChange

/-- The base change of `X` along the identity of `Spec k`, as a scheme over `k`. -/
private noncomputable local instance : (pullback (𝟙 S₀) f₀).Over S₀ := ⟨pullback.fst _ _⟩

private local instance : IsProper (pullback (𝟙 S₀) f₀ ↘ S₀) :=
  inferInstanceAs (IsProper (pullback.fst _ _))

private local instance : SmoothOfRelativeDimension 1 (pullback (𝟙 S₀) f₀ ↘ S₀) :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst _ _))

private local instance : GeometricallyConnected (pullback (𝟙 S₀) f₀ ↘ S₀) :=
  inferInstanceAs (GeometricallyConnected (pullback.fst _ _))

omit [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))] in
/-- The base change `Spec k ×_k X` of `X` along the identity, isomorphic to `X` over `k`, has
the genus of `X`. -/
private theorem finrank_cohomology_one_trivial_pullback_id :
    Module.finrank k
        (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback (𝟙 S₀) f₀)).obj 1) =
      Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) := by
  have : (pullback.snd (𝟙 S₀) f₀).IsOver S₀ := ⟨pullback.condition.symm.trans (Category.comp_id _)⟩
  exact (pullback.snd (𝟙 S₀) f₀).finrank_cohomology_trivial_of_isIso k 1

/-- **A genus-zero curve has index dividing two**: it has an effective divisor of degree two over
`k`, with or without a rational point. -/
theorem curveIndex_dvd_two_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    curveIndex f₀ ∣ 2 := by
  obtain ⟨I, hI, hd⟩ := exists_isEffectiveCartier_finrank_eq_two_of_genus_eq_zero
    (X := pullback (𝟙 S₀) f₀) (finrank_cohomology_one_trivial_pullback_id.trans hg)
  refine curveIndex_dvd f₀
    ⟨⟨I, (mem_relativeEffectiveCartierSubfunctor_obj_iff f₀).2
      ((Scheme.IdealSheafData.isRelativeEffectiveCartier_iff_isEffectiveCartier I
        (pullback.fst (𝟙 S₀) f₀)).2 hI)⟩, ?_⟩
  exact (mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff f₀).2
    (funext fun s : S₀ ↦ (congrArg _ (Subsingleton.elim s default)).trans hd)

/-- **A genus-zero curve without a rational point has index two**: every effective divisor over `k`
has even degree, and some has degree two. Its period is one
(`curvePeriod_eq_one_of_genus_eq_zero`), so the period of a curve can be strictly smaller than its
index. -/
theorem curveIndex_eq_two_of_genus_eq_zero_of_no_section
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (hs : ¬ ∃ s : S₀ ⟶ X, s ≫ f₀ = 𝟙 S₀) :
    curveIndex f₀ = 2 := by
  refine Nat.dvd_antisymm (curveIndex_dvd_two_of_genus_eq_zero hg) ((dvd_curveIndex_iff f₀).2 ?_)
  have hs' : ¬ ∃ s : S₀ ⟶ pullback (𝟙 S₀) f₀, s ≫ (pullback (𝟙 S₀) f₀ ↘ S₀) = 𝟙 S₀ := by
    rintro ⟨s, hs'⟩
    refine hs ⟨s ≫ pullback.snd _ _, ?_⟩
    rw [Category.assoc, ← pullback.condition, Category.comp_id]
    exact hs'
  rintro d ⟨⟨I, hrel⟩, hd⟩
  have hI := (Scheme.IdealSheafData.isRelativeEffectiveCartier_iff_isEffectiveCartier I
    (pullback.fst (𝟙 S₀) f₀)).1 ((mem_relativeEffectiveCartierSubfunctor_obj_iff f₀).1 hrel)
  have h := even_finrank_of_isEffectiveCartier_of_genus_eq_zero
    (X := pullback (𝟙 S₀) f₀) (finrank_cohomology_one_trivial_pullback_id.trans hg) hs' hI
  have hd' : (I.subschemeι ≫ pullback (𝟙 S₀) f₀ ↘ S₀).finrank (default : S₀) = d :=
    congrFun ((mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff f₀).1 hd) (default : S₀)
  rw [hd'] at h
  exact (Int.even_natCast d).1 h |>.two_dvd

/-- **A genus-zero curve has index one exactly when it has a rational point**; otherwise its index
is two (`curveIndex_eq_two_of_genus_eq_zero_of_no_section`). -/
theorem curveIndex_eq_one_iff_exists_section_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    curveIndex f₀ = 1 ↔ ∃ s : S₀ ⟶ X, s ≫ f₀ = 𝟙 S₀ := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ ↦ curveIndex_eq_one_of_comp_eq_id f₀ s hs⟩
  by_contra hs
  rw [curveIndex_eq_two_of_genus_eq_zero_of_no_section hg hs] at h
  omega

end BaseChange

end GenusZero

end TauCeti.AlgebraicGeometry
