/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.DualNumber
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Nonvanishing
import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Nonspecial
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.DualNumber
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Finite
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf
import TauCeti.AlgebraicGeometry.Pullback.FieldValued
import TauCeti.AlgebraicGeometry.RationalPoint.PointSeparation
public import TauCeti.AlgebraicGeometry.TangentSpace.SplitSquareZero
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy

/-!
# The Abel–Jacobi embedding in positive genus

The represented Abel–Jacobi morphism of a smooth proper geometrically connected pointed curve
of positive genus is a closed immersion over an algebraically closed field. A rational point
has a degree-one divisor line bundle with a one-dimensional space of sections. Over the dual
numbers a deformation with the class of a constant graph must therefore be cut out by a unit
multiple of the constant section. The two graph ideals coincide, so the lift is constant.
The tangent criterion gives formal unramifiedness; the existing finiteness and universal
injectivity results then give the closed immersion.

## References

* J. S. Milne, *Jacobian Varieties*, Section 2.
* A. Delaval, J. Xu and S. Xu, [Jacobian Challenge: Abel–Jacobi map][AbelJacobiMap].

[AbelJacobiMap]: https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/AlgebraicGeometry/Curve/AbelJacobiMap.lean
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Limits Order Opposite
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

section ClosedImmersion

open scoped PullbackFirstProjection FieldValuedPullback

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))

section GraphComparison

local notation "Z" => pullback (𝟙 (Spec (CommRingCat.of k))) f
local notation "W[" A "]" => pullback (Spec.algebraMap k A) f

private theorem eq_of_graphDivisorIdealClass_eq_constant {A : Type u} [CommRing A] [Algebra k A]
    {x : Over.mk (Spec.algebraMap k A) ⟶ Over.mk f}
    (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f)
    (hg : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) > 0)
    (h : graphDivisorIdealClass f x =
      graphDivisorIdealClass f (Over.homMk (Spec.algebraMap k A) ≫ y)) :
    x = Over.homMk (Spec.algebraMap k A) ≫ y := by
  let p : Over.mk (Spec.algebraMap k A) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
    Over.homMk (Spec.algebraMap k A)
  let j : W[A] ⟶ Z := ((Over.pullback f).map p).left
  have H : IsPullback j (W[A] ↘ Spec (.of A)) (Z ↘ Spec (.of k)) (Spec.algebraMap k A) :=
    Over.isPullback_pullback_map_left f p
  have : GeometricallyConnected (Z ↘ Spec (.of k)) :=
    inferInstanceAs (GeometricallyConnected (pullback.fst (𝟙 (Spec (CommRingCat.of k))) f))
  have : GeometricallyConnected (W[A] ↘ Spec (.of A)) :=
    inferInstanceAs (GeometricallyConnected (pullback.fst (Spec.algebraMap k A) f))
  have : IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton (Z ↘ Spec (.of k))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have hgenus : letI := finiteDimensional_cohomology_one_trivial_of_smooth k Z
      0 < (Z).genus k := by
    have := finiteDimensional_cohomology_one_trivial_of_smooth k Z
    rw [Scheme.genus_def]
    exact (finrank_cohomology_trivial_pullback k k (X := X) (𝟙 (Spec (.of k))) 1).symm ▸ hg
  let hy := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension _
    (graphSection_fst y)
  let hx := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension _
    (graphSection_fst x)
  let L : InvertibleSheaf Z := hy.isEffectiveCartier.toInvertibleSheaf.dual
  let L' : InvertibleSheaf W[A] := (InvertibleSheaf.pullback j).obj L
  have hr : Module.finrank k Γ(L.obj, ⊤) = 1 :=
    (cohomologyZeroBaseLinearEquiv k Z L.obj).finrank_eq.symm.trans
      (Scheme.Hom.finrank_cohomology_zero_dual_ker_eq_one_of_genus_pos
        (Y := Z) (graphSection y) (graphSection_fst y) hgenus)
  obtain ⟨s, hs, hys⟩ := (L.exists_ne_zero_zeroIdealSheaf_eq_iff (graphSection y).ker).2
    ⟨hy.isEffectiveCartier, by rw [← LineBundleClass.inv_mk, inv_inv]⟩
  have hk : (graphSection (p ≫ y)).ker = (graphSection y).ker.comap j := ker_graphSection_comp p y
  have hclass : LineBundleClass.mk hx.isEffectiveCartier.toInvertibleSheaf =
      (LineBundleClass.mk L')⁻¹ := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_inv, ← LineBundleClass.inv_mk,
      inv_inv]
    simpa only [graphDivisorIdealClass_def] using h.trans (graphDivisorIdealClass_comp f p y)
  obtain ⟨t, htx⟩ := L'.exists_zeroIdealSheaf_eq hx.isEffectiveCartier hclass
  have ht (q : Spec (.of A)) : ((W[A] ↘ Spec (.of A)).fiberι q).pullbackSections L'.obj ⊤ t ≠ 0 :=
    L'.pullbackSections_fiberι_ne_zero_of_isRelativeEffectiveCartier t (htx.symm ▸ hx) q
  apply ker_graphSection_inj.mp
  rw [hk, ← htx, ← hys, ← L.zeroIdealSheaf_pullbackSections]
  exact L.zeroIdealSheaf_eq_zeroIdealSheaf_pullbackSections_of_finrank_one H hr hs t ht

end GraphComparison

variable {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
  {J : Over (Spec (.of k))}
  (hPic : ((relativePicardDegreeZeroFppfSheaf (X ↘ Spec (.of k))).obj ⋙
    forget AddCommGrpCat).RepresentableBy J)

/-- If a point of a positive genus curve over a `k`-algebra with trivial Picard group has the
same Abel–Jacobi image as the constant lift of the rational point `y`, it equals that lift. -/
theorem eq_constant_of_abelJacobi_eq_constant {A : Type u} [CommRing A] [Algebra k A]
    [Subsingleton (LineBundleClass (Spec (.of A)))]
    (hg : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) > 0)
    (x : Over.mk (Spec.algebraMap k A) ⟶ Over.mk f)
    (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f)
    (h : x ≫ abelJacobi f hx₀ hPic =
      Over.homMk (Spec.algebraMap k A) ≫ y ≫ abelJacobi f hx₀ hPic) :
    x = Over.homMk (Spec.algebraMap k A) ≫ y := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  have : Subsingleton (LineBundleClass (Over.mk (Spec.algebraMap k A)).left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of A))))
  have : IsIso (relativePicardToFppfSheaf f) :=
    isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms f x₀ hx₀
      (hasTrivialRigidifiedAutomorphisms_of_universallyClosed f x₀ hx₀)
  let p : Over.mk (Spec.algebraMap k A) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
    Over.homMk (Spec.algebraMap k A)
  have hxc := congrArg hPic.homEquiv (show x ≫ abelJacobi f hx₀ hPic =
    (p ≫ y) ≫ abelJacobi f hx₀ hPic from h.trans (Category.assoc _ _ _).symm)
  rw [homEquiv_comp_abelJacobi, homEquiv_comp_abelJacobi] at hxc
  have hinj := (ConcreteCategory.bijective_of_isIso
    ((relativePicardToFppfSheaf f).app (op (Over.mk (Spec.algebraMap k A))))).1
  exact eq_of_graphDivisorIdealClass_eq_constant y hg
    (graphDivisorIdealClass_eq_of_abelJacobiMapToPicZeroFppf_eq f hx₀ hinj x (p ≫ y) hxc)

/-- Over an algebraically closed field, the Abel–Jacobi map of a smooth proper geometrically
connected pointed curve of positive genus is a closed immersion into its Picard
representative. -/
theorem isClosedImmersion_abelJacobi_of_isAlgClosed [IsAlgClosed k]
    (hg : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) > 0) :
    IsClosedImmersion (abelJacobi f hx₀ hPic).left := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have hgenus (K : Type u) [Field K] (ξ : Spec (.of K) ⟶ Spec (.of k)) :
      Nontrivial (Cohomology (InvertibleSheaf.trivial (pullback ξ f)).obj 1) := by
    exact Module.nontrivial_of_finrank_pos
      ((finrank_cohomology_trivial_pullback k K (X := X) ξ 1).symm ▸ hg)
  have := universallyInjective_abelJacobi f hx₀ hPic hgenus
  let := CommGrpObj.ofRepresentableBy J _ hPic.toMultiplicative
  have : IsSeparated J.hom := isSeparated_of_grpObj J
  have := isFinite_abelJacobi f hx₀ hPic hgenus
  have hft : LocallyOfFiniteType ((abelJacobi f hx₀ hPic).left ≫ J.hom) := by
    rw [Over.w]
    have := SmoothOfRelativeDimension.smooth 1 f
    exact inferInstanceAs (LocallyOfFiniteType f)
  have : FormallyUnramified (abelJacobi f hx₀ hPic).left := by
    apply FormallyUnramified.of_constant_tangent _ J.hom
    intro x hx heq
    -- The tangent test is `Spec (DualNumber k)` over `Spec k` via the algebra map.
    have hp : (tangentTest k k).hom = Spec.algebraMap k (DualNumber k) := rfl
    let x' : Over.mk (Spec.algebraMap k (DualNumber k)) ⟶ Over.mk f :=
      Over.homMk x (by simpa only [Over.w] using hx)
    have h' := eq_constant_of_abelJacobi_eq_constant hx₀ hPic (A := DualNumber k) hg x'
      (tangentTestReduction k k ≫ x') (Over.OverMorphism.ext (by
        simpa only [Over.comp_left, Over.homMk_left, Category.assoc, x', hp] using heq))
    simpa only [Over.comp_left, Over.homMk_left, x', hp] using congrArg (fun z ↦ z.left) h'
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr
    ⟨inferInstance, (FormallyUnramified.mono_iff_universallyInjective _).mpr inferInstance⟩

end ClosedImmersion

end TauCeti.AlgebraicGeometry
