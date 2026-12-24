/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Hilbert.Curve.RelativeDivisor
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Over
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Basic
import TauCeti.AlgebraicGeometry.Hilbert.Curve.Geometry
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Surjective
import TauCeti.AlgebraicGeometry.PicardFunctor.FinitePresentation
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
import TauCeti.AlgebraicGeometry.Pullback.FieldValued
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.GeometricallyIntegral
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.Topology.KrullDimension.Basic

/-!
# The locus of effective classes in a Picard component of a curve

Let `f : X ⟶ Spec k` be a smooth proper geometrically connected curve over a field `k`, whose
degree-`d` Picard component `Picᵈ_{X/k}` is representable. The locus `W_d ⊆ Picᵈ_{X/k}` of
**effective classes** is the scheme-theoretic image of the Abel morphism `Hilbᵈ_{X/k} ⟶ Picᵈ_{X/k}`,
`D ↦ 𝒪(D)`. No rational point of the curve is assumed.

As the image of the geometrically integral scheme `Hilbᵈ_{X/k}`, the closed subscheme `W_d` is
geometrically integral. The Abel morphism maps onto it, so over an algebraically closed field `K`
the `K`-points of `W_d` are the classes of the line bundles of degree `d` on `X_K` with a nonzero
global section. Over any extension `K` of `k`, the class of a line bundle of degree `d` on `X_K`
lies on `W_d` exactly when the line bundle has a nonzero global section.

If `X` has genus `g`, then `W_d` has dimension at most `d`, while `Picᵈ_{X/k}` has
dimension `g`, so `W_d` is all of `Picᵈ_{X/k}` exactly when `g ≤ d`.

For `g > 0`, the closed subscheme `W_{g-1}` is the one underlying the theta divisor. That it is an
effective Cartier divisor is not proved here.

The results which use that `Picᵈ_{X/k}` is proper also assume that `Pic⁰_{X/k}` is representable.

## Main declarations

* `TauCeti.AlgebraicGeometry.hilbertAbelMorphism`: the Abel morphism `Hilbᵈ_{X/k} ⟶ Picᵈ_{X/k}`;
* `TauCeti.AlgebraicGeometry.effectivePicardLocus`, `effectivePicardLocusι`: the locus `W_d` and
  its closed immersion into `Picᵈ_{X/k}`;
* `TauCeti.AlgebraicGeometry.geometricallyIntegral_effectivePicardLocus`: `W_d` is geometrically
  integral;
* `TauCeti.AlgebraicGeometry.exists_comp_effectivePicardLocusι_eq_iff`: over any extension of
  `k`, the class of a line bundle of degree `d` lies on `W_d` exactly when the line bundle has a
  nonzero global section;
* `TauCeti.AlgebraicGeometry.exists_comp_effectivePicardLocusι_eq_iff_exists`: the geometric
  points of `W_d` are the classes of line bundles with a nonzero global section;
* `TauCeti.AlgebraicGeometry.isIso_effectivePicardLocusι_iff`: `W_d` is all of `Picᵈ_{X/k}`
  exactly when `d` is at least the genus.

## References

* J. S. Milne, *Abelian varieties* (2008), Part III, *Jacobian varieties*, Section 6, for the theta
  divisor.
* The Stacks Project, *Picard schemes of curves*,
  [Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0).
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

section Locus

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

local instance isRepresentableHilbertFunctorCurve (d : ℕ) : (hilbertFunctor f d).IsRepresentable :=
  Hilbert.isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper f d

variable (d : ℕ) [HasPicardComponent f d]

/-- The **Abel morphism** `Hilbᵈ_{X/k} ⟶ Picᵈ_{X/k}` of a curve `X` over a field, sending an
effective divisor `D` of degree `d` to the class of `𝒪(D)`. -/
def hilbertAbelMorphism : (hilbertFunctor f d).reprX ⟶ picardComponent f d :=
  abelMorphismOfDegree f (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f d)
    (picardComponentRepresentableBy f d)

/-- The Abel morphism of the Hilbert scheme is the Abel morphism of the chosen representations of
the divisor functor and of the Picard component. -/
theorem hilbertAbelMorphism_def : hilbertAbelMorphism f d =
    abelMorphismOfDegree f (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f d)
      (picardComponentRepresentableBy f d) :=
  (rfl)

/-- The **locus of effective classes** `W_d` in the degree-`d` Picard component of a curve `X` over
a field `k`, as a scheme over `k`: the scheme-theoretic image of the Abel morphism
`Hilbᵈ_{X/k} ⟶ Picᵈ_{X/k}`. -/
def effectivePicardLocus : Over (Spec (.of k)) :=
  (hilbertAbelMorphism f d).imageOver

/-- The inclusion of the locus `W_d` of effective classes into `Picᵈ_{X/k}`. -/
def effectivePicardLocusι : effectivePicardLocus f d ⟶ picardComponent f d :=
  (hilbertAbelMorphism f d).imageιOver

/-- The Abel morphism as a morphism onto the locus `W_d` of effective classes. -/
def toEffectivePicardLocus : (hilbertFunctor f d).reprX ⟶ effectivePicardLocus f d :=
  (hilbertAbelMorphism f d).toImageOver

/-- The Abel morphism factors through the locus of effective classes. -/
@[reassoc (attr := simp)]
theorem toEffectivePicardLocus_comp_effectivePicardLocusι :
    toEffectivePicardLocus f d ≫ effectivePicardLocusι f d = hilbertAbelMorphism f d :=
  (hilbertAbelMorphism f d).toImageOver_imageιOver

/-- The locus of effective classes is a closed subscheme of the Picard component. -/
instance isClosedImmersion_effectivePicardLocusι :
    IsClosedImmersion (effectivePicardLocusι f d).left :=
  inferInstanceAs (IsClosedImmersion (hilbertAbelMorphism f d).imageιOver.left)

/-- The ideal sheaf of the locus of effective classes is the kernel of the Abel morphism. -/
theorem ker_effectivePicardLocusι :
    (effectivePicardLocusι f d).left.ker = (hilbertAbelMorphism f d).left.ker := by
  rw [effectivePicardLocusι, Over.Hom.imageιOver_left]
  exact Scheme.IdealSheafData.ker_subschemeι _

omit [GeometricallyConnected f] [HasPicardComponent f d] in
private theorem isNoetherian_reprX_hilbertFunctor : IsNoetherian (hilbertFunctor f d).reprX.left :=
  have := Hilbert.isProper_reprX_hilbertFunctor_of_isProper f d
  isNoetherian_of_finiteType (hilbertFunctor f d).reprX.hom

private theorem quasiCompact_hilbertAbelMorphism :
    QuasiCompact (hilbertAbelMorphism f d).left :=
  have := isNoetherian_reprX_hilbertFunctor f d
  quasiCompact_of_noetherianSpace_source _

/-- **The locus of effective classes is geometrically integral.** In particular it is
irreducible. -/
theorem geometricallyIntegral_effectivePicardLocus :
    GeometricallyIntegral (effectivePicardLocus f d).hom := by
  have := quasiCompact_hilbertAbelMorphism f d
  have : GeometricallyIntegral ((hilbertAbelMorphism f d).left ≫ (picardComponent f d).hom) := by
    rw [Over.w]
    exact Hilbert.geometricallyIntegral_reprX_hilbertFunctor_of_isProper f d
  exact (hilbertAbelMorphism f d).left.geometricallyIntegral_imageι_comp (picardComponent f d).hom

/-- The locus of effective classes is an integral scheme. -/
instance isIntegral_effectivePicardLocus : IsIntegral (effectivePicardLocus f d).left :=
  have := geometricallyIntegral_effectivePicardLocus f d
  GeometricallyIntegral.isIntegral_of_subsingleton (effectivePicardLocus f d).hom

section Proper

variable [HasPicardComponent f 0]

/-- The Abel morphism from the Hilbert scheme of a curve over a field is proper. -/
instance isProper_hilbertAbelMorphism : IsProper (hilbertAbelMorphism f d).left := by
  have := isProper_picardComponent_of_field f d
  have : IsProper ((hilbertAbelMorphism f d).left ≫ (picardComponent f d).hom) := by
    rw [Over.w]
    exact Hilbert.isProper_reprX_hilbertFunctor_of_isProper f d
  exact .of_comp _ (picardComponent f d).hom

/-- The locus of effective classes is proper over the field. -/
instance isProper_effectivePicardLocus : IsProper (effectivePicardLocus f d).hom := by
  have := isProper_picardComponent_of_field f d
  rw [← Over.w (effectivePicardLocusι f d)]
  infer_instance

/-- The morphism from the Hilbert scheme onto the locus of effective classes is proper. -/
instance isProper_toEffectivePicardLocus : IsProper (toEffectivePicardLocus f d).left := by
  have : IsProper ((toEffectivePicardLocus f d).left ≫ (effectivePicardLocus f d).hom) := by
    rw [Over.w]
    exact Hilbert.isProper_reprX_hilbertFunctor_of_isProper f d
  exact .of_comp _ (effectivePicardLocus f d).hom

/-- The Abel morphism maps the Hilbert scheme onto the locus of effective classes. -/
instance surjective_toEffectivePicardLocus : Surjective (toEffectivePicardLocus f d).left := by
  rw [toEffectivePicardLocus, Over.Hom.toImageOver_left]
  exact ⟨(hilbertAbelMorphism f d).left.toImage_surjective_of_isClosed_range
    (hilbertAbelMorphism f d).left.isClosedMap.isClosed_range⟩

/-- The points of the locus of effective classes are the points in the image of the Abel
morphism. -/
theorem range_effectivePicardLocusι :
    Set.range (effectivePicardLocusι f d).left = Set.range (hilbertAbelMorphism f d).left := by
  rw [← toEffectivePicardLocus_comp_effectivePicardLocusι, Over.comp_left, Scheme.Hom.comp_base,
    TopCat.coe_comp, (toEffectivePicardLocus f d).left.surjective.range_comp]

section FieldPoint

variable {K : Type u} [Field K] {g : Spec (.of K) ⟶ Spec (.of k)}

variable {f d} in
/-- Over an algebraically closed field, a line bundle whose class lies on `W_d` has a nonzero
global section, because points of `W_d` lift to the Hilbert scheme. -/
private theorem nontrivial_sections_of_comp_effectivePicardLocusι [IsAlgClosed K]
    {L : InvertibleSheaf (pullback g f)} (p : Over.mk g ⟶ effectivePicardLocus f d)
    (hL : (relativePicardToFppfSheaf f).app (op (Over.mk g))
        (relativePicardAddPresheafMk f (op (Over.mk g)) (LineBundleClass.mk L)) =
      ((picardComponentRepresentableBy f d).homEquiv (p ≫ effectivePicardLocusι f d)).val) :
    Nontrivial Γ(L.obj, ⊤) := by
  rw [← mem_range_abelMapOfDegreeToPicardDegreeFppf_app_iff f g hL,
    ← exists_comp_abelMorphismOfDegree_eq_iff f
      (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f d),
    ← hilbertAbelMorphism_def]
  -- The Hilbert scheme maps onto `W_d`, so the `K`-point `p` of `W_d` lifts to it.
  obtain ⟨x, hx⟩ := ((toEffectivePicardLocus f d).left.exists_comp_eq_iff_mem_range p.left).mpr
    ((toEffectivePicardLocus f d).left.surjective _)
  refine ⟨Over.homMk x ?_, ?_⟩
  · rw [← Over.w (toEffectivePicardLocus f d), reassoc_of% hx, Over.w p]
  · rw [← toEffectivePicardLocus_comp_effectivePicardLocusι, ← Category.assoc]
    exact congrArg (· ≫ _) (Over.OverMorphism.ext hx)

open scoped FieldValuedPullback in
variable {f d} in
/-- **The field-valued points of the locus of effective classes.** Let `K` be a field and `q` a
`K`-point of `Picᵈ_{X/k}` which is the class of a line bundle `L` on `X_K`. Then `q` lies on `W_d`
exactly when `L` has a nonzero global section. If `K` is algebraically closed, every `K`-point is
the class of a line bundle, by `exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed`. -/
theorem exists_comp_effectivePicardLocusι_eq_iff {q : Over.mk g ⟶ picardComponent f d}
    {L : InvertibleSheaf (pullback g f)}
    (hL : (relativePicardToFppfSheaf f).app (op (Over.mk g))
        (relativePicardAddPresheafMk f (op (Over.mk g)) (LineBundleClass.mk L)) =
      ((picardComponentRepresentableBy f d).homEquiv q).val) :
    (∃ p : Over.mk g ⟶ effectivePicardLocus f d, p ≫ effectivePicardLocusι f d = q) ↔
      Nontrivial Γ(L.obj, ⊤) := by
  constructor
  · rintro ⟨p, rfl⟩
    -- Global sections commute with extension to an algebraic closure, where `p` lifts to the
    -- Hilbert scheme.
    let φ := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    let j : Over.mk (φ ≫ g) ⟶ Over.mk g := Over.homMk φ
    let h : pullback (φ ≫ g) f ⟶ pullback g f := ((Over.pullback f).map j).left
    have hL' := congrArg ((relativePicardFppfSheaf f).obj.map j.op) hL
    rw [relativePicardFppfSheaf_map_toFppfSheaf_mk, LineBundleClass.pullback_mk] at hL'
    have hj := (picardComponentRepresentableBy f d).homEquiv_comp j (p ≫ effectivePicardLocusι f d)
    rw [← Category.assoc] at hj
    have hΓ := nontrivial_sections_of_comp_effectivePicardLocusι (j ≫ p)
      (hL'.trans (congrArg Subtype.val hj).symm)
    rw [InvertibleSheaf.pullback_obj_obj] at hΓ
    have H : IsPullback h (pullback _ f ↘ Spec (.of (AlgebraicClosure K)))
        (pullback g f ↘ Spec (.of K)) φ :=
      Over.isPullback_pullback_map_left f j
    have : CompactSpace ↥(pullback g f) :=
      QuasiCompact.compactSpace_of_compactSpace (pullback g f ↘ Spec (.of K))
    by_contra hL0
    have : Subsingleton (Scheme.Modules.Cohomology L.obj 0) :=
      have := not_nontrivial_iff_subsingleton.mp hL0
      (Scheme.Modules.cohomologyZeroEquiv L.obj).toEquiv.subsingleton
    have := (linearEquivTensorCohomologyZeroPullback (X := pullback g f) H L.obj).symm.subsingleton
    exact not_subsingleton _ (Scheme.Modules.cohomologyZeroEquiv
      ((Scheme.Modules.pullback h).obj L.obj)).symm.toEquiv.subsingleton
  · intro hΓ
    rw [← mem_range_abelMapOfDegreeToPicardDegreeFppf_app_iff f g hL,
      ← exists_comp_abelMorphismOfDegree_eq_iff f
        (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f d),
      ← hilbertAbelMorphism_def] at hΓ
    obtain ⟨x, rfl⟩ := hΓ
    exact ⟨x ≫ toEffectivePicardLocus f d, by simp⟩

/-- A geometric point of `Picᵈ_{X/k}` lies on the locus `W_d` of effective classes exactly when it
is the class of a line bundle with a nonzero global section. -/
theorem exists_comp_effectivePicardLocusι_eq_iff_exists [IsAlgClosed K]
    (q : Over.mk g ⟶ picardComponent f d) :
    (∃ p : Over.mk g ⟶ effectivePicardLocus f d, p ≫ effectivePicardLocusι f d = q) ↔
      ∃ L : InvertibleSheaf (pullback g f), Nontrivial Γ(L.obj, ⊤) ∧
        (relativePicardToFppfSheaf f).app (op (Over.mk g))
            (relativePicardAddPresheafMk f (op (Over.mk g)) (LineBundleClass.mk L)) =
          ((picardComponentRepresentableBy f d).homEquiv q).val := by
  refine ⟨fun h ↦ ?_, fun ⟨L, hΓ, hL⟩ ↦ (exists_comp_effectivePicardLocusι_eq_iff hL).mpr hΓ⟩
  obtain ⟨a, ha⟩ := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed f g
    ((picardComponentRepresentableBy f d).homEquiv q).val
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  exact ⟨L, (exists_comp_effectivePicardLocusι_eq_iff ha).mp h, ha⟩

end FieldPoint

/-- The locus `W_d` of effective classes has dimension at most `d`. -/
theorem topologicalKrullDim_effectivePicardLocus_le :
    topologicalKrullDim (effectivePicardLocus f d).left ≤ d := by
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton (f := f)
  exact ((toEffectivePicardLocus f d).left.isClosedMap.specializingMap
    |>.topologicalKrullDim_le_of_surjective (toEffectivePicardLocus f d).left.surjective).trans
    (Hilbert.topologicalKrullDim_reprX_hilbertFunctor_of_isProper f d).le

end Proper

end Locus

section Genus

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]
  (d : ℕ) [HasPicardComponent (X ↘ Spec (.of k)) 0] [HasPicardComponent (X ↘ Spec (.of k)) d]

/-- The locus `W_d` of effective classes is the whole Picard component as soon as it contains all
its points, because the Picard component is reduced. -/
theorem isIso_effectivePicardLocusι_of_surjective
    [Surjective (effectivePicardLocusι (X ↘ Spec (.of k)) d).left] :
    IsIso (effectivePicardLocusι (X ↘ Spec (.of k)) d) := by
  have := smoothOfRelativeDimension_picardComponent_of_field k X d
  have : Smooth (picardComponent (X ↘ Spec (.of k)) d).hom :=
    SmoothOfRelativeDimension.smooth (X.genus k) _
  have : IsReduced (picardComponent (X ↘ Spec (.of k)) d).left :=
    (picardComponent (X ↘ Spec (.of k)) d).hom.isReduced_of_smooth
  have : IsIso ((Over.forget _).map (effectivePicardLocusι (X ↘ Spec (.of k)) d)) :=
    isIso_of_isClosedImmersion_of_surjective (effectivePicardLocusι (X ↘ Spec (.of k)) d).left
  exact isIso_of_reflects_iso _ (Over.forget _)

/-- **The locus `W_d` of effective classes is the whole Picard component exactly when `d` is at
least the genus.** -/
theorem isIso_effectivePicardLocusι_iff :
    IsIso (effectivePicardLocusι (X ↘ Spec (.of k)) d) ↔ X.genus k ≤ d := by
  constructor
  · intro h
    have := smoothOfRelativeDimension_picardComponent_of_field k X d
    have : IsIso (effectivePicardLocusι (X ↘ Spec (.of k)) d).left :=
      inferInstanceAs
        (IsIso ((Over.forget _).map (effectivePicardLocusι (X ↘ Spec (.of k)) d)))
    have : Nonempty (picardComponent (X ↘ Spec (.of k)) d).left :=
      Nonempty.map (effectivePicardLocusι (X ↘ Spec (.of k)) d).left inferInstance
    have hdim := topologicalKrullDim_effectivePicardLocus_le (X ↘ Spec (.of k)) d
    rw [(effectivePicardLocusι (X ↘ Spec (.of k)) d).left.homeomorph.isHomeomorph
        |>.topologicalKrullDim_eq,
      topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := X.genus k)
        (picardComponent (X ↘ Spec (.of k)) d).hom] at hdim
    exact_mod_cast hdim
  · intro hd
    have : Surjective ((toEffectivePicardLocus (X ↘ Spec (.of k)) d).left ≫
        (effectivePicardLocusι (X ↘ Spec (.of k)) d).left) := by
      rw [← Over.comp_left, toEffectivePicardLocus_comp_effectivePicardLocusι,
        hilbertAbelMorphism_def]
      exact abelMorphismOfDegree_surjective_of_field k _ (by rwa [← Scheme.genus_def])
    have : Surjective (effectivePicardLocusι (X ↘ Spec (.of k)) d).left :=
      .of_comp (toEffectivePicardLocus (X ↘ Spec (.of k)) d).left _
    exact isIso_effectivePicardLocusι_of_surjective k X d

/-- In degrees below the genus, the locus of effective classes is a proper closed subset of the
Picard component. In positive genus `g` this applies to the locus `W_{g-1}` underlying the theta
divisor. -/
theorem range_effectivePicardLocusι_ne_univ (hd : d < X.genus k) :
    Set.range (effectivePicardLocusι (X ↘ Spec (.of k)) d).left ≠ Set.univ := by
  intro h
  have : Surjective (effectivePicardLocusι (X ↘ Spec (.of k)) d).left := ⟨Set.range_eq_univ.mp h⟩
  exact hd.not_ge ((isIso_effectivePicardLocusι_iff k X d).mp
    (isIso_effectivePicardLocusι_of_surjective k X d))

end Genus

end

end TauCeti.AlgebraicGeometry
