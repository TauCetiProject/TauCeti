/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Representability
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Decomposition
import TauCeti.AlgebraicGeometry.LineBundle.Zariski.Cohomology
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.DensePoints
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Divisor
import TauCeti.AlgebraicGeometry.PicardFunctor.NonspecialTranslate
import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf
import TauCeti.AlgebraicGeometry.Sites.Big.GroupOpenRepresentability
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# The Picard scheme of a smooth proper curve over a separably closed field

A smooth proper geometrically connected curve `X` over a separably closed field `k` has a Picard
scheme (`hasPicardScheme_of_isSepClosed`): the relative Picard fppf sheaf of `X` over `k` is
representable. The genus of `X` is arbitrary.

The proof covers the relative Picard functor by translates of one open chart. The chart is the open
subscheme of the Hilbert scheme of points of `X` of degree the genus which represents the classes
that are rank-one nonspecial at every point (`nonspecialDivisorSchemeRepresentableBy`). Every
field-valued class has a translate by a line bundle on `X` which is nonspecial, so the translates
cover. The relative Picard presheaf is already an fppf sheaf, because `X` has a rational point.

The degree decomposition of the Picard scheme then represents each `Picᵈ`, and in particular `Pic⁰`,
by an open and closed subscheme (`hasPicardComponent_of_isSepClosed`). The chart is smooth of
relative dimension the genus, and hence so are the Picard scheme and each of its degree components
(`smoothOfRelativeDimension_picardScheme_of_isSepClosed`,
`smoothOfRelativeDimension_picardComponent_of_isSepClosed`).

## References

* S. L. Kleiman, *The Picard scheme*, in *FGA Explained*, Theorem 4.8.
* [The Stacks Project, Tag 0B95](https://stacks.math.columbia.edu/tag/0B95)
* J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Presheaf

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The relative Picard presheaf with values in groups. -/
private abbrev groupPresheaf : (Over S)ᵒᵖ ⥤ GrpCat.{u + 1} :=
  relativePicardPresheaf f ⋙ forget₂ CommGrpCat GrpCat

/-- Forgetting the additive or the multiplicative group law gives the same presheaf of sets. -/
private def addPresheafForgetIso : relativePicardAddPresheaf f ⋙ forget AddCommGrpCat ≅
    groupPresheaf f ⋙ forget GrpCat :=
  Functor.isoWhiskerRight (eqToIso (relativePicardAddPresheaf_eq f)) _ ≪≫
    NatIso.ofComponents (fun T ↦ Equiv.toIso
      (Additive.toMul (α := (relativePicardPresheaf f).obj T))) (fun _ ↦ rfl)

private theorem small_lineBundleClass (Y : Scheme.{u}) : Small.{u} (LineBundleClass Y) :=
  small_of_injective (LineBundleClass.unitsH1MulEquiv Y).injective

private theorem small_groupPresheaf :
    FunctorToTypes.Small.{u} (groupPresheaf f ⋙ forget GrpCat) := fun T ↦
  have := small_lineBundleClass (pullback T.unop.hom f)
  small_of_surjective (β := (relativePicardPresheaf f).obj T) QuotientGroup.mk_surjective

end Presheaf

section Field

variable {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]

/-- Over a field, a line bundle with `h⁰ = 1` and `h¹ = 0` is nonspecial at the point of the
base. -/
private theorem rankOneNonspecialLocus_eq_univ_of_field [CompactSpace Y] [QuasiSeparatedSpace Y]
    (N : InvertibleSheaf Y) (h₀ : finrank K (Scheme.Modules.Cohomology N.obj 0) = 1)
    (h₁ : Subsingleton (Scheme.Modules.Cohomology N.obj 1)) :
    N.rankOneNonspecialLocus (Y ↘ Spec (.of K)) = Set.univ := by
  refine Set.eq_univ_of_forall fun s ↦ (N.mem_rankOneNonspecialLocus_iff _ s).2 ⟨?_, ?_⟩
  · rw [Scheme.Modules.fiberCohomologyFinrank_eq_finrank_cohomology, h₀]
  · exact (Scheme.Modules.subsingleton_cohomology_fiber_iff_of_field N.obj s 1).2 h₁

end Field

section Curve

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))

/-- The pullback of the open chart by a class is represented by its nonspecial locus. -/
private theorem exists_opens_chart {T : Over (Spec (.of k))}
    (x : (relativePicardPresheaf f).obj (op T)) :
    ∃ U : T.left.Opens, ∀ (W : Over (Spec (.of k))) (a : W ⟶ T),
      (∃ b : W ⟶ nonspecialDivisorScheme k X, (relativePicardPresheaf f).map a.op x =
        (relativePicardPresheaf f).map b.op (nonspecialDivisorClass k X)) ↔
          Set.range a.left ⊆ U := by
  refine ⟨⟨_, isOpen_relativePicardNonspecialLocus x⟩, fun W a ↦ ?_⟩
  have h : Set.range a.left ⊆ relativePicardNonspecialLocus f x ↔
      relativePicardNonspecialLocus f ((relativePicardPresheaf f).map a.op x) = Set.univ := by
    rw [relativePicardNonspecialLocus_map, Set.preimage_eq_univ_iff]
  refine Iff.trans ⟨?_, fun hx ↦ ?_⟩ h.symm
  · rintro ⟨b, hb⟩
    rw [hb, relativePicardNonspecialLocus_map, relativePicardNonspecialLocus_nonspecialDivisorClass,
      Set.preimage_univ]
  · exact (exists_map_nonspecialDivisorClass_eq k X hx).imp fun _ h ↦ h.symm

/-- Every field-valued class has a translate by a class over the base in the open chart. -/
private theorem exists_translate_chart [IsSepClosed k] (K : Type u) [Field K]
    (s : Spec (.of K) ⟶ Spec (.of k)) (x : (relativePicardPresheaf f).obj (op (Over.mk s))) :
    ∃ (g : (relativePicardPresheaf f).obj (op (Over.mk (𝟙 (Spec (.of k))))))
      (b : Over.mk s ⟶ nonspecialDivisorScheme k X),
      (relativePicardPresheaf f).map (Over.mkIdTerminal.from (Over.mk s)).op g * x =
        (relativePicardPresheaf f).map b.op (nonspecialDivisorClass k X) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective s
  let _ : Algebra k K := φ.hom.toAlgebra
  let _ : (pullback (Spec.map φ) f).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  obtain ⟨M, N, h₀, h₁, hN⟩ := exists_nonspecial_groundField_translate K x
  have : IsProper (pullback (Spec.map φ) f ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (pullback.fst _ _))
  have : CompactSpace ↥(pullback (Spec.map φ) f) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (Spec.map φ) f)
  have : QuasiSeparatedSpace ↥(pullback (Spec.map φ) f) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (Spec.map φ) f)
  let t := Over.mkIdTerminal.from (Over.mk (Spec.map φ))
  let g : (relativePicardPresheaf f).obj (op (Over.mk (𝟙 (Spec (.of k))))) :=
    QuotientGroup.mk (LineBundleClass.pullback (pullback.snd (𝟙 _) f) (LineBundleClass.mk M))
  have hg : (relativePicardPresheaf f).map t.op g = QuotientGroup.mk
      (LineBundleClass.pullback (pullback.snd (Spec.map φ) f) (LineBundleClass.mk M)) := by
    refine (relativePicardPresheaf_map_mk f t.op _).trans ?_
    rw [LineBundleClass.pullback_comp]
    congr 2
    simp
  have hloc : relativePicardNonspecialLocus f (T := Over.mk (Spec.map φ))
      (QuotientGroup.mk (LineBundleClass.mk N)) = Set.univ :=
    (relativePicardNonspecialLocus_mk f (T := Over.mk (Spec.map φ)) N).trans
      (rankOneNonspecialLocus_eq_univ_of_field N h₀ h₁)
  obtain ⟨b, hb⟩ := exists_map_nonspecialDivisorClass_eq k X hloc
  refine ⟨g, b, ?_⟩
  rw [hb, hg]
  exact (mul_comm (G := (relativePicardPresheaf f).obj (op (Over.mk (Spec.map φ)))) _ _).trans
    hN.symm

/-- The comparison of the relative Picard presheaf with its fppf sheafification is an isomorphism,
because the curve has a rational point. -/
private theorem isIso_relativePicardToFppfSheaf_of_isSepClosed [IsSepClosed k] :
    IsIso (relativePicardToFppfSheaf f) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  obtain ⟨x₀, hx₀⟩ := (Scheme.Hom.denseRange_rationalSections f).nonempty
  exact isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms f x₀ hx₀
    (hasTrivialRigidifiedAutomorphisms_of_universallyClosed f x₀ hx₀)

/-- The relative Picard presheaf, as a presheaf of sets, is its fppf sheafification. -/
private def groupPresheafForgetIso [IsSepClosed k] : groupPresheaf f ⋙ forget GrpCat ≅
    (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  have := isIso_relativePicardToFppfSheaf_of_isSepClosed k X
  (addPresheafForgetIso f).symm ≪≫
    Functor.isoWhiskerRight (asIso (relativePicardToFppfSheaf f)) (forget AddCommGrpCat)

private theorem isSheaf_groupPresheaf [IsSepClosed k] :
    Presheaf.IsSheaf (Scheme.zariskiTopology.over (Spec (.of k)))
      (groupPresheaf f ⋙ forget GrpCat) := by
  have h := (Presheaf.isSheaf_of_iso_iff (groupPresheafForgetIso k X)).2
    ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).1
      (relativePicardFppfSheaf f).property)
  exact (isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_of_le _
    (GrothendieckTopology.over_mono Scheme.zariskiTopology_le_fppfTopology _)
    ((isSheaf_iff_isSheaf_of_type _ _).1 h))

/-- **A smooth proper geometrically connected curve over a separably closed field has a Picard
scheme.** The relative Picard fppf sheaf is representable, in every genus. -/
instance hasPicardScheme_of_isSepClosed [IsSepClosed k] : HasPicardScheme f := by
  have := small_groupPresheaf f
  have hrep : (groupPresheaf f ⋙ forget GrpCat).IsRepresentable :=
    Scheme.LocalRepresentability.isRepresentable_of_translates (groupPresheaf f)
      (isSheaf_groupPresheaf k X) (A := nonspecialDivisorScheme k X) (nonspecialDivisorClass k X)
      (fun _ _ h ↦ map_nonspecialDivisorClass_injective k X _ h)
      (fun _ _ x ↦ (exists_opens_chart k X x).imp fun _ h W _ a ↦ h W a)
      (exists_translate_chart k X)
  exact ((Functor.representableBy _).ofIso (groupPresheafForgetIso k X)).isRepresentable

/-- Every point of the Picard scheme of a smooth proper geometrically connected curve over a
separably closed field lies in an open subscheme isomorphic to the scheme of nonspecial divisors
of degree the genus. -/
theorem exists_isOpenImmersion_nonspecialDivisorScheme [IsSepClosed k]
    (t : (picardScheme f).left) :
    ∃ ψ : nonspecialDivisorScheme k X ⟶ picardScheme f,
      IsOpenImmersion ψ.left ∧ t ∈ Set.range ψ.left :=
  Scheme.LocalRepresentability.exists_isOpenImmersion_of_translates (groupPresheaf f)
    (nonspecialDivisorClass k X)
    (fun _ _ h ↦ map_nonspecialDivisorClass_injective k X _ h)
    (fun _ _ x ↦ (exists_opens_chart k X x).imp fun _ h W _ a ↦ h W a)
    (exists_translate_chart k X)
    ((picardSchemeRepresentableBy f).ofIso (groupPresheafForgetIso k X).symm) t

/-- Every degree component `Picᵈ` of the Picard functor of a smooth proper geometrically connected
curve over a separably closed field is representable. For `d = 0` this is the Jacobian, as a
scheme. -/
theorem hasPicardComponent_of_isSepClosed [IsSepClosed k] (d : ℤ) : HasPicardComponent f d :=
  inferInstance

/-- The Picard scheme of a smooth proper geometrically connected curve over a separably closed
field is smooth, of relative dimension the genus. -/
theorem smoothOfRelativeDimension_picardScheme_of_isSepClosed [IsSepClosed k] :
    SmoothOfRelativeDimension
      (finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1))
      (picardScheme f).hom := by
  choose ψ hψ ht using exists_isOpenImmersion_nonspecialDivisorScheme k X
  let 𝒰 : (picardScheme f).left.OpenCover := Scheme.Cover.mkOfCovers (picardScheme f).left
    (fun _ ↦ (nonspecialDivisorScheme k X).left) (fun t ↦ (ψ t).left) (fun t ↦ ⟨t, ht t⟩) hψ
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension _) 𝒰 fun t ↦ ?_
  have h := smoothOfRelativeDimension_nonspecialDivisorScheme k X
  rwa [← Over.w (ψ t)] at h

/-- Every degree component of the Picard scheme of a smooth proper geometrically connected curve
over a separably closed field, and in particular its Jacobian, is smooth of relative dimension the
genus. -/
theorem smoothOfRelativeDimension_picardComponent_of_isSepClosed [IsSepClosed k] (d : ℤ) :
    SmoothOfRelativeDimension
      (finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1))
      (picardComponent f d).hom := by
  have h := smoothOfRelativeDimension_picardScheme_of_isSepClosed k X
  let e := picardSchemeDegreeLocusIso f (isLocallyConstant_picardSchemeDegree f) d
  rw [← Over.w e.inv]
  exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension _) e.inv.left
    _).2 (IsZariskiLocalAtSource.comp h _)

end Curve

end

end TauCeti.AlgebraicGeometry
