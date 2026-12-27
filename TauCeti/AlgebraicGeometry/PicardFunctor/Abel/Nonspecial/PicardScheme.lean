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
import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.DensePoints
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral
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
subscheme of the scheme of effective divisors of degree the genus which represents the classes
that are rank-one nonspecial at every point (`rankOneNonspecialDivisorSchemeRepresentableBy`). Every
field-valued class has a translate by a line bundle on `X` which is nonspecial, so the translates
cover. The relative Picard presheaf is already an fppf sheaf, because `X` has a rational point
(`isIso_relativePicardToFppfSheaf_of_isSepClosed`), so the Picard scheme represents
`T ↦ Pic(X_T) / Pic(T)` itself (`relativePicardGrpPresheafRepresentableBy`).

The degree decomposition of the Picard scheme then represents each `Picᵈ`, and in particular `Pic⁰`,
by an open and closed subscheme: instance search finds `HasPicardComponent f d` from
`hasPicardScheme_of_isSepClosed` and the degree-component instance of
`TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Decomposition`. The chart is smooth of
relative dimension the genus, and hence so are the Picard scheme and each of its degree components
(`smoothOfRelativeDimension_picardScheme_of_isSepClosed`,
`smoothOfRelativeDimension_picardComponent_of_isSepClosed`).

The covering by translates of a chart follows Milne's construction of the Jacobian, and the
Jacobian Challenge's construction of the Picard scheme from its cohomology chart; the gluing step is
`Scheme.LocalRepresentability.isRepresentable_of_translates`, adapted from the latter.

## References

* S. L. Kleiman, *The Picard scheme*, in *FGA Explained*, Theorem 4.8.
* [The Stacks Project, Tag 0B95](https://stacks.math.columbia.edu/tag/0B95)
* J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, §4.
* A. Delaval, J. Xu and S. Xu, [Jacobian Challenge: Group Representability][GroupRepresentability]
  and [Jacobian Challenge: Representing the Picard cohomology chart by a Hilbert
  open][ChartRepresentability].

[GroupRepresentability]: https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/AlgebraicGeometry/Group/Representability.lean
[ChartRepresentability]: https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/AlgebraicGeometry/Picard/ChartRepresentability.lean
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Curve

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))

section Chart

variable {k X} {d : ℕ} {D : Over (Spec (.of k))}
  (rD : (relativeEffectiveCartierDegreeSubfunctor (X ↘ Spec (.of k)) d).toFunctor.RepresentableBy
    D)
  (hd : X.genus k = d)

include hd in
/-- The pullback of the open chart by a class is represented by its rank-one nonspecial
locus. -/
private theorem exists_opens_chart {T : Over (Spec (.of k))}
    (x : (relativePicardPresheaf f).obj (op T)) :
    ∃ U : T.left.Opens, ∀ (W : Over (Spec (.of k))) (a : W ⟶ T),
      (∃ b : W ⟶ rankOneNonspecialDivisorScheme rD, (relativePicardPresheaf f).map a.op x =
        (relativePicardPresheaf f).map b.op (rankOneNonspecialDivisorClass rD)) ↔
          Set.range a.left ⊆ U := by
  refine ⟨⟨_, isOpen_relativePicardRankOneNonspecialLocus x⟩, fun W a ↦ ?_⟩
  have h : Set.range a.left ⊆ relativePicardRankOneNonspecialLocus f x ↔
      relativePicardRankOneNonspecialLocus f ((relativePicardPresheaf f).map a.op x) =
        Set.univ := by
    rw [relativePicardRankOneNonspecialLocus_map, Set.preimage_eq_univ_iff]
  refine Iff.trans ⟨?_, fun hx ↦ ?_⟩ h.symm
  · rintro ⟨b, hb⟩
    simp [hb]
  · exact (exists_map_rankOneNonspecialDivisorClass_eq rD hd hx).imp fun _ h ↦ h.symm

include hd in
/-- Every field-valued class has a translate by a class over the base in the open chart. -/
private theorem exists_translate_chart [IsSepClosed k] (K : Type u) [Field K]
    (s : Spec (.of K) ⟶ Spec (.of k)) (x : (relativePicardPresheaf f).obj (op (Over.mk s))) :
    ∃ (g : (relativePicardPresheaf f).obj (op (Over.mk (𝟙 (Spec (.of k))))))
      (b : Over.mk s ⟶ rankOneNonspecialDivisorScheme rD),
      (relativePicardPresheaf f).map (Over.mkIdTerminal.from (Over.mk s)).op g * x =
        (relativePicardPresheaf f).map b.op (rankOneNonspecialDivisorClass rD) := by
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
  have hloc : relativePicardRankOneNonspecialLocus f (T := Over.mk (Spec.map φ))
      (QuotientGroup.mk (LineBundleClass.mk N)) = Set.univ :=
    (relativePicardRankOneNonspecialLocus_mk f (T := Over.mk (Spec.map φ)) N).trans
      (N.rankOneNonspecialLocus_eq_univ_of_field h₀ h₁)
  obtain ⟨b, hb⟩ := exists_map_rankOneNonspecialDivisorClass_eq rD hd hloc
  refine ⟨g, b, ?_⟩
  rw [hb, hg]
  exact (mul_comm (G := (relativePicardPresheaf f).obj (op (Over.mk (Spec.map φ)))) _ _).trans
    hN.symm

end Chart

/-- The comparison of the relative Picard presheaf of a smooth proper geometrically connected curve
over a separably closed field with its fppf sheafification is an isomorphism, because the curve has
a rational point. -/
theorem isIso_relativePicardToFppfSheaf_of_isSepClosed [IsSepClosed k] :
    IsIso (relativePicardToFppfSheaf f) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  obtain ⟨x₀, hx₀⟩ := (Scheme.Hom.denseRange_rationalSections f).nonempty
  exact isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms f x₀ hx₀
    (hasTrivialRigidifiedAutomorphisms_of_universallyClosed f x₀ hx₀)

/-- The relative Picard presheaf, as a presheaf of sets, is its fppf sheafification. -/
private def groupPresheafForgetIso [IsSepClosed k] : relativePicardGrpPresheaf f ⋙ forget GrpCat ≅
    (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  have := isIso_relativePicardToFppfSheaf_of_isSepClosed k X
  (relativePicardAddPresheafForgetIso f).symm ≪≫
    Functor.isoWhiskerRight (asIso (relativePicardToFppfSheaf f)) (forget AddCommGrpCat)

private theorem isSheaf_groupPresheaf [IsSepClosed k] :
    Presheaf.IsSheaf (Scheme.zariskiTopology.over (Spec (.of k)))
      (relativePicardGrpPresheaf f ⋙ forget GrpCat) := by
  have h := (Presheaf.isSheaf_of_iso_iff (groupPresheafForgetIso k X)).2
    ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).1
      (relativePicardFppfSheaf f).property)
  exact (isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_of_le _
    (GrothendieckTopology.over_mono Scheme.zariskiTopology_le_fppfTopology _)
    ((isSheaf_iff_isSheaf_of_type _ _).1 h))

/-- **A smooth proper geometrically connected curve over a separably closed field has a Picard
scheme.** The relative Picard fppf sheaf is representable, in every genus. -/
instance hasPicardScheme_of_isSepClosed [IsSepClosed k] : HasPicardScheme f := by
  let rD := (relativeEffectiveCartierDegreeSubfunctor f (X.genus k)).toFunctor.representableBy
  have hrep : (relativePicardGrpPresheaf f ⋙ forget GrpCat).IsRepresentable :=
    Scheme.LocalRepresentability.isRepresentable_of_translates (relativePicardGrpPresheaf f)
      (isSheaf_groupPresheaf k X) (A := rankOneNonspecialDivisorScheme rD)
      (rankOneNonspecialDivisorClass rD)
      (fun _ _ h ↦ map_rankOneNonspecialDivisorClass_injective rD rfl _ h)
      (fun _ _ x ↦ (exists_opens_chart rD rfl x).imp fun _ h W _ a ↦ h W a)
      (exists_translate_chart rD rfl)
  exact ((Functor.representableBy _).ofIso (groupPresheafForgetIso k X)).isRepresentable

/-- The Picard scheme of a smooth proper geometrically connected curve over a separably closed
field represents the relative Picard presheaf `T ↦ Pic(X_T) / Pic(T)` itself, and not only its
fppf sheafification. -/
def relativePicardGrpPresheafRepresentableBy [IsSepClosed k] :
    (relativePicardGrpPresheaf f ⋙ forget GrpCat).RepresentableBy (picardScheme f) :=
  (picardSchemeRepresentableBy f).ofIso (groupPresheafForgetIso k X).symm

/-- A morphism to the Picard scheme corresponds to a relative Picard class whose image in the fppf
sheafification is the section that the morphism corresponds to under
`picardSchemeRepresentableBy`. -/
theorem relativePicardToFppfSheaf_app_relativePicardGrpPresheafRepresentableBy_homEquiv
    [IsSepClosed k] {T : Over (Spec (.of k))} (φ : T ⟶ picardScheme f) :
    (relativePicardToFppfSheaf f).app (op T) ((relativePicardAddPresheafForgetIso f).inv.app (op T)
      ((relativePicardGrpPresheafRepresentableBy k X).homEquiv φ)) =
      (picardSchemeRepresentableBy f).homEquiv φ := by
  have := isIso_relativePicardToFppfSheaf_of_isSepClosed k X
  simp [relativePicardGrpPresheafRepresentableBy, groupPresheafForgetIso,
    Functor.RepresentableBy.ofIso]

variable {k X} in
/-- Every point of the Picard scheme of a smooth proper geometrically connected curve over a
separably closed field lies in an open subscheme isomorphic to the scheme of rank-one nonspecial
divisors of degree the genus. -/
theorem exists_isOpenImmersion_rankOneNonspecialDivisorScheme [IsSepClosed k] {d : ℕ}
    {D : Over (Spec (.of k))}
    (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)
    (hd : X.genus k = d)
    (t : (picardScheme f).left) :
    ∃ ψ : rankOneNonspecialDivisorScheme rD ⟶ picardScheme f,
      IsOpenImmersion ψ.left ∧ t ∈ Set.range ψ.left :=
  Scheme.LocalRepresentability.exists_isOpenImmersion_of_translates (relativePicardGrpPresheaf f)
    (rankOneNonspecialDivisorClass rD)
    (fun _ _ h ↦ map_rankOneNonspecialDivisorClass_injective rD hd _ h)
    (fun _ _ x ↦ (exists_opens_chart rD hd x).imp fun _ h W _ a ↦ h W a)
    (exists_translate_chart rD hd) (relativePicardGrpPresheafRepresentableBy k X) t

/-- The Picard scheme of a smooth proper geometrically connected curve over a separably closed
field is smooth, of relative dimension the genus. -/
theorem smoothOfRelativeDimension_picardScheme_of_isSepClosed [IsSepClosed k] :
    SmoothOfRelativeDimension (X.genus k) (picardScheme f).hom := by
  let rD := (relativeEffectiveCartierDegreeSubfunctor f (X.genus k)).toFunctor.representableBy
  choose ψ hψ ht using exists_isOpenImmersion_rankOneNonspecialDivisorScheme rD rfl
  let 𝒰 : (picardScheme f).left.OpenCover := Scheme.Cover.mkOfCovers (picardScheme f).left
    (fun _ ↦ (rankOneNonspecialDivisorScheme rD).left) (fun t ↦ (ψ t).left) (fun t ↦ ⟨t, ht t⟩) hψ
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension _) 𝒰 fun t ↦ ?_
  have h := smoothOfRelativeDimension_rankOneNonspecialDivisorScheme rD
  rwa [← Over.w (ψ t)] at h

/-- Every degree component of the Picard scheme of a smooth proper geometrically connected curve
over a separably closed field, and in particular its Jacobian, is smooth of relative dimension the
genus. -/
theorem smoothOfRelativeDimension_picardComponent_of_isSepClosed [IsSepClosed k] (d : ℤ) :
    SmoothOfRelativeDimension (X.genus k) (picardComponent f d).hom := by
  have h := smoothOfRelativeDimension_picardScheme_of_isSepClosed k X
  let e := picardSchemeDegreeLocusIso f (isLocallyConstant_picardSchemeDegree f) d
  rw [← Over.w e.inv]
  exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension _) e.inv.left
    _).2 (IsZariskiLocalAtSource.comp h _)

end Curve

end

end TauCeti.AlgebraicGeometry
