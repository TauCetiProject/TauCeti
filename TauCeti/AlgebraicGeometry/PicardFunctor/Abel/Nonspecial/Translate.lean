/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Representability
public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Scheme
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Divisor
import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf
import TauCeti.AlgebraicGeometry.Sites.Big.GroupOpenRepresentability
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Gluing the Picard scheme from translates of the nonspecial chart

Let `f : X ⟶ S` be a smooth proper family of geometrically connected curves of genus `g` over a
locally Noetherian scheme, with a section, for which the functor of effective divisors of degree `g`
is representable. The rank-one nonspecial divisors of degree `g` form a chart of the relative Picard
functor (`rankOneNonspecialDivisorSchemeRepresentableBy`). The family **has nonspecial translates**
(`HasNonspecialTranslates`) if every line bundle on the base change of `f` to a field becomes
rank-one nonspecial after a twist by a line bundle on `X`. If so, the translates of the chart by
classes on `X` cover the relative Picard functor, and `f` has a Picard scheme
(`hasPicardScheme_of_hasNonspecialTranslates`). Every point of the Picard scheme lies in an open
subscheme isomorphic to the chart
(`exists_isOpenImmersion_rankOneNonspecialDivisorScheme`), so the Picard scheme is smooth of
relative dimension `g` if the effective divisors of every degree less than `g` are representable too
(`smoothOfRelativeDimension_picardScheme_of_hasNonspecialTranslates`).

A section of `f` makes the relative Picard presheaf an fppf sheaf
(`isIso_relativePicardToFppfSheaf_of_section`), so the Picard scheme represents
`T ↦ Pic(X_T) / Pic(T)` itself (`relativePicardGrpPresheafRepresentableBy`).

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

variable {X S : Scheme.{u}}

section Presheaf

variable (f : X ⟶ S) [IsIso (relativePicardToFppfSheaf f)]

/-- If the relative Picard presheaf is an fppf sheaf, it agrees with its sheafification as a
presheaf of sets. -/
private def groupPresheafForgetIso : relativePicardGrpPresheaf f ⋙ forget GrpCat ≅
    (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  (relativePicardAddPresheafForgetIso f).symm ≪≫
    Functor.isoWhiskerRight (asIso (relativePicardToFppfSheaf f)) (forget AddCommGrpCat)

private theorem isSheaf_groupPresheaf :
    Presheaf.IsSheaf (Scheme.zariskiTopology.over S)
      (relativePicardGrpPresheaf f ⋙ forget GrpCat) := by
  have h := (Presheaf.isSheaf_of_iso_iff (groupPresheafForgetIso f)).2
    ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).1
      (relativePicardFppfSheaf f).property)
  exact (isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_of_le _
    (GrothendieckTopology.over_mono Scheme.zariskiTopology_le_fppfTopology _)
    ((isSheaf_iff_isSheaf_of_type _ _).1 h))

/-- If the relative Picard presheaf `T ↦ Pic(X_T) / Pic(T)` is an fppf sheaf, for instance because
`f` has a section, then the Picard scheme represents it, and not only its fppf sheafification. -/
def relativePicardGrpPresheafRepresentableBy [HasPicardScheme f] :
    (relativePicardGrpPresheaf f ⋙ forget GrpCat).RepresentableBy (picardScheme f) :=
  (picardSchemeRepresentableBy f).ofIso (groupPresheafForgetIso f).symm

/-- A morphism to the Picard scheme corresponds to a relative Picard class whose image in the fppf
sheafification is the section that the morphism corresponds to under
`picardSchemeRepresentableBy`. -/
theorem relativePicardToFppfSheaf_app_relativePicardGrpPresheafRepresentableBy_homEquiv
    [HasPicardScheme f] {T : Over S} (φ : T ⟶ picardScheme f) :
    (relativePicardToFppfSheaf f).app (op T) ((relativePicardAddPresheafForgetIso f).inv.app (op T)
      ((relativePicardGrpPresheafRepresentableBy f).homEquiv φ)) =
      (picardSchemeRepresentableBy f).homEquiv φ := by
  simp [relativePicardGrpPresheafRepresentableBy, groupPresheafForgetIso,
    Functor.RepresentableBy.ofIso]

end Presheaf

variable (f : X ⟶ S)

/-- A family `f : X ⟶ S` **has nonspecial translates** if for every field-valued point
`s : Spec K ⟶ S` and every line-bundle class `a` on the base change `X_K`, there is a line-bundle
class `c` on `X` such that `a ⊗ c|_{X_K}` is rank-one nonspecial, that is, has `h⁰ = 1` and
`h¹ = 0`. -/
def HasNonspecialTranslates : Prop :=
  ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ S) (a : LineBundleClass (pullback s f)),
    ∃ c : LineBundleClass X, relativePicardRankOneNonspecialLocus f (T := Over.mk s)
      (QuotientGroup.mk (a * c.pullback (pullback.snd s f))) = Set.univ

/-- A family has nonspecial translates exactly when every line-bundle class on its base change to a
field becomes rank-one nonspecial after a twist by a class pulled back from the total space. -/
theorem hasNonspecialTranslates_iff : HasNonspecialTranslates f ↔
    ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ S) (a : LineBundleClass (pullback s f)),
      ∃ c : LineBundleClass X, relativePicardRankOneNonspecialLocus f (T := Over.mk s)
        (QuotientGroup.mk (a * c.pullback (pullback.snd s f))) = Set.univ :=
  Iff.rfl

variable {f} [IsLocallyNoetherian S] [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]

/-- The relative Picard presheaf of a smooth proper family of geometrically connected curves over a
locally Noetherian scheme is an fppf sheaf if the family has a section. -/
theorem isIso_relativePicardToFppfSheaf_of_section {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) :
    IsIso (relativePicardToFppfSheaf f) :=
  have := SmoothOfRelativeDimension.smooth 1 f
  isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms f x₀ hx₀
    (hasTrivialRigidifiedAutomorphisms_of_surjective_appTop f x₀ hx₀ fun V ↦
      (f.appTop_pullback_fst_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected
        V.hom).surjective)

section Chart

variable {d : ℕ} {D : Over S}
  (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)
  (hd : f.HasGenus d)

include hd in
/-- The pullback of the open chart by a class is represented by its rank-one nonspecial
locus. -/
private theorem exists_opens_chart {T : Over S} (x : (relativePicardPresheaf f).obj (op T)) :
    ∃ U : T.left.Opens, ∀ (W : Over S) (a : W ⟶ T),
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
/-- If `f` has nonspecial translates, every field-valued class has a translate by a class over the
base in the open chart. -/
private theorem exists_translate_chart (h : HasNonspecialTranslates f) (K : Type u) [Field K]
    (s : Spec (.of K) ⟶ S) (x : (relativePicardPresheaf f).obj (op (Over.mk s))) :
    ∃ (g : (relativePicardPresheaf f).obj (op (Over.mk (𝟙 S))))
      (b : Over.mk s ⟶ rankOneNonspecialDivisorScheme rD),
      (relativePicardPresheaf f).map (Over.mkIdTerminal.from (Over.mk s)).op g * x =
        (relativePicardPresheaf f).map b.op (rankOneNonspecialDivisorClass rD) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨c, hc⟩ := h K s a
  let t := Over.mkIdTerminal.from (Over.mk s)
  let g : (relativePicardPresheaf f).obj (op (Over.mk (𝟙 S))) :=
    QuotientGroup.mk (c.pullback (pullback.snd (𝟙 S) f))
  have hg : (relativePicardPresheaf f).map t.op g =
      QuotientGroup.mk (c.pullback (pullback.snd s f)) := by
    refine (relativePicardPresheaf_map_mk f t.op _).trans ?_
    rw [LineBundleClass.pullback_comp]
    congr 2
    simp
  obtain ⟨b, hb⟩ := exists_map_rankOneNonspecialDivisorClass_eq rD hd hc
  refine ⟨g, b, ?_⟩
  rw [hb, hg]
  exact mul_comm (G := (relativePicardPresheaf f).obj (op (Over.mk s))) _ _

include rD hd in
/-- **The Picard scheme, glued from translates of the nonspecial chart.** Let `f : X ⟶ S` be a
smooth proper family of geometrically connected curves of genus `d` over a locally Noetherian
scheme, with a section, whose effective divisors of degree `d` are representable. If `f` has
nonspecial translates, then its relative Picard fppf sheaf is representable. -/
theorem hasPicardScheme_of_hasNonspecialTranslates {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)
    (h : HasNonspecialTranslates f) : HasPicardScheme f := by
  have := isIso_relativePicardToFppfSheaf_of_section hx₀
  have hrep : (relativePicardGrpPresheaf f ⋙ forget GrpCat).IsRepresentable :=
    Scheme.LocalRepresentability.isRepresentable_of_translates (relativePicardGrpPresheaf f)
      (isSheaf_groupPresheaf f) (A := rankOneNonspecialDivisorScheme rD)
      (rankOneNonspecialDivisorClass rD)
      (fun _ _ h ↦ map_rankOneNonspecialDivisorClass_injective rD hd _ h)
      (fun _ _ x ↦ (exists_opens_chart rD hd x).imp fun _ h W _ a ↦ h W a)
      (exists_translate_chart rD hd h)
  exact ((Functor.representableBy _).ofIso (groupPresheafForgetIso f)).isRepresentable

variable [HasPicardScheme f] {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) (h : HasNonspecialTranslates f)

include hd hx₀ h in
/-- If a family of curves of genus `d` with a section has nonspecial translates, every point of its
Picard scheme lies in an open subscheme isomorphic to the scheme of rank-one nonspecial divisors of
degree `d`. -/
theorem exists_isOpenImmersion_rankOneNonspecialDivisorScheme (t : (picardScheme f).left) :
    ∃ ψ : rankOneNonspecialDivisorScheme rD ⟶ picardScheme f,
      IsOpenImmersion ψ.left ∧ t ∈ Set.range ψ.left :=
  have := isIso_relativePicardToFppfSheaf_of_section hx₀
  Scheme.LocalRepresentability.exists_isOpenImmersion_of_translates (relativePicardGrpPresheaf f)
    (rankOneNonspecialDivisorClass rD)
    (fun _ _ h ↦ map_rankOneNonspecialDivisorClass_injective rD hd _ h)
    (fun _ _ x ↦ (exists_opens_chart rD hd x).imp fun _ h W _ a ↦ h W a)
    (exists_translate_chart rD hd h) (relativePicardGrpPresheafRepresentableBy f) t

include hd hx₀ h in
/-- If a family of curves of genus `d` with a section has nonspecial translates and representable
effective divisors of every degree at most `d`, its Picard scheme is smooth over the base, of
relative dimension `d`. -/
theorem smoothOfRelativeDimension_picardScheme_of_hasNonspecialTranslates
    (hD : ∀ n ≤ d, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.IsRepresentable) :
    SmoothOfRelativeDimension d (picardScheme f).hom := by
  have := hD d le_rfl
  let rD := (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.representableBy
  choose ψ hψ ht using exists_isOpenImmersion_rankOneNonspecialDivisorScheme rD hd hx₀ h
  let 𝒰 : (picardScheme f).left.OpenCover := Scheme.Cover.mkOfCovers (picardScheme f).left
    (fun _ ↦ (rankOneNonspecialDivisorScheme rD).left) (fun t ↦ (ψ t).left) (fun t ↦ ⟨t, ht t⟩) hψ
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension _) 𝒰 fun t ↦ ?_
  have h := smoothOfRelativeDimension_rankOneNonspecialDivisorScheme rD fun n hn ↦ hD n hn.le
  rwa [← Over.w (ψ t)] at h

end Chart

end

end TauCeti.AlgebraicGeometry
