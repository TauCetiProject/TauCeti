/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.CurveDifference
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.GenusOne.Represented
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.PicardFunctor.FinitePresentation

/-!
# A curve of genus one is its degree-one Picard component

Let `X` be a smooth proper geometrically connected curve of genus one over a field `k`, possibly
without a rational point. The section-free Abel morphism `a₁ : X ⟶ Pic¹_{X/k}`, `x ↦ [𝒪(x)]`
(`abelMorphismToPicardComponent`), is an isomorphism
(`isIso_abelMorphismToPicardComponent_of_genus_eq_one`). So `X` is the `Pic⁰_{X/k}`-torsor
`Pic¹_{X/k}`, and the torsor theory of the Picard components applies to `X` itself:

* `X` has a `k`-rational point exactly when its period is one, that is, when `X` has a
  `k`-rational divisor class of degree one
  (`curvePeriod_eq_one_iff_exists_section_of_genus_eq_one`); a rational divisor class need not
  come from a line bundle on `X`, so this is stronger than the statement for line bundles of
  degree one. Since the period divides the index, `X` has a rational point exactly when its index
  is one (`curveIndex_eq_one_iff_exists_section_of_genus_eq_one`);
* `X ≅ Picᵈ_{X/k}` whenever the period divides `d - 1`
  (`nonempty_iso_picardComponent_of_genus_eq_one`); in particular, for an elliptic curve, a
  genus-one curve with a rational point, `X ≅ Picᵈ_{X/k}` for every `d ∈ ℤ`
  (`nonempty_iso_picardComponent_of_genus_eq_one_of_section`).

The statements assume that the relevant component of the Picard sheaf is representable
(`HasPicardComponent`); the other components needed are then representable as well
(`hasPicardComponent_of_curvePeriod_dvd_sub`).

## Proof

With a rational point `x₀`, the section-free Abel morphism is the pointed Abel–Jacobi morphism
`X ⟶ Pic⁰_{X/k}`, an isomorphism in genus one (`isIso_abelJacobi_of_genus_eq_one`), followed by
the translation `Pic⁰_{X/k} ≅ Pic¹_{X/k}` by `[𝒪(x₀)]`
(`abelJacobi_comp_picardComponentTrivialization_hom`). In general, `X` has a rational point over
the residue field `K = κ(x)` of any point `x` of `X`. The section-free Abel morphism commutes
with base change to `K` (`abelMorphismToPicardComponent_comp_picardComponentBaseChangeIso_hom`),
the genus is unchanged, and being an isomorphism descends along the fpqc covering
`Spec K ⟶ Spec k`.

## Main declarations

* `TauCeti.AlgebraicGeometry.isIso_abelMorphismToPicardComponent_of_genus_eq_one`: a genus-one
  curve is isomorphic to `Pic¹_{X/k}` by the section-free Abel morphism;
* `TauCeti.AlgebraicGeometry.curvePeriod_eq_one_iff_exists_section_of_genus_eq_one`,
  `TauCeti.AlgebraicGeometry.curveIndex_eq_one_iff_exists_section_of_genus_eq_one`: a genus-one
  curve has a rational point exactly when its period, equivalently its index, is one;
* `TauCeti.AlgebraicGeometry.nonempty_iso_picardComponent_of_genus_eq_one`,
  `TauCeti.AlgebraicGeometry.nonempty_iso_picardComponent_of_genus_eq_one_of_section`: a genus-one
  curve is isomorphic to `Picᵈ_{X/k}` when the period divides `d - 1`, so for every `d` when it
  has a rational point.

## References

* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math.
  150 (1999), Sections 2 and 8, for the torsors `Picᵈ_{X/k}` and the period.
* J. S. Milne, *Abelian varieties* (2008), Part III, Remark 1.11, for a genus-one curve as the
  torsor `Pic¹_{X/k}` under its Jacobian.
* The Stacks Project, Lemma 35.23.17 (02L4), for fpqc descent of isomorphisms.
-/

public section

open CategoryTheory Limits Opposite Module MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

local notation "f" => X ↘ Spec (CommRingCat.of k)

/-- The pointed case of `isIso_abelMorphismToPicardComponent_of_genus_eq_one`: with a rational
point, the section-free Abel morphism is the pointed Abel–Jacobi isomorphism followed by a
translation. -/
private theorem isIso_abelMorphismToPicardComponent_of_genus_eq_one_of_section
    [HasPicardComponent f 1] {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 _)
    (hg : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 1) :
    IsIso (abelMorphismToPicardComponent f) := by
  have : HasPicardComponent f 0 := hasPicardComponent_of_curvePeriod_dvd_sub f (d := 1)
    (by rw [curvePeriod_eq_one_of_comp_eq_id f x₀ hx₀, Nat.cast_one]; exact one_dvd _)
  have := isIso_abelJacobi_of_genus_eq_one_of_locallyOfFiniteType X hx₀
    (picardComponentZeroRepresentableBy f) hg
  have : IsIso ((Over.forget _).map (abelJacobi f hx₀ (picardComponentZeroRepresentableBy f))) := by
    rwa [Over.forget_map]
  have := isIso_of_reflects_iso (abelJacobi f hx₀ (picardComponentZeroRepresentableBy f))
    (Over.forget _)
  rw [← abelJacobi_comp_picardComponentTrivialization_hom f hx₀]
  infer_instance

/-- **A curve of genus one is its degree-one Picard component.** For a smooth proper
geometrically connected curve `X` of genus one over a field `k`, possibly without a rational
point, the section-free Abel morphism `X ⟶ Pic¹_{X/k}`, `x ↦ [𝒪(x)]`, is an isomorphism. So `X`
is a torsor under `Pic⁰_{X/k}`, the torsor `Pic¹_{X/k}`. -/
theorem isIso_abelMorphismToPicardComponent_of_genus_eq_one [HasPicardComponent f 1]
    (hg : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 1) :
    IsIso (abelMorphismToPicardComponent f) := by
  -- Base change to the residue field `K` of a point of `X`, where `X` has a rational point.
  obtain ⟨x, -⟩ := (f).surjective (IsLocalRing.closedPoint k)
  let K := X.residueField x
  let : Algebra k K := (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.toAlgebra
  let e := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have he : e = X.fromSpecResidueField x ≫ f := Spec.map_preimage _
  let : (pullback e f).Over (Spec (.of K)) := ⟨pullback.fst e f⟩
  have : IsProper (pullback e f ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.fst e f))
  have : SmoothOfRelativeDimension 1 (pullback e f ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst e f))
  have : GeometricallyConnected (pullback e f ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyConnected (pullback.fst e f))
  have : HasPicardComponent (pullback e f ↘ Spec (.of K)) 1 :=
    inferInstanceAs (HasPicardComponent (pullback.fst e f) 1)
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := quasiSeparatedSpace_of_quasiSeparated f
  have hσ : pullback.lift (𝟙 _) (X.fromSpecResidueField x) (by rw [Category.id_comp, he]) ≫
      (pullback e f ↘ Spec (.of K)) = 𝟙 _ := pullback.lift_fst _ _ _
  have : IsIso (abelMorphismToPicardComponent (pullback.fst e f)) :=
    isIso_abelMorphismToPicardComponent_of_genus_eq_one_of_section (k := K) (pullback e f) hσ
      ((finrank_cohomology_trivial_pullback k K e 1).trans hg)
  -- The base change of `a₁` to `K` is the Abel morphism of `X_K`, hence an isomorphism.
  have : IsIso ((Over.pullback e).map (abelMorphismToPicardComponent f)) := by
    rw [← (Iso.inv_comp_eq _).mpr
      (abelMorphismToPicardComponent_comp_picardComponentBaseChangeIso_hom f e)]
    infer_instance
  -- Being an isomorphism descends along the fpqc covering `Spec K ⟶ Spec k`.
  have : IsIso (abelMorphismToPicardComponent f).left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.isomorphisms _)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (Over.isPullback_pullback_map_left e (abelMorphismToPicardComponent f))
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ (inferInstance : IsIso (Over.Hom.left _))
  have : IsIso ((Over.forget _).map (abelMorphismToPicardComponent f)) := by
    rwa [Over.forget_map]
  exact isIso_of_reflects_iso _ (Over.forget _)

/-- **A genus-one curve has a rational point exactly when its period is one**, that is, when it
has a `k`-rational divisor class of degree one: such a class is a section of `Pic¹_{X/k}`, which
the Abel isomorphism `X ≅ Pic¹_{X/k}` carries back to a rational point of `X`. A rational divisor
class need not be the class of a line bundle on `X`. -/
theorem curvePeriod_eq_one_iff_exists_section_of_genus_eq_one [HasPicardComponent f 1]
    (hg : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 1) :
    curvePeriod f = 1 ↔ ∃ x₀ : Spec (.of k) ⟶ X, x₀ ≫ f = 𝟙 _ := by
  refine ⟨fun h ↦ ?_, fun ⟨x₀, hx₀⟩ ↦ curvePeriod_eq_one_of_comp_eq_id f x₀ hx₀⟩
  have := isIso_abelMorphismToPicardComponent_of_genus_eq_one X hg
  obtain ⟨s, hs⟩ := (exists_section_picardComponent_iff f 1).2 (by rw [h, Nat.cast_one])
  -- `Over.w` states the compatibility with `(Over.mk f).hom`, which is `f` by definition.
  exact ⟨s ≫ (inv (abelMorphismToPicardComponent f)).left, (Category.assoc _ _ _).trans
    ((congrArg (s ≫ ·) (Over.w (inv (abelMorphismToPicardComponent f)))).trans hs)⟩

/-- **A genus-one curve has a rational point exactly when its index is one**, that is, when the
degrees of its `k`-rational divisors have gcd one. The period divides the index, so index one
gives period one and hence a rational point. -/
theorem curveIndex_eq_one_iff_exists_section_of_genus_eq_one [HasPicardComponent f 1]
    (hg : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 1) :
    curveIndex f = 1 ↔ ∃ x₀ : Spec (.of k) ⟶ X, x₀ ≫ f = 𝟙 _ := by
  refine ⟨fun h ↦ ?_, fun ⟨x₀, hx₀⟩ ↦ curveIndex_eq_one_of_comp_eq_id f x₀ hx₀⟩
  rw [← curvePeriod_eq_one_iff_exists_section_of_genus_eq_one X hg]
  exact Nat.dvd_one.mp (h ▸ curvePeriod_dvd_curveIndex f)

/-- **A genus-one curve is its degree-`d` Picard component when the period divides `d - 1`**: an
`k`-rational divisor class of degree `d - 1` translates `Pic¹_{X/k}` onto `Picᵈ_{X/k}`, and
`X ≅ Pic¹_{X/k}` by the section-free Abel morphism. The isomorphism is one of schemes over `k`;
it is not equivariant for `Pic⁰_{X/k}` unless `d = 1`. -/
theorem nonempty_iso_picardComponent_of_genus_eq_one {d : ℤ} [HasPicardComponent f d]
    (hg : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 1)
    (hd : (curvePeriod f : ℤ) ∣ d - 1) :
    Nonempty (Over.mk f ≅ picardComponent f d) := by
  have : HasPicardComponent f 1 := hasPicardComponent_of_curvePeriod_dvd_sub f (d := d)
    (by rw [← neg_sub, dvd_neg]; exact hd)
  have := isIso_abelMorphismToPicardComponent_of_genus_eq_one X hg
  obtain ⟨c, hc⟩ := (curvePeriod_dvd_iff f).1 hd
  exact ⟨asIso (abelMorphismToPicardComponent f) ≪≫
    picardComponentTranslateIso f 1 d (add_sub_cancel 1 d) ⟨c, hc⟩⟩

/-- **An elliptic curve is each of its Picard components**: a genus-one curve with a rational
point is isomorphic to `Picᵈ_{X/k}` for every `d ∈ ℤ`, since its period is one. -/
theorem nonempty_iso_picardComponent_of_genus_eq_one_of_section {d : ℤ} [HasPicardComponent f d]
    (hg : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 1)
    {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 _) :
    Nonempty (Over.mk f ≅ picardComponent f d) :=
  nonempty_iso_picardComponent_of_genus_eq_one X hg
    (by rw [curvePeriod_eq_one_of_comp_eq_id f x₀ hx₀, Nat.cast_one]; exact one_dvd _)

end

end TauCeti.AlgebraicGeometry
