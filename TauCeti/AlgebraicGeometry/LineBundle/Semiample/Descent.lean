/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.NumericallyTrivial
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Relative
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.Basic
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.IntersectionNumber.Ample
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Relative
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple.AmpleLocus
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf
import TauCeti.AlgebraicGeometry.Rigidity.Contraction

/-!
# Descent of relatively semiample, relatively numerically trivial classes

Let `f : X ⟶ Z` be a contraction, a proper morphism with `𝒪_Z ≅ f_* 𝒪_X`, onto a Noetherian
scheme, and let `a` be a line-bundle class on `X`. If `a` is relatively semiample for `f` and
relatively numerically trivial for `f`, of degree zero on every integral curve in every fibre of
`f`, then a positive power `aⁿ` is pulled back from `Z`
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelySemiample.exists_pow_eq_pullback`).
Conversely a class with a positive power pulled back from `Z` has both properties, so this
characterizes the classes that become pullbacks from the target after passing to a power
(`TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelySemiample_and_relNumericallyTrivial_iff`).
More precisely, every relatively globally generated power `aⁿ` is already a pullback
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyGloballyGenerated.exists_eq_pullback`).

Semiampleness cannot be dropped: on an elliptic curve `E` over a field `k`, the class of
`𝒪(p - q)` for points `p ≠ q` of infinite order is numerically trivial, but no positive power of
it is pulled back from the point `Spec k`.

The proof uses rigidity of contractions. A relatively globally generated representative `L` of
`aⁿ` defines a morphism `φ : X ⟶ P(f_* L)` over `Z` with `φ^* 𝒪(1) ≅ L`. The pushforward `f_* L`
is coherent, so `𝒪(1)` is relatively ample for the projective bundle over `Z`, hence ample on its
fibres. A curve `C` in a fibre of `f` along which `φ` is not constant would therefore have
`deg (L|_C) > 0`, contradicting numerical triviality
(`LineBundleClass.RelNumericallyTrivial.subsingleton_range_of_isRelativelyAmple`). So `φ`
contracts the curves in the fibres of `f`, and rigidity
(`AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_isContraction`) factors it as `h ∘ f` for
some `h : Z ⟶ P(f_* L)`. Then `aⁿ = f^* (h^* 𝒪(1))`.

## References

* S. Schröer, *There is no Enriques surface over the integers*, Annals of Mathematics 197 (2023),
  proof of Theorem 1.3, for the factorization of the morphism defined by a semiample sheaf through
  a contraction collapsing the curves of degree zero.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik 48, Springer,
  2004, Theorem 2.1.27, for the morphism defined by a semiample line bundle.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {X Z : Scheme.{u}}

/-- **Morphisms pulling back a relatively ample class to a numerically trivial one contract the
curves in the fibres.** Let `f : X ⟶ Z` be proper and `φ : X ⟶ P` a morphism over `Z` to a scheme
locally of finite type over `Z`, and let `b` be a relatively ample class on `P`. If `φ^* b` is
relatively numerically trivial for `f`, then `φ` maps every integral curve in every fibre of `f`
to a single point of `P`. -/
theorem RelNumericallyTrivial.subsingleton_range_of_isRelativelyAmple {P : Scheme.{u}}
    {f : X ⟶ Z} [IsProper f] {q : P ⟶ Z} [LocallyOfFiniteType q] {φ : X ⟶ P}
    (hφ : φ ≫ q = f) {b : LineBundleClass P} (hb : b.IsRelativelyAmple q)
    (h : RelNumericallyTrivial f (LineBundleClass.pullback φ b)) (z : Z) (C : Scheme.{u})
    [IsIntegral C] (i : C ⟶ f.fiber z) [IsClosedImmersion i] (hC : topologicalKrullDim C = 1) :
    (Set.range (i ≫ f.fiberι z ≫ φ)).Subsingleton := by
  subst hφ
  have : IsSeparated q := hb.isSeparated
  let κ := Z.residueField z
  -- The curve `C` and the fibre of `q` over `z` are schemes over `κ(z)`.
  let : C.Over (Spec (.of κ)) := ⟨i ≫ (φ ≫ q).fiberToSpecResidueField z⟩
  have : IsProper (C ↘ Spec (.of κ)) :=
    inferInstanceAs (IsProper (i ≫ (φ ≫ q).fiberToSpecResidueField z))
  have : C.IsCurveOver κ := ⟨hC⟩
  let : (q.fiber z).Over (Spec (.of κ)) := ⟨q.fiberToSpecResidueField z⟩
  have : IsSeparated (q.fiber z ↘ Spec (.of κ)) :=
    MorphismProperty.of_isPullback (.of_hasPullback _ _) ‹IsSeparated q›
  have : LocallyOfFiniteType (q.fiber z ↘ Spec (.of κ)) :=
    MorphismProperty.of_isPullback (.of_hasPullback _ _) ‹LocallyOfFiniteType q›
  -- The curve maps into the fibre of `q` over `z` through the induced map of fibres.
  let j := i ≫ φ.fiberCompMap q z
  have : j.IsOver (Spec (.of κ)) :=
    ⟨by
      rw [Category.assoc]
      exact congrArg (i ≫ ·) (φ.fiberCompMap_fiberToSpecResidueField q z)⟩
  have hj : j ≫ q.fiberι z = i ≫ (φ ≫ q).fiberι z ≫ φ := by
    simp only [j, Category.assoc, Scheme.Hom.fiberCompMap_fiberι]
  rw [← hj, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  apply Set.Subsingleton.image
  by_contra hns
  have hi : ¬ Subsingleton j.image := fun _ ↦ hns <| by
    rw [← j.toImage_imageι, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact (Set.subsingleton_of_subsingleton).image _
  -- The class `b` is ample on the fibre of `q`, so its degree along `j` is positive.
  have hpos := (hb.isAmple_pullback_fiberι z).intersectionNumber_pos_of_not_subsingleton_image
    (k := κ) j hi
  rw [intersectionNumber_pullback, hj, ← Category.assoc, ← intersectionNumber_pullback,
    ← intersectionNumber_pullback] at hpos
  exact hpos.ne' ((((relNumericallyTrivial_iff _ _).mp h) z).intersectionNumber_eq_zero i rfl hC)

/-- **Relatively globally generated, relatively numerically trivial classes descend along a
contraction.** Let `f : X ⟶ Z` be a contraction onto a Noetherian scheme. If a line-bundle class
`a` on `X` is relatively globally generated and relatively numerically trivial for `f`, then
`a = f^* b` for some class `b` on `Z`. -/
theorem IsRelativelyGloballyGenerated.exists_eq_pullback {f : X ⟶ Z} [IsContraction f]
    [IsNoetherian Z] {a : LineBundleClass X} (hg : a.IsRelativelyGloballyGenerated f)
    (ht : RelNumericallyTrivial f a) :
    ∃ b : LineBundleClass Z, a = LineBundleClass.pullback f b := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  -- The morphism `φ : X ⟶ P(f_* L)` over `Z` defined by `L`, with `φ^* 𝒪(1) ≅ L`.
  let E := (Scheme.Modules.pushforward f).obj L.obj
  -- Instance search does not unfold the local definition `E`, so name its instances explicitly.
  have : E.IsQuasicoherent :=
    inferInstanceAs ((Scheme.Modules.pushforward f).obj L.obj).IsQuasicoherent
  have : E.IsFinitePresentation := f.isFinitePresentation_pushforward_of_isProper L.obj
  let φ := L.relativeProjectiveMap f hg
  have hφ : φ ≫ projectiveBundle.projection Z E = f := L.relativeProjectiveMap_projection f hg
  let O₁ := LineBundleClass.mk (projectiveBundle.twistingSheaf Z E 1)
  have hO₁ : LineBundleClass.pullback φ O₁ = LineBundleClass.mk L := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
      L.relativeProjectiveMapTwistIso f hg⟩
  -- By rigidity, `φ` factors through `f`, since it contracts the curves in the fibres of `f`.
  obtain ⟨h, hh, -⟩ := Scheme.Hom.existsUnique_comp_eq_of_isContraction f (𝟙 Z)
    (projectiveBundle.projection Z E) φ (by rw [Category.comp_id, hφ])
    fun z _ C i _ _ hC ↦ RelNumericallyTrivial.subsingleton_range_of_isRelativelyAmple hφ
      (projectiveBundle.isRelativelyAmple_twistingSheaf Z E one_pos) (hO₁ ▸ ht) z C i hC
  exact ⟨LineBundleClass.pullback h O₁, by rw [LineBundleClass.pullback_comp, hh, hO₁]⟩

/-- **Relatively semiample, relatively numerically trivial classes descend along a contraction
after a positive power.** Let `f : X ⟶ Z` be a contraction onto a Noetherian scheme. If a
line-bundle class `a` on `X` is relatively semiample and relatively numerically trivial for `f`,
then `aⁿ = f^* b` for some `n > 0` and some class `b` on `Z`. -/
theorem IsRelativelySemiample.exists_pow_eq_pullback {f : X ⟶ Z} [IsContraction f]
    [IsNoetherian Z] {a : LineBundleClass X} (hs : a.IsRelativelySemiample f)
    (ht : RelNumericallyTrivial f a) :
    ∃ n : ℕ, 0 < n ∧ ∃ b : LineBundleClass Z, a ^ n = LineBundleClass.pullback f b := by
  obtain ⟨n, hn, hg⟩ := isRelativelySemiample_iff.mp hs
  exact ⟨n, hn, hg.exists_eq_pullback ((relNumericallyTrivial_pow_iff hn.ne').mpr ht)⟩

/-- **Classes with a power pulled back from the target of a contraction.** For a contraction
`f : X ⟶ Z` onto a Noetherian scheme, a line-bundle class `a` on `X` is relatively semiample and
relatively numerically trivial for `f` exactly when some positive power `aⁿ` is the pullback of a
class on `Z`. -/
theorem isRelativelySemiample_and_relNumericallyTrivial_iff {f : X ⟶ Z} [IsContraction f]
    [IsNoetherian Z] {a : LineBundleClass X} :
    a.IsRelativelySemiample f ∧ RelNumericallyTrivial f a ↔
      ∃ n : ℕ, 0 < n ∧ ∃ b : LineBundleClass Z, a ^ n = pullback f b := by
  refine ⟨fun ⟨hs, ht⟩ ↦ hs.exists_pow_eq_pullback ht, fun ⟨n, hn, b, hb⟩ ↦
    ⟨isRelativelySemiample_of_pow_eq_pullback hn hb, ?_⟩⟩
  rw [← relNumericallyTrivial_pow_iff hn.ne', hb]
  exact relNumericallyTrivial_pullback f b

end TauCeti.AlgebraicGeometry.LineBundleClass
