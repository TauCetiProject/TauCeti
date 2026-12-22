/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.LocallyConstant
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.NumericallyTrivial
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.IntersectionNumber.NumericallyTrivial.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Numerical equivalence on a surface under extension of the ground field

Let `X` be a proper, geometrically integral surface, smooth over a field `k`, let `K / k` be an
arbitrary field extension, and let `g : X_K ⟶ X` be the projection from the base change. Two
line-bundle classes `a` and `b` on `X` are numerically equivalent if and only if `g^* a` and `g^* b`
are (`TauCeti.AlgebraicGeometry.Chow.numericallyEquivalent_pullback_iff`).

Since pullback preserves intersection numbers, numerical equivalence descends from `X_K` to `X`
(`TauCeti.AlgebraicGeometry.Chow.NumericallyEquivalent.of_pullback`). For the converse one has to
show that a numerically trivial class `t` on `X` satisfies `g^* t · c = 0` for every class `c` on
`X_K`, and `c` need not come from `X`.

* If `K / k` is finite, an integral curve of `X_K` maps to a point or to a curve of `X`, and the
  projection formula shows that `g^* t` has degree zero on it. On a proper surface numerical
  equivalence is tested on curves.
* In general, `c` is the restriction of a class on `X ×_k S` for some affine scheme `S` of finite
  type over `k` and some point `Spec K ⟶ S`. The intersection number of `t` with this class on the
  fibres of `X ×_k S ⟶ S` is locally constant on `S`
  (`TauCeti.AlgebraicGeometry.Chow.isLocallyConstant_classIntersectionNumber_fiber`), so it can be
  computed at a closed point of `S` in the closure of the image of `Spec K`. The residue field of a
  closed point is finite over `k`, and the intersection number there is zero by the first case.

The surface is not assumed to be projective.

## Main results

* `TauCeti.AlgebraicGeometry.Chow.NumericallyEquivalent.pullback`: numerical equivalence is
  preserved by extension of the ground field;
* `TauCeti.AlgebraicGeometry.Chow.numericallyEquivalent_pullback_iff`: it is preserved and
  reflected.

## References

* W. Fulton, *Intersection Theory*, Proposition 2.5 (c), the projection formula.
* [The Stacks Project, Lemma 0B9T](https://stacks.math.columbia.edu/tag/0B9T), the Euler
  characteristic of the fibres.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

section FieldExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))] {g : Y ⟶ X}
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
  [GeometricallyIntegral (X ↘ Spec (.of k))]

/-- The case of a finite extension: the pullback of a numerically trivial class has degree zero on
every integral curve, by the projection formula. -/
private lemma classIntersectionNumber_pullback_eq_zero_of_finiteDimensional [FiniteDimensional k K]
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {t : LineBundleClass X} (ht : LineBundleClass.NumericallyTrivial k (X ↘ Spec (.of k)) t)
    (c : LineBundleClass Y) :
    classIntersectionNumber K Y (LineBundleClass.pullback g t) c = 0 := by
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback H ‹_›
  have : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of K)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 2).of_isPullback H ‹_›
  have : GeometricallyIntegral (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback H ‹_›
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton (Y ↘ Spec (.of K))
  have h := ht.pullback_of_finiteDimensional H.w
  refine numericallyEquivalent_one_right.1 ?_ c
  rw [numericallyEquivalent_iff_numericallyTrivial_of_smooth, mul_one]
  exact h.inv

omit [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
  [GeometricallyIntegral (X ↘ Spec (.of k))] in
/-- A line-bundle class `c` on the base change `Y` of `X` along `K / k` spreads out: there are an
affine scheme `U` of finite type over `k`, a point `u : Spec K ⟶ U` and a class `b` on `X ×_k U`
such that `Y` is the fibre at `u` of `X ×_k U ⟶ U`, compatibly with the projections to `X`, and `c`
is the restriction of `b`. -/
private lemma exists_isPullback_finiteType
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) (c : LineBundleClass Y) :
    ∃ (U : Over (Spec (.of k))) (_ : IsAffineHom U.hom) (_ : LocallyOfFiniteType U.hom)
      (u : Spec (.of K) ⟶ U.left) (h : Y ⟶ pullback U.hom (X ↘ Spec (.of k)))
      (b : LineBundleClass (pullback U.hom (X ↘ Spec (.of k)))),
      IsPullback h (Y ↘ Spec (.of K)) (pullback.fst U.hom (X ↘ Spec (.of k))) u ∧
        h ≫ pullback.snd U.hom (X ↘ Spec (.of k)) = g ∧ LineBundleClass.pullback h b = c := by
  let x := X ↘ Spec (.of k)
  let β : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  obtain ⟨U, hU, hU', ι, b, hb⟩ := exists_lineBundleClass_pullback_finiteType x β
    (LineBundleClass.pullback H.flip.isoPullback.inv c)
  have hι : ι.left ≫ U.hom = β := Over.w ι
  let h : Y ⟶ pullback U.hom x :=
    pullback.lift ((Y ↘ Spec (.of K)) ≫ ι.left) g (by rw [Category.assoc, hι]; exact H.w.symm)
  have hhb : LineBundleClass.pullback h b = c := by
    have hh : h = H.flip.isoPullback.hom ≫ ((Over.pullback x).map ι).left := by
      apply pullback.hom_ext
      · simp only [h, pullback.lift_fst, Category.assoc, Over.pullback_map_left]
        exact (H.flip.isoPullback_hom_fst_assoc _).symm
      · simp only [h, pullback.lift_snd, Category.assoc, Over.pullback_map_left]
        exact H.flip.isoPullback_hom_snd.symm
    rw [hh, ← LineBundleClass.pullback_comp, hb, LineBundleClass.pullback_comp, Iso.hom_inv_id,
      LineBundleClass.pullback_id]
  have hhq : h ≫ pullback.snd U.hom x = g := pullback.lift_snd _ _ _
  refine ⟨U, hU, hU', ι.left, h, b, ?_, hhq, hhb⟩
  refine .of_right (t := (IsPullback.of_hasPullback U.hom x).flip) ?_ (pullback.lift_fst _ _ _)
  rw [hhq, hι]
  exact H

/-- The pullback of a numerically trivial class along an arbitrary extension of the ground field is
numerically trivial. The class `c` spreads out over an affine scheme of finite type over `k`, and
intersection numbers in the resulting family are computed at a closed point. -/
private lemma classIntersectionNumber_pullback_eq_zero
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {t : LineBundleClass X} (ht : LineBundleClass.NumericallyTrivial k (X ↘ Spec (.of k)) t)
    (c : LineBundleClass Y) :
    classIntersectionNumber K Y (LineBundleClass.pullback g t) c = 0 := by
  obtain ⟨U, _, _, u, h, b, Hh, hhq, hhb⟩ := exists_isPullback_finiteType H c
  -- `f : X ×_k U ⟶ U` is a family of surfaces, and `Y` is its fibre at the point `u` of `U`.
  let f := pullback.fst U.hom (X ↘ Spec (.of k))
  let q := pullback.snd U.hom (X ↘ Spec (.of k))
  have Hq : IsPullback q f (X ↘ Spec (.of k)) U.hom := (IsPullback.of_hasPullback U.hom _).flip
  have : IsProper f := MorphismProperty.of_isPullback Hq ‹_›
  have : SmoothOfRelativeDimension 2 f :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 2).of_isPullback Hq ‹_›
  have : GeometricallyIntegral f := MorphismProperty.of_isPullback Hq ‹_›
  have : IsNoetherian U.left := isNoetherian_of_finiteType U.hom
  -- Move to a closed point `s` in the closure of the image of `u`.
  obtain ⟨s, hs, hsc⟩ := (isClosed_closure (s := {u (IsLocalRing.closedPoint K)}))
    |>.exists_closed_singleton (closure_nonempty_iff.mpr (Set.singleton_nonempty _))
  have hJ := isLocallyConstant_classIntersectionNumber_fiber f (LineBundleClass.pullback q t) b
  rw [← hhq, ← LineBundleClass.pullback_comp, ← hhb, classIntersectionNumber_pullback_eq_fiber Hh]
  refine ((specializes_iff_mem_closure.mpr hs).map hJ.continuous).eq.trans ?_
  -- The residue field of `s` is finite over `k`, and the fibre over `s` is the base change of `X`.
  let : U.left.Over (Spec (.of k)) := ⟨U.hom⟩
  have : LocallyOfFiniteType (U.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType U.hom›
  have : IsClosedImmersion (U.left.fromSpecResidueField s) :=
    isClosed_singleton_iff_isClosedImmersion.mp hsc
  have : IsFinite (U.left.fromSpecResidueField s ≫ U.left ↘ Spec (.of k)) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have : FiniteDimensional k (U.left.residueField s) := by
    rwa [Scheme.fromSpecResidueField_comp_over, IsFinite.SpecMap_iff] at this
  let := f.fiberOverSpecResidueField s
  rw [LineBundleClass.pullback_comp]
  exact classIntersectionNumber_pullback_eq_zero_of_finiteDimensional
    ((X ↘ Spec (.of k)).isPullback_fiber_pullback_fst_over_spec s) ht _

/-- **Numerical equivalence is preserved by extension of the ground field.** Let `X` be a proper,
geometrically integral surface, smooth over a field `k`, and let `Y` be its base change along an
arbitrary field extension `K / k`, given as a cartesian square with projection `g : Y ⟶ X`. If two
line-bundle classes on `X` are numerically equivalent, then so are their pullbacks to `Y`. The test
classes on `Y` need not come from `X`. -/
theorem NumericallyEquivalent.pullback
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {a b : LineBundleClass X} (h : NumericallyEquivalent k X a b) :
    NumericallyEquivalent K Y (LineBundleClass.pullback g a) (LineBundleClass.pullback g b) := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of K)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 2).of_isPullback H ‹_›
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback H ‹_›
  have : GeometricallyIntegral (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback H ‹_›
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton (Y ↘ Spec (.of K))
  have : Smooth (Y ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 2 _
  have : IsRegular Y := IsRegular.of_smooth (Y ↘ Spec (.of K))
  have hdim : topologicalKrullDim Y = 2 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (Y ↘ Spec (.of K))
  rw [numericallyEquivalent_iff_numericallyTrivial_of_smooth] at h
  -- Write `b = a * (a⁻¹ * b)` and use bilinearity on `Y`.
  refine numericallyEquivalent_iff.2 fun c ↦ ?_
  rw [← mul_inv_cancel_left a b, LineBundleClass.pullback_mul,
    classIntersectionNumber_mul_left K hdim.le,
    classIntersectionNumber_pullback_eq_zero H h, add_zero]

/-- **Numerical equivalence and extension of the ground field.** On a proper, geometrically integral
surface, smooth over a field `k`, two line-bundle classes are numerically equivalent exactly when
their pullbacks to the base change along an arbitrary field extension `K / k` are. -/
theorem numericallyEquivalent_pullback_iff
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {a b : LineBundleClass X} :
    NumericallyEquivalent K Y (LineBundleClass.pullback g a) (LineBundleClass.pullback g b) ↔
      NumericallyEquivalent k X a b :=
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  ⟨NumericallyEquivalent.of_pullback H, NumericallyEquivalent.pullback H⟩

end FieldExtension

end TauCeti.AlgebraicGeometry.Chow
