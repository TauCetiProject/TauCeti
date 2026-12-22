/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Semicontinuity
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Intersection numbers in families of surfaces are locally constant

Let `f : X ⟶ S` be a proper morphism, smooth of relative dimension two, with geometrically integral
fibres, over a Noetherian scheme `S`, and let `a` and `b` be line-bundle classes on `X`.
Then the intersection number `a_s · b_s` on the fibre `X_s`, computed over the residue field `κ(s)`,
is a locally constant function of `s`.

The intersection number is the second mixed difference of the Euler characteristic, which is locally
constant on the fibres of a proper flat family. The Euler characteristic entering the definition is
truncated: it is the alternating sum of the dimensions of `H⁰`, `H¹` and `H²`. Local constancy holds
for the alternating sum over all degrees in which some fibre has cohomology. The two agree when the
cohomology of the fibres vanishes in degrees at least three. We do not use this vanishing, but only
the fact that every truncation below `n ≥ 3` computes the intersection number on a proper integral
surface with factorial local rings
(`TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_eq_of_three_le`).

## Main results

* `TauCeti.AlgebraicGeometry.Chow.isLocallyConstant_classIntersectionNumber_fiber`: local constancy
  of the intersection number of two classes on the fibres of a family of surfaces.

## References

* [The Stacks Project, Lemma 0B9T](https://stacks.math.columbia.edu/tag/0B9T), the Euler
  characteristic of the fibres.
* [The Stacks Project, Definition 0BEP](https://stacks.math.columbia.edu/tag/0BEP), the
  intersection number as a coefficient of the Euler characteristic.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

section Family

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsNoetherian S] [IsProper f]

/-- For a proper flat family over a Noetherian base, the Euler characteristics of the
restrictions of a line-bundle class to the fibres, truncated below any large enough `n`, are locally
constant. The bound does not depend on the class. -/
private lemma exists_isLocallyConstant_eulerCharBelow_fiber [Flat f] :
    ∃ b : ℕ, ∀ n, b ≤ n → ∀ a : LineBundleClass X, IsLocallyConstant fun s : S ↦
      letI := f.fiberOverSpecResidueField s
      LineBundleClass.eulerCharBelow (S.residueField s)
        (LineBundleClass.pullback (f.fiberι s) a) n := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨b, hb⟩ := Scheme.Modules.exists_subsingleton_cohomology_of_isAffineHom X
  refine ⟨b, fun n hn a ↦ ?_⟩
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  -- The inverse image of an open under a map from a one-point scheme is empty or everything.
  have (s : S) : IsAffineHom (S.fromSpecResidueField s) :=
    ⟨fun _ _ ↦ .of_subsingleton Set.subsingleton_of_subsingleton⟩
  have (s : S) : IsAffineHom (f.fiberι s) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).flip (this s)
  have hflat (x : X) : letI := Module.compHom (L.obj.presheaf.stalk x) (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (L.obj.presheaf.stalk x) := by
    let := Module.compHom (L.obj.presheaf.stalk x) (f.stalkMap x).hom
    let := (f.stalkMap x).hom.toAlgebra
    have : IsScalarTower (S.presheaf.stalk (f x)) (X.presheaf.stalk x) (L.obj.presheaf.stalk x) :=
      .of_compHom _ _ _
    have : Module.Flat (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
    exact Module.Flat.trans (S.presheaf.stalk (f x)) (X.presheaf.stalk x) _
  simpa only [LineBundleClass.pullback_mk, LineBundleClass.eulerCharBelow_mk,
    InvertibleSheaf.pullback_obj_obj] using
    f.isLocallyConstant_eulerCharBelow_fiber L.obj hflat n
      fun s m hm ↦ hb (f.fiberι s) _ m (hn.trans hm)

/-- **Intersection numbers in families of surfaces are locally constant.** Let `f : X ⟶ S` be a
proper morphism, smooth of relative dimension two with geometrically integral fibres, over a
Noetherian scheme, and let `a` and `b` be line-bundle classes on `X`. Then the intersection number
of the restrictions of `a` and `b` to the fibre `X_s` over the residue field `κ(s)` is a locally
constant function of `s`. -/
theorem isLocallyConstant_classIntersectionNumber_fiber [SmoothOfRelativeDimension 2 f]
    [GeometricallyIntegral f] (a b : LineBundleClass X) :
    IsLocallyConstant fun s : S ↦
      letI := f.fiberOverSpecResidueField s
      classIntersectionNumber (S.residueField s) (f.fiber s)
        (LineBundleClass.pullback (f.fiberι s) a) (LineBundleClass.pullback (f.fiberι s) b) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  obtain ⟨m, hm⟩ := exists_isLocallyConstant_eulerCharBelow_fiber f
  obtain ⟨n, hmn, hn₃⟩ : ∃ n, m ≤ n ∧ 3 ≤ n := ⟨max m 3, le_max_left _ _, le_max_right _ _⟩
  have hn := hm n hmn
  convert (((hn 1).sub (hn a⁻¹)).sub (hn b⁻¹)).add (hn (a⁻¹ * b⁻¹)) using 2 with s
  let := f.fiberOverSpecResidueField s
  have : IsProper (f.fiber s ↘ Spec (.of (S.residueField s))) :=
    f.isProper_fiberToSpecResidueField s
  have : SmoothOfRelativeDimension 2 (f.fiber s ↘ Spec (.of (S.residueField s))) :=
    Scheme.Hom.smoothOfRelativeDimension_fiberToSpecResidueField 2 f s
  have : Smooth (f.fiber s ↘ Spec (.of (S.residueField s))) := SmoothOfRelativeDimension.smooth 2 _
  have : IsRegular (f.fiber s) := IsRegular.of_smooth (f.fiber s ↘ Spec (.of (S.residueField s)))
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := 2)
    (f.fiber s ↘ Spec (.of (S.residueField s)))
  rw [classIntersectionNumber_eq_of_three_le _ hdim.le hn₃]
  simp only [Pi.add_apply, Pi.sub_apply, LineBundleClass.pullback_one,
    LineBundleClass.pullback_inv, LineBundleClass.pullback_mul]

end Family

end TauCeti.AlgebraicGeometry.Chow
