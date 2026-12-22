/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange

/-!
# The surface intersection pairing under extension of the base field

The surface intersection number of two line-bundle classes is unchanged by extension of the
ground field. The comparison uses the actual pullback classes in a cartesian square.
Quasi-compactness and quasi-separation suffice for flat base change of the truncated Euler
characteristic defining the pairing. This truncated Euler characteristic uses `Module.finrank`,
so infinite-dimensional cohomology contributes zero. In particular, the intersection number on the
base change of a family `f : X ⟶ S` along a field-valued point of `S` is the intersection number on
the scheme-theoretic fibre of `f` over the image point
(`TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_pullback_eq_fiber`).

Numerical equivalence of the extended classes implies numerical equivalence of the original
classes. The converse requires testing against classes on the extended scheme that need not
descend, and does not follow just from preservation of the pairing on pullback classes. For smooth
proper geometrically integral surfaces it is proved in
`TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.FieldExtension`.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3 (flat base change).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Chow

universe u

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  [CompactSpace X] [QuasiSeparatedSpace X]

include H in
/-- Extension of the ground field preserves the surface intersection number of two
line-bundle classes. -/
theorem classIntersectionNumber_pullback (a b : LineBundleClass X) :
    classIntersectionNumber K Y (LineBundleClass.pullback g a) (LineBundleClass.pullback g b) =
      classIntersectionNumber k X a b := by
  rw [classIntersectionNumber_eq, classIntersectionNumber_eq,
    ← LineBundleClass.pullback_one g, ← LineBundleClass.pullback_inv,
    ← LineBundleClass.pullback_inv, ← LineBundleClass.pullback_mul]
  simp only [LineBundleClass.eulerCharBelow_pullback H]

include H in
/-- Extension of the ground field preserves the surface intersection number of two actual
invertible sheaves. -/
theorem intersectionNumber_pullback (L M : InvertibleSheaf X) :
    intersectionNumber K Y ((InvertibleSheaf.pullback g).obj L)
        ((InvertibleSheaf.pullback g).obj M) = intersectionNumber k X L M := by
  simpa only [LineBundleClass.pullback_mk, classIntersectionNumber_mk_mk] using
    classIntersectionNumber_pullback H (LineBundleClass.mk L) (LineBundleClass.mk M)

include H in
/-- Numerical equivalence after extension of the ground field implies numerical equivalence
before extension. -/
theorem NumericallyEquivalent.of_pullback {a b : LineBundleClass X}
    (h : NumericallyEquivalent K Y (LineBundleClass.pullback g a) (LineBundleClass.pullback g b)) :
    NumericallyEquivalent k X a b := by
  rw [numericallyEquivalent_iff]
  intro c
  simpa only [classIntersectionNumber_pullback H] using
    h.classIntersectionNumber_right (LineBundleClass.pullback g c)

end

section Point

variable {X S : Scheme.{u}} {f : X ⟶ S} [QuasiCompact f] [QuasiSeparated f]

/-- **Intersection numbers on the fibre at a field-valued point.** Let `Y` be the base change of
`f : X ⟶ S` along a point `u : Spec K ⟶ S` with values in a field. The intersection number over `K`
of the pullbacks to `Y` of two classes on `X` is that of their restrictions to the
scheme-theoretic fibre of `f` over the image of `u`, over its residue field. -/
theorem classIntersectionNumber_pullback_eq_fiber {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] {g : Y ⟶ X} {u : Spec (.of K) ⟶ S}
    (H : IsPullback g (Y ↘ Spec (.of K)) f u) (a b : LineBundleClass X) :
    letI := f.fiberOverSpecResidueField (u (IsLocalRing.closedPoint K))
    classIntersectionNumber K Y (LineBundleClass.pullback g a) (LineBundleClass.pullback g b) =
      classIntersectionNumber (S.residueField (u (IsLocalRing.closedPoint K)))
        (f.fiber (u (IsLocalRing.closedPoint K)))
        (LineBundleClass.pullback (f.fiberι _) a) (LineBundleClass.pullback (f.fiberι _) b) := by
  let s := u (IsLocalRing.closedPoint K)
  let := f.fiberOverSpecResidueField s
  let φ := S.descResidueField (Scheme.stalkClosedPointTo u)
  let : Algebra (S.residueField s) K := φ.hom.toAlgebra
  let i : Spec (.of K) ⟶ Spec (S.residueField s) :=
    Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) K))
  have hi : i ≫ S.fromSpecResidueField s = u :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K S u
  -- `Y` is the base change of the residue fibre along `i`, by cancelling the residue-fibre square.
  have Hs : IsPullback (f.fiberι s) (f.fiberToSpecResidueField s) f (S.fromSpecResidueField s) :=
    .of_hasPullback f (S.fromSpecResidueField s)
  rw [← hi] at H
  have hw : g ≫ f = ((Y ↘ Spec (.of K)) ≫ i) ≫ S.fromSpecResidueField s := by
    rw [H.w, Category.assoc]
  have : QuasiCompact (f.fiberToSpecResidueField s) := MorphismProperty.of_isPullback Hs ‹_›
  have : QuasiSeparated (f.fiberToSpecResidueField s) := MorphismProperty.of_isPullback Hs ‹_›
  have : CompactSpace (f.fiber s) :=
    QuasiCompact.compactSpace_of_compactSpace (f.fiberToSpecResidueField s)
  have : QuasiSeparatedSpace (f.fiber s) :=
    quasiSeparatedSpace_of_quasiSeparated (f.fiberToSpecResidueField s)
  rw [← Hs.lift_fst g ((Y ↘ Spec (.of K)) ≫ i) hw, ← LineBundleClass.pullback_comp,
    ← LineBundleClass.pullback_comp]
  exact classIntersectionNumber_pullback (k := S.residueField s) (X := f.fiber s)
    (H.of_right' Hs) _ _

end Point

end TauCeti.AlgebraicGeometry.Chow
