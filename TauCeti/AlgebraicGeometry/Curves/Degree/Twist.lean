/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Degree.Power
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Fibers.BaseChange

/-!
# Degrees of twists after scalar extension

After an arbitrary extension of the ground field, if the base-changed proper curve is integral,
twisting by a class pulled back from the original curve adds its degree.
For a family obtained by scalar extension of a proper scheme of dimension at most one over
a field, on an integral residue fibre the twist by the pullback of `A^⊗n` has degree
`deg(Lₚ) + n * deg(A)`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

/-- After scalar extension of a proper scheme of dimension at most one over a field,
tensoring with the pullback of the integer power `b ^ n` of a class `b` adds `n` times its degree
if the base-changed scheme is integral. -/
theorem LineBundleClass.eulerDegree_mul_pullback_zpow
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {C Y : Scheme.{u}} [C.Over (Spec (.of k))] [Y.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of k))] [IsIntegral Y]
    [RelativeDimensionLE 1 (C ↘ Spec (.of k))] {g : Y ⟶ C}
    (a : LineBundleClass Y)
    (hY : IsPullback g (Y ↘ Spec (.of K)) (C ↘ Spec (.of k)) (Spec.algebraMap k K))
    (b : LineBundleClass C) (n : ℤ) :
    eulerDegree K (a * pullback g (b ^ n)) = eulerDegree K a + n * eulerDegree k b := by
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback hY inferInstance
  have : RelativeDimensionLE 1 (Y ↘ Spec (.of K)) := RelativeDimensionLE.of_isPullback hY
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial Y).obj 0
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial Y).obj 1
  rw [pullback_zpow, eulerDegree_mul_of_isIntegral, eulerDegree_zpow_of_isIntegral,
    eulerDegree_pullback hY]

/-- After an arbitrary extension of the ground field of a proper curve, provided the
base-changed curve is integral, tensoring with the pullback of a class from the original
curve adds the degree of that class. -/
theorem LineBundleClass.eulerDegree_mul_pullback
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {C Y : Scheme.{u}} [C.Over (Spec (.of k))] [Y.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of k))] [IsIntegral Y]
    [RelativeDimensionLE 1 (C ↘ Spec (.of k))] {g : Y ⟶ C}
    (a : LineBundleClass Y)
    (hY : IsPullback g (Y ↘ Spec (.of K)) (C ↘ Spec (.of k)) (Spec.algebraMap k K))
    (b : LineBundleClass C) :
    eulerDegree K (a * pullback g b) = eulerDegree K a + eulerDegree k b := by
  simpa only [zpow_one, Int.cast_one, one_mul] using eulerDegree_mul_pullback_zpow a hY b 1

namespace InvertibleSheaf

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    {C X : Scheme.{u}} [C.Over (Spec (.of k))] [X.Over (Spec (.of R))]
    [IsProper (C ↘ Spec (.of k))] {g : X ⟶ C}

section

variable [RelativeDimensionLE 1 (C ↘ Spec (.of k))]

/-- In a family obtained by scalar extension of a proper scheme of dimension at most one over
a field, a twist by the pullback of `A^⊗n` adds `n * deg(A)` to the degree of an integral residue
fibre. -/
theorem eulerDegree_residueFiber_tensorProduct_pullback_tensorZPow (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (A : InvertibleSheaf C) (n : ℤ) (p : PrimeSpectrum R)
    [IsIntegral (Limits.pullback (X ↘ Spec (.of R))
      (Spec.algebraMap R p.asIdeal.ResidueField))] :
    ((L.tensorProduct ((pullback g).obj (A.tensorZPow n))).residueFiber
      p).eulerDegree p.asIdeal.ResidueField =
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField + n * A.eulerDegree k := by
  simp only [← LineBundleClass.eulerDegree_mk, LineBundleClass.mk_residueFiber_tensorProduct,
    LineBundleClass.mk_residueFiber_pullback, LineBundleClass.mk_tensorZPow]
  exact LineBundleClass.eulerDegree_mul_pullback_zpow _ (hX.isPullback_residueFiber p) _ n

end

/-- For a proper geometrically integral scheme of dimension at most one over a field,
after base change to an affine scheme, twisting by the pullback of `A^⊗n` adds
`n * deg(A)` on every residue fibre. -/
theorem eulerDegree_residueFiber_tensorProduct_pullback_tensorZPow_of_geometricallyIntegral
    (L : InvertibleSheaf X)
    [GeometricallyIntegral (C ↘ Spec (.of k))]
    [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (A : InvertibleSheaf C) (n : ℤ) (p : PrimeSpectrum R) :
    ((L.tensorProduct ((pullback g).obj (A.tensorZPow n))).residueFiber p).eulerDegree
      p.asIdeal.ResidueField = (L.residueFiber p).eulerDegree p.asIdeal.ResidueField +
        n * A.eulerDegree k := by
  have : IsIntegral (Limits.pullback (X ↘ Spec (.of R))
      (Spec.algebraMap R p.asIdeal.ResidueField)) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (hX.isPullback_residueFiber p)
  exact L.eulerDegree_residueFiber_tensorProduct_pullback_tensorZPow hX A n p

end InvertibleSheaf

end

end TauCeti.AlgebraicGeometry
