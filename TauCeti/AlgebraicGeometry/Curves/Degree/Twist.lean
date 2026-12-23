/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Degree.Power
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Power
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Fibers.BaseChange

/-!
# Degrees of twists after scalar extension

After an arbitrary extension of the ground field, if the base-changed proper curve is integral,
twisting by a class pulled back from the original curve adds its degree.
For a family obtained from a geometrically integral curve,
the degree of the residue-fibre twist by the pullback of `A^⊗n` is `deg(Lₚ) + n * deg(A)`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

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
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback hY inferInstance
  have : RelativeDimensionLE 1 (Y ↘ Spec (.of K)) := RelativeDimensionLE.of_isPullback hY
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial Y).obj 0
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial Y).obj 1
  rw [eulerDegree_mul_of_isIntegral, eulerDegree_pullback hY b]

namespace InvertibleSheaf

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    {C X : Scheme.{u}} [C.Over (Spec (.of k))] [X.Over (Spec (.of R))]
    [IsProper (C ↘ Spec (.of k))] [GeometricallyIntegral (C ↘ Spec (.of k))]
    [RelativeDimensionLE 1 (C ↘ Spec (.of k))] {g : X ⟶ C}

/-- Tensoring with the pullback of a ground-field line bundle adds its degree on each fibre. -/
theorem eulerDegree_residueFiber_tensorProduct_pullback (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (A : InvertibleSheaf C) (p : PrimeSpectrum R) :
    ((L.tensorProduct ((pullback g).obj A)).residueFiber p).eulerDegree
        p.asIdeal.ResidueField =
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField + A.eulerDegree k := by
  have hFiber := hX.isPullback_residueFiber p
  let Y := Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R p.asIdeal.ResidueField)
  have : IsIntegral Y :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ hFiber
  simp only [← LineBundleClass.eulerDegree_mk, LineBundleClass.mk_residueFiber_tensorProduct,
    LineBundleClass.mk_residueFiber_pullback]
  exact LineBundleClass.eulerDegree_mul_pullback _ hFiber (LineBundleClass.mk A)

/-- A twist by the pullback of `A^⊗n` adds `n * deg(A)` to the degree of each residue fibre. -/
theorem eulerDegree_residueFiber_tensorProduct_pullback_tensorPow (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (A : InvertibleSheaf C) (n : ℕ) (p : PrimeSpectrum R) :
    ((L.tensorProduct ((pullback g).obj (TauCeti.tensorPow A n))).residueFiber
      p).eulerDegree p.asIdeal.ResidueField =
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField + n * A.eulerDegree k := by
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of k))
  have hA : (TauCeti.tensorPow A n).eulerDegree k = n * A.eulerDegree k := by
    simpa only [← LineBundleClass.mk_tensorPow, LineBundleClass.eulerDegree_mk] using
      LineBundleClass.eulerDegree_pow_of_isIntegral k (LineBundleClass.mk A) n
  rw [L.eulerDegree_residueFiber_tensorProduct_pullback hX, hA]

end InvertibleSheaf

end

end TauCeti.AlgebraicGeometry
