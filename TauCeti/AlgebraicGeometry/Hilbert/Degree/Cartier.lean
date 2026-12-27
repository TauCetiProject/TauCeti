/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Hilbert.Basic

/-!
# Hilbert degree of a finite effective Cartier divisor

Over a field, the Euler degree of the divisor class determines the Hilbert degree of a
finite effective Cartier divisor. The Euler-characteristic formula requires finite-dimensional
structure-sheaf cohomology in degrees zero and one.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

universe u

/-- A finite effective Cartier divisor over a field is finite locally free of degree `d` if its
divisor class has Euler degree `d`. -/
theorem isFiniteLocallyFreeOfDegree_of_eulerDegree (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {I : X.IdealSheafData}
    [IsFinite (I.subschemeι ≫ X ↘ Spec (.of k))]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (hI : I.IsEffectiveCartier) {d : ℕ}
    (hd : LineBundleClass.eulerDegree k (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = d) :
    I.IsFiniteLocallyFreeOfDegree (X ↘ Spec (.of k)) d := by
  refine isFiniteLocallyFreeOfDegree_iff.mpr
    ⟨inferInstance, ((I.isRelativeEffectiveCartier_iff_isEffectiveCartier _).mpr hI).flat, ?_⟩
  funext s
  have hrank := hI.eulerDegree_inv_mk_toInvertibleSheaf k I s
  rw [hd] at hrank
  exact_mod_cast hrank.symm

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
