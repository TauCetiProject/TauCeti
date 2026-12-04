/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Ample invertible sheaves on projective schemes

An embedding into projective space gives an ample invertible sheaf by pulling back
the first twisting sheaf.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IsProjectiveOver

universe u

/-- A scheme projective over a commutative ring has an ample invertible sheaf. -/
theorem exists_isAmple (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [X.IsProjectiveOver R] :
    ∃ L : InvertibleSheaf X, (LineBundleClass.mk L).IsAmple := by
  obtain ⟨V, _, _, _, f, hf, _⟩ := exists_isClosedImmersion (R := R) (X := X)
  let L : InvertibleSheaf _ :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V) 1, inferInstance⟩
  refine ⟨(InvertibleSheaf.pullback f).obj L, ?_⟩
  rw [← LineBundleClass.pullback_mk]
  exact (TauCeti.SymmetricAlgebra.isAmple_twistingSheaf R V Nat.one_pos).pullback f

end AlgebraicGeometry.Scheme.IsProjectiveOver
