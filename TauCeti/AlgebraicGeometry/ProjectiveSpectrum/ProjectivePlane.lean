/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.KrullDimension
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Normal
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Flatness of locally quasi-finite morphisms to the projective plane

A locally quasi-finite morphism locally of finite type from a normal integral scheme of dimension
at least two to the projective plane is flat by miracle flatness. In particular, a finite
morphism in this situation is a finite flat cover with a well-defined degree.

## References

* [The Stacks Project, Lemma 10.128.1, Tag 00R4](https://stacks.math.columbia.edu/tag/00R4)
  (miracle flatness).
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A locally quasi-finite morphism locally of finite type from a normal integral scheme of
dimension at least two to the projective plane `Proj (Sym V)`, with `V` of dimension three, is
flat. -/
theorem flat_of_locallyQuasiFinite_to_projectivePlane {k V : Type u}
    [Field k] [AddCommGroup V] [Module k V]
    (hV : Module.finrank k V = 3) {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
    (hX : 2 ≤ topologicalKrullDim X) (f : X ⟶ Proj (homogeneousSubmodule k V))
    [LocallyQuasiFinite f] [LocallyOfFiniteType f] : Flat f := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  have : IsRegular (Proj (homogeneousSubmodule k V)) :=
    IsRegular.of_smooth (Proj (homogeneousSubmodule k V) ↘ Spec (.of k))
  have hdim := topologicalKrullDim_proj_le_of_finrank_eq_succ (n := 2) hV
  exact f.flat_of_locallyQuasiFinite_of_topologicalKrullDim_le hdim (hdim.trans hX)

end AlgebraicGeometry.Scheme.Hom
