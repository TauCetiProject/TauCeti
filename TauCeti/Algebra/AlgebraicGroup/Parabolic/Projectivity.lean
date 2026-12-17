/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Projectivity

/-!
# Projective quotients and parabolic subgroups

For a reduced affine group of finite type over an algebraically closed field, a quotient by a
closed subgroup is projective exactly when the subgroup contains a Borel subgroup. For a smooth
closed subgroup this is exactly parabolicity. These criteria apply to every scheme representing
the native fppf quotient, and make no reductivity assumption on the ambient group.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.16.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §21.3.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  [IsReduced G] (I : HopfIdeal k G)
  {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
  (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅
    CommAlgCat.pointsSheaf (X.asOver (Spec (.of k))))

include e

/-- A closed subgroup of a reduced finite-type affine group has projective homogeneous quotient
if and only if it contains a Borel subgroup. No smoothness of the subgroup is required. -/
theorem isProjectiveOver_iff_exists_le_isBorelOverAlgClosed :
    X.IsProjectiveOver k ↔ ∃ B : HopfIdeal k G, IsBorelOverAlgClosed k G B ∧ I ≤ B :=
  (CommHopfAlgCat.isProjectiveOver_iff_isProper_of_fppfHomogeneousQuotient_iso G.obj I e).trans
    (isProper_overHom_iff_exists_le_isBorelOverAlgClosed I e)

/-- A smooth closed subgroup of a reduced finite-type affine group is parabolic if and only if
its homogeneous quotient is projective. Together with the properness criterion, this identifies
parabolicity, properness and projectivity without assuming reductivity. -/
theorem isProjectiveOver_iff_isParabolicOverAlgClosed
    (hI : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G I).obj) :
    X.IsProjectiveOver k ↔ IsParabolicOverAlgClosed k G I :=
  (CommHopfAlgCat.isProjectiveOver_iff_isProper_of_fppfHomogeneousQuotient_iso G.obj I e).trans
    (isProper_overHom_iff_isParabolicOverAlgClosed I hI e)

end TauCeti.HopfIdeal
