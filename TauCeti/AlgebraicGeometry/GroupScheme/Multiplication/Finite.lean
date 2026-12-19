/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Unramified
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Finite multiplication on group schemes

On a proper commutative group scheme, multiplication by an integer invertible on the
base is finite since it is proper and formally unramified.
-/

public section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

/-- Multiplication by an invertible integer on a proper commutative group scheme
is finite. -/
theorem isFinite_zpow_id_left_of_isUnit {S : Scheme.{u}} (G : Over S) [CommGrpObj G]
    [IsProper G.hom] {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) :
    IsFinite (𝟙 G ^ n).left := by
  have := formallyUnramified_zpow_id_left_of_isUnit G hn
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end TauCeti.GroupScheme
