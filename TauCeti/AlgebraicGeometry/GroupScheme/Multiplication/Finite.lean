/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Etale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Finite multiplication on proper smooth commutative group schemes

Multiplication by an invertible integer is proper and étale, hence finite by the finiteness
criterion for proper locally quasi-finite morphisms.

## References

* [Stacks Project, Tag 02LS](https://stacks.math.columbia.edu/tag/02LS).
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

/-- Multiplication by an invertible integer on a proper smooth commutative group scheme
is finite. -/
theorem isFinite_zpow_left_of_isUnit {S : Scheme.{u}} (G : Over S) [CommGrpObj G]
    [Smooth G.hom] [IsProper G.hom] {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) :
    IsFinite (𝟙 G ^ n).left := by
  let f := (𝟙 G ^ n).left
  have : IsProper f := inferInstance
  have : Etale f := etale_zpow_left_of_isUnit G hn
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end TauCeti.GroupScheme
