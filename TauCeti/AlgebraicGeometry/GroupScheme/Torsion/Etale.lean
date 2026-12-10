/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.InfinitesimalPoints.ZPow

/-!
# Étale torsion of smooth commutative group schemes over a field

On a smooth commutative group scheme over a field, multiplication by an integer invertible
in the field is étale (`TauCeti.GroupScheme.etale_zpow_of_intCast_ne_zero`). The
scheme-theoretic torsion, as the fibre of this map over the unit section, is therefore étale.

## References

* J. S. Milne, *Abelian Varieties* (2022), §8, Theorem 8.2, for the abelian variety statement.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

variable {K : Type u} [Field K]

/-- The scheme-theoretic `n`-torsion of a smooth commutative group scheme over a field
is étale over the field when `n` is invertible there. -/
theorem etale_torsion_hom_of_intCast_ne_zero (G : CommGrp (Over (Spec (.of K)))) [Smooth G.X.hom]
    {n : ℤ} (hn : (n : K) ≠ 0) : Etale (torsion G n).X.hom := by
  rw [torsion_eq_kernel]
  apply Grp.etale_kernel_hom
  rw [CommGrp.forget₂Grp_map_hom, CommGrp.intCast_hom_hom_hom]
  exact etale_zpow_of_intCast_ne_zero G hn

end TauCeti.GroupScheme
