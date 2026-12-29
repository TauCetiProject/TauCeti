/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Etale
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# The torsion of a smooth commutative group scheme at an invertible index

The torsion kernel is étale over the base whenever the index is invertible.

## References

* J. S. Milne, *Abelian Varieties* (2022), §8, Theorem 8.2, for the abelian variety statement.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.GroupScheme

universe u

/-- The scheme-theoretic torsion of a smooth commutative group scheme is étale over the
base when its index is invertible. -/
theorem etale_torsion_hom_of_isUnit {S : Scheme.{u}} (G : CommGrp (Over S)) [Smooth G.X.hom]
    {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) : Etale (torsion G n).X.hom := by
  rw [torsion_eq_kernel]
  apply Grp.etale_kernel_hom ((CommGrp.forget₂Grp (Over S)).map (n : End G).asHom)
  rw [CommGrp.forget₂Grp_map_hom, CommGrp.intCast_hom_hom_hom]
  exact etale_zpow_id_left_of_isUnit G.X hn

/-- The scheme-theoretic torsion kernel of a smooth commutative group scheme is étale over
the ground field when its index is nonzero in that field. -/
theorem etale_torsion_hom_of_intCast_ne_zero {K : Type u} [Field K]
    (G : CommGrp (Over (Spec (.of K)))) [Smooth G.X.hom] {n : ℤ} (hn : (n : K) ≠ 0) :
    Etale (torsion G n).X.hom :=
  etale_torsion_hom_of_isUnit G
    ((CommRingCat.isUnit_intCast_ΓSpec_iff (.of K) n).2 (isUnit_iff_ne_zero.mpr hn))

end TauCeti.GroupScheme
