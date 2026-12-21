/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Finite

/-!
# Finite torsion of group schemes

The torsion of a proper commutative group scheme is finite at an invertible index:
it is the kernel of a finite multiplication endomorphism.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.GroupScheme

universe u

/-- The torsion of a proper commutative group scheme is finite over the base
when its index is invertible. -/
theorem isFinite_torsion_hom_of_isUnit {S : Scheme.{u}} (G : CommGrp (Over S))
    [IsProper G.X.hom] {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) :
    IsFinite (torsion G n).X.hom := by
  rw [torsion_eq_kernel]
  have : IsFinite ((CommGrp.forget₂Grp (Over S)).map (n : End G).asHom).hom.hom.left := by
    rw [CommGrp.forget₂Grp_map_hom, CommGrp.intCast_hom_hom_hom]
    exact isFinite_zpow_id_left_of_isUnit G.X hn
  infer_instance

end TauCeti.GroupScheme
