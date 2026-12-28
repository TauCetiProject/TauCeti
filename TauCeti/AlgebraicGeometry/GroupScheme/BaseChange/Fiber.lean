/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers.Equality
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# Fibrewise equality of group scheme homomorphisms

The underlying morphisms agree on a fibre exactly when the base-changed group homomorphisms
over the residue field agree.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace CategoryTheory.Grp

/-- Membership in the fibrewise equality locus can be tested on group homomorphisms. -/
theorem mem_fiberEqLocus_iff {S : Scheme.{u}} {G H : Grp (Over S)} (φ ψ : G ⟶ H) (s : S) :
    s ∈ Over.fiberEqLocus φ.hom.hom ψ.hom.hom ↔
      (Over.pullback (S.fromSpecResidueField s)).mapGrp.map φ =
        (Over.pullback (S.fromSpecResidueField s)).mapGrp.map ψ := by
  rw [Over.mem_fiberEqLocus, ← (Grp.forget (Over (Spec (S.residueField s)))).map_injective_iff]
  simp only [Grp.forget_map, Functor.mapGrp_map_hom_hom]
  -- The hom types depend on the source and target, so `simp` cannot rewrite them separately.
  -- Unfolding `Functor.mapGrp` on objects gives `Functor.mapGrp_obj_X` definitionally.
  rfl

/-- The preimage of the fibrewise equality locus of two group scheme homomorphisms is
the equality locus of the base-changed homomorphisms. -/
theorem preimage_fiberEqLocus {S T : Scheme.{u}} {G H : Grp (Over S)} (φ ψ : G ⟶ H)
    (f : T ⟶ S) :
    f ⁻¹' Over.fiberEqLocus φ.hom.hom ψ.hom.hom =
      Over.fiberEqLocus ((Over.pullback f).mapGrp.map φ).hom.hom
        ((Over.pullback f).mapGrp.map ψ).hom.hom := by
  simp only [Over.preimage_fiberEqLocus, Functor.mapGrp_map_hom_hom]
  -- As above, unfolding `Functor.mapGrp` identifies the objects in the dependent hom types.
  rfl

end CategoryTheory.Grp
