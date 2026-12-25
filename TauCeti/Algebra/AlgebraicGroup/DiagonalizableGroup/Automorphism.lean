/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.DSimpPercent
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv

/-!
# Automorphisms of a diagonalizable group from automorphisms of its character group

Let `Γ` act by automorphisms on a commutative group `G`. Then `Γ` acts on the coordinate ring
`R[G]` of the diagonalizable group `D(G)`. For example, a finite quotient of a Galois group acts on
the dual group of a torus through its action on the cocharacters of the torus.

## Main definitions

* `TauCeti.DiagonalizableGroup.monoidAlgebraAut`: the action of `Γ` on `R[G]`, as a homomorphism to
  the automorphisms of the commutative Hopf algebra `R[G]`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.5 (diagonalizable groups).
-/

public section

open CategoryTheory

universe u w

namespace TauCeti.DiagonalizableGroup

variable (R : Type u) [CommRing R] (Γ : Type*) [Group Γ] (G : Type w) [CommGroup G]
  [MulDistribMulAction Γ G]

/-- An action of `Γ` on the character group `G` by automorphisms gives an action on `R[G]`, the
coordinate ring of the diagonalizable group `D(G)`. -/
noncomputable def monoidAlgebraAut : Γ →* Aut (_root_.CommHopfAlgCat.of R (MonoidAlgebra R G)) where
  toFun γ := .of (_root_.CommHopfAlgCat.isoMk
    (MonoidAlgebra.domCongrBialgEquiv R R (MulDistribMulAction.toMulEquiv G γ)))
  map_one' := by
    ext g
    simp
  map_mul' γ δ := by
    ext g
    simp [mul_smul]

/-- The automorphism given by `γ` sends the character `g` to `γ • g`. -/
@[simp]
theorem monoidAlgebraAut_single (γ : Γ) (g : G) (r : R) :
    (dsimp% only ((monoidAlgebraAut R Γ G γ).asIso.hom.hom (MonoidAlgebra.single g r))) =
      MonoidAlgebra.single (γ • g) r :=
  MonoidAlgebra.domCongrBialgEquiv_single _ g r

end TauCeti.DiagonalizableGroup
