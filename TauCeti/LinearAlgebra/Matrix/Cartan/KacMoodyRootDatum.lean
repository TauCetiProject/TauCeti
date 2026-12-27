/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable

/-!
# Kac–Moody root data

A *Kac–Moody root datum* over a symmetrizable generalized Cartan matrix `(aᵢⱼ)` consists of an
abelian group `X` of weights, simple roots `αᵢ ∈ X` and simple coroots `hᵢ : X → ℤ` such that
`⟨hᵢ, αⱼ⟩ = aᵢⱼ`. This is the weight-theoretic input of a Kac–Moody `2`-category, whose objects are
the elements of `X`.

Nothing else is assumed: the index set and the rank of `X` may be infinite, `X` may have torsion,
and neither the roots nor the coroots need be linearly independent. This is what distinguishes it
from `TauCeti.CartanDatum`, which records a perfect pairing with a coweight lattice and independent
roots and coroots, and which has an underlying Kac–Moody root datum
(`TauCeti.CartanDatum.toKacMoodyRootDatum`).

## References

* Raphaël Rouquier, *2-Kac–Moody algebras*, arXiv:0812.5023, §4.1.2.
* Jonathan Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350, §1.
-/

public section

namespace TauCeti

variable {I X : Type*} [AddCommGroup X]

/-- A **Kac–Moody root datum** over a symmetrizable generalized Cartan matrix, on the abelian group
`X` of weights: simple roots `αᵢ ∈ X` and simple coroots `hᵢ : X → ℤ` with `⟨hᵢ, αⱼ⟩ = aᵢⱼ`. -/
@[ext]
structure KacMoodyRootDatum (A : SymmetrizableDatum I) (X : Type*) [AddCommGroup X] where
  /-- The simple roots `αᵢ`. -/
  root : I → X
  /-- The simple coroots `hᵢ`, as homomorphisms on weights. -/
  coroot : I → X →+ ℤ
  /-- The pairings of the simple coroots with the simple roots are the Cartan entries. -/
  coroot_root (i j : I) : coroot i (root j) = A.cartan i j

namespace KacMoodyRootDatum

attribute [simp] coroot_root

end KacMoodyRootDatum

/-- The Kac–Moody root datum underlying a Cartan datum on full lattices: the coweight lattice is
forgotten, and the simple coroots are retained as homomorphisms on weights. -/
def CartanDatum.toKacMoodyRootDatum {Y : Type*} [AddCommGroup Y] (D : CartanDatum I X Y) :
    KacMoodyRootDatum D.toSymmetrizableDatum X where
  root := D.root
  coroot i := (D.pairing.flip (D.coroot i)).toAddMonoidHom
  coroot_root i j := by simp

@[simp]
theorem CartanDatum.toKacMoodyRootDatum_root {Y : Type*} [AddCommGroup Y] (D : CartanDatum I X Y)
    (i : I) : D.toKacMoodyRootDatum.root i = D.root i := (rfl)

@[simp]
theorem CartanDatum.toKacMoodyRootDatum_coroot_apply {Y : Type*} [AddCommGroup Y]
    (D : CartanDatum I X Y) (i : I) (x : X) :
    D.toKacMoodyRootDatum.coroot i x = D.pairing x (D.coroot i) := (rfl)

end TauCeti
