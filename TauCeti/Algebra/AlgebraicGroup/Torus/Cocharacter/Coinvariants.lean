/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Basic
public import TauCeti.RepresentationTheory.Dual

/-!
# Galois coinvariants of the cocharacter lattice of a torus

Let `T` be a torus over a field `k` with absolute Galois group `Γ`. The perfect pairing between the
characters and the cocharacters of `T` induces a map `X_*(T)_Γ → Hom(X^*(T)^Γ, ℤ)` from the Galois
coinvariants of the cocharacters to the dual of the Galois-invariant characters. This file proves
that its kernel is the torsion of `X_*(T)_Γ`, and that it is surjective.

Over a henselian discretely valued field with separably closed residue field, `X_*(T)_Γ` is the
target of the Kottwitz homomorphism of `T`. The result then says that a class in this target is
torsion exactly when every character of `T` defined over the field takes the value zero on it.

## Main declarations

* `TauCeti.TorusCommHopfAlgCat.cocharacterCoinvariantsPairing`: the map
  `X_*(T)_Γ → Hom(X^*(T)^Γ, ℤ)`.
* `TauCeti.TorusCommHopfAlgCat.ker_cocharacterCoinvariantsPairing_eq_torsion`: its kernel is the
  torsion of `X_*(T)_Γ`.
* `TauCeti.TorusCommHopfAlgCat.cocharacterCoinvariantsPairing_surjective`: it is surjective.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §7.2.
-/

public section

namespace TauCeti

universe u

namespace TorusCommHopfAlgCat

open MultiplicativeTypeCommHopfAlgCat

variable {k : Type u} [Field k]

/-- The map `X_*(T)_Γ → Hom(X^*(T)^Γ, ℤ)` from the Galois coinvariants of the cocharacters of a
torus to the dual of its Galois-invariant characters, induced by the character--cocharacter
pairing. -/
noncomputable def cocharacterCoinvariantsPairing (T : TorusCommHopfAlgCat k) :
    (cocharacterGaloisRepresentation (toMultiplicativeTypeCommHopfAlgCat T)).Coinvariants →ₗ[ℤ]
      (Representation.ofMulDistribMulAction (Field.absoluteGaloisGroup k)
        (CommHopfAlgCat.geometricCharacterGroup T.obj.obj)).invariants →ₗ[ℤ] ℤ :=
  Representation.coinvariantsPairing _ _
    (characterCocharacterPairing (toMultiplicativeTypeCommHopfAlgCat T)) fun σ x f ↦ by
      have hx : Representation.ofMulDistribMulAction (Field.absoluteGaloisGroup k)
          (CommHopfAlgCat.geometricCharacterGroup T.obj.obj) σ x = σ • x := by
        -- Mathlib's lemma acts on the group and then applies `Additive.ofMul`. This is the
        -- scalar action on the additive character group by definition.
        rw [Representation.ofMulDistribMulAction_apply_apply]
        rfl
      rw [hx]
      exact characterCocharacterPairing_galois_invariant _ σ x f

/-- The class of a cocharacter pairs with a Galois-invariant character as the cocharacter does. -/
@[simp]
theorem cocharacterCoinvariantsPairing_mk_apply (T : TorusCommHopfAlgCat k)
    (f : cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T))
    (x : (Representation.ofMulDistribMulAction (Field.absoluteGaloisGroup k)
      (CommHopfAlgCat.geometricCharacterGroup T.obj.obj)).invariants) :
    cocharacterCoinvariantsPairing T (Representation.Coinvariants.mk _ f) x =
      characterCocharacterPairing (toMultiplicativeTypeCommHopfAlgCat T) x f :=
  Representation.coinvariantsPairing_mk_apply ..

/-- **The kernel of `X_*(T)_Γ → Hom(X^*(T)^Γ, ℤ)` is the torsion** of the Galois coinvariants
`X_*(T)_Γ` of the cocharacter lattice, for every torus `T` over a field. -/
theorem ker_cocharacterCoinvariantsPairing_eq_torsion (T : TorusCommHopfAlgCat k) :
    LinearMap.ker (cocharacterCoinvariantsPairing T) = Submodule.torsion ℤ
      (cocharacterGaloisRepresentation (toMultiplicativeTypeCommHopfAlgCat T)).Coinvariants :=
  have := cocharacterLattice_module_finite T
  Representation.ker_coinvariantsPairing_eq_torsion _ _ _
    (LinearMap.IsPerfPair.bijective_left _)

/-- The map `X_*(T)_Γ → Hom(X^*(T)^Γ, ℤ)` is surjective: every functional on the Galois-invariant
characters of a torus is the pairing with a class of cocharacters. -/
theorem cocharacterCoinvariantsPairing_surjective (T : TorusCommHopfAlgCat k) :
    Function.Surjective (cocharacterCoinvariantsPairing T) :=
  have := cocharacterLattice_module_finite T
  Representation.coinvariantsPairing_surjective _ _ _ (LinearMap.IsPerfPair.bijective_left _)

end TorusCommHopfAlgCat

end TauCeti
