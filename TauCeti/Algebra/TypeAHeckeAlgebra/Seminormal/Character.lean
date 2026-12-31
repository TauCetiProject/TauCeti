/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Specht
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

/-!
# The seminormal characters at parameter one

This file identifies the character of the seminormal block of a partition `ν` at parameter one,
as a representation of the symmetric group, with the integer Specht character `χ^ν` cast into
the coefficient field. The same nonvanishing of the integers from `1` to `n` that defines the
block gives its equivalence with the Specht module over that field
(`TauCeti.TypeAHeckeAlgebra.spechtEquivSeminormalBlock`), so `TauCeti.spechtChar_cast` applies
directly. In characteristic zero the nonvanishing is automatic.

## Main results

* `TauCeti.TypeAHeckeAlgebra.character_groupRepresentationEquiv_seminormalBlockRep_one`: at
  parameter one, the seminormal block of `ν` has the character `χ^ν`.

## References

* A. Young, *On quantitative substitutional analysis* (sixth paper), Proc. London Math. Soc. (2)
  34 (1932), 196–230, for the seminormal form.
* A. Ram, *Seminormal representations of Weyl groups and Iwahori-Hecke algebras*, Proc. London
  Math. Soc. 75 (1997), 99–133.
-/

public section

open _root_.Representation YoungDiagram Module

namespace TauCeti.TypeAHeckeAlgebra

section One

variable {K : Type*} [Field K] {n : ℕ}

/-- **Young's seminormal form has the Specht character.** Whenever the seminormal block of `ν`
is defined at parameter one, its symmetric-group character is the cast of `χ^ν`. -/
@[simp]
theorem character_groupRepresentationEquiv_seminormalBlockRep_one
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent (((1 : Kˣ) : K) ^ 2) d ≠ 0)
    (ν : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (groupRepresentationEquiv (permCoxeterSystem n) inv_one.symm
      (seminormalBlockRep hn ν)).character σ = spechtChar ν σ := by
  rw [spechtChar_cast, char_iso (spechtEquivSeminormalBlock K ν hn)]

/-- Over `ℂ`, the class function of the seminormal block of a partition at parameter one is the
character of the complex Specht module. -/
theorem ofCharacter_groupRepresentationEquiv_seminormalBlockRep_one {m : ℕ} (μ : m.Partition) :
    ClassFunction.ofCharacter
        (groupRepresentationEquiv (permCoxeterSystem m) inv_one.symm
          (seminormalBlockRep (additiveContent_sq_ne_zero_of_eq_inv (R := ℂ) inv_one.symm) μ)) =
      ClassFunction.ofCharacter (spechtModuleℂ μ).ρ :=
  Subtype.ext <| funext fun σ => by
    rw [ClassFunction.ofCharacter_apply, ClassFunction.ofCharacter_apply,
      character_groupRepresentationEquiv_seminormalBlockRep_one, ← character_spechtModuleℂ_intCast,
      FDRep.character, Representation.character]

end One

end TauCeti.TypeAHeckeAlgebra
