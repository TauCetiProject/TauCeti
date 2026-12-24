/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.SchurElement
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Specht
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

/-!
# The seminormal characters at parameter one

This file identifies the character of the seminormal block of a partition `ν` at parameter one,
as a representation of the symmetric group, with the integer Specht character `χ^ν`, over every
field of characteristic zero. The seminormal matrices are rational, so the character is computed
over `ℚ`, where the seminormal block is the Specht module
(`TauCeti.TypeAHeckeAlgebra.spechtEquivSeminormalBlock`). Together with
`TauCeti.TypeAHeckeAlgebra.finrank_range_seminormalCentralIdempotent_of_character_eq_sum`, this
computes the dimensions of the images of the central Young idempotents on finite-dimensional
modules whose characters are multiplicity-free sums of Specht characters.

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

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- **Young's seminormal form has the Specht character.** Over a field of characteristic zero, the
seminormal block of a partition `ν` at parameter one, as a representation of the symmetric group,
has the integer Specht character `χ^ν`. -/
@[simp]
theorem character_groupRepresentationEquiv_seminormalBlockRep_one (ν : n.Partition)
    (σ : Equiv.Perm (Fin n)) :
    (groupRepresentationEquiv (permCoxeterSystem n) inv_one.symm (seminormalBlockRep
      (additiveContent_sq_ne_zero_of_eq_inv (R := K) inv_one.symm) ν)).character σ =
      spechtChar ν σ := by
  have hℚ := additiveContent_sq_ne_zero_of_eq_inv (R := ℚ) (m := n) inv_one.symm
  have h1 : algebraMap ℚ K ((1 : ℚˣ) : ℚ) = ((1 : Kˣ) : K) := by simp
  have hchar := congrFun (char_iso (spechtEquivSeminormalBlock ℚ ν hℚ)) σ
  have hs : (spechtChar ν σ : ℚ) =
      LinearMap.trace ℚ _ ((spechtModule (R := ℚ) ν).ρ σ) := by
    rw [spechtChar_cast, FDRep.character]
  simp only [character, groupRepresentationEquiv_apply, trace_seminormalBlockRep,
    seminormalCharacter_apply] at hchar ⊢
  rw [← map_Tw _ h1, seminormalPiEquiv_map h1 hℚ, ← AddMonoidHom.map_trace (algebraMap ℚ K),
    ← hchar, ← hs, map_intCast]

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
