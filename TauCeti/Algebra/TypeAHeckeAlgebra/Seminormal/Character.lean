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
# Traces of central Young idempotents and seminormal characters

At a group-algebra parameter `q = q⁻¹` a module over the type-A Hecke algebra is a representation
of the symmetric group, and the trace of a Hecke element on it is a linear function of the
character of that representation
(`TauCeti.TypeAHeckeAlgebra.trace_eq_sum_trace_of_character_eq_sum`). The central shape
idempotent `z_Λ` has trace `f^Λ` on the seminormal block of a shape `μ` if `μ = Λ` and `0`
otherwise, since the trace of the block is the seminormal character
(`TauCeti.TypeAHeckeAlgebra.trace_seminormalBlockRep`). In characteristic zero the rank of an
idempotent on a finite-dimensional space is its trace. Hence, on a finite-dimensional module whose
character is the sum of the seminormal block characters over a finite set of shapes, the image of
`z_Λ` has dimension `f^Λ` if `Λ` lies in the set and `0` otherwise
(`TauCeti.TypeAHeckeAlgebra.finrank_range_seminormalCentralIdempotent_of_character_eq_sum`).

To apply this to modules described by symmetric-group characters, the file identifies the
character of the seminormal block of a partition `ν` at parameter one with the integer Specht
character `χ^ν`, over every field of characteristic zero. The seminormal matrices are rational,
so the character is computed over `ℚ`, where the seminormal block is the Specht module
(`TauCeti.TypeAHeckeAlgebra.spechtEquivSeminormalBlock`).

## Main results

* `TauCeti.TypeAHeckeAlgebra.finrank_range_seminormalCentralIdempotent_of_character_eq_sum`: the
  dimension of the image of `z_Λ` on a finite-dimensional module with a sum of seminormal
  characters.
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

section GroupAlgebra

variable {K : Type*} [Field K] [CharZero K] {q : Kˣ} {n : ℕ} {W : Type*} [Group W]
  (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (hq : q = q⁻¹)

/-- At a group-algebra parameter in characteristic zero, the image of a central shape idempotent
on a finite-dimensional module whose character is a sum of seminormal block characters over a
finite set of shapes has dimension the number of standard tableaux of the shape if it occurs in
the set, and zero otherwise. -/
theorem finrank_range_seminormalCentralIdempotent_of_character_eq_sum
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (φ : TypeAHeckeAlgebra K q n →ₐ[K] Module.End K V) (s : Finset n.Partition)
    (h : (groupRepresentationEquiv cs hq φ).character =
      ∑ μ ∈ s, (groupRepresentationEquiv cs hq (seminormalBlockRep
        (additiveContent_sq_ne_zero_of_eq_inv hq) μ)).character)
    (Λ : n.Partition) :
    finrank K (LinearMap.range (φ (seminormalCentralIdempotent
        (additiveContent_sq_ne_zero_of_eq_inv hq) Λ))) =
      if Λ ∈ s then standardCount (ofPartition Λ) else 0 := by
  set hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0 :=
    additiveContent_sq_ne_zero_of_eq_inv hq
  have hP : IsIdempotentElem (φ (seminormalCentralIdempotent hn Λ)) :=
    ((completeOrthogonalIdempotents_seminormalCentralIdempotent hn).idem Λ).map φ
  apply Nat.cast_injective (R := K)
  rw [← (LinearMap.IsIdempotentElem.isProj_range _ hP).trace,
    trace_eq_sum_trace_of_character_eq_sum cs s hq φ _ h]
  simp_rw [trace_seminormalBlockRep, seminormalCharacter_seminormalCentralIdempotent,
    Finset.sum_ite_eq']
  split_ifs <;> simp

end GroupAlgebra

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
      LinearMap.trace ℚ _ ((spechtModule (R := ℚ) ν).ρ σ) := spechtChar_cast ν σ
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
      character_groupRepresentationEquiv_seminormalBlockRep_one]
    exact (character_spechtModuleℂ_intCast μ σ).symm

end One

end TauCeti.TypeAHeckeAlgebra
