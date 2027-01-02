/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.GroupAlgebra
public import TauCeti.RepresentationTheory.Symmetric.InductionProduct
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.Symmetric.Specht.Pieri

/-!
# The character of the shuffle module at `q = 1`

Let `K` be a commutative ring and `U` a free `K`-module of any rank with an action
`ρ : H_l →ₐ[K] Module.End K U` of `H_l = TypeAHeckeAlgebra K 1 l`. At `q = 1` the Hecke algebra
is the group algebra of the symmetric group, so `U` is a representation of `S_l` and the shuffle
module `Sh_k(U)` (`TauCeti.TypeAHeckeAlgebra.shuffleRep k ρ`) is a representation of `S_(k+l)`
(`TauCeti.TypeAHeckeAlgebra.groupRepresentationEquiv`). By
`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraOneEquiv`, `Sh_k(U)` is then the representation
induced from `triv_k ⊠ U` along the block embedding `S_k × S_l → S_(k+l)`, so its character is the
induction product `1 ∘ χ_U` of the trivial character of `S_k` and the character of `U`
(`TauCeti.TypeAHeckeAlgebra.ofCharacter_shuffleRep_one`).

Over `ℂ`, when `U` has the character of the Specht module `S^ν` of a partition `ν` of `l`, the
Pieri rule for induced characters
(`Nat.Partition.characterPairing_inductionProduct_trivial_spechtCharacter`) computes the
decomposition of `Sh_k(U)`: the Specht module `S^μ` of a partition `μ` of `k + l` occurs in it
once if `μ / ν` is a horizontal strip (`YoungDiagram.InterlacedBy`), and not at all otherwise
(`TauCeti.TypeAHeckeAlgebra.characterPairing_spechtCharacter_shuffleRep_one` and
`TauCeti.TypeAHeckeAlgebra.finrank_intertwiningMap_shuffleRep_one`). This is the parabolic Pieri
rule for the shuffle module at `Q = 1`, the value of the parameter at which the multiplicities of
the positive-real shuffle modules can be read off from symmetric functions.

## Main results

* `TauCeti.TypeAHeckeAlgebra.ofCharacter_shuffleRep_one`: the character of `Sh_k(U)` at `q = 1` is
  the induction product of the trivial character of `S_k` with the character of `U`.
* `TauCeti.TypeAHeckeAlgebra.characterPairing_spechtCharacter_shuffleRep_one`: over `ℂ`, if `U` has
  the character of `S^ν`, then `⟨χ^μ, χ_(Sh_k(U))⟩` is `1` on horizontal strips `μ / ν` and `0`
  otherwise.
* `TauCeti.TypeAHeckeAlgebra.finrank_intertwiningMap_shuffleRep_one`: the same multiplicity as the
  dimension of the space of `S_(k+l)`-maps from `Sh_k(U)` to `S^μ`, for `U` in any universe.
* `TauCeti.TypeAHeckeAlgebra.finrank_intertwiningMap_shuffleRep_one_spechtModuleℂ`: the case where
  `U` is the complex Specht module `S^ν` itself.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, for induction from parabolic subalgebras.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Chapter I, Sections 5
  and 7, for the Pieri rule and the characteristic map of induced characters.
-/

public section

open _root_.Representation YoungDiagram

namespace TauCeti.TypeAHeckeAlgebra

open ClassFunction

section CommRing

variable {K : Type*} [CommRing K] (k : ℕ) {l : ℕ} {U : Type*} [AddCommGroup U] [Module K U]
  [Module.Free K U]

/-- **The character of the shuffle module at `q = 1`.** As a representation of `S_(k+l)`, the
shuffle module `Sh_k(U)` of an `H_l`-module `U` at `q = 1` has the character
`1 ∘ χ_U`, the induction product of the trivial character of `S_k` and the character of `U` as a
representation of `S_l`. -/
theorem ofCharacter_shuffleRep_one (ρ : TypeAHeckeAlgebra K 1 l →ₐ[K] Module.End K U) :
    ofCharacter
        (groupRepresentationEquiv (permCoxeterSystem (k + l)) inv_one.symm (shuffleRep k ρ)) =
      inductionProduct (ofCharacter (Representation.trivial K (Equiv.Perm (Fin k)) K))
        (ofCharacter (groupRepresentationEquiv (permCoxeterSystem l) inv_one.symm ρ)) := by
  rw [← ofCharacter_ind_finSumPermHom_externalTensor]
  refine Subtype.ext (funext fun g => ?_)
  rw [ofCharacter_apply, ofCharacter_apply, char_iso (shuffleGroupAlgebraOneEquiv k ρ)]

end CommRing

section Complex

variable (k : ℕ) {l : ℕ}

open scoped Classical in
/-- **The Pieri multiplicities of the shuffle module at `q = 1`.** If an `H_l`-module `U` over `ℂ`
at `q = 1` has the character of the Specht module `S^ν` as a representation of `S_l`, then the
multiplicity `⟨χ^μ, χ_(Sh_k(U))⟩` of the Specht character `χ^μ` of a partition `μ` of `k + l` in
the shuffle module is `1` when `μ / ν` is a horizontal strip and `0` otherwise. -/
theorem characterPairing_spechtCharacter_shuffleRep_one {U : Type*} [AddCommGroup U] [Module ℂ U]
    {ν : l.Partition} (ρ : TypeAHeckeAlgebra ℂ 1 l →ₐ[ℂ] Module.End ℂ U)
    (hρ : ofCharacter (groupRepresentationEquiv (permCoxeterSystem l) inv_one.symm ρ) =
      ofCharacter (spechtModuleℂ ν).ρ)
    (μ : (k + l).Partition) :
    characterPairing (ofCharacter (spechtModuleℂ μ).ρ)
        (ofCharacter
          (groupRepresentationEquiv (permCoxeterSystem (k + l)) inv_one.symm (shuffleRep k ρ))) =
      if (ofPartition μ).InterlacedBy (ofPartition ν) then 1 else 0 := by
  rw [ofCharacter_shuffleRep_one, hρ,
    Nat.Partition.characterPairing_inductionProduct_trivial_spechtCharacter]

open scoped Classical in
/-- **The parabolic Pieri rule for the shuffle module at `q = 1`.** If an `H_l`-module `U` over `ℂ`
at `q = 1` has the character of the Specht module `S^ν` as a representation of `S_l`, then for a
partition `μ` of `k + l` the space of `S_(k+l)`-equivariant maps from the shuffle module `Sh_k(U)`
to the Specht module `S^μ` has dimension `1` when `μ / ν` is a horizontal strip and `0`
otherwise. The character equality forces `U` to be finite-dimensional, since the Specht character
is nonzero at the identity. -/
theorem finrank_intertwiningMap_shuffleRep_one {U : Type*} [AddCommGroup U] [Module ℂ U]
    {ν : l.Partition} (ρ : TypeAHeckeAlgebra ℂ 1 l →ₐ[ℂ] Module.End ℂ U)
    (hρ : ofCharacter (groupRepresentationEquiv (permCoxeterSystem l) inv_one.symm ρ) =
      ofCharacter (spechtModuleℂ ν).ρ)
    (μ : (k + l).Partition) :
    Module.finrank ℂ (IntertwiningMap
        (groupRepresentationEquiv (permCoxeterSystem (k + l)) inv_one.symm (shuffleRep k ρ))
        (spechtModuleℂ μ).ρ) =
      if (ofPartition μ).InterlacedBy (ofPartition ν) then 1 else 0 := by
  have : FiniteDimensional ℂ U := by
    refine finiteDimensional_of_character_ne_zero
      (groupRepresentationEquiv (permCoxeterSystem l) inv_one.symm ρ) (g := 1) ?_
    rw [← ofCharacter_apply, hρ, ofCharacter_apply, FDRep.character_ρ]
    exact apply_one_ne_zero_of_mem_irreducibleCharacters
      (spechtModuleℂ ν).character_mem_irreducibleCharacters
  have : Invertible ((Nat.card (Equiv.Perm (Fin (k + l))) : ℂ)) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h := characterPairing_spechtCharacter_shuffleRep_one k ρ hρ μ
  rw [characterPairing_ofCharacter_eq_finrank] at h
  split_ifs at h ⊢ <;> exact_mod_cast h

open scoped Classical in
/-- **The parabolic Pieri rule for the shuffle module of a Specht module at `q = 1`.** Let
`S^ν` be the complex Specht module of a partition `ν` of `l`, regarded as a module over the Hecke
algebra `H_l` at `q = 1`. For a partition `μ` of `k + l`, the space of `S_(k+l)`-equivariant maps
from the shuffle module `Sh_k(S^ν)` to `S^μ` has dimension `1` when `μ / ν` is a horizontal strip
and `0` otherwise. -/
theorem finrank_intertwiningMap_shuffleRep_one_spechtModuleℂ (ν : l.Partition)
    (μ : (k + l).Partition) :
    Module.finrank ℂ (IntertwiningMap
        (groupRepresentationEquiv (permCoxeterSystem (k + l)) inv_one.symm
          (shuffleRep k ((groupRepresentationEquiv (permCoxeterSystem l) inv_one.symm).symm
            (spechtModuleℂ ν).ρ)))
        (spechtModuleℂ μ).ρ) =
      if (ofPartition μ).InterlacedBy (ofPartition ν) then 1 else 0 :=
  finrank_intertwiningMap_shuffleRep_one k _ (by rw [Equiv.apply_symm_apply]) μ

end Complex

end TauCeti.TypeAHeckeAlgebra
