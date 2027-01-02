/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Coinduced
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.GeneralLinearGroup.Semisimple
import TauCeti.RepresentationTheory.AsGroupHom
import TauCeti.RepresentationTheory.Coinduced.Reciprocity
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.LeftCoset
import TauCeti.RepresentationTheory.Irreducible.LowDimension
import TauCeti.RepresentationTheory.LinearCharacter.Intertwining

/-!
# Representations induced from linear characters

Let `S` be a subgroup of finite index of a group `G`, which may be infinite, and let `χ` be a linear
character of `S` with values in a domain. By Frobenius reciprocity on either side, a character `ψ`
of `G` is a subrepresentation, or a quotient, of the representation of `G` induced from `χ` exactly
when it restricts to `χ` on `S`. Over a field, a reducible representation of dimension two or three
has a line as a subrepresentation or as a quotient. So if `S` has index two or three, the induced
representation is irreducible exactly when `χ` does not extend to `G`.

Mackey's criterion `TauCeti.simple_indFDRep_ofLinearCharacter_iff` for a normal subgroup of a finite
group is in terms of conjugates of `χ`. The criterion here also applies to a subgroup of index three
that is not normal, and there is no hypothesis on the characteristic, on roots of unity or on the
finiteness of `G`.

## Main results

* `Representation.nontrivial_intertwiningMap_ofLinearCharacter_coind_iff`,
  `Representation.nontrivial_intertwiningMap_coind_ofLinearCharacter_iff`: the characters that are
  subrepresentations, and those that are quotients, of a representation induced from a character.
* `Representation.isIrreducible_coind_ofLinearCharacter_iff`: the irreducibility criterion for a
  subgroup of index two or three.
* `Representation.isSemisimple_coind_ofLinearCharacter_apply`: the operators of a representation
  induced from a character are semisimple, if the index of the normal core of the subgroup is
  invertible in the field.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, GTM 42 (1977), Chapter 7.
-/

public section

open Module

namespace Representation

/-- **Lines in a coinduced line.** There is a nonzero intertwining map from the line of `ψ` to the
representation coinduced along `φ` from the line of `χ` exactly when `ψ ∘ φ = χ`. -/
@[simp]
theorem nontrivial_intertwiningMap_ofLinearCharacter_coind_iff {k G H : Type*} [CommSemiring k]
    [IsCancelMulZero k] [Nontrivial k] [Monoid G] [Monoid H] {φ : H →* G} {χ : H →* kˣ}
    {ψ : G →* kˣ} :
    Nontrivial (IntertwiningMap (ofLinearCharacter ψ) ((ofLinearCharacter χ).coind φ)) ↔
      ψ.comp φ = χ := by
  rw [← (coindLiftEquiv φ (ofLinearCharacter ψ) (ofLinearCharacter χ)).toEquiv.nontrivial_congr,
    ofLinearCharacter_comp, nontrivial_intertwiningMap_ofLinearCharacter_iff]

/-- **Lines that are quotients of a coinduced line.** For a subgroup `S` of finite index, there is a
nonzero intertwining map from the representation coinduced from the line of `χ` to the line of `ψ`
exactly when `ψ` restricts to `χ` on `S`. -/
@[simp]
theorem nontrivial_intertwiningMap_coind_ofLinearCharacter_iff {k G : Type*} [CommRing k]
    [IsDomain k] [Group G] {S : Subgroup G} [S.FiniteIndex] {χ : S →* kˣ} {ψ : G →* kˣ} :
    Nontrivial (IntertwiningMap ((ofLinearCharacter χ).coind S.subtype) (ofLinearCharacter ψ)) ↔
      ψ.comp S.subtype = χ := by
  rw [(coindResHomEquiv (ofLinearCharacter χ) (ofLinearCharacter ψ)).toEquiv.nontrivial_congr,
    ofLinearCharacter_comp, nontrivial_intertwiningMap_ofLinearCharacter_iff, eq_comm]

/-- **Irreducibility of a representation induced from a character of a subgroup of index two or
three.** It is irreducible exactly when the character does not extend to the whole group. The
subgroup of index three need not be normal, and there is no hypothesis on the field. -/
theorem isIrreducible_coind_ofLinearCharacter_iff {k G : Type*} [Field k] [Group G]
    {S : Subgroup G} {χ : S →* kˣ} (hS : S.index = 2 ∨ S.index = 3) :
    ((ofLinearCharacter χ).coind S.subtype).IsIrreducible ↔
      ∀ ψ : G →* kˣ, ψ.comp S.subtype ≠ χ := by
  have : S.FiniteIndex := ⟨by lia⟩
  rw [isIrreducible_iff_of_finrank_le_three (by rw [finrank_coindV, finrank_self]; lia)
    (by rw [finrank_coindV, finrank_self]; lia)]
  simp only [← not_nontrivial_iff_subsingleton,
    nontrivial_intertwiningMap_ofLinearCharacter_coind_iff,
    nontrivial_intertwiningMap_coind_ofLinearCharacter_iff, and_self, ne_eq]

/-- **The operators of a representation induced from a character are semisimple.** Suppose that the
index of the normal core `N` of `S` is invertible in `k`; in characteristic zero this says that `S`
has finite index in `G`. Then every `g ∈ G` acts on the representation induced from a character `χ`
of `S` by a semisimple operator. Indeed a power of `g` lies in `N`, and the elements of `N` act by
diagonal matrices. -/
theorem isSemisimple_coind_ofLinearCharacter_apply {k G : Type*} [Field k] [Group G]
    {S : Subgroup G} (hn : (S.normalCore.index : k) ≠ 0) (χ : S →* kˣ) (g : G) :
    Module.End.IsSemisimple ((ofLinearCharacter χ).coind S.subtype g) := by
  have : S.normalCore.FiniteIndex := ⟨fun h ↦ hn (by rw [h, Nat.cast_zero])⟩
  have : S.FiniteIndex := Subgroup.finiteIndex_of_le S.normalCore_le
  let e := coindVEquivPi S (ofLinearCharacter χ)
  have : Module.Finite k (coindV S.subtype (ofLinearCharacter χ)) := .equiv e.symm
  have hdiag (s : G ⧸ S → S) :
      Module.End.IsSemisimple (LinearMap.piMap fun q ↦ ofLinearCharacter χ (s q)) := by
    convert TauCeti.isSemisimple_lmul fun q ↦ (χ (s q) : k)
    ext
    simp
  -- It suffices to prove that a power of the operator is semisimple.
  rw [← asGroupHom_apply, ← LinearMap.GeneralLinearGroup.isSemisimple_def,
    ← LinearMap.GeneralLinearGroup.isSemisimple_pow_iff hn, ← map_pow,
    LinearMap.GeneralLinearGroup.isSemisimple_def, asGroupHom_apply,
    e.isSemisimple_iff _ (e.conj ((ofLinearCharacter χ).coind S.subtype (g ^ S.normalCore.index)))
      (LinearMap.ext fun f ↦ by simp [-map_pow]),
    coindVEquivPi_conj_coind_of_mem_normalCore _ _ (S.normalCore.pow_index_mem g)]
  exact hdiag _

end Representation
