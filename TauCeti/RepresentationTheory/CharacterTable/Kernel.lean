/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# The kernel of a character

A representation `ρ` of a group has a kernel, the subgroup `ρ.ker` of the elements acting as the
identity, and it is normal because it is the kernel of a homomorphism. The character sees that
kernel: for a finite-dimensional complex representation and an element `g` of **finite order**,

`g ∈ ρ.ker ↔ ρ.character g = ρ.character 1`,

so the kernel is read off the character alone. That equivalence is the first result of this file
(`Representation.mem_ker_iff_char_eq` and its `FDRep` form `FDRep.mem_ker_iff_char_eq`), together
with the consequence that the locus where a whole *family* of characters takes its value at the
identity is the common kernel of that family (`FDRep.coe_iInf_ker`), a normal subgroup by
`FDRep.normal_iInf_ker` (`TauCeti/RepresentationTheory/FDRep/Basic.lean`, that normality needing no
characters).

The second result is a criterion for a whole subgroup `N` to act trivially, over every field of
characteristic zero and without finite order (`Representation.le_ker_iff_forall_character_eq`): if
the restriction of `ρ` to `N` is semisimple and the character is constant on `N`, then that
restriction has the character of a trivial representation, so it is trivial.

In the equivalence for a single element, one direction is immediate: if `ρ g` is the identity then
its trace is `finrank ℂ V`. The other is not, and it is where the analysis enters. The eigenvalues
of `ρ g` are roots of unity, so each has real part at most `1`; the character value is those
eigenvalues summed with the dimensions of the eigenspaces as weights, and those dimensions add up to
`finrank ℂ V`. Attaining the value `finrank ℂ V` therefore forces every eigenvalue to have real part
`1`, hence to be `1`, and `ρ g` is diagonalizable, so it is the identity. That argument is carried
out for a bare endomorphism in `Module.End.trace_eq_finrank_iff`; here it is only transported to
representations and characters.

Finite order is exactly what this equivalence for a single element needs, and it is all that is
assumed of the element. For an element of infinite order there is no constraint on the eigenvalues
of `ρ g`, and the character can take the value `finrank ℂ V` without `ρ g` being the identity: the
representation of `ℤ` on `ℂ²` sending `n` to the unipotent matrix with off-diagonal entry `n` has
character constantly `2`, while no nonzero `n` acts as the identity. The statements are therefore
given first for an element with `g ^ n = 1`, where the hypothesis is explicit, then for one of
finite order; the statements about the whole kernel assume `IsMulTorsion G`, which a finite group
satisfies by `isOfFinOrder_of_finite`.

All statements except `Representation.le_ker_iff_forall_character_eq` are over `ℂ`, where the
character theory downstream of this file works. `Module.End.trace_eq_finrank_iff` itself holds over
any field of characteristic zero.

The kernel description turns a character computation into a normal subgroup, as used in the
character-theoretic proof of Frobenius's theorem. The exceptional characters of
`TauCeti/RepresentationTheory/Induction/ExceptionalCharacter.lean` are irreducible characters of
`G`, and the classical argument exhibits the Frobenius kernel `TauCeti.frobeniusKernel` as their
common kernel; `FDRep.coe_iInf_ker` and `FDRep.normal_iInf_ker` are the generic half of that step,
saying that such a common kernel is cut out by character equations and is a normal subgroup.

## Main statements

* `Representation.char_eq_finrank_iff_of_pow_eq_one` and `Representation.char_eq_finrank_iff`:
  **a complex character attains its degree at `g` exactly when `g` acts as the identity.**
* `Representation.mem_ker_iff_char_eq` and `FDRep.mem_ker_iff_char_eq`: the same, read as a
  description of the kernel; `FDRep.coe_ker` states it as an equality of sets.
* `Representation.le_ker_iff_forall_character_eq`: in characteristic zero, a subgroup with
  semisimple restriction lies in the kernel exactly when the character is constant on it.
* `FDRep.coe_iInf_ker`: **the locus where every member of a family of characters takes its value at
  the identity is the common kernel of that family**, which `FDRep.normal_iInf_ker`
  (`TauCeti/RepresentationTheory/FDRep/Basic.lean`) records as a normal subgroup.
* `FDRep.ker_eq_ker_of_char_eq`: the kernel depends on the representation only through its
  character.
* `FDRep.ker_eq_top_iff` and `FDRep.ker_eq_bot_iff`: the kernel is everything exactly when the
  character is constant, and trivial exactly when the character detects the identity.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea (1976), Lemma 2.15 and Chapter 7,
  Section 7B.
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Section 2.1.
-/

public section

open Module

universe u v w

namespace Representation

section Monoid

variable {G : Type v} {V : Type w} [Monoid G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- **A complex character attains its degree exactly on the elements acting as the identity.**
Stated for an element with `g ^ n = 1`; `Representation.char_eq_finrank_iff` is the form for an
element of finite order. -/
theorem char_eq_finrank_iff_of_pow_eq_one (ρ : Representation ℂ G V) {g : G} {n : ℕ}
    (hn : n ≠ 0) (hg : g ^ n = 1) :
    ρ.character g = (finrank ℂ V : ℂ) ↔ ρ g = 1 :=
  Module.End.trace_eq_finrank_iff hn (by rw [← map_pow, hg, map_one])

/-- **A complex character attains its degree at an element of finite order exactly when that
element acts as the identity.** -/
theorem char_eq_finrank_iff (ρ : Representation ℂ G V) {g : G} (hg : IsOfFinOrder g) :
    ρ.character g = (finrank ℂ V : ℂ) ↔ ρ g = 1 :=
  char_eq_finrank_iff_of_pow_eq_one ρ hg.orderOf_pos.ne' (pow_orderOf_eq_one g)

end Monoid

section Group

variable {G : Type v} {V : Type w} [Group G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- **The kernel of a complex representation is read off its character**: an element of finite
order acts as the identity exactly when the character takes at it the value it takes at the
identity. -/
theorem mem_ker_iff_char_eq (ρ : Representation ℂ G V) {g : G} (hg : IsOfFinOrder g) :
    g ∈ ρ.ker ↔ ρ.character g = ρ.character 1 := by
  rw [MonoidHom.mem_ker, char_one, char_eq_finrank_iff ρ hg]

end Group

/-- **The kernel of a representation, read from its character.** In characteristic zero, let `ρ` be
a finite-dimensional representation of `G` whose restriction to the subgroup `N` is semisimple, for
instance because `N` is finite, or because `ρ` is irreducible and `N` is normal. Then `N` acts
trivially exactly when the character takes the value `χ 1` on all of `N`. -/
theorem le_ker_iff_forall_character_eq {k G V : Type*} [Field k] [CharZero k]
    [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V)
    {N : Subgroup G} [IsSemisimpleRepresentation (ρ.comp N.subtype)] :
    N ≤ ρ.ker ↔ ∀ n ∈ N, ρ.character n = ρ.character 1 := by
  refine ⟨fun h n hn ↦ ?_, fun h ↦ ?_⟩
  · rw [character, character, MonoidHom.mem_ker.1 (h hn), ρ.map_one]
  · -- The restriction to `N` has the character of the trivial representation of dimension `dim V`.
    have hchar : character (ρ.comp N.subtype) = character (trivial k N V) := funext fun m ↦ by
      rw [character_comp, Function.comp_apply, Subgroup.subtype_apply, h m m.property, char_one,
        char_trivial]
    obtain ⟨e⟩ := nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation _ _ hchar
    rw [← Subgroup.subgroupOf_eq_top, Subgroup.subgroupOf, MonoidHom.comap_ker, e.ker_eq,
      ker_trivial]

end Representation

namespace FDRep

variable {G : Type u} [Group G]

/-- **The kernel of a finite-dimensional complex representation is read off its character**: an
element `g` of finite order acts as the identity exactly when the character takes at `g` the value
it takes at the identity. -/
theorem mem_ker_iff_char_eq (V : FDRep ℂ G) {g : G} (hg : IsOfFinOrder g) :
    g ∈ V.ρ.ker ↔ V.character g = V.character 1 :=
  Representation.mem_ker_iff_char_eq V.ρ hg

/-- **The kernel of a finite-dimensional complex representation of a torsion group, as the set of
elements at which the character takes its value at the identity.** -/
theorem coe_ker (V : FDRep ℂ G) (hG : IsMulTorsion G) :
    (V.ρ.ker : Set G) = {g | V.character g = V.character 1} :=
  Set.ext fun g => mem_ker_iff_char_eq V (hG g)

/-- **Representations with the same character have the same kernel.** The kernel depends on the
representation only through its character, being cut out by the character values. -/
theorem ker_eq_ker_of_char_eq (hG : IsMulTorsion G) {V W : FDRep ℂ G}
    (h : V.character = W.character) : V.ρ.ker = W.ρ.ker :=
  SetLike.ext fun g => by
    rw [mem_ker_iff_char_eq V (hG g), mem_ker_iff_char_eq W (hG g), h]

/-- **A representation of a torsion group is trivial exactly when its character is constant.** -/
theorem ker_eq_top_iff (V : FDRep ℂ G) (hG : IsMulTorsion G) :
    V.ρ.ker = ⊤ ↔ ∀ g : G, V.character g = V.character 1 := by
  rw [Subgroup.eq_top_iff']
  exact forall_congr' fun g => mem_ker_iff_char_eq V (hG g)

/-- **A representation of a torsion group is faithful exactly when its character detects the
identity.** -/
theorem ker_eq_bot_iff (V : FDRep ℂ G) (hG : IsMulTorsion G) :
    V.ρ.ker = ⊥ ↔ ∀ g : G, V.character g = V.character 1 → g = 1 := by
  rw [Subgroup.eq_bot_iff_forall]
  exact forall_congr' fun g => imp_congr_left (mem_ker_iff_char_eq V (hG g))

section Family

variable {ι : Type*}

/-- **The common kernel of a family of representations, as a set of character equations.** An
element lies in it exactly when every character of the family takes at it the value it takes at the
identity. Together with `FDRep.normal_iInf_ker` this is how a character computation produces a
normal subgroup. -/
theorem coe_iInf_ker (W : ι → FDRep ℂ G) (hG : IsMulTorsion G) :
    ((⨅ i, (W i).ρ.ker : Subgroup G) : Set G)
      = {g | ∀ i, (W i).character g = (W i).character 1} :=
  Set.ext fun g => by
    rw [SetLike.mem_coe, Subgroup.mem_iInf]
    exact forall_congr' fun i => mem_ker_iff_char_eq (W i) (hG g)

end Family

end FDRep
