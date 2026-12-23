/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.GroupTheory.OrderOfElement.PPart
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.RepresentationTheory.GroupAlgebra.PRegularClasses
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.Absolute.Independence

/-!
# Linear independence of characters in every characteristic

Over an algebraically closed field `k` of any characteristic, the characters of pairwise
inequivalent finite-dimensional irreducible representations of a monoid `G` are linearly
independent over `k` (`TauCeti.linearIndependent_character`). When `|G|` is invertible in
`k` this also follows from the orthogonality relations
(`TauCeti.ClassFunction.linearIndependent_ofCharacter`); the argument here uses no pairing and so
applies in the modular case as well. By Burnside's theorem the representations are absolutely
irreducible, so this is a case of
`Representation.linearIndependent_character_of_isAbsolutelyIrreducible`, a density argument: an
element of `k[G]` acting as a rank-one idempotent on one irreducible and as zero on the others has
trace `1` on the first and `0` on the others.

In characteristic `p` the trace of `g` agrees with the trace of its `p`-regular part
`TauCeti.pFreePart p g` (`Representation.character_pFreePart`): the `p`-part acts unipotently,
so `ρ g - ρ (pFreePart p g)` is nilpotent. Hence for a finite group, the characters of pairwise
inequivalent absolutely irreducible representations over any field of characteristic `p` stay
linearly independent as functions on the `p`-regular elements alone
(`TauCeti.linearIndependent_character_pRegular`). This is the input from which the linear
independence of the irreducible Brauer characters is deduced.

## Main results

* `TauCeti.linearIndependent_character`: the characters of pairwise inequivalent
  finite-dimensional irreducible representations over an algebraically closed field are linearly
  independent.
* `Representation.character_pFreePart`: in characteristic `p`, the character takes the same value
  at `g` and at its `p`-regular part.
* `TauCeti.linearIndependent_character_pRegular`: in characteristic `p`, the characters of pairwise
  inequivalent absolutely irreducible representations are linearly independent on the `p`-regular
  elements of a finite group.

## References

* S. Lang, *Algebra*, revised third edition, Springer (2002), Chapter XVII, §3.
* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Lemma 9.3.4.
-/

public section

open MonoidAlgebra

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- **Characters only see the `p`-regular part.** In characteristic `p`, the character of a
representation takes the same value at `g` and at its `p`-regular part `pFreePart p g`. -/
@[simp]
theorem character_pFreePart (p : ℕ) [Fact p.Prime] [CharP k p] (ρ : Representation k G V)
    (g : G) : ρ.character (TauCeti.pFreePart p g) = ρ.character g := by
  have h := (LinearMap.isNilpotent_trace_of_isNilpotent
    ((TauCeti.isNilpotent_single_sub_single_pFreePart p k g 1).map ρ.asAlgebraHom)).eq_zero
  rw [map_sub, map_sub, sub_eq_zero] at h
  simp only [character, ← asAlgebraHom_single_one, h]

end Representation

namespace TauCeti

variable {k G : Type*} [Field k] {ι : Type*} {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]

section Monoid

variable [Monoid G] [IsAlgClosed k]

/-- **The characters of pairwise inequivalent finite-dimensional irreducible representations are
linearly independent**, over an algebraically closed field of any characteristic. -/
theorem linearIndependent_character (ρ : ∀ i, Representation k G (V i))
    [∀ i, (ρ i).IsIrreducible] (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) :
    LinearIndependent k fun i ↦ (ρ i).character :=
  Representation.linearIndependent_character_of_isAbsolutelyIrreducible ρ
    (fun i ↦ (‹∀ i, (ρ i).IsIrreducible› i).isAbsolutelyIrreducible) h

end Monoid

omit [∀ i, FiniteDimensional k (V i)] in
/-- **Independence on the `p`-regular elements.** Over a field of characteristic `p`, the characters
of pairwise inequivalent absolutely irreducible representations of a finite group are linearly
independent as functions on the `p`-regular elements. Over an algebraically closed field every
irreducible representation is absolutely irreducible
(`Representation.IsIrreducible.isAbsolutelyIrreducible`). -/
theorem linearIndependent_character_pRegular [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    [CharP k p] (ρ : ∀ i, Representation k G (V i))
    (hρ : ∀ i, (ρ i).IsAbsolutelyIrreducible)
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) :
    LinearIndependent k fun i (g : {g : G // p.Coprime (orderOf g)}) ↦ (ρ i).character g := by
  let r : G → {g : G // p.Coprime (orderOf g)} := fun g ↦
    ⟨pFreePart p g, (coprime_orderOf_pFreePart Fact.out (isOfFinOrder_of_finite g)).symm⟩
  refine LinearIndependent.of_comp (LinearMap.funLeft k k r) ?_
  convert Representation.linearIndependent_character_of_isAbsolutelyIrreducible ρ hρ h using 2
    with i
  ext g
  exact (ρ i).character_pFreePart p g

end TauCeti
