/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.GroupTheory.OrderOfElement.PPart
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.GroupAlgebra.PRegularClasses
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RingTheory.Semisimple.Burnside

/-!
# Linear independence of characters in every characteristic

Over an algebraically closed field `k` of any characteristic, the characters of pairwise
inequivalent finite-dimensional irreducible representations of a monoid `G` are linearly
independent over `k` (`TauCeti.linearIndependent_character`). When `|G|` is invertible in
`k` this also follows from the orthogonality relations
(`TauCeti.ClassFunction.linearIndependent_ofCharacter`); the argument here uses no pairing and so
applies in the modular case as well. It is a density argument: an element of `k[G]` acting as a
rank-one idempotent on one irreducible and as zero on the others has trace `1` on the first and
`0` on the others.

In characteristic `p` the trace of `g` agrees with the trace of its `p`-regular part
`TauCeti.pFreePart p g` (`Representation.character_pFreePart`): the `p`-part acts unipotently,
so `ρ g - ρ (pFreePart p g)` is nilpotent. Hence for a finite group, the characters of pairwise
inequivalent irreducibles stay linearly independent as functions on the `p`-regular elements
alone (`TauCeti.linearIndependent_character_pRegular`). This is the input from which the linear
independence of the irreducible Brauer characters is deduced.

## Main results

* `TauCeti.linearIndependent_character`: the characters of pairwise inequivalent
  finite-dimensional irreducible representations over an algebraically closed field are linearly
  independent.
* `Representation.character_pFreePart`: in characteristic `p`, the character takes the same value
  at `g` and at its `p`-regular part.
* `TauCeti.linearIndependent_character_pRegular`: in characteristic `p`, the same characters are
  linearly independent on the `p`-regular elements of a finite group.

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
    LinearIndependent k fun i ↦ (ρ i).character := by
  classical
  rw [linearIndependent_iff']
  intro s c hc j hj
  -- A linear relation among the characters holds for the traces of every element of `k[G]`.
  have hA (x : MonoidAlgebra k G) :
      ∑ i ∈ s, c i * LinearMap.trace k (V i) ((ρ i).asAlgebraHom x) = 0 := by
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      simpa [Representation.asAlgebraHom_of, Representation.character] using congrFun hc g
    | add x y hx hy => simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul r x hx =>
      simp only [map_smul, smul_eq_mul, mul_left_comm (c _), ← Finset.mul_sum, hx, mul_zero]
  -- By Burnside's theorem for the pairwise inequivalent `ρ i`, `i ∈ s`, some `a` acts on `ρ j` as
  -- a rank-one idempotent and as zero on the other `ρ i`, so it has trace `1` on `ρ j` and `0` on
  -- the others.
  have : Nontrivial (ρ j).asModule := IsSimpleModule.nontrivial (MonoidAlgebra k G) _
  let B := Module.Free.chooseBasis k (ρ j).asModule
  obtain ⟨i₀⟩ := B.index_nonempty
  have hs : Pairwise fun i i' : s ↦
      IsEmpty ((ρ i).asModule ≃ₗ[MonoidAlgebra k G] (ρ i').asModule) := fun i i' hii' ↦
    ⟨fun e ↦ (h (Subtype.coe_ne_coe.mpr hii')).false
      (TauCeti.Representation.nonempty_equiv_iff.mpr ⟨e⟩).some⟩
  obtain ⟨a, ha⟩ := IsSemisimpleModule.exists_forall_lsmul_eq hs
    (Pi.single ⟨j, hj⟩ ((B.coord i₀).smulRight (B i₀)) : ∀ i : s, Module.End k (ρ i).asModule)
  have htr (i : ι) (hi : i ∈ s) :
      LinearMap.trace k (V i) ((ρ i).asAlgebraHom a) = if i = j then 1 else 0 := by
    have hai : (ρ i).asAlgebraHom a = (ρ i).asModuleEquiv.conj (Algebra.lsmul k k _ a) := by
      ext v
      obtain ⟨x, rfl⟩ := (ρ i).asModuleEquiv.surjective v
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, Algebra.lsmul_coe,
        Representation.asModuleEquiv_map_smul]
    rw [hai, LinearMap.trace_conj', ha ⟨i, hi⟩]
    split_ifs with hij
    · subst hij
      simp [B]
    · rw [Pi.single_eq_of_ne fun h' ↦ hij (congrArg Subtype.val h'), map_zero]
  have := hA a
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [htr i hi]] at this
  simpa [hj] using this

end Monoid

variable [IsAlgClosed k]

/-- **Independence on the `p`-regular elements.** Over an algebraically closed field of
characteristic `p`, the characters of pairwise inequivalent irreducible representations of a
finite group are linearly independent as functions on the `p`-regular elements. -/
theorem linearIndependent_character_pRegular [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    [CharP k p] (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) :
    LinearIndependent k fun i (g : {g : G // p.Coprime (orderOf g)}) ↦ (ρ i).character g := by
  let r : G → {g : G // p.Coprime (orderOf g)} := fun g ↦
    ⟨pFreePart p g, (coprime_orderOf_pFreePart Fact.out (isOfFinOrder_of_finite g)).symm⟩
  refine LinearIndependent.of_comp (LinearMap.funLeft k k r) ?_
  convert linearIndependent_character ρ h using 2 with i
  ext g
  exact (ρ i).character_pFreePart p g

end TauCeti
