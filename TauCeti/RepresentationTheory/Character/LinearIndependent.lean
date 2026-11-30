/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.GroupTheory.OrderOfElement.PPart
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.MonoidAlgebra.NotReduced
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RingTheory.SimpleModule.Isotypic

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

* `TauCeti.exists_asAlgebraHom_eq_ite`: for finitely many pairwise inequivalent irreducibles, an
  element of `k[G]` acts as the identity on a chosen one and as zero on the others.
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
  set s := TauCeti.pFreePart p g
  set q := TauCeti.pPart p g
  have hnil : IsNilpotent (single q (1 : k) - 1) :=
    TauCeti.isNilpotent_single_sub_one p (n := (orderOf g).factorization p) <| by
      rw [← TauCeti.orderOf_pPart, pow_orderOf_eq_one]
  have hcomm : Commute (single q (1 : k) - 1) (single s 1) :=
    (single_commute_single (TauCeti.commute_pFreePart_pPart p g).symm (Commute.one_left 1)).sub_left
      (Commute.one_left _)
  have hg : single g (1 : k) = single s 1 + (single q 1 - 1) * single s 1 := by
    rw [sub_mul, single_mul_single, one_mul, one_mul, TauCeti.pPart_mul_pFreePart,
      add_sub_cancel]
  have htr : LinearMap.trace k V (ρ.asAlgebraHom ((single q 1 - 1) * single s 1)) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent
      ((hcomm.isNilpotent_mul_right hnil).map ρ.asAlgebraHom)).eq_zero
  simp only [character, ← asAlgebraHom_single_one, hg, map_add, htr, add_zero]

end Representation

namespace TauCeti

variable {k G : Type*} [Field k] {ι : Type*} {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]

section Monoid

variable [Monoid G]

/-- **Separating pairwise inequivalent irreducibles.** For finitely many pairwise inequivalent
finite-dimensional irreducible representations `ρ i`, `i ∈ s`, and an index `j`, some element of
`k[G]` acts as the identity on `ρ j` and as zero on every other `ρ i`. -/
theorem exists_asAlgebraHom_eq_ite (ρ : ∀ i, Representation k G (V i))
    [∀ i, (ρ i).IsIrreducible] (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    [DecidableEq ι] (s : Finset ι) (j : ι) :
    ∃ a : MonoidAlgebra k G, ∀ i ∈ s, (ρ i).asAlgebraHom a = if i = j then 1 else 0 := by
  -- The projection onto the `ρ j`-isotypic component of the semisimple module `∏ i ∈ s, ρ i`.
  let M := ∀ i : s, (ρ i).asModule
  have : Module.Finite (Module.End (MonoidAlgebra k G) M) M :=
    Module.Finite.of_restrictScalars_finite k _ M
  obtain ⟨a, ha⟩ := IsSemisimpleModule.exists_forall_smul_eq_ite (R := MonoidAlgebra k G) (M := M)
    (ρ j).asModule
  refine ⟨a, fun i hi ↦ LinearMap.ext fun v ↦ ?_⟩
  have hv := IsSemisimpleModule.smul_eq_ite_of_injective ha
    (LinearMap.single (MonoidAlgebra k G) (fun i : s ↦ (ρ i).asModule) ⟨i, hi⟩)
    (Pi.single_injective (M := fun i : s ↦ (ρ i).asModule) ⟨i, hi⟩) ((ρ i).asModuleEquiv.symm v)
  have hiso : Nonempty ((ρ j).asModule ≃ₗ[MonoidAlgebra k G] (ρ i).asModule) ↔ i = j := by
    refine ⟨fun he ↦ by_contra fun hij ↦ ?_, fun hij ↦ hij ▸ ⟨LinearEquiv.refl _ _⟩⟩
    obtain ⟨φ⟩ := TauCeti.Representation.nonempty_equiv_iff.mpr he
    exact (h (Ne.symm hij)).false φ
  have hv' := congrArg (ρ i).asModuleEquiv hv
  simp only [hiso, Representation.asModuleEquiv_map_smul, apply_ite (ρ i).asModuleEquiv,
    LinearEquiv.apply_symm_apply, map_zero] at hv'
  split_ifs at hv' ⊢ <;> simpa using hv'

variable [IsAlgClosed k]

/-- **The characters of pairwise inequivalent irreducible representations are linearly
independent**, over an algebraically closed field of any characteristic. -/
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
  -- An element `a` acting as the identity on `ρ j` and as zero on the other `ρ i`, and an
  -- element `b` acting on `ρ j` as an endomorphism of trace `1` (Burnside's density theorem).
  obtain ⟨a, ha⟩ := exists_asAlgebraHom_eq_ite ρ h s j
  have : Nontrivial (V j) := (‹∀ i, (ρ i).IsIrreducible› j).nontrivial
  let B := Module.Free.chooseBasis k (V j)
  obtain ⟨i₀⟩ := B.index_nonempty
  obtain ⟨b, hb⟩ := Representation.asAlgebraHom_surjective_of_isIrreducible (ρ j) inferInstance
    ((B.coord i₀).smulRight (B i₀))
  -- The element `a * b` has trace `1` on `ρ j` and `0` on the other `ρ i`.
  have htr (i : ι) (hi : i ∈ s) :
      LinearMap.trace k (V i) ((ρ i).asAlgebraHom (a * b)) = if i = j then 1 else 0 := by
    split_ifs with hij
    · subst hij
      simp [ha i hi, hb]
    · simp [ha i hi, hij]
  have := hA (a * b)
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
