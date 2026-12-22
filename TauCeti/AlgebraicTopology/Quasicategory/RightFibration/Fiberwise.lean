/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Fibrewise tests for trivial right fibrations

A right fibration `f : X ⟶ Y` over a further simplicial set `S` is a trivial fibration
exactly when its restrictions to the fibres over every vertex of `S` are trivial
fibrations. If the fibres of `Y ⟶ S` are Kan complexes, the test is equivalently
that each restriction is an intrinsic weak homotopy equivalence. In particular,
this applies when `Y ⟶ S` is a right fibration. The same tests hold for left
fibrations, with no further hypothesis on the base `S`.

Consequently a right or left fibration is a trivial fibration as soon as its composite with a
trivial fibration is one (`SSet.RightFibration.rlp_monomorphisms_of_comp`,
`SSet.LeftFibration.rlp_monomorphisms_of_comp`).

This permits testing relative slice restrictions on their Kan fibres, rather than
on the generally non-Kan total slice. No model structure or straightening theorem
is used. The argument uses the contractible-fibre test for right fibrations
(Lurie, *Higher Topos Theory*, Lemma 2.1.3.4).
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial HomotopicalAlgebra

namespace SSet

open modelCategoryQuillen

variable {X Y S : SSet.{u}}

namespace RightFibration

/-- A right fibration over `S` is a trivial fibration exactly when the induced map
on each fibre over a vertex of `S` is a trivial fibration. The further map `p` to
`S` need not be a fibration. -/
theorem rlp_monomorphisms_iff_forall_rlp_monomorphisms_fiber_map (f : X ⟶ Y) [RightFibration f]
    (p : Y ⟶ S) {q : X ⟶ S} (hq : f ≫ p = q) :
    (monomorphisms SSet.{u}).rlp f ↔
      ∀ s : S _⦋0⦌, (monomorphisms SSet.{u}).rlp (fiber.map f hq s) := by
  exact rlp_monomorphisms_iff_forall_rlp_monomorphisms_fiber_map_of_isWeaklyContractible_fiber_imp
    f p hq
    (rlp_monomorphisms_iff_isWeaklyContractible_fiber f).2

/-- For a right fibration over `S`, if the fibres of `Y ⟶ S` are Kan complexes,
triviality is detected by intrinsic weak homotopy equivalences on these fibres. -/
theorem rlp_monomorphisms_iff_forall_isWeakHomotopyEquivalence_fiber_map
    (f : X ⟶ Y) [RightFibration f] (p : Y ⟶ S) {q : X ⟶ S} (hq : f ≫ p = q)
    (hp : ∀ s : S _⦋0⦌, KanComplex (fiber p s : SSet.{u})) :
    (monomorphisms SSet.{u}).rlp f ↔
      ∀ s : S _⦋0⦌, IsWeakHomotopyEquivalence (fiber.map f hq s) := by
  rw [rlp_monomorphisms_iff_forall_rlp_monomorphisms_fiber_map f p hq]
  refine forall_congr' fun s ↦ ?_
  have := hp s
  have : RightFibration (fiber.map f hq s) := .of_isPullback (fiber.isPullback_map f hq s)
  have := RightFibration.fibration_of_kanComplex (fiber.map f hq s)
  exact rlp_monomorphisms_iff_isWeakHomotopyEquivalence _

/-- **Cancellation of trivial fibrations**: a right fibration `f` is a trivial fibration when its
composite `f ≫ g` with a trivial fibration `g` is one. -/
theorem rlp_monomorphisms_of_comp (f : X ⟶ Y) (g : Y ⟶ S) [RightFibration f]
    (hfg : (monomorphisms SSet.{u}).rlp (f ≫ g)) (hg : (monomorphisms SSet.{u}).rlp g) :
    (monomorphisms SSet.{u}).rlp f := by
  -- On the fibres over a vertex of `S`, `f` is a map of weakly contractible Kan complexes.
  have hfg' := rlp_monomorphisms_iff_fibration_and_isWeaklyContractible_fiber.1 hfg
  have hg' := rlp_monomorphisms_iff_fibration_and_isWeaklyContractible_fiber.1 hg
  have := hg'.1
  refine (rlp_monomorphisms_iff_forall_isWeakHomotopyEquivalence_fiber_map f g rfl
    fun _ ↦ inferInstance).2 fun s ↦ ?_
  have := hfg'.2 s
  have := hg'.2 s
  exact .of_postcomp _ (stdSimplex.isTerminalObj₀.from (fiber g s : SSet))

end RightFibration

namespace LeftFibration

/-- A left fibration over `S` is a trivial fibration exactly when the induced map
on each fibre over a vertex of `S` is a trivial fibration. -/
theorem rlp_monomorphisms_iff_forall_rlp_monomorphisms_fiber_map (f : X ⟶ Y) [LeftFibration f]
    (p : Y ⟶ S) {q : X ⟶ S} (hq : f ≫ p = q) :
    (monomorphisms SSet.{u}).rlp f ↔
      ∀ s : S _⦋0⦌, (monomorphisms SSet.{u}).rlp (fiber.map f hq s) := by
  exact rlp_monomorphisms_iff_forall_rlp_monomorphisms_fiber_map_of_isWeaklyContractible_fiber_imp
    f p hq
    (rlp_monomorphisms_iff_isWeaklyContractible_fiber f).2

/-- For a left fibration over `S`, if the fibres of `Y ⟶ S` are Kan complexes,
triviality is detected by intrinsic weak homotopy equivalences on these fibres. -/
theorem rlp_monomorphisms_iff_forall_isWeakHomotopyEquivalence_fiber_map
    (f : X ⟶ Y) [LeftFibration f] (p : Y ⟶ S) {q : X ⟶ S} (hq : f ≫ p = q)
    (hp : ∀ s : S _⦋0⦌, KanComplex (fiber p s : SSet.{u})) :
    (monomorphisms SSet.{u}).rlp f ↔
      ∀ s : S _⦋0⦌, IsWeakHomotopyEquivalence (fiber.map f hq s) := by
  rw [rlp_monomorphisms_iff_forall_rlp_monomorphisms_fiber_map f p hq]
  refine forall_congr' fun s ↦ ?_
  have := hp s
  have : LeftFibration (fiber.map f hq s) := .of_isPullback (fiber.isPullback_map f hq s)
  have := LeftFibration.fibration_of_kanComplex (fiber.map f hq s)
  exact rlp_monomorphisms_iff_isWeakHomotopyEquivalence _

/-- **Cancellation of trivial fibrations**: a left fibration `f` is a trivial fibration when its
composite `f ≫ g` with a trivial fibration `g` is one. -/
theorem rlp_monomorphisms_of_comp (f : X ⟶ Y) (g : Y ⟶ S) [LeftFibration f]
    (hfg : (monomorphisms SSet.{u}).rlp (f ≫ g)) (hg : (monomorphisms SSet.{u}).rlp g) :
    (monomorphisms SSet.{u}).rlp f := by
  rw [← rlp_monomorphisms_opFunctor_map_iff] at hfg hg ⊢
  rw [Functor.map_comp] at hfg
  have := (rightFibration_opFunctor_map_iff f).2 inferInstance
  exact RightFibration.rlp_monomorphisms_of_comp _ _ hfg hg

end LeftFibration

end SSet
