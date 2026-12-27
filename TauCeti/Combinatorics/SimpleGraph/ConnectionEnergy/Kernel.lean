/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.LinearAlgebra.Pi
public import TauCeti.Combinatorics.SimpleGraph.ConnectionEnergy.Vanishing

/-!
# The kernels of the connection energies and their exchange on a bipartite graph

Let `A` be a `V × V` matrix of `n × n` blocks on a finite simple graph `G`. The Hermitian fields `D`
of vertex matrices whose connection energy vanishes form a linear subspace, since they are the
solutions of the linear equations `D i = A i j * D j * (A i j)ᴴ` on the edges. The same holds for
the opposite energy and the equations `D i = -(A i j * D j * (A i j)ᴴ)`.

A proper two-colouring of `G` identifies the two subspaces: every edge has exactly one end in the
colour class `true`, so negating a field there exchanges the two systems of equations. Neither
connectedness of `G` nor any condition on the blocks of `A` is needed.

## Main definitions

* `SimpleGraph.connectionEnergyKer`, `SimpleGraph.oppositeEnergyKer`: the Hermitian fields with
  vanishing connection energy, respectively opposite energy, as submodules.
* `SimpleGraph.Coloring.connectionEnergyKerEquiv`: on a graph with a proper two-colouring,
  negation on one colour class is a linear equivalence between the two.

## References

* J. Beasley, *Non-Normality Is Connection Energy*, v15, https://zenodo.org/records/23787997,
  and its Lean companion `dicipler-pixel/nonnormality-connection-energy-lean`, commit `b6d82acd`
  (`connectionEnergy_eq_oppositeEnergy_of_bipartite`).
-/

public section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

namespace SimpleGraph

variable {V n 𝕜 : Type*} [Fintype V] [Fintype n] [NonUnitalNormedRing 𝕜] [StarRing 𝕜]
  (R : Type*) [CommRing R] [StarRing R] [TrivialStar R] [Module R 𝕜] [StarModule R 𝕜]
  [IsScalarTower R 𝕜 𝕜] [SMulCommClass R 𝕜 𝕜]
  (G : SimpleGraph V) [DecidableRel G.Adj] (A : Matrix V V (Matrix n n 𝕜))

/-- The Hermitian fields whose connection energy vanishes. -/
def connectionEnergyKer : Submodule R (V → selfAdjoint.submodule R (Matrix n n 𝕜)) where
  carrier := {D | G.connectionEnergy A (fun i ↦ (D i : Matrix n n 𝕜)) = 0}
  zero_mem' := by simp [connectionEnergy_eq_zero_iff]
  add_mem' {D E} hD hE := by
    simp only [Set.mem_ofPred_eq, connectionEnergy_eq_zero_iff] at hD hE ⊢
    intro i j h
    simp [Matrix.mul_add, Matrix.add_mul, ← hD i j h, ← hE i j h]
  smul_mem' r D hD := by
    simp only [Set.mem_ofPred_eq, connectionEnergy_eq_zero_iff] at hD ⊢
    intro i j h
    simp [← hD i j h]

/-- The Hermitian fields whose opposite energy vanishes. -/
def oppositeEnergyKer : Submodule R (V → selfAdjoint.submodule R (Matrix n n 𝕜)) where
  carrier := {D | G.oppositeEnergy A (fun i ↦ (D i : Matrix n n 𝕜)) = 0}
  zero_mem' := by simp [oppositeEnergy_eq_zero_iff]
  add_mem' {D E} hD hE := by
    simp only [Set.mem_ofPred_eq, oppositeEnergy_eq_zero_iff] at hD hE ⊢
    intro i j h
    simp [Matrix.mul_add, Matrix.add_mul, add_comm, ← hD i j h, ← hE i j h]
  smul_mem' r D hD := by
    simp only [Set.mem_ofPred_eq, oppositeEnergy_eq_zero_iff] at hD ⊢
    intro i j h
    simp [← smul_neg, ← hD i j h]

variable {R G A} {D : V → selfAdjoint.submodule R (Matrix n n 𝕜)}

/-- A Hermitian field lies in `connectionEnergyKer` when its connection energy vanishes. -/
@[simp]
theorem mem_connectionEnergyKer_iff :
    D ∈ G.connectionEnergyKer R A ↔ G.connectionEnergy A (fun i ↦ (D i : Matrix n n 𝕜)) = 0 :=
  Iff.rfl

/-- A Hermitian field lies in `oppositeEnergyKer` when its opposite energy vanishes. -/
@[simp]
theorem mem_oppositeEnergyKer_iff :
    D ∈ G.oppositeEnergyKer R A ↔ G.oppositeEnergy A (fun i ↦ (D i : Matrix n n 𝕜)) = 0 :=
  Iff.rfl

namespace Coloring

variable (R) in
/-- Negation of a Hermitian field on the colour class `true`, as a linear involution. -/
private def negTrue (c : G.Coloring Bool) :
    (V → selfAdjoint.submodule R (Matrix n n 𝕜)) ≃ₗ[R]
      (V → selfAdjoint.submodule R (Matrix n n 𝕜)) :=
  LinearEquiv.piCongrRight fun v ↦ bif c v then LinearEquiv.neg R else LinearEquiv.refl R _

omit [Fintype V] [Fintype n] [IsScalarTower R 𝕜 𝕜] [SMulCommClass R 𝕜 𝕜] [DecidableRel G.Adj] in
private theorem coe_negTrue_apply (c : G.Coloring Bool)
    (D : V → selfAdjoint.submodule R (Matrix n n 𝕜)) (v : V) :
    (negTrue R c D v : Matrix n n 𝕜) = if c v then -(D v : Matrix n n 𝕜) else D v := by
  cases h : c v <;> simp [negTrue, h]

private theorem negTrue_mem_oppositeEnergyKer_iff (c : G.Coloring Bool) :
    negTrue R c D ∈ G.oppositeEnergyKer R A ↔ D ∈ G.connectionEnergyKer R A := by
  simp only [mem_oppositeEnergyKer_iff, mem_connectionEnergyKer_iff, oppositeEnergy_eq_zero_iff,
    connectionEnergy_eq_zero_iff, coe_negTrue_apply]
  refine forall₃_congr fun i j h ↦ ?_
  have hc := c.valid h
  cases hi : c i <;> cases hj : c j <;> simp_all

variable (R A) in
/-- **Bipartite exchange of the kernels.** On a graph with a proper two-colouring, negating a
Hermitian field on one colour class is a linear equivalence from the fields with vanishing
connection energy to those with vanishing opposite energy. -/
def connectionEnergyKerEquiv (c : G.Coloring Bool) :
    G.connectionEnergyKer R A ≃ₗ[R] G.oppositeEnergyKer R A :=
  (negTrue R c).ofSubmodules _ _ <| by
    rw [← Submodule.map_comap_eq_of_surjective (negTrue R c).surjective (G.oppositeEnergyKer R A)]
    exact congrArg _ (by
      ext D
      rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, negTrue_mem_oppositeEnergyKer_iff])

/-- `connectionEnergyKerEquiv` negates a field on one colour class. -/
@[simp]
theorem coe_connectionEnergyKerEquiv_apply (c : G.Coloring Bool) (D : G.connectionEnergyKer R A)
    (v : V) :
    ((c.connectionEnergyKerEquiv R A D : V → selfAdjoint.submodule R (Matrix n n 𝕜)) v :
        Matrix n n 𝕜) =
      if c v then -((D : V → selfAdjoint.submodule R (Matrix n n 𝕜)) v : Matrix n n 𝕜)
      else (D : V → selfAdjoint.submodule R (Matrix n n 𝕜)) v := by
  rw [connectionEnergyKerEquiv, LinearEquiv.ofSubmodules_apply, coe_negTrue_apply]

/-- The inverse of `connectionEnergyKerEquiv` negates a field on the same colour class. -/
@[simp]
theorem coe_connectionEnergyKerEquiv_symm_apply (c : G.Coloring Bool)
    (D : G.oppositeEnergyKer R A) (v : V) :
    (((c.connectionEnergyKerEquiv R A).symm D : V → selfAdjoint.submodule R (Matrix n n 𝕜)) v :
        Matrix n n 𝕜) =
      if c v then -((D : V → selfAdjoint.submodule R (Matrix n n 𝕜)) v : Matrix n n 𝕜)
      else (D : V → selfAdjoint.submodule R (Matrix n n 𝕜)) v := by
  obtain ⟨E, rfl⟩ := (c.connectionEnergyKerEquiv R A).surjective D
  rw [LinearEquiv.symm_apply_apply, coe_connectionEnergyKerEquiv_apply]
  split_ifs <;> simp

end Coloring

end SimpleGraph
