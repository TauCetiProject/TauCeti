/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.DenseEmbedding
public import TauCeti.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Testing unipotent inertia on a generator

Let `ρ` be a continuous two-dimensional representation, over a Hausdorff topological commutative
ring, of a monoid in which the natural powers of `τ` are dense. The condition that every `ρ g` has
characteristic polynomial `(X - 1) ^ 2` can be tested on `τ`: if an off-diagonal entry of `ρ τ` is
regular, it holds exactly when `ρ τ - 1` squares to zero.

In the motivating application, `ρ` is a lift of a residual Galois representation whose restriction
to inertia factors through a procyclic tame quotient with generator `τ`. Choose a residual basis in
which `τ` acts by `[[1, 1], [0, 1]]`, and write `ρ` in a basis lifting it. The upper-right entry of
`ρ τ` then reduces to one, so it is a unit.

Over a nonreduced ring the entry hypothesis matters: a diagonal matrix with entries `1 + ε` and `1`
for a nonzero square-zero `ε` passes the square-zero test but has trace `2 + ε`.

This generalizes the Cayley–Hamilton argument for a generator of tame inertia in CaptainSude,
*Every elliptic curve over a CM number field is modular* (v1.0.0, 2026), Lemma 3.1 and its proof.
-/

public section

open Polynomial

/-- Let `ρ` be a continuous two-dimensional representation over a Hausdorff topological commutative
ring, of a monoid in which the natural powers of `τ` are dense. If an off-diagonal entry of `ρ τ`
is regular, then every `ρ g` has characteristic polynomial `(X - 1) ^ 2` if and only if
`(ρ τ - 1) ^ 2 = 0`. -/
theorem DenseRange.forall_charpoly_eq_iff_sub_one_sq_eq_zero
    {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    {G : Type*} [Monoid G] [TopologicalSpace G] {τ : G}
    (hτ : DenseRange (fun n : ℕ => τ ^ n)) (ρ : G →* Matrix (Fin 2) (Fin 2) R)
    (hρ : Continuous ρ) {i j : Fin 2} (hij : i ≠ j) (hreg : IsRightRegular (ρ τ i j)) :
    (∀ g, (ρ g).charpoly = (X - 1) ^ 2) ↔ (ρ τ - 1) ^ 2 = 0 := by
  constructor
  · intro h
    simpa only [h τ, map_pow, map_sub, aeval_X, map_one] using (ρ τ).aeval_self_charpoly
  · intro hsq
    refine isClosed_property hτ ((Matrix.isClosed_setOf_charpoly_eq _).preimage hρ) ?_
    intro n
    rw [map_pow]
    exact (ρ τ).charpoly_pow_of_sub_one_sq_eq_zero_fin_two hij hreg hsq n
