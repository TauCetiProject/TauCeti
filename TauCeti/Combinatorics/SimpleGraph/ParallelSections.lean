/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.SimpleGraph.Walk.DartProd

/-!
# Parallel sections of a transport on a graph

Let `M` be a module and let `τ` assign to every dart `u → v` of a simple graph `G` a linear
automorphism of `M`, thought of as transport from the copy of `M` at `u` to the copy at `v`. A
function `D : V → M` is a **parallel section** of `τ` if `D v = τ (D u)` for every dart `u → v`.

On a connected graph a parallel section is determined by its value at one vertex `b`, and the
values that occur are exactly the vectors fixed by transport along every closed walk at `b`. So
evaluation at `b` is a linear equivalence from the parallel sections onto these **holonomy
invariants**. This is the graph analogue of the description of the flat sections of a local system
by the invariants of its monodromy representation. No relation between the transports along a dart
and along its reverse is needed: if they are not inverse to each other, going back and forth along
an edge is one of the closed walks.

## Main definitions

* `SimpleGraph.parallelSections τ`: the submodule of parallel sections of `τ`.
* `SimpleGraph.holonomyInvariants τ b`: the submodule of vectors fixed by transport along every
  closed walk at `b`.
* `SimpleGraph.Preconnected.parallelSectionsEquiv`: on a connected graph, evaluation at `b` as a
  linear equivalence from the parallel sections onto the holonomy invariants at `b`.

## Main results

* `SimpleGraph.apply_eq_dartProd_apply_of_mem_parallelSections`: a parallel section is carried along
  every walk by the transport of the walk.
* `SimpleGraph.Preconnected.parallelSectionsEquiv_symm_apply_eq`: the extension of an invariant
  vector is computed by transport along any walk from `b`.
* `SimpleGraph.Preconnected.mem_holonomyInvariants_iff_existsUnique`: a vector is a holonomy
  invariant if and only if it extends to a unique parallel section.
* `SimpleGraph.Preconnected.parallelSections_eq_bot_iff`: zero is the only parallel section if and
  only if zero is the only holonomy invariant at `b`.
-/

public section

namespace SimpleGraph

variable {V R M : Type*} {G : SimpleGraph V} [Semiring R] [AddCommMonoid M] [Module R M]
  {τ : G.Dart → M ≃ₗ[R] M} {b : V}

variable (τ) in
/-- The parallel sections of a transport `τ` on the darts of a graph: the functions `D` on the
vertices with `D v = τ (D u)` for every dart `u → v`. -/
def parallelSections : Submodule R (V → M) where
  carrier := {D | ∀ d : G.Dart, D d.snd = τ d (D d.fst)}
  add_mem' hD hE d := by simp [hD d, hE d]
  zero_mem' d := by simp
  smul_mem' c D hD d := by simp [hD d]

@[simp]
theorem mem_parallelSections_iff {D : V → M} :
    D ∈ parallelSections τ ↔ ∀ d : G.Dart, D d.snd = τ d (D d.fst) := (Iff.rfl)

/-- The condition for a parallel section in terms of adjacent vertices: `D i` is the transport of
`D j` along the dart `j → i`. -/
theorem mem_parallelSections_iff_forall_adj {D : V → M} :
    D ∈ parallelSections τ ↔ ∀ i j (h : G.Adj i j), D i = τ ⟨(j, i), h.symm⟩ (D j) :=
  mem_parallelSections_iff.trans
    ⟨fun h i j hij ↦ h ⟨(j, i), hij.symm⟩, fun h d ↦ h _ _ d.adj.symm⟩

variable (τ b) in
/-- The holonomy invariants at `b` of a transport `τ` on the darts of a graph: the vectors fixed by
transport along every closed walk at `b`. -/
def holonomyInvariants : Submodule R M where
  carrier := {X | ∀ p : G.Walk b b, p.dartProd τ X = X}
  add_mem' hX hY p := by rw [map_add, hX p, hY p]
  zero_mem' p := map_zero _
  smul_mem' c X hX p := by rw [map_smul, hX p]

@[simp]
theorem mem_holonomyInvariants_iff {X : M} :
    X ∈ holonomyInvariants τ b ↔ ∀ p : G.Walk b b, p.dartProd τ X = X := (Iff.rfl)

/-- A parallel section is carried along every walk by the transport of the walk. -/
theorem apply_eq_dartProd_apply_of_mem_parallelSections {D : V → M} (hD : D ∈ parallelSections τ)
    {u v : V} (p : G.Walk u v) : D v = p.dartProd τ (D u) := by
  induction p with
  | nil => simp
  | cons h p ih => rw [ih, Walk.dartProd_cons, mul_apply_eq_comp, ← hD ⟨(_, _), h⟩]

/-- The value of a parallel section at `b` is fixed by transport along the closed walks at `b`. -/
theorem apply_mem_holonomyInvariants {D : V → M} (hD : D ∈ parallelSections τ) (b : V) :
    D b ∈ holonomyInvariants τ b :=
  fun p ↦ (apply_eq_dartProd_apply_of_mem_parallelSections hD p).symm

/-- Transport of a holonomy invariant at `b` along a walk from `b` depends only on the endpoint of
the walk. -/
theorem dartProd_apply_eq_of_mem_holonomyInvariants {X : M} (hX : X ∈ holonomyInvariants τ b)
    {v : V} (p q : G.Walk b v) : p.dartProd τ X = q.dartProd τ X := by
  apply (p.reverse.dartProd τ).injective
  simpa only [Walk.dartProd_append, mul_apply_eq_comp] using
    (hX (p.append p.reverse)).trans (hX (q.append p.reverse)).symm

namespace Preconnected

/-- **Evaluation of parallel sections.** On a connected graph, evaluation at a vertex `b` is a
linear equivalence from the parallel sections onto the vectors fixed by transport along every closed
walk at `b`. Its inverse transports a vector along walks from `b`
(`SimpleGraph.Preconnected.parallelSectionsEquiv_symm_apply_eq`). -/
noncomputable def parallelSectionsEquiv (hG : G.Preconnected) (τ : G.Dart → M ≃ₗ[R] M) (b : V) :
    parallelSections τ ≃ₗ[R] holonomyInvariants τ b where
  toFun D := ⟨D.val b, apply_mem_holonomyInvariants D.property b⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun X := ⟨fun v ↦ (hG b v).some.dartProd τ X, fun d ↦
    (dartProd_apply_eq_of_mem_holonomyInvariants X.property _
      ((hG b d.fst).some.concat d.adj)).trans <| by
        rw [Walk.dartProd_concat, mul_apply_eq_comp]⟩
  left_inv D := Subtype.ext <| funext fun _ ↦
    (apply_eq_dartProd_apply_of_mem_parallelSections D.property _).symm
  right_inv X := Subtype.ext (X.property _)

@[simp]
theorem coe_parallelSectionsEquiv_apply (hG : G.Preconnected) (D : parallelSections τ) :
    (hG.parallelSectionsEquiv τ b D : M) = (D : V → M) b := (rfl)

/-- The parallel section extending a holonomy invariant at `b` is given by transport along any walk
from `b`. -/
theorem parallelSectionsEquiv_symm_apply_eq (hG : G.Preconnected) (X : holonomyInvariants τ b)
    {v : V} (p : G.Walk b v) :
    ((hG.parallelSectionsEquiv τ b).symm X : V → M) v = p.dartProd τ X :=
  dartProd_apply_eq_of_mem_holonomyInvariants X.property _ p

/-- The parallel section extending a holonomy invariant at `b` takes the given value at `b`. -/
@[simp]
theorem parallelSectionsEquiv_symm_apply_self (hG : G.Preconnected) (X : holonomyInvariants τ b) :
    ((hG.parallelSectionsEquiv τ b).symm X : V → M) b = X := by
  simpa using hG.parallelSectionsEquiv_symm_apply_eq X .nil

/-- On a connected graph, a vector at `b` is fixed by transport along every closed walk at `b` if
and only if it extends to a unique parallel section. -/
theorem mem_holonomyInvariants_iff_existsUnique (hG : G.Preconnected) {X : M} :
    X ∈ holonomyInvariants τ b ↔ ∃! D : V → M, D b = X ∧ D ∈ parallelSections τ := by
  refine ⟨fun hX ↦ ⟨(hG.parallelSectionsEquiv τ b).symm ⟨X, hX⟩, ⟨by simp, Subtype.prop _⟩, ?_⟩, ?_⟩
  · rintro D ⟨rfl, hD⟩
    exact congrArg Subtype.val ((hG.parallelSectionsEquiv τ b).symm_apply_apply ⟨D, hD⟩).symm
  · rintro ⟨D, ⟨rfl, hD⟩, -⟩
    exact apply_mem_holonomyInvariants hD b

/-- On a connected graph, zero is the only parallel section if and only if zero is the only holonomy
invariant at `b`. -/
theorem parallelSections_eq_bot_iff (hG : G.Preconnected) (b : V) :
    parallelSections τ = ⊥ ↔ holonomyInvariants τ b = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (hG.parallelSectionsEquiv τ b).toEquiv.subsingleton_congr

end Preconnected

end SimpleGraph
