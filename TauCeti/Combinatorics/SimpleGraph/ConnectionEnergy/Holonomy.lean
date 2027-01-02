/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import TauCeti.Combinatorics.SimpleGraph.ConnectionEnergy.Basic
public import TauCeti.Combinatorics.SimpleGraph.ParallelSections
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.Logic.Function.Basic

/-!
# Holonomy of links and extension of parallel and anti-parallel fields

Let `A` be a family of links on the edges of a simple graph `G` (`SimpleGraph.IsLinkFamily`). The
**walk product** `W(p)` of a walk `p` is the product of the blocks along its steps, with the first
step on the right, so that `W(p) = A v u` for the single step `u → v`. It is unitary, and since
links are skew under reversal, `W(p.reverse) = (-1) ^ length(p) • W(p)ᴴ`.

For real or complex entries a walk from `u` to `v` carries a Hermitian matrix `X` at `u` to the
matrices `W(p) * X * W(p)ᴴ` and `(-1) ^ length(p) • (W(p) * X * W(p)ᴴ)` at `v`. The first is the
composite of the transports `X ↦ A j i * X * (A j i)ᴴ` along the steps `i → j`, the second that of
the negated transports. A Hermitian field `D` is *parallel* if `D i = A i j * D j * (A i j)ᴴ` on
every edge, and *anti-parallel* if `D i = -(A i j * D j * (A i j)ᴴ)` on every edge. So the parallel
and the anti-parallel fields are the parallel sections (`SimpleGraph.parallelSections`) of these two
transports, and on a connected graph evaluation at a vertex `b`
(`SimpleGraph.Preconnected.parallelSectionsEquiv`) identifies them with the Hermitian matrices fixed
by the corresponding transport along every closed walk at `b`. The sign makes the parity of closed
walks matter. For one-dimensional fibres, every Hermitian matrix at `b` is fixed by the first
transport along every closed walk, whereas on a connected graph with one-dimensional fibres nonzero
anti-parallel fields exist if and only if the graph is bipartite.

## Main definitions

* `SimpleGraph.Walk.linkProd A p`: the walk product `W(p)`, for any matrix `A` of elements of a
  monoid indexed by the vertices.
* `SimpleGraph.IsLinkFamily.dartTransport`, `SimpleGraph.IsLinkFamily.dartAntiTransport`:
  transport of Hermitian matrices along a dart, and its negative, as real-linear equivalences.

## Main results

* `SimpleGraph.Walk.linkProd_nil`, `SimpleGraph.Walk.linkProd_cons`,
  `SimpleGraph.Walk.linkProd_toWalk`, `SimpleGraph.Walk.linkProd_append`,
  `SimpleGraph.Walk.linkProd_concat`: the walk product of the empty walk, of a walk with a first
  step, of a single step, of a concatenation, and of a walk with a last step.
* `SimpleGraph.IsLinkFamily.linkProd_mem_unitary`, `SimpleGraph.IsLinkFamily.linkProd_reverse`:
  walk products are unitary, and their behaviour under reversal.
* `SimpleGraph.IsLinkFamily.coe_dartProd_dartTransport_apply`,
  `SimpleGraph.IsLinkFamily.coe_dartProd_dartAntiTransport_apply`: transport along a walk in terms
  of the walk product.
* `SimpleGraph.IsLinkFamily.forall_linkProd_conj_eq_iff_existsUnique`,
  `SimpleGraph.IsLinkFamily.forall_neg_one_pow_smul_linkProd_conj_eq_iff_existsUnique`: on a
  connected graph, a Hermitian matrix at `b` is invariant under the closed walks at `b` if and only
  if it extends to a unique parallel, respectively anti-parallel, Hermitian field.
* `SimpleGraph.IsLinkFamily.parallelSections_dartAntiTransport_eq_bot_iff`: for one-dimensional
  fibres on a connected graph, zero is the only anti-parallel Hermitian field if and only if the
  graph is not bipartite.

## References

* J. Beasley, *Non-Normality Is Connection Energy*, v15, https://zenodo.org/records/23787997,
  and its Lean companion `dicipler-pixel/nonnormality-connection-energy-lean`, commit `b6d82acd`
  (`holonomy`, `parallelSectionsEquivHolonomyFixed` and
  `antiParallelSectionsEquivTwistedHolonomyFixed`).
-/

public section

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius TauCeti.SelfAdjointMatrix

namespace SimpleGraph

variable {V n : Type*} {G : SimpleGraph V}

namespace Walk

variable {M : Type*} [Monoid M] (A : Matrix V V M)

/-- The walk product of a matrix `A` indexed by the vertices: the product of the entries
`A v u` along the steps `u → v` of a walk, with the first step on the right. -/
def linkProd {u v : V} (p : G.Walk u v) : M :=
  p.dartProd fun d ↦ A d.snd d.fst

theorem linkProd_def {u v : V} (p : G.Walk u v) :
    p.linkProd A = p.dartProd fun d ↦ A d.snd d.fst := (rfl)

/-- The walk product of the empty walk is `1`. -/
@[simp]
theorem linkProd_nil {u : V} : (nil : G.Walk u u).linkProd A = 1 := by
  simp [linkProd_def]

/-- The first step of a walk is the rightmost factor of its walk product. -/
@[simp]
theorem linkProd_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (cons h p).linkProd A = p.linkProd A * A v u := by
  simp [linkProd_def]

/-- The walk product of a single step `u → v` is `A v u`. -/
theorem linkProd_toWalk {u v : V} (h : G.Adj u v) : h.toWalk.linkProd A = A v u := by
  simp

/-- **Concatenation.** The walk product of `p` followed by `q` is the walk product of `q` times the
walk product of `p`. -/
@[simp]
theorem linkProd_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).linkProd A = q.linkProd A * p.linkProd A := by
  simp [linkProd_def]

/-- The last step of a walk is the leftmost factor of its walk product. -/
@[simp]
theorem linkProd_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).linkProd A = A w v * p.linkProd A := by
  simp [linkProd_def]

end Walk

namespace IsLinkFamily

variable [Fintype n] [DecidableEq n]

section StarRing

variable {α : Type*} [Ring α] [StarRing α] {A : Matrix V V (Matrix n n α)}

/-- Walk products of links are unitary. -/
theorem linkProd_mem_unitary (hA : G.IsLinkFamily A) {u v : V} (p : G.Walk u v) :
    p.linkProd A ∈ unitary (Matrix n n α) := by
  rw [Walk.linkProd_def]
  exact Walk.dartProd_mem (fun d ↦ hA.mem_unitary d.adj.symm) p

/-- Reversing a walk takes the adjoint of its walk product, with a sign for each step. -/
theorem linkProd_reverse (hA : G.IsLinkFamily A) {u v : V} (p : G.Walk u v) :
    p.reverse.linkProd A = (-1 : ℤˣ) ^ p.length • (p.linkProd A)ᴴ := by
  induction p with
  | nil => simp
  | @cons u v w h p ih => simp [ih, hA.apply_swap v u, pow_succ]

end StarRing

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {A : Matrix V V (Matrix n n 𝕜)}

/-- Transport of Hermitian matrices along a dart `u → v`, `X ↦ A v u * X * (A v u)ᴴ`, as a
real-linear equivalence. -/
def dartTransport (hA : G.IsLinkFamily A) (d : G.Dart) :
    selfAdjoint.submodule ℝ (Matrix n n 𝕜) ≃ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix n n 𝕜) :=
  (hA.transport d.adj.symm).toLinearEquiv

@[simp]
theorem coe_dartTransport_apply (hA : G.IsLinkFamily A) (d : G.Dart)
    (X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    (hA.dartTransport d X : Matrix n n 𝕜) = A d.snd d.fst * X * (A d.snd d.fst)ᴴ :=
  hA.coe_transport_apply d.adj.symm X

/-- Transport along the reversed dart is the inverse transport. By
`SimpleGraph.Walk.dartProd_reverse`, transport along the reversed walk is then the inverse too. -/
@[simp]
theorem dartTransport_symm (hA : G.IsLinkFamily A) (d : G.Dart) :
    hA.dartTransport d.symm = (hA.dartTransport d)⁻¹ :=
  LinearEquiv.ext fun X ↦ Subtype.ext <| by simp [dartTransport]

/-- The negated transport of Hermitian matrices along a dart `u → v`,
`X ↦ -(A v u * X * (A v u)ᴴ)`, as a real-linear equivalence. -/
def dartAntiTransport (hA : G.IsLinkFamily A) (d : G.Dart) :
    selfAdjoint.submodule ℝ (Matrix n n 𝕜) ≃ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix n n 𝕜) :=
  (hA.dartTransport d).trans (LinearEquiv.neg ℝ)

@[simp]
theorem dartAntiTransport_apply (hA : G.IsLinkFamily A) (d : G.Dart)
    (X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    hA.dartAntiTransport d X = -hA.dartTransport d X := by
  simp [dartAntiTransport]

/-- The negated transport along the reversed dart is the inverse of the negated transport. By
`SimpleGraph.Walk.dartProd_reverse`, the same holds along walks. -/
@[simp]
theorem dartAntiTransport_symm (hA : G.IsLinkFamily A) (d : G.Dart) :
    hA.dartAntiTransport d.symm = (hA.dartAntiTransport d)⁻¹ :=
  -- The instance search of the generic `map_neg` times out on the Hermitian submodule.
  LinearEquiv.ext fun X ↦ by
    simpa [dartAntiTransport, -map_neg] using
      ((hA.dartTransport d)⁻¹.toLinearMap.map_neg X).symm

/-- Transport along a walk conjugates by its walk product. -/
@[simp]
theorem coe_dartProd_dartTransport_apply (hA : G.IsLinkFamily A) {u v : V} (p : G.Walk u v)
    (X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    (p.dartProd hA.dartTransport X : Matrix n n 𝕜) = p.linkProd A * X * (p.linkProd A)ᴴ := by
  induction p generalizing X with
  | nil => simp
  | cons h p ih => simp [mul_apply_eq_comp, ih, Matrix.mul_assoc]

/-- The negated transports compose along a walk to conjugation by its walk product, with a sign for
each step. -/
@[simp]
theorem coe_dartProd_dartAntiTransport_apply (hA : G.IsLinkFamily A) {u v : V} (p : G.Walk u v)
    (X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    (p.dartProd hA.dartAntiTransport X : Matrix n n 𝕜) =
      (-1 : ℤˣ) ^ p.length • (p.linkProd A * X * (p.linkProd A)ᴴ) := by
  induction p generalizing X with
  | nil => simp
  | cons h p ih =>
    -- As above, the instance search of `map_neg` times out here.
    simp [mul_apply_eq_comp, ih, pow_succ, Matrix.mul_assoc, -map_neg]

/-- The parallel sections of the transport are the parallel fields. -/
theorem mem_parallelSections_dartTransport_iff (hA : G.IsLinkFamily A)
    {D : V → selfAdjoint.submodule ℝ (Matrix n n 𝕜)} :
    D ∈ parallelSections hA.dartTransport ↔
      ∀ i j, G.Adj i j → (D i : Matrix n n 𝕜) = A i j * D j * (A i j)ᴴ := by
  simp only [mem_parallelSections_iff_forall_adj, Subtype.ext_iff, coe_dartTransport_apply]

/-- The parallel sections of the negated transport are the anti-parallel fields. -/
theorem mem_parallelSections_dartAntiTransport_iff (hA : G.IsLinkFamily A)
    {D : V → selfAdjoint.submodule ℝ (Matrix n n 𝕜)} :
    D ∈ parallelSections hA.dartAntiTransport ↔
      ∀ i j, G.Adj i j → (D i : Matrix n n 𝕜) = -(A i j * D j * (A i j)ᴴ) := by
  simp only [mem_parallelSections_iff_forall_adj, Subtype.ext_iff, dartAntiTransport_apply,
    Submodule.coe_neg, coe_dartTransport_apply]

/-- The holonomy invariants of the transport are the Hermitian matrices fixed under conjugation by
the walk products of the closed walks. -/
theorem mem_holonomyInvariants_dartTransport_iff (hA : G.IsLinkFamily A) {b : V}
    {X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)} :
    X ∈ holonomyInvariants hA.dartTransport b ↔
      ∀ p : G.Walk b b, p.linkProd A * X * (p.linkProd A)ᴴ = (X : Matrix n n 𝕜) := by
  simp only [mem_holonomyInvariants_iff, Subtype.ext_iff, coe_dartProd_dartTransport_apply]

/-- The holonomy invariants of the negated transport are the Hermitian matrices fixed under
conjugation by the walk products of the closed walks, up to the sign of the parity of the walk. -/
theorem mem_holonomyInvariants_dartAntiTransport_iff (hA : G.IsLinkFamily A) {b : V}
    {X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)} :
    X ∈ holonomyInvariants hA.dartAntiTransport b ↔
      ∀ p : G.Walk b b, (-1 : ℤˣ) ^ p.length • (p.linkProd A * X * (p.linkProd A)ᴴ) =
        (X : Matrix n n 𝕜) := by
  simp only [mem_holonomyInvariants_iff, Subtype.ext_iff, coe_dartProd_dartAntiTransport_apply]

/-- **Extension of parallel fields.** On a connected graph, a Hermitian matrix at `b` is fixed under
conjugation by the walk products of all closed walks at `b` if and only if it is the value at `b` of
a unique parallel Hermitian field. -/
theorem forall_linkProd_conj_eq_iff_existsUnique (hA : G.IsLinkFamily A) (hG : G.Preconnected)
    {b : V} {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    (∀ p : G.Walk b b, p.linkProd A * X * (p.linkProd A)ᴴ = X) ↔
      ∃! D : V → Matrix n n 𝕜, (D b = X ∧ ∀ i j, G.Adj i j → D i = A i j * D j * (A i j)ᴴ) ∧
        ∀ i, (D i).IsHermitian := by
  refine .trans ?_ (Function.existsUnique_pi_subtype_iff
    (p := fun _ (Y : Matrix n n 𝕜) ↦ Y ∈ selfAdjoint.submodule ℝ (Matrix n n 𝕜)))
  rw [← hA.mem_holonomyInvariants_dartTransport_iff (X := ⟨X, hX⟩),
    hG.mem_holonomyInvariants_iff_existsUnique]
  simp only [hA.mem_parallelSections_dartTransport_iff, Subtype.ext_iff]

/-- **Extension of anti-parallel fields.** On a connected graph, a Hermitian matrix at `b` is fixed
under conjugation by the walk products of all closed walks at `b`, with the sign of the parity of
the walk, if and only if it is the value at `b` of a unique anti-parallel Hermitian field. -/
theorem forall_neg_one_pow_smul_linkProd_conj_eq_iff_existsUnique (hA : G.IsLinkFamily A)
    (hG : G.Preconnected) {b : V} {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    (∀ p : G.Walk b b, (-1 : ℤˣ) ^ p.length • (p.linkProd A * X * (p.linkProd A)ᴴ) = X) ↔
      ∃! D : V → Matrix n n 𝕜, (D b = X ∧ ∀ i j, G.Adj i j → D i = -(A i j * D j * (A i j)ᴴ)) ∧
        ∀ i, (D i).IsHermitian := by
  refine .trans ?_ (Function.existsUnique_pi_subtype_iff
    (p := fun _ (Y : Matrix n n 𝕜) ↦ Y ∈ selfAdjoint.submodule ℝ (Matrix n n 𝕜)))
  rw [← hA.mem_holonomyInvariants_dartAntiTransport_iff (X := ⟨X, hX⟩),
    hG.mem_holonomyInvariants_iff_existsUnique]
  simp only [hA.mem_parallelSections_dartAntiTransport_iff, Subtype.ext_iff]

section Unique

variable [Unique n]

/-- For one-dimensional fibres, conjugation by a walk product fixes every Hermitian matrix. -/
theorem linkProd_conj_eq_self (hA : G.IsLinkFamily A) {u v : V} (p : G.Walk u v)
    {X : Matrix n n 𝕜} (hX : X.IsHermitian) : p.linkProd A * X * (p.linkProd A)ᴴ = X := by
  rw [hX.eq_algebraMap_re, ← Algebra.commutes, Matrix.mul_assoc, ← star_eq_conjTranspose,
    Unitary.mul_star_self_of_mem (hA.linkProd_mem_unitary p), Matrix.mul_one]

/-- For one-dimensional fibres, every Hermitian matrix is a holonomy invariant of the transport. -/
theorem holonomyInvariants_dartTransport_eq_top (hA : G.IsLinkFamily A) (b : V) :
    holonomyInvariants hA.dartTransport b = ⊤ :=
  eq_top_iff.2 fun X _ ↦ hA.mem_holonomyInvariants_dartTransport_iff.2 fun p ↦
    hA.linkProd_conj_eq_self p X.property

/-- For one-dimensional fibres, a closed walk of odd length at `b` forces every holonomy invariant
of the negated transport at `b` to vanish. -/
theorem holonomyInvariants_dartAntiTransport_eq_bot (hA : G.IsLinkFamily A) {b : V}
    (p : G.Walk b b) (hp : Odd p.length) : holonomyInvariants hA.dartAntiTransport b = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun X hX ↦ Subtype.ext (Matrix.ext fun i j ↦ ?_)
  have h := hA.mem_holonomyInvariants_dartAntiTransport_iff.1 hX p
  rw [hA.linkProd_conj_eq_self p X.property, hp.neg_one_pow, Units.neg_smul, one_smul] at h
  exact neg_eq_self.1 (congrFun (congrFun h i) j)

/-- **Anti-parallel fields and bipartite graphs.** For one-dimensional fibres on a connected graph,
zero is the only anti-parallel Hermitian field if and only if the graph is not bipartite. -/
theorem parallelSections_dartAntiTransport_eq_bot_iff (hA : G.IsLinkFamily A)
    (hG : G.Connected) : parallelSections hA.dartAntiTransport = ⊥ ↔ ¬G.IsBipartite := by
  rw [isBipartite_iff_forall_walk_even_length]
  refine ⟨fun h heven ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨b⟩ := hG.nonempty
    have h1 : (⟨1, isHermitian_one⟩ : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) ∈
        holonomyInvariants hA.dartAntiTransport b :=
      hA.mem_holonomyInvariants_dartAntiTransport_iff.2 fun p ↦ by
        rw [hA.linkProd_conj_eq_self p isHermitian_one, (heven b p).neg_one_pow, one_smul]
    rw [(hG.preconnected.parallelSections_eq_bot_iff b).1 h, Submodule.mem_bot] at h1
    exact one_ne_zero (congrArg Subtype.val h1)
  · push Not at h
    obtain ⟨b, p, hp⟩ := h
    exact (hG.preconnected.parallelSections_eq_bot_iff b).2
      (hA.holonomyInvariants_dartAntiTransport_eq_bot p hp)

end Unique

end RCLike

end IsLinkFamily

end SimpleGraph
