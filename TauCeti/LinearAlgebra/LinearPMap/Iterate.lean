/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearPMap.Word
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Iterates of a partially defined linear map

The `n`-th iterate `Aⁿ` of a partially defined linear map `A : E →ₗ.[R] E` is the partial linear
map `LinearPMap.iterate A n` with the iterated domain `D(Aⁿ) = LinearPMap.domainPow A n`. It is the
value of the one-letter word of length `n` (`LinearPMap.wordPMap`).

Its graph is described recursively, `(x, z) ∈ Γ(Aⁿ⁺¹)` exactly when `(x, y) ∈ Γ(Aⁿ)` and
`(y, z) ∈ Γ(A)` for some `y`. Hence a sequence `v` with `(v n, v (n + 1)) ∈ Γ(A)` for all `n` is the
orbit `v n = Aⁿ (v 0)`, and every vector lying in all the iterated domains has such an orbit.

## Main declarations

* `LinearPMap.iterate`: the partial linear map `Aⁿ`.
* `LinearPMap.domain_iterate`: its domain is `A.domainPow n`.
* `LinearPMap.wordPMap_replicate`: repeating one letter of a word gives the iterate of its operator.
* `LinearPMap.mem_graph_iterate_succ_iff`: the recursive description of its graph.
* `LinearPMap.mem_graph_iterate_of_forall_mem_graph` and
  `LinearPMap.iterate_apply_mem_graph`: orbits of `A` are the sequences of iterates.
* `LinearPMap.iterate_mono`: iterates of an extension extend the iterates.
-/

public section

noncomputable section

namespace LinearPMap

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- The `n`-th iterate `Aⁿ` of a partially defined linear map `A`, with domain the vectors to which
`A` may be applied `n` times in succession. -/
def iterate (A : E →ₗ.[R] E) (n : ℕ) : E →ₗ.[R] E :=
  wordPMap (fun _ : Unit ↦ A) (List.replicate n ())

/-- The domain of the `n`-th iterate is the iterated domain `D(Aⁿ)`. -/
@[simp]
theorem domain_iterate (A : E →ₗ.[R] E) (n : ℕ) : (A.iterate n).domain = A.domainPow n := by
  rw [iterate, domain_wordPMap, wordDomain_replicate]

/-- The domains of the iterates decrease. -/
theorem domain_iterate_succ_le (A : E →ₗ.[R] E) (n : ℕ) :
    (A.iterate (n + 1)).domain ≤ (A.iterate n).domain := by
  rw [domain_iterate, domain_iterate]
  exact A.domainPow_succ_le n

private theorem applyWord_replicate {I : Type*} (S : I → E →ₗ.[R] E) (i : I) (n : ℕ) (x : E) :
    applyWord S (List.replicate n i) x =
      applyWord (fun _ : Unit ↦ S i) (List.replicate n ()) x := by
  induction n with
  | zero => rw [List.replicate_zero, List.replicate_zero, applyWord_nil, applyWord_nil]
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, applyWord_cons, applyWord_cons, ih]

/-- Repeating one letter `n` times gives the `n`-th iterate of its operator. -/
@[simp]
theorem wordPMap_replicate {I : Type*} (S : I → E →ₗ.[R] E) (i : I) (n : ℕ) :
    wordPMap S (List.replicate n i) = (S i).iterate n := by
  refine eq_of_eq_graph (Submodule.ext fun ⟨x, y⟩ ↦ ?_)
  rw [iterate, ← exists_apply_eq_iff_mem_graph, ← exists_apply_eq_iff_mem_graph,
    ← applyWord_eq_some_iff, ← applyWord_eq_some_iff, applyWord_replicate]

/-- The zeroth iterate is the identity, defined everywhere. -/
@[simp]
theorem iterate_zero (A : E →ₗ.[R] E) :
    A.iterate 0 = (LinearMap.id : E →ₗ[R] E).toPMap ⊤ := by
  rw [iterate, List.replicate_zero, wordPMap_nil]

/-- The first iterate is the map itself, with its domain. -/
@[simp]
theorem iterate_one (A : E →ₗ.[R] E) : A.iterate 1 = A := by
  rw [iterate, List.replicate_one, wordPMap_singleton]

/-- The graph of an iterate records the successful evaluations of the one-letter word. -/
private theorem mem_graph_iterate_iff {A : E →ₗ.[R] E} {n : ℕ} {x y : E} :
    (x, y) ∈ (A.iterate n).graph ↔
      applyWord (fun _ : Unit ↦ A) (List.replicate n ()) x = some y := by
  rw [iterate, applyWord_eq_some_iff, exists_apply_eq_iff_mem_graph]

/-- The graph of the zeroth iterate is the diagonal. -/
theorem mem_graph_iterate_zero_iff {A : E →ₗ.[R] E} {x y : E} :
    (x, y) ∈ (A.iterate 0).graph ↔ x = y := by
  rw [mem_graph_iterate_iff, List.replicate_zero, applyWord_nil, Option.some.injEq]

/-- The graph of `Aⁿ⁺¹` is the composite of the graphs of `Aⁿ` and `A`. -/
theorem mem_graph_iterate_succ_iff {A : E →ₗ.[R] E} {n : ℕ} {x z : E} :
    (x, z) ∈ (A.iterate (n + 1)).graph ↔
      ∃ y, (x, y) ∈ (A.iterate n).graph ∧ (y, z) ∈ A.graph := by
  rw [mem_graph_iterate_iff, List.replicate_succ, applyWord_cons_eq_some_iff]
  exact exists_congr fun y ↦
    and_congr mem_graph_iterate_iff.symm A.exists_apply_eq_iff_mem_graph

/-- A sequence each of whose terms is the image under `A` of the preceding one is the sequence of
iterates of `A` at its initial term. -/
theorem mem_graph_iterate_of_forall_mem_graph {A : E →ₗ.[R] E} {v : ℕ → E}
    (hv : ∀ n, (v n, v (n + 1)) ∈ A.graph) (n : ℕ) : (v 0, v n) ∈ (A.iterate n).graph := by
  induction n with
  | zero => exact mem_graph_iterate_zero_iff.2 rfl
  | succ n ih => exact mem_graph_iterate_succ_iff.2 ⟨v n, ih, hv n⟩

/-- `A` maps `Aⁿ x` to `Aⁿ⁺¹ x`. -/
theorem iterate_apply_mem_graph {A : E →ₗ.[R] E} {n : ℕ} {x : E}
    (hx : x ∈ (A.iterate (n + 1)).domain) :
    (A.iterate n ⟨x, A.domain_iterate_succ_le n hx⟩, A.iterate (n + 1) ⟨x, hx⟩) ∈ A.graph := by
  obtain ⟨y, hy, hyz⟩ :=
    mem_graph_iterate_succ_iff.1 ((A.iterate (n + 1)).mem_graph ⟨x, hx⟩)
  have hyx : y = A.iterate n ⟨x, A.domain_iterate_succ_le n hx⟩ := (image_iff _).2 hy
  rwa [hyx] at hyz

/-- If `B` extends `A`, then every iterate of `B` extends the corresponding iterate of `A`. -/
theorem iterate_mono {A B : E →ₗ.[R] E} (h : A ≤ B) (n : ℕ) : A.iterate n ≤ B.iterate n := by
  refine le_of_le_graph ?_
  induction n with
  | zero =>
    rintro ⟨x, y⟩ hxy
    exact mem_graph_iterate_zero_iff.2 (mem_graph_iterate_zero_iff.1 hxy)
  | succ n ih =>
    rintro ⟨x, z⟩ hxz
    obtain ⟨y, hxy, hyz⟩ := mem_graph_iterate_succ_iff.1 hxz
    exact mem_graph_iterate_succ_iff.2 ⟨y, ih hxy, le_graph_of_le h hyz⟩

end LinearPMap
