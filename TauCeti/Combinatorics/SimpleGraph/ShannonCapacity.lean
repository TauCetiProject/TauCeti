/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.SimpleGraph.StrongProduct

import TauCeti.Analysis.Subadditive
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# The Shannon capacity of a graph

The *Shannon capacity* `Θ(G)` of a simple graph `G` is the supremum over `k ≥ 1` of
`α(G^⊠k)^(1/k)`, where `G^⊠k = SimpleGraph.strongPow G k` is the `k`-th strong power and `α` is
the independence number. On a finite vertex type, an independent set of `G^⊠k` is a code of
length `k` that can be decoded without error over a channel whose confusable letters are the edges
of `G`. For a memoryless channel with a finite nonempty input alphabet, the zero-error capacity in
bits per use is `log₂ Θ(G)` (Shannon). On a finite vertex type the supremum is finite, since
`α(G^⊠k) ≤ nᵏ` for `n` vertices.

On an infinite vertex type the value does not have this meaning. There `α(G^⊠k)` is `0` when the
independent sets of `G^⊠k` have no bound in size, by the convention of `SimpleGraph.indepNum`,
and the supremum in `ℝ` is `0` when the terms have no upper bound.

The index `k = 0` is excluded from the supremum: `G^⊠0` has one vertex, and the term
`α(G^⊠0)^(1/0)` is `1` in Lean, which would give `Θ = 1` on the empty vertex type.

## Main definitions

* `SimpleGraph.shannonCapacity G`: the Shannon capacity
  `⨆ k : ℕ, α(G^⊠(k + 1))^(1/(k + 1))`.

## Main statements

* `SimpleGraph.shannonCapacity_le`: a common upper bound of the terms `α(G^⊠k)^(1/k)` with
  `k ≥ 1` bounds `Θ(G)`.
* `SimpleGraph.tendsto_shannonCapacity`: on a finite vertex type, `α(G^⊠k)^(1/k)` tends to
  `Θ(G)` as `k → ∞`.
* `SimpleGraph.indepNum_le_shannonCapacity`: `α(G) ≤ Θ(G)` on a finite vertex type.
* `SimpleGraph.indepNum_strongPow_le_shannonCapacity_pow`: `α(G^⊠k) ≤ Θ(G)^k` for every `k` on a
  finite vertex type.
* `SimpleGraph.shannonCapacity_le_of_colorable_compl`: Shannon's bound `Θ(G) ≤ m` if the vertices
  of `G` are covered by `m` cliques.
* `SimpleGraph.shannonCapacity_eq_indepNum_of_colorable_compl`: `Θ(G) = α(G)` if the vertices of
  `G` are covered by `α(G)` cliques.
* `SimpleGraph.shannonCapacity_nonneg`, `SimpleGraph.one_le_shannonCapacity`,
  `SimpleGraph.shannonCapacity_le_natCard`: `0 ≤ Θ(G)`, and `1 ≤ Θ(G) ≤ n` on a nonempty finite
  vertex type with `n` vertices.
* `SimpleGraph.Iso.shannonCapacity_eq`: isomorphic graphs have the same Shannon capacity.
* `SimpleGraph.shannonCapacity_of_isEmpty`, `SimpleGraph.shannonCapacity_bot`,
  `SimpleGraph.shannonCapacity_top`: `Θ = 0` on the empty vertex type, `Θ = n` for the edgeless
  graph on `n` vertices and `Θ = 1` for a complete graph on a nonempty vertex type.

## References

* C. E. Shannon, *The zero error capacity of a noisy channel*, IRE Trans. Inform. Theory 2
  (1956).
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979).
-/

public section

open Filter Topology

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The **Shannon capacity** `Θ(G)` of a simple graph: the supremum over `k ≥ 1` of
`α(G^⊠k)^(1/k)`, written as `⨆ k : ℕ, α(G^⊠(k + 1))^(1/(k + 1))`.

This is the usual Shannon capacity on a finite vertex type. On an infinite vertex type a term is
`0` when the independent sets of `G^⊠k` have no bound in size, and the supremum is `0` when the
terms have no upper bound. -/
noncomputable def shannonCapacity : ℝ :=
  ⨆ k : ℕ, ((G.strongPow (k + 1)).indepNum : ℝ) ^ ((1 : ℝ) / (k + 1))

/-- The unfolding lemma of `SimpleGraph.shannonCapacity`. -/
theorem shannonCapacity_def : G.shannonCapacity =
    ⨆ k : ℕ, ((G.strongPow (k + 1)).indepNum : ℝ) ^ ((1 : ℝ) / (k + 1)) := by
  rw [shannonCapacity]

/-- For `k ≥ 1`, the term `α(G^⊠k)^(1/k)` is at most the number of vertices. -/
theorem indepNum_strongPow_rpow_le_natCard [Finite V] {k : ℕ} (hk : k ≠ 0) :
    ((G.strongPow k).indepNum : ℝ) ^ ((1 : ℝ) / k) ≤ Nat.card V := by
  rw [one_div, Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by positivity), Real.rpow_natCast]
  exact_mod_cast G.indepNum_strongPow_le_natCard_pow k

/-- For `k ≥ 1`, the term `α(G^⊠k)^(1/k)` is at most the Shannon capacity. -/
theorem indepNum_strongPow_rpow_le_shannonCapacity [Finite V] {k : ℕ} (hk : k ≠ 0) :
    ((G.strongPow k).indepNum : ℝ) ^ ((1 : ℝ) / k) ≤ G.shannonCapacity := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  rw [Nat.cast_add_one, shannonCapacity_def]
  refine le_ciSup (f := fun k : ℕ => ((G.strongPow (k + 1)).indepNum : ℝ) ^ ((1 : ℝ) / (k + 1)))
    ⟨Nat.card V, ?_⟩ k
  rintro - ⟨j, rfl⟩
  simpa only [Nat.cast_add_one] using G.indepNum_strongPow_rpow_le_natCard j.succ_ne_zero

/-- If `b` bounds each term `α(G^⊠k)^(1/k)` with `k ≥ 1`, then `b` bounds the Shannon
capacity. -/
theorem shannonCapacity_le {b : ℝ}
    (h : ∀ k : ℕ, k ≠ 0 → ((G.strongPow k).indepNum : ℝ) ^ ((1 : ℝ) / k) ≤ b) :
    G.shannonCapacity ≤ b := by
  rw [shannonCapacity_def]
  exact ciSup_le fun k => by simpa only [Nat.cast_add_one] using h (k + 1) k.succ_ne_zero

variable {G} in
/-- If the vertices of `G` are covered by `m` cliques, then `α(G^⊠k) ≤ m ^ k`. -/
theorem indepNum_strongPow_le_pow_of_colorable_compl {m : ℕ} (h : Gᶜ.Colorable m) (k : ℕ) :
    (G.strongPow k).indepNum ≤ m ^ k := by
  obtain ⟨C⟩ := h
  -- Colouring a word letter by letter is a colouring of the complement of `G^⊠k`.
  have hC : (G.strongPow k)ᶜ.Coloring (Fin k → Fin m) :=
    Coloring.mk (fun x i ↦ C (x i)) fun {x y} hxy hC ↦ by
      rw [compl_adj, strongPow_adj, not_and] at hxy
      refine hxy.2 hxy.1 fun i ↦ ?_
      by_contra! hi
      exact C.valid ((compl_adj _ _ _).2 hi) (congrFun hC i)
  rw [← cliqueNum_compl, ← Nat.lt_succ_iff]
  exact (hC.colorable.cliqueFree (by simp)).cliqueNum_lt

variable {G} in
/-- If the vertices of `G` are covered by `m` cliques, then the term `α(G^⊠k)^(1/k)` with `k ≥ 1`
is at most `m`. -/
theorem indepNum_strongPow_rpow_le_of_colorable_compl {m : ℕ} (h : Gᶜ.Colorable m) {k : ℕ}
    (hk : k ≠ 0) : ((G.strongPow k).indepNum : ℝ) ^ ((1 : ℝ) / k) ≤ m := by
  rw [one_div, Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by positivity), Real.rpow_natCast]
  exact_mod_cast indepNum_strongPow_le_pow_of_colorable_compl h k

variable {G} in
/-- **Shannon's clique cover bound.** If the vertices of `G` are covered by `m` cliques, then
`Θ(G) ≤ m`. -/
theorem shannonCapacity_le_of_colorable_compl {m : ℕ} (h : Gᶜ.Colorable m) :
    G.shannonCapacity ≤ m :=
  G.shannonCapacity_le fun _ hk ↦ indepNum_strongPow_rpow_le_of_colorable_compl h hk

/-- The Shannon capacity is nonnegative. -/
theorem shannonCapacity_nonneg : 0 ≤ G.shannonCapacity := by
  rw [shannonCapacity_def]
  exact Real.iSup_nonneg fun _ => by positivity

/-- The Shannon capacity of a graph on `n` vertices is at most `n`. -/
theorem shannonCapacity_le_natCard [Finite V] : G.shannonCapacity ≤ Nat.card V :=
  G.shannonCapacity_le fun _ hk => G.indepNum_strongPow_rpow_le_natCard hk

variable {G} in
/-- The Shannon capacity is invariant under graph isomorphism. -/
theorem Iso.shannonCapacity_eq {W : Type*} {G' : SimpleGraph W} (e : G ≃g G') :
    G.shannonCapacity = G'.shannonCapacity := by
  simp only [shannonCapacity_def, indepNum_congr (e.strongPowCongr _)]

/-- On the empty vertex type every term `α(G^⊠k)^(1/k)` with `k ≥ 1` is `0`. -/
private theorem indepNum_strongPow_rpow_of_isEmpty [IsEmpty V] {k : ℕ} (hk : k ≠ 0) :
    ((G.strongPow k).indepNum : ℝ) ^ ((1 : ℝ) / k) = 0 := by
  have hα : (G.strongPow k).indepNum = 0 := by
    simpa [hk] using G.indepNum_strongPow_le_natCard_pow k
  rw [hα, Nat.cast_zero, Real.zero_rpow (by positivity)]

/-- The Shannon capacity of a graph on the empty vertex type is `0`. -/
@[simp]
theorem shannonCapacity_of_isEmpty [IsEmpty V] : G.shannonCapacity = 0 := by
  rw [shannonCapacity_def]
  refine (iSup_congr fun k => ?_).trans ciSup_const
  simpa only [Nat.cast_add_one] using G.indepNum_strongPow_rpow_of_isEmpty k.succ_ne_zero

private theorem tendsto_shannonCapacity_of_isEmpty [IsEmpty V] :
    Tendsto (fun k : ℕ => ((G.strongPow k).indepNum : ℝ) ^ ((1 : ℝ) / k)) atTop
      (𝓝 G.shannonCapacity) := by
  rw [shannonCapacity_of_isEmpty]
  exact tendsto_const_nhds.congr' (eventually_atTop.2
    ⟨1, fun k hk => (G.indepNum_strongPow_rpow_of_isEmpty (by omega)).symm⟩)

/-- On a finite nonempty vertex type, `α(G^⊠k)^(1/k)` tends to `Θ(G)` as `k → ∞`. -/
private theorem tendsto_shannonCapacity_of_nonempty [Finite V] [Nonempty V] :
    Tendsto (fun k : ℕ => ((G.strongPow k).indepNum : ℝ) ^ ((1 : ℝ) / k)) atTop
      (𝓝 G.shannonCapacity) := by
  -- Fekete's lemma for the supermultiplicative sequence `α(G^⊠k)`, bounded by `nᵏ`.
  have hlim := (TauCeti.iSup_pos_and_tendsto_rpow_inv_of_supermultiplicative
    (q := fun k : ℕ => ((G.strongPow k).indepNum : ℝ))
    (fun k => by exact_mod_cast (G.strongPow k).indepNum_pos)
    (fun m n => by exact_mod_cast G.indepNum_mul_le_indepNum_strongPow_add m n)
    (C := Nat.card V) fun k => by exact_mod_cast G.indepNum_strongPow_le_natCard_pow k).2
  rw [shannonCapacity_def]
  simpa only [Nat.cast_add_one, one_div] using hlim

/-- **The Shannon capacity is a limit.** On a finite vertex type, `α(G^⊠k)^(1/k)` tends to the
Shannon capacity `Θ(G)` as `k → ∞`. -/
theorem tendsto_shannonCapacity [Finite V] :
    Tendsto (fun k : ℕ => ((G.strongPow k).indepNum : ℝ) ^ ((1 : ℝ) / k)) atTop
      (𝓝 G.shannonCapacity) := by
  cases isEmpty_or_nonempty V
  · exact G.tendsto_shannonCapacity_of_isEmpty
  · exact G.tendsto_shannonCapacity_of_nonempty

/-- On a finite vertex type, the independence number is at most the Shannon capacity:
`α(G) ≤ Θ(G)`. -/
theorem indepNum_le_shannonCapacity [Finite V] : (G.indepNum : ℝ) ≤ G.shannonCapacity := by
  have h := G.indepNum_strongPow_rpow_le_shannonCapacity one_ne_zero
  rwa [indepNum_congr G.strongPowOneIso, Nat.cast_one, div_one, Real.rpow_one] at h

/-- On a finite vertex type, `α(G^⊠k) ≤ Θ(G)^k` for every `k`, including `k = 0`. -/
theorem indepNum_strongPow_le_shannonCapacity_pow [Finite V] (k : ℕ) :
    ((G.strongPow k).indepNum : ℝ) ≤ G.shannonCapacity ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [pow_zero]
    exact_mod_cast (G.indepNum_strongPow_le_natCard_pow 0).trans_eq (pow_zero _)
  have h := pow_le_pow_left₀ (by positivity) (G.indepNum_strongPow_rpow_le_shannonCapacity hk) k
  rwa [one_div, Real.rpow_inv_natCast_pow (by positivity) hk] at h

variable {G} in
/-- If the vertices of `G` are covered by `α(G)` cliques, then `Θ(G) = α(G)`. -/
theorem shannonCapacity_eq_indepNum_of_colorable_compl (h : Gᶜ.Colorable G.indepNum) :
    G.shannonCapacity = G.indepNum := by
  refine (shannonCapacity_le_of_colorable_compl h).antisymm ?_
  -- The clique cover bounds the supremum, so its first term `α(G)` is at most `Θ(G)`.
  rw [shannonCapacity_def]
  refine le_of_eq_of_le ?_ (le_ciSup
    (f := fun k : ℕ ↦ ((G.strongPow (k + 1)).indepNum : ℝ) ^ ((1 : ℝ) / (k + 1)))
    ⟨G.indepNum, ?_⟩ 0)
  · simp [indepNum_congr G.strongPowOneIso]
  · rintro - ⟨j, rfl⟩
    simpa only [Nat.cast_add_one] using
      indepNum_strongPow_rpow_le_of_colorable_compl h j.succ_ne_zero

/-- A graph on a nonempty finite vertex type has Shannon capacity at least `1`. -/
theorem one_le_shannonCapacity [Finite V] [Nonempty V] : 1 ≤ G.shannonCapacity :=
  le_trans (by exact_mod_cast G.indepNum_pos) G.indepNum_le_shannonCapacity

/-- The Shannon capacity of the edgeless graph on `n` vertices is `n`. -/
@[simp]
theorem shannonCapacity_bot : (⊥ : SimpleGraph V).shannonCapacity = Nat.card V := by
  rw [shannonCapacity_def]
  refine (iSup_congr fun k => ?_).trans ciSup_const
  rw [strongPow_bot, ← cliqueNum_compl]
  simpa [Nat.card_fun, one_div] using
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg (Nat.card V)) k.succ_ne_zero

/-- The Shannon capacity of the complete graph on a nonempty vertex type is `1`. -/
@[simp]
theorem shannonCapacity_top [Nonempty V] : (⊤ : SimpleGraph V).shannonCapacity = 1 := by
  rw [shannonCapacity_def]
  refine (iSup_congr fun k => ?_).trans ciSup_const
  rw [strongPow_top, indepNum_top, Nat.cast_one, Real.one_rpow]

end SimpleGraph
