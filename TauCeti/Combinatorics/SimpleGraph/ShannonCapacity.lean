/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import TauCeti.Combinatorics.SimpleGraph.StrongProduct

import TauCeti.Analysis.Subadditive
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# The Shannon capacity of a graph

If the vertices of a finite simple graph `G` are the letters of a channel and adjacency means that
two letters can be confused, then the independent sets of the strong power `G^⊠k` are the codes of
length `k` that can be decoded without error, and `α(G^⊠k)` is the size of the largest one. The
Shannon capacity `Θ(G)` measures the best rate of such codes: it is the supremum of
`α(G^⊠k)^(1/k)` over the lengths `k ≥ 1`.

Concatenation of codes makes `k ↦ α(G^⊠k)` supermultiplicative
(`SimpleGraph.indepNum_mul_le_indepNum_strongPow_add`), and `α(G^⊠k) ≤ nᵏ` on `n` vertices, so by
Fekete's lemma the roots `α(G^⊠k)^(1/k)` converge, and their limit is `Θ(G)`. The supremum is
taken over `k ≥ 1` only: the strong power `G^⊠0` has one vertex, and the term `1 ^ (1/0) = 1` it
would contribute exceeds the capacity `0` of the graph on the empty vertex type.

## Main definitions

* `SimpleGraph.shannonCapacity G`: the Shannon capacity `Θ(G)`, the supremum over `k ≥ 1` of
  `α(G^⊠k)^(1/k)`.

## Main results

* `SimpleGraph.tendsto_shannonCapacity`: `α(G^⊠k)^(1/k) → Θ(G)` as `k → ∞`.
* `SimpleGraph.indepNum_strongPow_rpow_inv_le_shannonCapacity`,
  `SimpleGraph.shannonCapacity_le`: `Θ(G)` is the least upper bound of the terms
  `α(G^⊠k)^(1/k)` with `k ≥ 1`.
* `SimpleGraph.indepNum_strongPow_le_shannonCapacity_pow`: `α(G^⊠k) ≤ Θ(G)^k` for every `k`.
* `SimpleGraph.indepNum_le_shannonCapacity`: `α(G) ≤ Θ(G)`.
* `SimpleGraph.shannonCapacity_le_natCard`: `Θ(G) ≤ n` on `n` vertices.
* `SimpleGraph.Iso.shannonCapacity_eq`: isomorphic graphs have the same Shannon capacity.
* `SimpleGraph.shannonCapacity_bot`, `SimpleGraph.shannonCapacity_top`: the edgeless graph on `n`
  vertices has capacity `n`, and a nonempty complete graph has capacity `1`.

## References

* C. E. Shannon, *The zero error capacity of a noisy channel*, IRE Trans. Inform. Theory 2
  (1956), 8–19.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979), 1–7.
-/

public section

open Filter
open scoped Topology

namespace SimpleGraph

variable {V : Type*}

/-- The **Shannon capacity** `Θ(G)` of a graph: the supremum over the lengths `k ≥ 1` of
`α(G^⊠k)^(1/k)`, where `α(G^⊠k)` is the independence number of the strong power
`SimpleGraph.strongPow G k`. It is meaningful for a finite vertex type, where the supremum is
bounded and is also the limit of `α(G^⊠k)^(1/k)` (`SimpleGraph.tendsto_shannonCapacity`). -/
noncomputable def shannonCapacity (G : SimpleGraph V) : ℝ :=
  ⨆ k : ℕ, ((G.strongPow (k + 1)).indepNum : ℝ) ^ ((k + 1 : ℕ) : ℝ)⁻¹

variable {G : SimpleGraph V}

/-- The Shannon capacity is invariant under graph isomorphism. -/
theorem Iso.shannonCapacity_eq {W : Type*} {G' : SimpleGraph W} (e : G ≃g G') :
    G.shannonCapacity = G'.shannonCapacity := by
  simp only [shannonCapacity, indepNum_congr (e.strongPowCongr _)]

/-- The Shannon capacity is nonnegative. -/
theorem shannonCapacity_nonneg : 0 ≤ G.shannonCapacity :=
  Real.iSup_nonneg fun _ => by positivity

/-- The Shannon capacity is at most any common upper bound of the terms `α(G^⊠k)^(1/k)` with
`k ≥ 1`. -/
theorem shannonCapacity_le {c : ℝ}
    (h : ∀ k ≠ 0, ((G.strongPow k).indepNum : ℝ) ^ (k : ℝ)⁻¹ ≤ c) : G.shannonCapacity ≤ c :=
  ciSup_le fun k => h (k + 1) k.succ_ne_zero

/-- On a finite vertex type, every term `α(G^⊠k)^(1/k)` with `k ≥ 1` is at most the number of
vertices. -/
private theorem indepNum_strongPow_rpow_inv_le_natCard [Finite V] {k : ℕ} (hk : k ≠ 0) :
    ((G.strongPow k).indepNum : ℝ) ^ (k : ℝ)⁻¹ ≤ Nat.card V := by
  have h : ((G.strongPow k).indepNum : ℝ) ≤ (Nat.card V : ℝ) ^ k := by
    exact_mod_cast G.indepNum_strongPow_le_natCard_pow k
  exact (Real.rpow_le_rpow (by positivity) h (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast (by positivity) hk)

/-- On a finite vertex type, `Θ(G)` is at least every term `α(G^⊠k)^(1/k)` with `k ≥ 1`. -/
theorem indepNum_strongPow_rpow_inv_le_shannonCapacity [Finite V] {k : ℕ} (hk : k ≠ 0) :
    ((G.strongPow k).indepNum : ℝ) ^ (k : ℝ)⁻¹ ≤ G.shannonCapacity := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  refine le_ciSup (f := fun k : ℕ => ((G.strongPow (k + 1)).indepNum : ℝ) ^ ((k + 1 : ℕ) : ℝ)⁻¹)
    ⟨Nat.card V, ?_⟩ k
  rintro _ ⟨m, rfl⟩
  exact indepNum_strongPow_rpow_inv_le_natCard m.succ_ne_zero

/-- On a finite vertex type, `α(G^⊠k) ≤ Θ(G)^k` for every `k`, including `k = 0`. -/
theorem indepNum_strongPow_le_shannonCapacity_pow [Finite V] (k : ℕ) :
    ((G.strongPow k).indepNum : ℝ) ≤ G.shannonCapacity ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [pow_zero, strongPow_zero, ← cliqueNum_compl, compl_bot, cliqueNum_top]
    simp
  have h := pow_le_pow_left₀ (by positivity)
    (indepNum_strongPow_rpow_inv_le_shannonCapacity (G := G) hk) k
  rwa [Real.rpow_inv_natCast_pow (by positivity) hk] at h

/-- On a finite vertex type, the independence number is at most the Shannon capacity:
`α(G) ≤ Θ(G)`. -/
theorem indepNum_le_shannonCapacity [Finite V] : (G.indepNum : ℝ) ≤ G.shannonCapacity := by
  have h := indepNum_strongPow_le_shannonCapacity_pow (G := G) 1
  rwa [indepNum_congr G.strongPowOneIso, pow_one] at h

/-- A nonempty finite graph has Shannon capacity at least `1`. -/
theorem one_le_shannonCapacity [Finite V] [Nonempty V] : 1 ≤ G.shannonCapacity :=
  le_trans (by exact_mod_cast G.indepNum_pos) (indepNum_le_shannonCapacity (G := G))

/-- The Shannon capacity of a graph on `n` vertices is at most `n`. -/
theorem shannonCapacity_le_natCard [Finite V] : G.shannonCapacity ≤ Nat.card V :=
  shannonCapacity_le fun _ hk => indepNum_strongPow_rpow_inv_le_natCard hk

/-- The graph on the empty vertex type has Shannon capacity `0`. -/
@[simp]
theorem shannonCapacity_of_isEmpty [IsEmpty V] : G.shannonCapacity = 0 :=
  shannonCapacity_nonneg.antisymm' ((shannonCapacity_le_natCard (G := G)).trans_eq (by simp))

/-- **The Shannon capacity is a limit.** On a finite vertex type, `α(G^⊠k)^(1/k) → Θ(G)` as
`k → ∞`. -/
theorem tendsto_shannonCapacity [Finite V] :
    Tendsto (fun k : ℕ => ((G.strongPow k).indepNum : ℝ) ^ (k : ℝ)⁻¹) atTop
      (𝓝 G.shannonCapacity) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · -- Every term with `k ≥ 1` is `0`, as is the capacity.
    rw [shannonCapacity_of_isEmpty]
    refine tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun k hk => ?_)
    have : IsEmpty (Fin k → V) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      infer_instance
    dsimp only
    rw [indepNum_of_isEmpty, Nat.cast_zero, Real.zero_rpow (by simpa using hk)]
  -- Fekete's lemma for the positive supermultiplicative sequence `α(G^⊠k) ≤ nᵏ`.
  refine (TauCeti.iSup_pos_and_tendsto_rpow_inv_of_supermultiplicative
    (q := fun k => ((G.strongPow k).indepNum : ℝ)) (C := Nat.card V)
    (fun k => by exact_mod_cast (G.strongPow k).indepNum_pos)
    (fun a b => by exact_mod_cast G.indepNum_mul_le_indepNum_strongPow_add a b)
    fun k => by exact_mod_cast G.indepNum_strongPow_le_natCard_pow k).2

/-- The edgeless graph on `n` vertices has Shannon capacity `n`: every word of every length is a
code word. On an infinite vertex type both sides are `0`. -/
@[simp]
theorem shannonCapacity_bot : (⊥ : SimpleGraph V).shannonCapacity = Nat.card V := by
  have h (k : ℕ) (hk : k ≠ 0) :
      (((⊥ : SimpleGraph V).strongPow k).indepNum : ℝ) ^ (k : ℝ)⁻¹ = Nat.card V := by
    rw [strongPow_bot, ← cliqueNum_compl, compl_bot, cliqueNum_top, Nat.card_fun, Nat.card_fin,
      Nat.cast_pow]
    exact Real.pow_rpow_inv_natCast (by positivity) hk
  rw [shannonCapacity, iSup_congr fun k => h (k + 1) k.succ_ne_zero, ciSup_const]

/-- A nonempty complete graph has Shannon capacity `1`: any two distinct words can be confused. -/
@[simp]
theorem shannonCapacity_top [Finite V] [Nonempty V] : (⊤ : SimpleGraph V).shannonCapacity = 1 := by
  refine (shannonCapacity_le fun k _ => ?_).antisymm one_le_shannonCapacity
  rw [strongPow_top, ← cliqueNum_compl, compl_top, cliqueNum_bot]
  simp

end SimpleGraph
