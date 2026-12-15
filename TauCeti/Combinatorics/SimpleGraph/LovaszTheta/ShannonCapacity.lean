/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
public import TauCeti.Combinatorics.SimpleGraph.StrongProduct

import Mathlib.Analysis.Subadditive
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Sandwich
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.StrongProduct

/-!
# The Shannon capacity of a graph

The *Shannon capacity* `Θ(G)` of a simple graph `G` is the supremum over `k ≥ 1` of
`α(G^⊠k)^(1/k)`, where `G^⊠k = SimpleGraph.strongPow G k` is the `k`-th strong power and `α` is
the independence number. An independent set of `G^⊠k` is a code of length `k` that can be decoded
without error over a channel whose confusable letters are the edges of `G`, so `Θ(G)` is the
zero-error capacity of that channel (Shannon). On a finite vertex type the supremum is finite,
since `α(G^⊠k) ≤ nᵏ` for `n` vertices.

The index `k = 0` is excluded from the supremum: `G^⊠0` has one vertex, and the term
`α(G^⊠0)^(1/0)` is `1` in Lean, which would give `Θ = 1` on the empty vertex type.

## Main definitions

* `SimpleGraph.shannonCapacity G`: the Shannon capacity
  `⨆ k : ℕ, α(G^⊠(k + 1))^(1/(k + 1))`.

## Main statements

* `SimpleGraph.tendsto_shannonCapacity`: on a finite vertex type, `α(G^⊠k)^(1/k)` tends to
  `Θ(G)` as `k → ∞`.
* `SimpleGraph.indepNum_le_shannonCapacity_le_lovaszTheta`: Lovász's bound
  `α(G) ≤ Θ(G) ≤ ϑ(G)` on a finite vertex type, with the two halves
  `SimpleGraph.indepNum_le_shannonCapacity` and `SimpleGraph.shannonCapacity_le_lovaszTheta`.
* `SimpleGraph.shannonCapacity_of_isEmpty`, `SimpleGraph.shannonCapacity_bot`,
  `SimpleGraph.shannonCapacity_top`: `Θ = 0` on the empty vertex type, `Θ = n` for the edgeless
  graph on `n` vertices and `Θ = 1` for a complete graph on a nonempty vertex type.
* `SimpleGraph.indepNum_strongPow_cycleGraph_five_two`: `α(C₅ ⊠ C₅) = 5`.
* `SimpleGraph.shannonCapacity_cycleGraph_five`: Lovász's theorem `Θ(C₅) = √5`.

## References

* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979).
* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1.
* C. E. Shannon, *The zero error capacity of a noisy channel*, IRE Trans. Inform. Theory 2
  (1956).
-/

public section

open Filter Topology

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The **Shannon capacity** `Θ(G)` of a simple graph: the supremum over `k ≥ 1` of
`α(G^⊠k)^(1/k)`, written as `⨆ k : ℕ, α(G^⊠(k + 1))^(1/(k + 1))`. -/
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
  have hpos (k : ℕ) : (0 : ℝ) < (G.strongPow k).indepNum := by
    exact_mod_cast (G.strongPow k).indepNum_pos
  have hu : Submultiplicative fun k : ℕ => ((G.strongPow k).indepNum : ℝ)⁻¹ := fun m n => by
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos (hpos m) (hpos n))
      (by exact_mod_cast G.indepNum_mul_le_indepNum_strongPow_add m n)
  have hbdd (k : ℕ) : 0 ≤ ((G.strongPow k).indepNum : ℝ)⁻¹ := (inv_pos.2 (hpos k)).le
  have hinv (k : ℕ) : ((((G.strongPow k).indepNum : ℝ)⁻¹) ^ (k : ℝ)⁻¹)⁻¹ =
      ((G.strongPow k).indepNum : ℝ) ^ ((1 : ℝ) / k) := by
    rw [Real.inv_rpow (hpos k).le, inv_inv, one_div]
  have hlim := hu.tendsto_lim hbdd
  have hL : (Nat.card V : ℝ)⁻¹ ≤ hu.lim := by
    refine ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
    rw [← inv_inv ((((G.strongPow k).indepNum : ℝ)⁻¹) ^ (k : ℝ)⁻¹), hinv]
    exact inv_anti₀ (Real.rpow_pos_of_pos (hpos k) _)
      (G.indepNum_strongPow_rpow_le_natCard (by omega))
  have hL0 : 0 < hu.lim := (inv_pos.2 (by exact_mod_cast Nat.card_pos)).trans_le hL
  have ht := (hlim.inv₀ hL0.ne').congr hinv
  have hΘ : G.shannonCapacity = hu.lim⁻¹ := by
    refine le_antisymm (ciSup_le fun k => ?_) (le_of_tendsto ht (eventually_atTop.2
      ⟨1, fun k hk => G.indepNum_strongPow_rpow_le_shannonCapacity (by omega)⟩))
    have h := inv_anti₀ hL0 (hu.lim_le_rpow hbdd k.succ_ne_zero)
    rwa [hinv, Nat.cast_add_one] at h
  rwa [hΘ]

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

/-- The Shannon capacity is at most the Lovász theta function: `Θ(G) ≤ ϑ(G)`. -/
theorem shannonCapacity_le_lovaszTheta [Fintype V] : G.shannonCapacity ≤ G.lovaszTheta := by
  rw [shannonCapacity_def]
  refine ciSup_le fun k => ?_
  rw [one_div, ← Nat.cast_add_one, Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _)
    G.lovaszTheta_nonneg (by positivity), Real.rpow_natCast, ← lovaszTheta_strongPow]
  exact indepNum_le_lovaszTheta _

/-- **Lovász's bound.** On a finite vertex type, `α(G) ≤ Θ(G) ≤ ϑ(G)`. -/
theorem indepNum_le_shannonCapacity_le_lovaszTheta [Fintype V] :
    (G.indepNum : ℝ) ≤ G.shannonCapacity ∧ G.shannonCapacity ≤ G.lovaszTheta :=
  ⟨G.indepNum_le_shannonCapacity, G.shannonCapacity_le_lovaszTheta⟩

/-- The Shannon capacity of the edgeless graph on `n` vertices is `n`. -/
@[simp]
theorem shannonCapacity_bot : (⊥ : SimpleGraph V).shannonCapacity = Nat.card V := by
  rw [shannonCapacity_def]
  refine (iSup_congr fun k => ?_).trans ciSup_const
  rw [strongPow_bot, ← cliqueNum_compl, compl_bot, cliqueNum_top, Nat.card_fun, Nat.card_fin,
    Nat.cast_pow, one_div, ← Nat.cast_add_one,
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) k.succ_ne_zero]

/-- The Shannon capacity of the complete graph on a nonempty vertex type is `1`. -/
@[simp]
theorem shannonCapacity_top [Nonempty V] : (⊤ : SimpleGraph V).shannonCapacity = 1 := by
  rw [shannonCapacity_def]
  refine (iSup_congr fun k => ?_).trans ciSup_const
  -- The independent sets of a complete graph have at most one vertex.
  have hbdd : ∀ n ∈ {n | ∃ s, (⊥ : SimpleGraph (Fin (k + 1) → V)).IsNClique n s}, n ≤ 1 :=
    fun n ⟨s, h⟩ => (isNClique_bot_iff.1 h).1
  have hα : ((⊤ : SimpleGraph V).strongPow (k + 1)).indepNum = 1 := by
    rw [strongPow_top, ← cliqueNum_compl, compl_top]
    refine le_antisymm (csSup_le' hbdd) (le_csSup ⟨1, hbdd⟩ (Set.mem_ofPred.2 ?_))
    exact ⟨{Classical.arbitrary _}, isNClique_bot_iff.2 ⟨le_rfl, Finset.card_singleton _⟩⟩
  rw [hα, Nat.cast_one, Real.one_rpow]

/-- The independence number of the strong square of the pentagon is `5`. -/
theorem indepNum_strongPow_cycleGraph_five_two : ((cycleGraph 5).strongPow 2).indepNum = 5 := by
  -- The five words `(i, 2 i)` are independent, and `α(C₅ ⊠ C₅) ≤ ϑ(C₅)² = 5`.
  have hle : (((cycleGraph 5).strongPow 2).indepNum : ℝ) ≤ 5 := by
    have h := indepNum_le_lovaszTheta ((cycleGraph 5).strongPow 2)
    rwa [lovaszTheta_strongPow, lovaszTheta_cycleGraph_five, Real.sq_sqrt (by norm_num)] at h
  refine le_antisymm (by exact_mod_cast hle) ?_
  have hinj : Function.Injective fun i : Fin 5 => ![i, 2 * i] := fun i j h => by
    simpa using congrFun h 0
  have hind : ((cycleGraph 5).strongPow 2).IsIndepSet
      ↑(Finset.univ.image fun i : Fin 5 => ![i, 2 * i]) := by
    intro x hx y hy hxy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    revert i j
    decide
  simpa [Finset.card_image_of_injective _ hinj] using hind.card_le_indepNum

/-- **Lovász's theorem.** The Shannon capacity of the pentagon is `√5`. -/
theorem shannonCapacity_cycleGraph_five : (cycleGraph 5).shannonCapacity = √5 := by
  refine le_antisymm
    ((cycleGraph 5).shannonCapacity_le_lovaszTheta.trans_eq lovaszTheta_cycleGraph_five) ?_
  have h := (cycleGraph 5).indepNum_strongPow_rpow_le_shannonCapacity two_ne_zero
  rwa [indepNum_strongPow_cycleGraph_five_two, Nat.cast_ofNat, Nat.cast_two,
    ← Real.sqrt_eq_rpow] at h

end SimpleGraph
