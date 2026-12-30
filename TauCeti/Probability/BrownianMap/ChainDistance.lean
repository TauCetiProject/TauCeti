/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CodedTree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Topology.ContinuousMap.Compact
import TauCeti.Topology.MetricSpace.Pseudo.TriangleBound

/-!
# The arc cost of labels and the chain distance of the Brownian map

Let `g, z : C(I, ℝ)` be continuous functions on `I = [0, 1]`: `g` is a contour function coding the
tree `T_g`, and `z` assigns labels to the times. Gluing `0` to `1` turns `I` into a circle, and two
times `s, t` cut it into two arcs: `[s ∧ t, s ∨ t]` and the arc `[s ∨ t, 1] ∪ [0, s ∧ t]` through
the root. Write `m_z(s, t)` for the minimum of `z` between `s` and `t` (`TauCeti.codingMin`). The
*arc cost*

`A_z(s, t) = z s + z t - 2 max (m_z(s, t), min (m_z(0, s ∧ t), m_z(s ∨ t, 1)))`

(`TauCeti.arcCost`) pays the sum of the labels at the two ends minus twice the lowest label met on
the better of the two arcs; `TauCeti.arcMin` is that lowest label. The arc cost lies between
`|z s - z t|` and the tree pseudometric `d_z(s, t)` coded by `z`, which uses the first arc only.

A *chain* from `s` to `t` is a finite sequence of paid segments `(u₀, v₀), …, (u_k, v_k)` with
`u₀ = s` and `v_k = t`, where each join from `v_i` to `u_{i + 1}` is free but must stay at one
vertex of `T_g`: `d_g(v_i, u_{i + 1}) = 0`. Its cost is `∑ i, A_z(u_i, v_i)`. The *chain distance*
`D*_{g, z}(s, t)` (`TauCeti.chainDist`) is the infimum of the costs of all chains from `s` to `t`.
It is the greatest function satisfying the triangle inequality which is bounded by `A_z` and
vanishes on pairs of times coding the same vertex of `T_g`; in particular it is a pseudometric,
and it is continuous in the two times. For the Brownian snake `(e, Z)`, where `Z` is constant on
the fibres of `d_e`, the pseudometric `D*_{e, Z}` is the distance of the Brownian map.

## Main definitions

* `TauCeti.arcMin z s t`: the larger of the minima of `z` on the two arcs joining `s` and `t`.
* `TauCeti.arcCost z s t`: the arc cost `A_z(s, t) = z s + z t - 2 arcMin z s t`.
* `TauCeti.chainCosts g z s t k`: the costs of the chains from `s` to `t` with `k + 1` paid
  segments.
* `TauCeti.chainDist g z s t`: the chain distance `D*_{g, z}(s, t)`.
* `TauCeti.chainDistMap g z`: the chain distance as a continuous function of the two times.

## Main statements

* `TauCeti.abs_sub_le_arcCost`, `TauCeti.arcCost_le_codingDist`:
  `|z s - z t| ≤ A_z(s, t) ≤ d_z(s, t)`.
* `Continuous.arcCost`: `A_z(s, t)` is jointly continuous in `z`, `s` and `t`.
* `TauCeti.arcCost_smul`, `TauCeti.arcCost_add_const`, `TauCeti.abs_arcCost_sub_arcCost_le`:
  `A_{a z} = a A_z` for `a ≥ 0`, `A_{z + c} = A_z` for a constant `c`, and
  `|A_z(s, t) - A_{z'}(s, t)| ≤ 4 ‖z - z'‖`.
* `TauCeti.arcCost_eq_sub_of_forall_le`: `A_z(s, t) = z s - z t` when `z` is smallest at `t`
  between `s` and `t`.
* `TauCeti.mem_chainCosts_zero`, `TauCeti.mem_chainCosts_succ`: a chain is a single paid segment,
  or a paid segment followed by a free join and a shorter chain.
* `TauCeti.le_chainDist_iff`, `TauCeti.chainDist_lt_iff`: `D*_{g, z}(s, t)` is the infimum of
  the chain costs.
* `TauCeti.isCompact_chainCosts`, `TauCeti.exists_isLeast_chainCosts`: the costs of the chains
  with a fixed number of segments form a compact set, so some such chain has the least cost.
* `TauCeti.isClosed_setOf_exists_mem_chainCosts_le`: for a fixed number of segments, the set of
  `(g, z, s, t)` for which some chain from `s` to `t` costs at most `r` is closed. This is the step
  towards the measurability of `D*_{g, z}` in `g` and `z`, in
  `TauCeti.Probability.BrownianMap.Measurable`.
* `TauCeti.isGreatest_chainDist`: `D*_{g, z}` is the greatest function `B` with
  `B s u ≤ B s t + B t u`, `B ≤ A_z` and `B s t = 0` whenever `d_g(s, t) = 0`. In particular
  `D*_{g, z}` is a pseudometric (`TauCeti.chainDist_self`, `TauCeti.chainDist_comm`,
  `TauCeti.chainDist_triangle`).
* `TauCeti.chainDist_smul`, `TauCeti.chainDist_add_const`: `D*_{g, a z} = a D*_{g, z}` for
  `a ≥ 0`, and `D*_{g, z + c} = D*_{g, z}` for a constant `c`.
* `TauCeti.continuous_chainDist`, `Continuous.chainDist`: `D*_{g, z}` is continuous in the two
  times, as is every function satisfying the triangle inequality and bounded by the continuous
  function `A_z` (`TauCeti.continuous_uncurry_of_triangle_of_le`).
* `TauCeti.abs_sub_le_chainDist`, `TauCeti.chainDist_eq_sub_of_forall_le`: if `z` is constant on
  the fibres of `d_g`, then `|z s - z t| ≤ D*_{g, z}(s, t)`, with `D*_{g, z}(s, t) = z s - z t`
  when `z` is smallest at `t` between `s` and `t`.

## References

* J.-F. Le Gall, Uniqueness and universality of the Brownian map, *Annals of Probability* 41
  (2013), 2880-2960, arXiv:1105.4842v2, §2.4, where the distances `D°` (here `A_Z`) and `D*`
  of the Brownian map are introduced.
* J.-F. Le Gall, The topological structure of scaling limits of large planar maps, *Inventiones
  Mathematicae* 169 (2007), 621-670, arXiv:math/0607567v2, for `D*` as the largest pseudometric
  below `D°` which vanishes on pairs of times coding the same vertex of the tree.
-/

public noncomputable section

open Set unitInterval

namespace TauCeti

/-! ### The arc cost -/

/-- The larger of the minima of `z` on the two arcs of the circle `I / (0 ∼ 1)` joining `s` and `t`:
the arc `[s ∧ t, s ∨ t]` and the arc `[s ∨ t, 1] ∪ [0, s ∧ t]` through the root. -/
def arcMin (z : C(I, ℝ)) (s t : I) : ℝ :=
  max (codingMin z s t) (min (codingMin z 0 (min s t)) (codingMin z (max s t) 1))

/-- The defining formula of `arcMin`. -/
theorem arcMin_def (z : C(I, ℝ)) (s t : I) :
    arcMin z s t =
      max (codingMin z s t) (min (codingMin z 0 (min s t)) (codingMin z (max s t) 1)) :=
  (rfl)

/-- The arc cost `A_z(s, t) = z s + z t - 2 max (m_z(s, t), min (m_z(0, s ∧ t), m_z(s ∨ t, 1)))`:
travelling from `s` to `t` along an arc of the circle `I / (0 ∼ 1)` costs the sum of the labels at
the two ends minus twice the lowest label on the way, and `A_z(s, t)` is the cost along the better
of the two arcs. -/
def arcCost (z : C(I, ℝ)) (s t : I) : ℝ :=
  z s + z t - 2 * arcMin z s t

/-- The defining formula of `arcCost`. -/
theorem arcCost_def (z : C(I, ℝ)) (s t : I) : arcCost z s t = z s + z t - 2 * arcMin z s t :=
  (rfl)

/-- The minimum of `z` on the arc `[s ∧ t, s ∨ t]` is at most `arcMin z s t`. -/
theorem codingMin_le_arcMin (z : C(I, ℝ)) (s t : I) : codingMin z s t ≤ arcMin z s t :=
  le_max_left _ _

/-- `arcMin z s t` does not depend on the order of `s` and `t`. -/
theorem arcMin_comm (z : C(I, ℝ)) (s t : I) : arcMin z s t = arcMin z t s := by
  rw [arcMin_def, arcMin_def, codingMin_comm z s t, min_comm s t, max_comm s t]

/-- Both arcs contain `s`, so `arcMin z s t ≤ z s`. -/
theorem arcMin_le_left (z : C(I, ℝ)) (s t : I) : arcMin z s t ≤ z s := by
  refine max_le (codingMin_le z left_mem_uIcc) ?_
  rcases le_total s t with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (codingMin_le z right_mem_uIcc)
  · rw [max_eq_left h]
    exact (min_le_right _ _).trans (codingMin_le z left_mem_uIcc)

/-- Both arcs contain `t`, so `arcMin z s t ≤ z t`. -/
theorem arcMin_le_right (z : C(I, ℝ)) (s t : I) : arcMin z s t ≤ z t :=
  arcMin_comm z s t ▸ arcMin_le_left z t s

@[simp]
theorem arcMin_self (z : C(I, ℝ)) (s : I) : arcMin z s s = z s :=
  le_antisymm (arcMin_le_left z s s) (codingMin_self z s ▸ codingMin_le_arcMin z s s)

/-- If `z` is smallest at `t` between `s` and `t`, then `arcMin z s t = z t`. -/
theorem arcMin_eq_of_forall_le {z : C(I, ℝ)} {s t : I} (ht : ∀ r ∈ uIcc s t, z t ≤ z r) :
    arcMin z s t = z t := by
  refine le_antisymm (arcMin_le_right z s t) ?_
  rw [← (isMinOn_iff.2 ht).codingMin_eq (right_mem_uIcc : t ∈ uIcc s t)]
  exact codingMin_le_arcMin z s t

/-- `arcMin (a • z) = a * arcMin z` for `a ≥ 0`. -/
theorem arcMin_smul {a : ℝ} (ha : 0 ≤ a) (z : C(I, ℝ)) (s t : I) :
    arcMin (a • z) s t = a * arcMin z s t := by
  rw [arcMin_def, arcMin_def, codingMin_smul ha, codingMin_smul ha, codingMin_smul ha,
    mul_max_of_nonneg _ _ ha, mul_min_of_nonneg _ _ ha]

/-- Adding a constant `c` to the labels adds `c` to `arcMin`. -/
@[simp]
theorem arcMin_add_const (z : C(I, ℝ)) (c : ℝ) (s t : I) :
    arcMin (z + ContinuousMap.const I c) s t = arcMin z s t + c := by
  simp only [arcMin_def, codingMin_add_const, min_add_add_right, max_add_add_right]

/-- `|arcMin z s t - arcMin z' s t| ≤ ‖z - z'‖`. -/
theorem abs_arcMin_sub_arcMin_le (z z' : C(I, ℝ)) (s t : I) :
    |arcMin z s t - arcMin z' s t| ≤ ‖z - z'‖ := by
  rw [arcMin_def, arcMin_def]
  refine (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (abs_codingMin_sub_codingMin_le z z' s t) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (abs_codingMin_sub_codingMin_le z z' _ _) (abs_codingMin_sub_codingMin_le z z' _ _))

/-- `arcMin z s t` is jointly continuous in the labels `z` and the two times `s` and `t`. -/
@[fun_prop]
theorem _root_.Continuous.arcMin {X : Type*} [TopologicalSpace X] {f : X → C(I, ℝ)}
    {s t : X → I} (hf : Continuous f) (hs : Continuous s) (ht : Continuous t) :
    Continuous fun x ↦ TauCeti.arcMin (f x) (s x) (t x) := by
  simp only [arcMin_def]
  fun_prop

/-- `A_z(s, t)` does not depend on the order of `s` and `t`. -/
theorem arcCost_comm (z : C(I, ℝ)) (s t : I) : arcCost z s t = arcCost z t s := by
  rw [arcCost_def, arcCost_def, arcMin_comm, add_comm (z s)]

@[simp]
theorem arcCost_self (z : C(I, ℝ)) (s : I) : arcCost z s s = 0 := by
  rw [arcCost_def, arcMin_self]
  ring

/-- The arc cost is at least the difference of the labels: `|z s - z t| ≤ A_z(s, t)`. -/
theorem abs_sub_le_arcCost (z : C(I, ℝ)) (s t : I) : |z s - z t| ≤ arcCost z s t := by
  have hs := arcMin_le_left z s t
  have ht := arcMin_le_right z s t
  rw [arcCost_def, abs_le]
  constructor <;> linarith

@[simp]
theorem arcCost_nonneg (z : C(I, ℝ)) (s t : I) : 0 ≤ arcCost z s t :=
  (abs_nonneg _).trans (abs_sub_le_arcCost z s t)

/-- The arc cost is at most the cost `d_z(s, t)` along the arc `[s ∧ t, s ∨ t]` alone. -/
theorem arcCost_le_codingDist (z : C(I, ℝ)) (s t : I) : arcCost z s t ≤ codingDist z s t := by
  have := codingMin_le_arcMin z s t
  rw [arcCost_def, codingDist_def]
  linarith

/-- If `z` is smallest at `t` between `s` and `t`, then `A_z(s, t) = z s - z t`. -/
theorem arcCost_eq_sub_of_forall_le {z : C(I, ℝ)} {s t : I} (ht : ∀ r ∈ uIcc s t, z t ≤ z r) :
    arcCost z s t = z s - z t := by
  rw [arcCost_def, arcMin_eq_of_forall_le ht]
  ring

/-- **Homogeneity of the arc cost**: `A_{a z} = a A_z` for `a ≥ 0`. -/
theorem arcCost_smul {a : ℝ} (ha : 0 ≤ a) (z : C(I, ℝ)) (s t : I) :
    arcCost (a • z) s t = a * arcCost z s t := by
  simp only [arcCost_def, arcMin_smul ha, smul_apply, smul_eq_mul]
  ring

/-- **Translation invariance of the arc cost**: `A_{z + c} = A_z` for a constant `c`. -/
@[simp]
theorem arcCost_add_const (z : C(I, ℝ)) (c : ℝ) (s t : I) :
    arcCost (z + ContinuousMap.const I c) s t = arcCost z s t := by
  simp only [arcCost_def, arcMin_add_const, add_apply, ContinuousMap.const_apply]
  ring

/-- `A_z(s, t)` is `4`-Lipschitz in the labels `z` for the uniform norm. -/
theorem abs_arcCost_sub_arcCost_le (z z' : C(I, ℝ)) (s t : I) :
    |arcCost z s t - arcCost z' s t| ≤ 4 * ‖z - z'‖ := by
  rw [arcCost_def, arcCost_def]
  exact z.abs_add_sub_two_mul_sub_le z' s t (abs_arcMin_sub_arcMin_le z z' s t)

/-- `A_z(s, t)` is jointly continuous in the labels `z` and the two times `s` and `t`. -/
@[fun_prop]
theorem _root_.Continuous.arcCost {X : Type*} [TopologicalSpace X] {f : X → C(I, ℝ)}
    {s t : X → I} (hf : Continuous f) (hs : Continuous s) (ht : Continuous t) :
    Continuous fun x ↦ TauCeti.arcCost (f x) (s x) (t x) := by
  simp only [arcCost_def]
  fun_prop

/-! ### Chains and the chain distance -/

/-- The costs of the chains from `s` to `t` with `k + 1` paid segments `(u i, v i)`: the chain
starts at `u 0 = s` and ends at `v (Fin.last k) = t`, each join from `v i` to `u (i + 1)` stays at
one vertex of the tree `T_g` (`d_g(v i, u (i + 1)) = 0`), and the cost is `∑ i, A_z(u i, v i)`. -/
def chainCosts (g z : C(I, ℝ)) (s t : I) (k : ℕ) : Set ℝ :=
  {c | ∃ u v : Fin (k + 1) → I, u 0 = s ∧ v (Fin.last k) = t ∧
    (∀ i : Fin k, codingDist g (v i.castSucc) (u i.succ) = 0) ∧ c = ∑ i, arcCost z (u i) (v i)}

/-- The chain distance `D*_{g, z}(s, t)`: the infimum of the costs of all chains from `s` to `t`,
where a chain pays the arc cost `A_z` along each of its segments and moves freely between times
coding the same vertex of the tree `T_g`. -/
def chainDist (g z : C(I, ℝ)) (s t : I) : ℝ :=
  sInf (⋃ k, chainCosts g z s t k)

section Chains

variable {g z : C(I, ℝ)} {s t : I} {k : ℕ} {c : ℝ}

/-- The defining property of `chainCosts`. -/
theorem mem_chainCosts :
    c ∈ chainCosts g z s t k ↔ ∃ u v : Fin (k + 1) → I, u 0 = s ∧ v (Fin.last k) = t ∧
      (∀ i : Fin k, codingDist g (v i.castSucc) (u i.succ) = 0) ∧
      c = ∑ i, arcCost z (u i) (v i) :=
  Iff.rfl

/-- A chain with a single paid segment costs `A_z(s, t)`. -/
@[simp]
theorem mem_chainCosts_zero : c ∈ chainCosts g z s t 0 ↔ c = arcCost z s t := by
  constructor
  · rintro ⟨u, v, rfl, rfl, -, rfl⟩
    simp
  · rintro rfl
    exact ⟨fun _ ↦ s, fun _ ↦ t, rfl, rfl, finZeroElim, by simp⟩

/-- A chain with `k + 2` paid segments is a paid segment from `s` to some `v`, a free join from `v`
to a time `w` coding the same vertex of `T_g`, and a chain with `k + 1` paid segments from `w`
to `t`. -/
theorem mem_chainCosts_succ :
    c ∈ chainCosts g z s t (k + 1) ↔ ∃ v w c', codingDist g v w = 0 ∧
      c' ∈ chainCosts g z w t k ∧ c = arcCost z s v + c' := by
  constructor
  · rintro ⟨u, v, rfl, rfl, hj, rfl⟩
    refine ⟨v 0, u 1, ∑ i : Fin (k + 1), arcCost z (u i.succ) (v i.succ), by simpa using hj 0,
      ⟨fun i ↦ u i.succ, fun i ↦ v i.succ, by simp, by simp, fun i ↦ ?_, rfl⟩,
      Fin.sum_univ_succ _⟩
    simpa only [Fin.succ_castSucc] using hj i.succ
  · rintro ⟨v₀, w, c', hvw, ⟨u, v, rfl, rfl, hj, rfl⟩, rfl⟩
    refine ⟨Fin.cons s u, Fin.cons v₀ v, rfl, ?_, fun i ↦ ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
    · cases i using Fin.cases with
      | zero => simpa using hvw
      | succ i => simpa [← Fin.succ_castSucc] using hj i
    · simp [Fin.sum_univ_succ]

/-- Every function `B` which satisfies the triangle inequality, is bounded by the arc cost `A_z`,
and is nonpositive on pairs of times coding the same vertex of `T_g`, is bounded by the cost of
every chain. -/
theorem le_of_mem_chainCosts {B : I → I → ℝ} (htri : ∀ s t u, B s u ≤ B s t + B t u)
    (hle : ∀ s t, B s t ≤ arcCost z s t) (hfib : ∀ s t, codingDist g s t = 0 → B s t ≤ 0)
    (hc : c ∈ chainCosts g z s t k) : B s t ≤ c := by
  induction k generalizing s c with
  | zero => exact mem_chainCosts_zero.1 hc ▸ hle s t
  | succ k ih =>
    obtain ⟨v, w, c', hvw, hc', rfl⟩ := mem_chainCosts_succ.1 hc
    linarith [htri s v t, htri v w t, hle s v, hfib v w hvw, ih hc']

theorem nonneg_of_mem_chainCosts (hc : c ∈ chainCosts g z s t k) : 0 ≤ c :=
  le_of_mem_chainCosts (B := fun _ _ ↦ 0) (fun _ _ _ ↦ by simp) (fun _ _ ↦ arcCost_nonneg z _ _)
    (fun _ _ _ ↦ le_rfl) hc

private theorem nonempty_iUnion_chainCosts : (⋃ k, chainCosts g z s t k).Nonempty :=
  ⟨_, mem_iUnion.2 ⟨0, mem_chainCosts_zero.2 rfl⟩⟩

private theorem bddBelow_chainCosts : BddBelow (⋃ k, chainCosts g z s t k) :=
  ⟨0, fun _ hc ↦ (mem_iUnion.1 hc).elim fun _ ↦ nonneg_of_mem_chainCosts⟩

/-- The defining formula of `chainDist`. -/
theorem chainDist_def (g z : C(I, ℝ)) (s t : I) :
    chainDist g z s t = sInf (⋃ k, chainCosts g z s t k) :=
  (rfl)

/-- `D*_{g, z}(s, t)` is at most the cost of every chain from `s` to `t`. -/
theorem chainDist_le_of_mem_chainCosts (hc : c ∈ chainCosts g z s t k) : chainDist g z s t ≤ c :=
  csInf_le bddBelow_chainCosts (mem_iUnion.2 ⟨k, hc⟩)

/-- `a ≤ D*_{g, z}(s, t)` exactly when `a` is at most the cost of every chain from `s` to `t`. -/
theorem le_chainDist_iff {a : ℝ} :
    a ≤ chainDist g z s t ↔ ∀ k, ∀ c ∈ chainCosts g z s t k, a ≤ c := by
  rw [chainDist_def, le_csInf_iff bddBelow_chainCosts nonempty_iUnion_chainCosts]
  simp only [mem_iUnion, forall_exists_index]
  exact forall_comm

/-- `D*_{g, z}(s, t) < a` exactly when some chain from `s` to `t` costs less than `a`. -/
theorem chainDist_lt_iff {a : ℝ} :
    chainDist g z s t < a ↔ ∃ k, ∃ c ∈ chainCosts g z s t k, c < a := by
  simp only [← not_le, le_chainDist_iff, not_forall, exists_prop]

end Chains

/-! ### Chains with a fixed number of segments -/

/-- Some chain from `s` to `t` has `k + 1` paid segments: pay `A_z(s, t)` along the first segment,
then pay nothing along `k` segments of length zero. -/
theorem nonempty_chainCosts (g z : C(I, ℝ)) (s t : I) (k : ℕ) :
    (chainCosts g z s t k).Nonempty :=
  ⟨_, fun i ↦ if i = 0 then s else t, fun _ ↦ t, by simp, rfl,
    fun i ↦ by simp [Fin.succ_ne_zero], rfl⟩

/-- The pairs of a parameter `x` and the ends `(u, v)` of `k + 1` segments forming a chain from
`s x` to `t x`, with joins in the fibres of `d_{g x}`, form a closed set. -/
private theorem isClosed_setOf_chain {X : Type*} [TopologicalSpace X] {g : X → C(I, ℝ)}
    {s t : X → I} (hg : Continuous g) (hs : Continuous s) (ht : Continuous t) (k : ℕ) :
    IsClosed {p : X × (Fin (k + 1) → I) × (Fin (k + 1) → I) |
      p.2.1 0 = s p.1 ∧ p.2.2 (Fin.last k) = t p.1 ∧
      ∀ i : Fin k, codingDist (g p.1) (p.2.2 i.castSucc) (p.2.1 i.succ) = 0} := by
  simp only [ofPred_and, ofPred_forall]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter <|
    (isClosed_eq (by fun_prop) (by fun_prop)).inter <|
    isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const

/-- The costs of the chains from `s` to `t` with `k + 1` paid segments form a compact set. -/
theorem isCompact_chainCosts (g z : C(I, ℝ)) (s t : I) (k : ℕ) :
    IsCompact (chainCosts g z s t k) := by
  -- the image of the closed set of chains in the compact cube of ends of segments
  convert ((isClosed_setOf_chain (X := Unit) (g := fun _ ↦ g) (s := fun _ ↦ s) (t := fun _ ↦ t)
    continuous_const continuous_const continuous_const k).isCompact).image
    (f := fun p ↦ ∑ i, arcCost z (p.2.1 i) (p.2.2 i)) (by fun_prop) using 1
  ext c
  simp only [mem_chainCosts, mem_image, mem_ofPred_eq, Prod.exists, exists_const]
  constructor
  · rintro ⟨u, v, hu, hv, hj, rfl⟩
    exact ⟨u, v, ⟨hu, hv, hj⟩, rfl⟩
  · rintro ⟨u, v, ⟨hu, hv, hj⟩, rfl⟩
    exact ⟨u, v, hu, hv, hj, rfl⟩

/-- **Chains with a fixed number of segments attain their least cost**: among the chains from `s`
to `t` with `k + 1` paid segments, some chain has the least cost. -/
theorem exists_isLeast_chainCosts (g z : C(I, ℝ)) (s t : I) (k : ℕ) :
    ∃ c, IsLeast (chainCosts g z s t k) c :=
  (isCompact_chainCosts g z s t k).exists_isLeast (nonempty_chainCosts g z s t k)

/-- **Closed sublevel sets of the chains with a fixed number of segments.** If `g`, `z`, `s` and
`t` depend continuously on a parameter `x`, then the set of parameters for which some chain from
`s x` to `t x` with `k + 1` paid segments costs at most `r` is closed. -/
theorem isClosed_setOf_exists_mem_chainCosts_le {X : Type*} [TopologicalSpace X]
    {g z : X → C(I, ℝ)} {s t : X → I} (hg : Continuous g) (hz : Continuous z)
    (hs : Continuous s) (ht : Continuous t) (k : ℕ) (r : ℝ) :
    IsClosed {x | ∃ c ∈ chainCosts (g x) (z x) (s x) (t x) k, c ≤ r} := by
  -- the projection of the closed set of pairs `(x, chain)` along the compact cube of chains
  have hS := (isClosed_setOf_chain hg hs ht k).inter
    (isClosed_le (f := fun p : X × (Fin (k + 1) → I) × (Fin (k + 1) → I) ↦
      ∑ i, arcCost (z p.1) (p.2.1 i) (p.2.2 i)) (by fun_prop) (continuous_const (y := r)))
  convert isClosedMap_fst_of_compactSpace _ hS using 1
  ext x
  simp only [mem_chainCosts, mem_image, mem_inter_iff, mem_ofPred_eq, Prod.exists,
    exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨_, ⟨u, v, hu, hv, hj, rfl⟩, hc⟩
    exact ⟨u, v, ⟨hu, hv, hj⟩, hc⟩
  · rintro ⟨u, v, ⟨hu, hv, hj⟩, hc⟩
    exact ⟨_, ⟨u, v, hu, hv, hj, rfl⟩, hc⟩

/-- **Translation invariance of the chain costs**: adding a constant to the labels does not change
the cost of any chain. -/
@[simp]
theorem chainCosts_add_const (g z : C(I, ℝ)) (c : ℝ) (s t : I) (k : ℕ) :
    chainCosts g (z + ContinuousMap.const I c) s t k = chainCosts g z s t k :=
  Set.ext fun _ ↦ by simp only [mem_chainCosts, arcCost_add_const]

/-- **Translation invariance of the chain distance**: `D*_{g, z + c} = D*_{g, z}` for a
constant `c`. -/
@[simp]
theorem chainDist_add_const (g z : C(I, ℝ)) (c : ℝ) (s t : I) :
    chainDist g (z + ContinuousMap.const I c) s t = chainDist g z s t := by
  simp only [chainDist_def, chainCosts_add_const]

open scoped Pointwise in
/-- Scaling the labels by `a ≥ 0` scales the cost of every chain by `a`. -/
theorem chainCosts_smul {a : ℝ} (ha : 0 ≤ a) (g z : C(I, ℝ)) (s t : I) (k : ℕ) :
    chainCosts g (a • z) s t k = a • chainCosts g z s t k := by
  ext c
  simp only [mem_chainCosts, mem_smul_set, arcCost_smul ha, ← Finset.mul_sum, smul_eq_mul]
  constructor
  · rintro ⟨u, v, hu, hv, hj, rfl⟩
    exact ⟨_, ⟨u, v, hu, hv, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, v, hu, hv, hj, rfl⟩, rfl⟩
    exact ⟨u, v, hu, hv, hj, rfl⟩

open scoped Pointwise in
/-- **Homogeneity of the chain distance**: `D*_{g, a z} = a D*_{g, z}` for `a ≥ 0`. -/
theorem chainDist_smul {a : ℝ} (ha : 0 ≤ a) (g z : C(I, ℝ)) (s t : I) :
    chainDist g (a • z) s t = a * chainDist g z s t := by
  simp only [chainDist_def, chainCosts_smul ha, ← smul_set_iUnion, Real.sInf_smul_of_nonneg ha,
    smul_eq_mul]

@[simp]
theorem chainDist_nonneg (g z : C(I, ℝ)) (s t : I) : 0 ≤ chainDist g z s t :=
  le_chainDist_iff.2 fun _ _ ↦ nonneg_of_mem_chainCosts

/-- The chain with a single paid segment: `D*_{g, z}(s, t) ≤ A_z(s, t)`. -/
theorem chainDist_le_arcCost (g z : C(I, ℝ)) (s t : I) : chainDist g z s t ≤ arcCost z s t :=
  chainDist_le_of_mem_chainCosts (k := 0) (mem_chainCosts_zero.2 rfl)

/-- Paying for a first segment from `s` to `v`, then jumping freely from `v` to a time `w` coding
the same vertex of `T_g`: `D*_{g, z}(s, t) ≤ A_z(s, v) + D*_{g, z}(w, t)`. -/
theorem chainDist_le_arcCost_add (g z : C(I, ℝ)) {s t v w : I} (h : codingDist g v w = 0) :
    chainDist g z s t ≤ arcCost z s v + chainDist g z w t := by
  rw [← sub_le_iff_le_add', le_chainDist_iff]
  intro k c hc
  rw [sub_le_iff_le_add']
  exact chainDist_le_of_mem_chainCosts (mem_chainCosts_succ.2 ⟨v, w, c, h, hc, rfl⟩)

/-- Concatenating a chain from `s` to `t` with chains from `t` to `u`. -/
private theorem chainDist_le_add_of_mem_chainCosts {g z : C(I, ℝ)} {s t : I} {k : ℕ} {c : ℝ}
    (hc : c ∈ chainCosts g z s t k) (u : I) : chainDist g z s u ≤ c + chainDist g z t u := by
  induction k generalizing s c with
  | zero =>
    rw [mem_chainCosts_zero.1 hc]
    exact chainDist_le_arcCost_add g z (codingDist_self g t)
  | succ k ih =>
    obtain ⟨v, w, c', hvw, hc', rfl⟩ := mem_chainCosts_succ.1 hc
    linarith [chainDist_le_arcCost_add g z (s := s) (t := u) hvw, ih hc']

/-- **The triangle inequality** for the chain distance. -/
theorem chainDist_triangle (g z : C(I, ℝ)) (s t u : I) :
    chainDist g z s u ≤ chainDist g z s t + chainDist g z t u := by
  rw [← sub_le_iff_le_add, le_chainDist_iff]
  intro k c hc
  rw [sub_le_iff_le_add]
  exact chainDist_le_add_of_mem_chainCosts hc u

@[simp]
theorem chainDist_self (g z : C(I, ℝ)) (s : I) : chainDist g z s s = 0 :=
  le_antisymm ((chainDist_le_arcCost g z s s).trans_eq (arcCost_self z s))
    (chainDist_nonneg g z s s)

/-- Times coding the same vertex of `T_g` are at chain distance `0`. -/
theorem chainDist_eq_zero_of_codingDist_eq_zero (g z : C(I, ℝ)) {s t : I}
    (h : codingDist g s t = 0) : chainDist g z s t = 0 := by
  refine le_antisymm ?_ (chainDist_nonneg g z s t)
  simpa using chainDist_le_arcCost_add g z (s := s) (t := t) h

/-- **Maximality of the chain distance.** Every function `B` which satisfies the triangle
inequality, is bounded by the arc cost `A_z`, and is nonpositive on pairs of times coding the
same vertex of `T_g`, is bounded by `D*_{g, z}`. -/
theorem le_chainDist {g z : C(I, ℝ)} {B : I → I → ℝ} (htri : ∀ s t u, B s u ≤ B s t + B t u)
    (hle : ∀ s t, B s t ≤ arcCost z s t) (hfib : ∀ s t, codingDist g s t = 0 → B s t ≤ 0)
    (s t : I) : B s t ≤ chainDist g z s t :=
  le_chainDist_iff.2 fun _ _ hc ↦ le_of_mem_chainCosts htri hle hfib hc

/-- The chain distance is symmetric. -/
theorem chainDist_comm (g z : C(I, ℝ)) (s t : I) : chainDist g z s t = chainDist g z t s := by
  -- the reversed chain distance is again below `A_z` and vanishes on the fibres of `d_g`
  have h (s t : I) : chainDist g z t s ≤ chainDist g z s t :=
    le_chainDist (B := fun s t ↦ chainDist g z t s)
      (fun s t u ↦ by linarith [chainDist_triangle g z u t s])
      (fun s t ↦ (chainDist_le_arcCost g z t s).trans_eq (arcCost_comm z t s))
      (fun s t hst ↦ (chainDist_eq_zero_of_codingDist_eq_zero g z
        ((codingDist_comm g t s).trans hst)).le) s t
  exact le_antisymm (h t s) (h s t)

/-- **`D*` is the greatest pseudometric below the arc cost which vanishes on the fibres of `d_g`**:
the chain distance `D*_{g, z}` is the greatest function `B` with `B s u ≤ B s t + B t u`,
`B ≤ A_z`, and `B s t = 0` whenever `s` and `t` code the same vertex of `T_g`. -/
theorem isGreatest_chainDist (g z : C(I, ℝ)) :
    IsGreatest {B : I → I → ℝ | (∀ s t u, B s u ≤ B s t + B t u) ∧
      (∀ s t, B s t ≤ arcCost z s t) ∧ ∀ s t, codingDist g s t = 0 → B s t = 0}
      (chainDist g z) :=
  ⟨⟨chainDist_triangle g z, chainDist_le_arcCost g z,
      fun _ _ ↦ chainDist_eq_zero_of_codingDist_eq_zero g z⟩,
    fun _ ⟨htri, hle, hfib⟩ s t ↦ le_chainDist htri hle (fun s t h ↦ (hfib s t h).le) s t⟩

/-- The chain distance is continuous in the two times. -/
theorem continuous_chainDist (g z : C(I, ℝ)) :
    Continuous fun p : I × I ↦ chainDist g z p.1 p.2 :=
  continuous_uncurry_of_triangle_of_le (by fun_prop) (arcCost_self z) (chainDist_triangle g z)
    (chainDist_le_arcCost g z)

/-- `D*_{g, z}(s, t)` is continuous in the two times `s` and `t`. -/
@[fun_prop]
theorem _root_.Continuous.chainDist {X : Type*} [TopologicalSpace X] (g z : C(I, ℝ))
    {s t : X → I} (hs : Continuous s) (ht : Continuous t) :
    Continuous fun x ↦ TauCeti.chainDist g z (s x) (t x) :=
  (continuous_chainDist g z).comp (hs.prodMk ht)

/-- The chain distance `D*_{g, z}` as a continuous function of the two times. -/
def chainDistMap (g z : C(I, ℝ)) : C(I × I, ℝ) :=
  ⟨fun p ↦ chainDist g z p.1 p.2, continuous_chainDist g z⟩

@[simp]
theorem chainDistMap_apply (g z : C(I, ℝ)) (p : I × I) :
    chainDistMap g z p = chainDist g z p.1 p.2 :=
  (rfl)

/-- **The radial lower bound.** If the labels `z` are constant on the fibres of `d_g`, then
`|z s - z t| ≤ D*_{g, z}(s, t)`. -/
theorem abs_sub_le_chainDist {g z : C(I, ℝ)} (hz : ∀ s t, codingDist g s t = 0 → z s = z t)
    (s t : I) : |z s - z t| ≤ chainDist g z s t :=
  le_chainDist (B := fun s t ↦ |z s - z t|) (fun _ _ _ ↦ abs_sub_le _ _ _) (abs_sub_le_arcCost z)
    (fun s t h ↦ by simp [hz s t h]) s t

/-- **Radial distances are exact.** If the labels `z` are constant on the fibres of `d_g` and
smallest at `t` between `s` and `t`, then `D*_{g, z}(s, t) = z s - z t`. -/
theorem chainDist_eq_sub_of_forall_le {g z : C(I, ℝ)}
    (hz : ∀ s t, codingDist g s t = 0 → z s = z t) {s t : I} (ht : ∀ r ∈ uIcc s t, z t ≤ z r) :
    chainDist g z s t = z s - z t :=
  le_antisymm ((chainDist_le_arcCost g z s t).trans_eq (arcCost_eq_sub_of_forall_le ht))
    ((le_abs_self _).trans (abs_sub_le_chainDist hz s t))

end TauCeti
