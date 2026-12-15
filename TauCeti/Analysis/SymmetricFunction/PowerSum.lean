/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed
import TauCeti.RingTheory.Polynomial.PrescribedPowerSums

/-!
# The power-sum map and continuous symmetric functions of real tuples

The *power-sum map* `TauCeti.powerSum M` sends a tuple `x : Fin M → R` to its first `M` power
sums, `(∑ i, x i, ∑ i, x i ^ 2, …, ∑ i, x i ^ M)`. It is invariant under permuting the
coordinates of `x`, and in characteristic zero it separates the orbits: two tuples have the same
power sums exactly when they have the same multiset of coordinates, by Newton's identities.

Over `ℝ` the power-sum map is moreover proper, since its second coordinate `∑ i, x i ^ 2` (its
only coordinate `x 0` when `M = 1`) bounds every `|x i|`. Restricted to the closed cone of
nondecreasing tuples, which meets every orbit exactly once, it is therefore a closed embedding of
the cone into `ℝ^M`. The cone is a retract of `ℝ^M` (by the running maximum), so Tietze's
extension theorem extends the inverse of this embedding, as a map into the cone, to a continuous
map `s : ℝ^M → ℝ^M` with `s (powerSum M x) = x ∘ Tuple.sort x` for every `x`: the nondecreasing
rearrangement of a tuple depends continuously on its power sums.

This is what lets continuous permutation-invariant functions be written through the power sums:
a continuous invariant `f : ℝ^M → Y`, with values in any topological space, is `(f ∘ s) ∘
powerSum M`, that is, `ρ (∑ i, φ (x i))` with `φ t = (t, t ^ 2, …, t ^ M)` and `ρ = f ∘ s`
continuous. So `M` latent dimensions suffice for the sum decomposition of every continuous
function of a set of `M` reals. In the same way, a continuous permutation-equivariant
`F : ℝ^n → Y^n` has `F x i = ρ (x i, ∑ j ≠ i, (x j, x j ^ 2, …, x j ^ (n - 1)))`, with `ρ (t, p)`
the `0`-th output of `F` at the tuple with `0`-th coordinate `t` followed by `s p`: equivariance
recovers every output from the `0`-th one, which does not depend on the order of the other
coordinates.

## Main definitions

* `TauCeti.powerSum M x`: the power sums `∑ i, x i ^ (q + 1)` of `x : Fin M → R`, `q : Fin M`.

## Main results

* `TauCeti.powerSum_comp_perm`: the power sums are invariant under permuting the coordinates.
* `TauCeti.powerSum_eq_powerSum_iff`: over a domain of characteristic zero, two tuples have the
  same power sums if and only if they have the same multiset of coordinates.
* `TauCeti.injOn_powerSum_monotone`: hence the power-sum map is injective on nondecreasing tuples.
* `TauCeti.isProperMap_powerSum`: the real power-sum map is proper.
* `TauCeti.isClosedEmbedding_powerSum_monotone`: on the cone of nondecreasing real tuples it is a
  closed embedding into `ℝ^M`.
* `TauCeti.exists_continuous_apply_powerSum_eq_comp_sort`: a continuous map recovering the
  nondecreasing rearrangement of a real tuple from its power sums.
* `TauCeti.invariant_iff_exists_continuous_comp_powerSum`: a continuous `f` on `ℝ^M` is
  permutation-invariant if and only if `f = ρ ∘ powerSum M` for a continuous `ρ`.
* `TauCeti.equivariant_iff_exists_continuous`: a continuous `F : ℝ^n → Y^n` is
  permutation-equivariant if and only if `F x i = ρ (x i, ∑ j ≠ i, (x j, …, x j ^ (n - 1)))` for
  a continuous `ρ`.

## References

* M. Zaheer, S. Kottur, S. Ravanbakhsh, B. Póczos, R. Salakhutdinov, A. Smola, *Deep sets*,
  NIPS 2017, [arXiv:1703.06114v3](https://arxiv.org/abs/1703.06114v3), Lemmas 4 and 6 and
  Theorem 7 (there on the cube `[0, 1]^M`, with the extra coordinate `∑ i, x i ^ 0`).
* E. Wagstaff, F. B. Fuchs, M. Engelcke, I. Posner, M. A. Osborne, *On the limitations of
  representing functions on sets*, ICML 2019,
  [arXiv:1901.09006v2](https://arxiv.org/abs/1901.09006v2), Theorem 4.3.
* A. Sannai, Y. Takai, M. Cordonnier, *Universal approximations of permutation
  invariant/equivariant functions by deep neural networks*,
  [arXiv:1903.01939v3](https://arxiv.org/abs/1903.01939v3), Corollaries 3.1 and 3.2 (there on a
  compact set).
-/

public section

open Filter Topology

universe u

namespace TauCeti

section CommSemiring

variable {R : Type*} [CommSemiring R] {M : ℕ}

/-- The **power-sum map** on `M`-tuples: coordinate `q : Fin M` of `powerSum M x` is the power sum
`∑ i, x i ^ (q + 1)`, so `powerSum M x = (∑ i, x i, ∑ i, x i ^ 2, …, ∑ i, x i ^ M)`. -/
def powerSum (M : ℕ) (x : Fin M → R) : Fin M → R :=
  fun q => ∑ i, x i ^ ((q : ℕ) + 1)

@[simp]
theorem powerSum_apply (x : Fin M → R) (q : Fin M) :
    powerSum M x q = ∑ i, x i ^ ((q : ℕ) + 1) :=
  (rfl)

/-- Each power sum of a tuple is the power sum of its multiset of coordinates. -/
theorem powerSum_apply_eq_sum_map (x : Fin M → R) (q : Fin M) :
    powerSum M x q = ((Finset.univ.val.map x).map (· ^ ((q : ℕ) + 1))).sum := by
  simp only [powerSum_apply, Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def]

/-- The power sums of a tuple are invariant under permuting its coordinates. -/
@[simp]
theorem powerSum_comp_perm (x : Fin M → R) (σ : Equiv.Perm (Fin M)) :
    powerSum M (x ∘ σ) = powerSum M x :=
  funext fun q => Equiv.sum_comp σ fun i => x i ^ ((q : ℕ) + 1)

/-- The power-sum map is continuous. -/
@[fun_prop]
theorem continuous_powerSum [TopologicalSpace R] [IsTopologicalSemiring R] :
    Continuous (powerSum (R := R) M) := by
  unfold powerSum
  fun_prop

end CommSemiring

section Domain

variable {K : Type*} [CommRing K] [IsDomain K] [CharZero K] {M : ℕ}

/-- Over a domain of characteristic zero, two `M`-tuples have the same power sums if and only if
they have the same multiset of coordinates. -/
theorem powerSum_eq_powerSum_iff {x y : Fin M → K} :
    powerSum M x = powerSum M y ↔ Finset.univ.val.map x = Finset.univ.val.map y := by
  refine ⟨fun h => Multiset.eq_of_sum_map_pow_eq (by simp) fun k hk hkM => ?_,
    fun h => funext fun q => by rw [powerSum_apply_eq_sum_map, powerSum_apply_eq_sum_map, h]⟩
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hkM
  have hq := congrFun h ⟨k - 1, by omega⟩
  rwa [powerSum_apply_eq_sum_map, powerSum_apply_eq_sum_map, Nat.sub_add_cancel hk] at hq

/-- Over a domain of characteristic zero with any partial order, the power-sum map is injective
on the nondecreasing tuples. -/
theorem injOn_powerSum_monotone [PartialOrder K] :
    Set.InjOn (powerSum M) {x : Fin M → K | Monotone x} := by
  intro x hx y hy h
  rw [powerSum_eq_powerSum_iff, Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h
  exact List.ofFn_injective (h.eq_of_sortedLE hx.sortedLE_ofFn hy.sortedLE_ofFn)

end Domain

section Real

variable {M : ℕ}

/-- Every coordinate of a real tuple is bounded through its power sums: by the first power sum
when `M = 1`, and through the second, `∑ i, x i ^ 2`, when `M ≥ 2`. -/
private theorem abs_le_norm_powerSum_add_one (x : Fin M → ℝ) (i : Fin M) :
    |x i| ≤ ‖powerSum M x‖ + 1 := by
  match M, x, i with
  | 1, x, i =>
    have hx : powerSum 1 x 0 = x i := by simp [Fin.fin_one_eq_zero i]
    have := norm_le_pi_norm (powerSum 1 x) 0
    rw [hx, Real.norm_eq_abs] at this
    linarith
  | M + 2, x, i =>
    have hsq : x i ^ 2 ≤ powerSum (M + 2) x 1 := by
      simpa using Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hnorm := (le_abs_self _).trans
      ((Real.norm_eq_abs (powerSum (M + 2) x 1)).symm.le.trans (norm_le_pi_norm _ 1))
    nlinarith [sq_abs (x i), sq_nonneg (|x i| - 1)]

/-- The sup norm of a real tuple is bounded by the sup norm of its power sums, plus one. -/
private theorem norm_le_norm_powerSum_add_one (x : Fin M → ℝ) : ‖x‖ ≤ ‖powerSum M x‖ + 1 :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (Real.norm_eq_abs (x i)).trans_le (abs_le_norm_powerSum_add_one x i)

/-- The real power-sum map tends to infinity at infinity. -/
theorem tendsto_powerSum_cocompact :
    Tendsto (powerSum M) (cocompact (Fin M → ℝ)) (cocompact (Fin M → ℝ)) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun x => ?_)
    (tendsto_atTop_add_const_right _ (-1) (tendsto_norm_cobounded_atTop (E := Fin M → ℝ)))
  linarith [norm_le_norm_powerSum_add_one x]

/-- The real power-sum map is proper. -/
theorem isProperMap_powerSum : IsProperMap (powerSum (R := ℝ) M) :=
  isProperMap_iff_tendsto_cocompact.2 ⟨continuous_powerSum, tendsto_powerSum_cocompact⟩

/-- **The power-sum embedding.** On the closed cone of nondecreasing tuples
`x 0 ≤ x 1 ≤ ⋯ ≤ x (M - 1)`, the real power-sum map is a closed embedding into `ℝ^M`. -/
theorem isClosedEmbedding_powerSum_monotone (M : ℕ) :
    IsClosedEmbedding fun x : {x : Fin M → ℝ // Monotone x} => powerSum M x.val := by
  have hp := isProperMap_powerSum.restrict (isClosed_monotone (β := Fin M) (α := ℝ))
  exact .of_continuous_injective_isClosedMap hp.continuous
    (fun x y h => Subtype.ext (injOn_powerSum_monotone x.property y.property h)) hp.isClosedMap

/-- The cone of nondecreasing real tuples has the Tietze extension property: it is a retract of
`ℝ^M`, by the running maximum `x ↦ (x 0, x 0 ⊔ x 1, …)` (`partialSups`). -/
instance instTietzeExtensionMonotone : TietzeExtension.{u} {x : Fin M → ℝ // Monotone x} :=
  .of_retract ⟨Subtype.val, continuous_subtypeVal⟩
    ⟨fun x => ⟨partialSups x, (partialSups x).monotone⟩, by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      simp only [partialSups_apply]
      exact Continuous.finset_sup'_apply _ fun j _ => continuous_apply j⟩
    (ContinuousMap.ext fun x => Subtype.ext x.property.partialSups_eq)

/-- **A continuous inverse of the power sums.** There is a continuous map `s : ℝ^M → ℝ^M` that
recovers from the power sums of any tuple `x` its nondecreasing rearrangement
`x ∘ Tuple.sort x`. -/
theorem exists_continuous_apply_powerSum_eq_comp_sort (M : ℕ) :
    ∃ s : (Fin M → ℝ) → Fin M → ℝ, Continuous s ∧
      ∀ x, s (powerSum M x) = x ∘ Tuple.sort x := by
  -- Extend the inverse of the power-sum embedding of the cone, as a map into the cone, by Tietze.
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' (isClosedEmbedding_powerSum_monotone M)
    (ContinuousMap.id {x : Fin M → ℝ // Monotone x})
  refine ⟨fun y => (g y).val, by fun_prop, fun x => ?_⟩
  have hx := congrArg Subtype.val (congrFun hg ⟨x ∘ Tuple.sort x, Tuple.monotone_sort x⟩)
  simpa only [Function.comp_apply, ContinuousMap.coe_id, id, powerSum_comp_perm] using hx

/-- **Sum decomposition of continuous invariant functions.** A continuous function `f` on `ℝ^M`
is invariant under permutations of the coordinates if and only if `f = ρ ∘ powerSum M` for a
continuous `ρ`, that is, `f x = ρ (∑ i, φ (x i))` with `φ t = (t, t ^ 2, …, t ^ M)`. -/
theorem invariant_iff_exists_continuous_comp_powerSum {Y : Type*} [TopologicalSpace Y]
    {f : (Fin M → ℝ) → Y} (hf : Continuous f) :
    (∀ (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ), f (x ∘ σ) = f x) ↔
      ∃ ρ : (Fin M → ℝ) → Y, Continuous ρ ∧ f = ρ ∘ powerSum M := by
  refine ⟨fun hinv => ?_, ?_⟩
  · obtain ⟨s, hs, hsx⟩ := exists_continuous_apply_powerSum_eq_comp_sort M
    exact ⟨f ∘ s, hf.comp hs, funext fun x => by rw [Function.comp_apply, Function.comp_apply,
      hsx, hinv]⟩
  · rintro ⟨ρ, -, rfl⟩ σ x
    simp

/-- The power sums of the coordinates of `x` other than the `i`-th: those of the tail of `x`
after the transposition of `0` and `i`. -/
private theorem powerSum_tail_comp_swap {m : ℕ} (x : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    powerSum m (Fin.tail (x ∘ Equiv.swap 0 i)) =
      ∑ j ∈ Finset.univ.erase i, fun q : Fin m => x j ^ ((q : ℕ) + 1) := by
  funext q
  have hsum := Fin.sum_univ_succ fun k => x (Equiv.swap 0 i k) ^ ((q : ℕ) + 1)
  rw [Equiv.sum_comp (Equiv.swap 0 i) fun j => x j ^ ((q : ℕ) + 1),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Equiv.swap_apply_left] at hsum
  simp only [powerSum_apply, Finset.sum_apply, Fin.tail, Function.comp_apply]
  linarith

/-- Prepending a coordinate commutes with permuting the others, through the permutation of
`Fin (m + 1)` that fixes `0` and acts on the successors by `τ`. -/
private theorem cons_comp_perm {m : ℕ} (t : ℝ) (y : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    (Fin.cons t (y ∘ τ) : Fin (m + 1) → ℝ) =
      (Fin.cons t y : Fin (m + 1) → ℝ) ∘ Equiv.Perm.decomposeFin.symm (0, τ) := by
  funext k
  cases k using Fin.cases with
  | zero => simp [Equiv.Perm.decomposeFin_symm_apply_zero]
  | succ k => simp [Equiv.Perm.decomposeFin_symm_apply_succ]

/-- **Continuous permutation-equivariant maps.** A continuous `F : ℝ^n → Y^n` commutes with
permutations of the coordinates if and only if there is one continuous
`ρ : ℝ × ℝ^(n - 1) → Y` with `F x i = ρ (x i, ∑ j ≠ i, (x j, x j ^ 2, …, x j ^ (n - 1)))` for all
`x` and `i`. -/
theorem equivariant_iff_exists_continuous {Y : Type*} [TopologicalSpace Y] [Nonempty Y] {n : ℕ}
    {F : (Fin n → ℝ) → Fin n → Y} (hF : Continuous F) :
    (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x ∘ σ) ↔
      ∃ ρ : ℝ × (Fin (n - 1) → ℝ) → Y, Continuous ρ ∧
        ∀ x i, F x i = ρ (x i, ∑ j ∈ Finset.univ.erase i,
          fun q : Fin (n - 1) => x j ^ ((q : ℕ) + 1)) := by
  refine ⟨fun hequiv => ?_, ?_⟩
  · cases n with
    | zero => exact ⟨fun _ => Classical.arbitrary Y, continuous_const, fun _ i => i.elim0⟩
    | succ m =>
      rw [Nat.add_sub_cancel]
      -- `ρ (t, p)` is the `0`-th output at `x 0 = t` and the other coordinates recovered,
      -- up to order, from their power sums `p`.
      obtain ⟨s, hs, hsx⟩ := exists_continuous_apply_powerSum_eq_comp_sort m
      refine ⟨fun p => F (Fin.cons p.fst (s p.snd)) 0, by fun_prop, fun x i => ?_⟩
      -- The `i`-th output is the `0`-th output after swapping `0` and `i`.
      have hi := congrFun (hequiv (Equiv.swap 0 i) x) 0
      rw [Function.comp_apply, Equiv.swap_apply_left] at hi
      have hx := Fin.cons_self_tail (x ∘ Equiv.swap 0 i)
      rw [Function.comp_apply, Equiv.swap_apply_left] at hx
      -- The order of the coordinates other than the `0`-th does not matter.
      rw [← powerSum_tail_comp_swap]
      dsimp only
      rw [hsx, cons_comp_perm, hequiv, Function.comp_apply,
        Equiv.Perm.decomposeFin_symm_apply_zero, hx, hi]
  · rintro ⟨ρ, -, hρ⟩ σ x
    funext i
    rw [Function.comp_apply, hρ, hρ]
    congr 2
    exact Finset.sum_equiv σ (by simp) (by simp)

end Real

end TauCeti
