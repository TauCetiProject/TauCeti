/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Tree.Lyons
public import TauCeti.Combinatorics.Tree.Growth

/-!
# Biased random walks on spherically symmetric trees

Let `T` be a spherically symmetric tree: the number of children of a vertex depends only on its
depth. If `T` is infinite and `0 < λ`, the electrical current of the `λ`-biased network from the
root to infinity divides equally among the vertices of each generation, and the generations act as
resistors in series. The edges into the generation `T_n` have conductance `λ ^ (-n)` each, so the
resistance from the root to infinity is `∑ λ ^ n / |T_n|` over `n ≥ 1`. At `λ = 0` the network has
no edges and this interpretation fails, but the formula still holds: both sides are `0`, the
resistance by the convention for disconnected networks. For `0 < λ`, whether `T` is finite or
infinite, the `λ`-biased random walk is transient exactly when the sum is finite.

This decides the critical case `λ = br T`, which Lyons's theorem leaves open. On the complete
`b`-ary tree, whose branching number is `b`, the walk is recurrent at `λ = b`. On a spherically
symmetric tree whose generations exceed `(br T) ^ n` by enough to make the sum finite, it is
transient at `λ = br T`.

## Main results

* `TauCeti.LocallyFiniteTree.IsSphericallySymmetric.resistanceToInfty_biasedNetwork`: the resistance
  from the root to infinity of an infinite spherically symmetric tree.
* `TauCeti.LocallyFiniteTree.IsSphericallySymmetric.isTransient_walk_biasedNetwork_iff`: for
  `0 < λ`, the `λ`-biased walk on a spherically symmetric tree is transient exactly when the sum is
  finite.
* `TauCeti.LocallyFiniteTree.resistanceToInfty_biasedNetwork_prune_const`: the resistance of the
  complete `b`-ary tree, for `b ≥ 1`, is `λ / (b - λ)`.
* `TauCeti.LocallyFiniteTree.isTransient_walk_biasedNetwork_prune_const_iff`: for `0 < λ`, the
  `λ`-biased walk on the complete `b`-ary tree is transient exactly when `λ < b`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Section 3.2 and Exercise 3.5.
-/

public section

open ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.LocallyFiniteTree

variable {T : LocallyFiniteTree} {lam : ℝ≥0}

/-- **The resistance of a spherically symmetric tree**: on an infinite spherically symmetric tree
with generations `T_n`, the resistance of the `λ`-biased network from the root to infinity is
`∑ λ ^ n / |T_n|` over `n ≥ 1`. -/
theorem IsSphericallySymmetric.resistanceToInfty_biasedNetwork (hs : T.IsSphericallySymmetric)
    (hT : ¬T.IsFinite) (lam : ℝ≥0) :
    (T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩ =
      ∑' n : ℕ, (lam : ℝ≥0∞) ^ (n + 1) / T.generationSize (n + 1) := by
  refine le_antisymm ?_ (tsum_pow_div_generationSize_le_resistanceToInfty_biasedNetwork hT lam)
  obtain rfl | hlam := eq_zero_or_pos lam
  · simp
  have hsize (n : ℕ) : T.generationSize n ≠ 0 := fun h ↦
    hT (isFinite_iff_exists_generationSize_eq_zero.2 ⟨n, h⟩)
  -- The uniform flow `1 / |T_n|` is `w n * λ ^ (-n)` at depth `n ≥ 1`.
  let w (n : ℕ) : ℝ≥0 := if n = 0 then 0 else lam ^ n / T.generationSize n
  have hflow := hs.isFlow_div_generationSize hT 1
  have hstr : T.strength (fun x ↦ 1 / T.generationSize x.length) = 1 :=
    strength_div_generationSize (by simpa using hsize 1) 1
  obtain ⟨Θ, hΘ, hE⟩ := hflow.exists_isUnitFlowToInfty_and_flowEnergyToInfty_eq
    (c := fun x ↦ (lam ^ x.length)⁻¹) (one_pos.trans_eq hstr.symm) (N := T.biasedNetwork lam)
    (fun x y j h ↦ by simp [h]) fun x _ _ h ↦ absurd h (inv_ne_zero (pow_ne_zero _ hlam.ne'))
  have hle := hflow.tsum_sq_div_le_tsum_mul_strength (w := w) (c := fun x ↦ (lam ^ x.length)⁻¹)
    fun x _ hx ↦ le_of_eq <| by
      have := hlam.ne'
      simp only [w, ite_eq_right (List.length_pos_iff.2 hx).ne']
      field_simp
  rw [hstr, ENNReal.coe_one, mul_one] at hle
  calc (T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩
      ≤ (T.biasedNetwork lam).flowEnergyToInfty Θ :=
        ElectricalNetwork.resistanceToInfty_le_flowEnergyToInfty
          (T.isLocallyFiniteNetwork_biasedNetwork lam) hΘ
    _ ≤ ∑' n, (w n : ℝ≥0∞) := by rwa [hE, hstr, ENNReal.coe_one, one_pow, div_one]
    _ = _ := by
        rw [tsum_eq_zero_add' CompleteLattice.summable]
        simp [w, ENNReal.coe_div (Nat.cast_ne_zero.2 (hsize _))]

/-- **The resistance of the complete `b`-ary tree**: for `b ≥ 1`, the resistance of the `λ`-biased
network of the complete `b`-ary tree from the root to infinity is `λ / (b - λ)`, which is infinite
for `λ ≥ b`. -/
@[simp]
theorem resistanceToInfty_biasedNetwork_prune_const {b : ℕ} (hb : b ≠ 0) (lam : ℝ≥0) :
    ((prune fun _ ↦ b).biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩ =
      lam / (b - lam) := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hb
  have hbt : (b : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top b
  rw [(isSphericallySymmetric_prune_const b).resistanceToInfty_biasedNetwork (by simpa)]
  have h (n : ℕ) : (lam : ℝ≥0∞) ^ (n + 1) / (prune fun _ ↦ b).generationSize (n + 1) =
      ((lam : ℝ≥0∞) / b) ^ (n + 1) := by
    simp [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  rw [tsum_congr h, ENNReal.tsum_geometric_add_one]
  calc (lam : ℝ≥0∞) / b * (1 - (lam : ℝ≥0∞) / b)⁻¹
      = lam * (b * (1 - (lam : ℝ≥0∞) / b))⁻¹ := by
        rw [ENNReal.mul_inv (.inl hb') (.inl hbt), ← mul_assoc, div_eq_mul_inv]
    _ = lam / (b - lam) := by
        rw [ENNReal.mul_sub fun _ _ ↦ hbt, mul_one, ENNReal.mul_div_cancel hb' hbt, div_eq_mul_inv]

variable [MeasurableSpace {u : List ℕ // T.IsVertex u}]
  [DiscreteMeasurableSpace {u : List ℕ // T.IsVertex u}]

/-- **The transience criterion for spherically symmetric trees**: for `0 < λ`, the `λ`-biased random
walk on a spherically symmetric tree with generations `T_n` is transient at a vertex, and then at
every vertex, exactly when `∑ λ ^ n / |T_n|` over `n ≥ 1` is finite. On a finite tree the sum is
infinite, since `|T_n| = 0` for large `n`. -/
theorem IsSphericallySymmetric.isTransient_walk_biasedNetwork_iff (hs : T.IsSphericallySymmetric)
    (hlam : 0 < lam) (x : {u : List ℕ // T.IsVertex u}) :
    (T.biasedNetwork lam).walk.IsTransient x ↔
      ∑' n : ℕ, (lam : ℝ≥0∞) ^ (n + 1) / T.generationSize (n + 1) < ⊤ := by
  by_cases hT : T.IsFinite
  · obtain ⟨N, hN⟩ := isFinite_iff_exists_generationSize_eq_zero.1 hT
    have htop : ∑' n : ℕ, (lam : ℝ≥0∞) ^ (n + 1) / T.generationSize (n + 1) = ⊤ :=
      tsum_eq_top_of_eq_top ⟨N, by
        simp [generationSize_eq_zero_of_le N.le_succ hN, ENNReal.div_zero, hlam.ne']⟩
    rw [Kernel.isTransient_iff, htop]
    exact iff_of_false (not_not.2 (isRecurrent_walk_biasedNetwork_of_tsum_eq_top htop x))
      (lt_irrefl _)
  · rw [isTransient_walk_biasedNetwork_iff_resistanceToInfty_lt_top hlam hT,
      hs.resistanceToInfty_biasedNetwork hT]

/-- **The biased walk on the complete `b`-ary tree**: for `0 < λ`, it is transient exactly when
`λ < b`. In particular it is recurrent at the critical value `λ = b`. -/
@[simp]
theorem isTransient_walk_biasedNetwork_prune_const_iff {b : ℕ}
    [MeasurableSpace {u : List ℕ // (prune fun _ ↦ b).IsVertex u}]
    [DiscreteMeasurableSpace {u : List ℕ // (prune fun _ ↦ b).IsVertex u}] (hlam : 0 < lam)
    (x : {u : List ℕ // (prune fun _ ↦ b).IsVertex u}) :
    ((prune fun _ ↦ b).biasedNetwork lam).walk.IsTransient x ↔ lam < b := by
  obtain rfl | hb := eq_or_ne b 0
  · simpa [Kernel.isTransient_iff] using
      isRecurrent_walk_biasedNetwork_of_branchingNumber_lt (by simpa) x
  · rw [isTransient_walk_biasedNetwork_iff_resistanceToInfty_lt_top hlam (by simpa),
      resistanceToInfty_biasedNetwork_prune_const hb]
    obtain h | h := lt_or_ge lam (b : ℝ≥0)
    · have h' : (lam : ℝ≥0∞) < b := by exact_mod_cast h
      exact iff_of_true (ENNReal.div_lt_top ENNReal.coe_ne_top (tsub_pos_of_lt h').ne') h
    · have h' : (b : ℝ≥0∞) ≤ lam := by exact_mod_cast h
      simp [tsub_eq_zero_of_le h', ENNReal.div_zero, hlam.ne', h]

end TauCeti.LocallyFiniteTree
