/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure
import TauCeti.Analysis.Asymptotics.ExpGrowth
import TauCeti.Dynamics.TopologicalEntropy.Window

/-!
# Pressure at a single scale through a window of times

If closeness at a coarse scale `V` during a window of times forces closeness at a fine scale `U`,
then for a nonnegative potential the pressure sums at the scale `U` are at most those at the scale
`V` for a slightly longer time. Hence the pressure is computed at the single scale `V`. This
extends `TauCeti.Dynamics.TopologicalEntropy.Window` from entropy to pressure; the expansive maps
are treated in `TauCeti.Dynamics.Expansive.Pressure`.

## Main results

* `TauCeti.pressureNetSum_le_pressureNetSum_add_of_window`,
  `TauCeti.pressureNetSum_le_pressureNetSum_add_of_forward_window`: the comparison of pressure sums
  for a two-sided and for a forward window.
* `TauCeti.topologicalPressure_eq_netPressureEntourage_of_window`: such comparisons at every scale
  of a basis of the uniformity compute the pressure at the single scale `V`.

## References

* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, proof of Theorem 7.11, for the zero potential.
-/

public section

open Dynamics ExpGrowth Function Set
open scoped ENNReal Uniformity

namespace TauCeti

variable {X : Type*} {φ : X → ℝ} {U V : SetRel X X} {N : ℕ}

/-- **Comparison of pressure sums through a two-sided window.** Let `T` be a permutation and `U`,
`V` relations such that a pair is `U`-related as soon as its images under `T ^ i` are `V`-related
for all `|i| ≤ N`. Then the pressure sums of a nonnegative potential at `U` and time `n` are at most
those at `V` and time `n + 2 N`. -/
theorem pressureNetSum_le_pressureNetSum_add_of_window (T : Equiv.Perm X) (hφ : 0 ≤ φ)
    (hwin : ∀ x y, (∀ i : ℤ, |i| ≤ N → ((T ^ i) x, (T ^ i) y) ∈ V) → (x, y) ∈ U) (n : ℕ) :
    pressureNetSum T φ U n ≤ pressureNetSum T φ V (n + 2 * N) := by
  classical
  refine pressureNetSum_le_iff.2 fun s hs ↦ ?_
  have hinj : Injective (T ^ (-(N : ℤ))) := Equiv.injective _
  have hnet : IsDynNetIn T univ V (n + 2 * N) (s.image (T ^ (-(N : ℤ))) : Finset X) := by
    rw [Finset.coe_image]
    exact hs.image_zpow_neg_of_window hwin
  refine le_trans ?_ hnet.sum_le_pressureNetSum
  rw [Finset.sum_image hinj.injOn]
  refine Finset.sum_le_sum fun x _ ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hx : T^[N] ((T ^ (-(N : ℤ))) x) = x := by
    rw [Equiv.Perm.iterate_eq_pow, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
    simp
  rw [show n + 2 * N = N + (n + N) by ring, birkhoffSum_add_right_apply, hx,
    birkhoffSum_add_right_apply]
  have hnonneg (m : ℕ) (y : X) : 0 ≤ birkhoffSum T φ m y := Finset.sum_nonneg fun _ _ ↦ hφ _
  linarith [hnonneg N ((T ^ (-(N : ℤ))) x), hnonneg N (T^[n] x)]

/-- **Comparison of pressure sums through a forward window.** Let `T` be a map and `U`, `V`
relations such that a pair is `U`-related as soon as its images under `T^[i]` are `V`-related
for all `i ≤ N`. Then the pressure sums of a nonnegative potential at `U` and time `n` are at most
those at `V` and time `n + N`. -/
theorem pressureNetSum_le_pressureNetSum_add_of_forward_window (T : X → X) (hφ : 0 ≤ φ)
    (hwin : ∀ x y, (∀ i ≤ N, (T^[i] x, T^[i] y) ∈ V) → (x, y) ∈ U) (n : ℕ) :
    pressureNetSum T φ U n ≤ pressureNetSum T φ V (n + N) := by
  refine pressureNetSum_le_iff.2 fun s hs ↦
    le_trans (Finset.sum_le_sum fun x _ ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      (hs.of_forward_window hwin).sum_le_pressureNetSum
  rw [birkhoffSum_add_right_apply]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ hφ _)

variable [UniformSpace X]

/-- **Pressure at a single scale.** Let `V ∈ 𝓤 X`, let `s` be a basis of the uniformity, and let
`φ + c` be nonnegative. If for each `s i` some time shift `N` bounds the pressure sums of `φ + c` at
`s i` and time `n` by those at `V` and time `n + N`, then the pressure of `φ` is the growth rate of
its pressure sums at `V`. -/
theorem topologicalPressure_eq_netPressureEntourage_of_window {ι : Sort*} {p : ι → Prop}
    {s : ι → SetRel X X} (hb : (𝓤 X).HasBasis p s) {T : X → X} (hV : V ∈ 𝓤 X) {c : ℝ}
    (hφ : ∀ x, 0 ≤ φ x + c)
    (hwin : ∀ i, p i → ∃ N : ℕ, ∀ n, pressureNetSum T (fun x ↦ φ x + c) (s i) n ≤
      pressureNetSum T (fun x ↦ φ x + c) V (n + N)) :
    topologicalPressure T φ = netPressureEntourage T φ V := by
  refine le_antisymm ?_ (netPressureEntourage_le_topologicalPressure hV)
  rw [topologicalPressure_eq_iSup_basis hb]
  refine iSup₂_le fun i hi ↦ ?_
  obtain ⟨N, hN⟩ := hwin i hi
  refine (EReal.addLECancellable_coe c).add_le_add_iff_right.1 ?_
  rw [← netPressureEntourage_add_const, ← netPressureEntourage_add_const]
  simp only [netPressureEntourage_def]
  exact (expGrowthSup_monotone hN).trans_eq
    (Monotone.expGrowthSup_comp_add (pressureNetSum_monotone_time (φ := fun x ↦ φ x + c) hφ T V) N)

end TauCeti
