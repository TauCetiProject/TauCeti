/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Incidence.AxisParallelLines
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Grids and sharpness of the joints theorem

The coordinate lines of a grid with side length `k` in dimension `d ≥ 2` give
`d * k ^ (d - 1)` distinct lines with exactly `k ^ d` joints. Over an infinite field
this rules out every exponent below `d / (d - 1)` in `Finset.card_pow_le_of_isJoint`.

The spanning condition in the definition of a joint matters even for three distinct
lines through the origin in three dimensions. They can all lie in a coordinate plane.
-/

public section

open AffineSubspace

namespace TauCeti.Examples.Joints

open Finset Filter

/-- Over an infinite ring satisfying the strong rank condition, a bound on the number of
joints of `n` lines by `C * n ^ r` fails for every real exponent `r < d / (d - 1)` in
dimension `d ≥ 2`. -/
theorem exists_mul_card_rpow_lt_card_of_lt (K σ : Type*) [Ring K]
    [StrongRankCondition K] [Infinite K] [Fintype σ] [Nontrivial σ] {r : ℝ}
    (hr : r < Fintype.card σ / (Fintype.card σ - 1 : ℝ)) (C : ℝ) :
    ∃ (L : Finset (AffineSubspace K (σ → K))) (J : Finset (σ → K)),
      (∀ ℓ ∈ L, Module.finrank K ℓ.direction = 1) ∧
      (∀ x, x ∈ J ↔ L.IsJoint x) ∧ C * (#L : ℝ) ^ r < #J := by
  classical
  let d := Fintype.card σ
  have hd : 1 < d := Fintype.one_lt_card
  have hpos : 0 < (d : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hd)
  have hgap : 0 < (d : ℝ) - (↑(d - 1) : ℝ) * r := by
    rw [Nat.cast_sub hd.le, Nat.cast_one, sub_pos, mul_comm]
    exact (lt_div_iff₀ hpos).mp hr
  -- Choose the side length so the extra power of k absorbs the constant.
  have hgrowth := (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk, hlarge⟩ := ((eventually_gt_atTop 0).and
    (hgrowth.eventually (eventually_gt_atTop (C * (d : ℝ) ^ r)))).exists
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq K k
  refine ⟨S.axisParallelLines σ, Fintype.piFinset (fun _ ↦ S), ?_, ?_, ?_⟩
  · exact fun _ hℓ ↦ finrank_direction_of_mem_axisParallelLines hℓ
  · simp
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [Function.comp_apply, Real.rpow_sub hk', Real.rpow_natCast] at hlarge
    rw [card_axisParallelLines, Fintype.card_piFinset, hS, prod_const, card_univ]
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,
      ← Real.rpow_natCast_mul hk'.le]
    exact (lt_div_iff₀ (by positivity)).mp hlarge

open Classical in
/-- The four edges in each of the three coordinate directions of the binary cube
give twelve lines with eight joints. -/
example (K : Type*) [Ring K] [StrongRankCondition K] :
    let S : Finset K := {0, 1}
    let L := S.axisParallelLines (Fin 3)
    let J := Fintype.piFinset (fun _ : Fin 3 ↦ S)
    #L = 12 ∧ #J = 8 ∧ (∀ ℓ ∈ L, Module.finrank K ℓ.direction = 1) ∧
      ∀ x, x ∈ J ↔ L.IsJoint x := by
  refine ⟨?_, ?_, fun _ hℓ ↦ finrank_direction_of_mem_axisParallelLines hℓ, ?_⟩ <;> simp

open Submodule in
/-- Three distinct concurrent lines in the plane `x₂ = 0` in three dimensions have no
joint, even over a field with two elements. -/
theorem exists_three_concurrent_lines_not_isJoint (K : Type*) [Ring K] [StrongRankCondition K] :
    ∃ L : Finset (AffineSubspace K (Fin 3 → K)), #L = 3 ∧
      (∀ ℓ ∈ L, 0 ∈ ℓ ∧ Module.finrank K ℓ.direction = 1 ∧
        ℓ.direction ≤ LinearMap.ker (LinearMap.proj 2)) ∧ ∀ x, ¬ L.IsJoint x := by
  classical
  let line (v : Fin 3 → K) := mk' (0 : Fin 3 → K) (K ∙ v)
  let a : Fin 3 → K := Pi.single 0 1
  let b : Fin 3 → K := Pi.single 1 1
  let L : Finset (AffineSubspace K (Fin 3 → K)) := {line a, line b, line (a + b)}
  have hne {u v : Fin 3 → K} (i : Fin 3) (hu : u i = 0) (hv : v i = 1) :
      line u ≠ line v := by
    intro h
    have he := congrArg direction h
    simp only [line, direction_mk'] at he
    have hm : v ∈ K ∙ u := he.symm ▸ mem_span_singleton_self v
    obtain ⟨c, hc⟩ := mem_span_singleton.mp hm
    simpa [hu, hv] using congrFun hc i
  have hL : ∀ ℓ ∈ L, 0 ∈ ℓ ∧ Module.finrank K ℓ.direction = 1 ∧
      ℓ.direction ≤ LinearMap.ker (LinearMap.proj 2) := by
    have hline {v : Fin 3 → K} (i : Fin 3) (hv : v i = 1) (hz : v 2 = 0) :
        0 ∈ line v ∧ Module.finrank K (line v).direction = 1 ∧
          (line v).direction ≤ LinearMap.ker (LinearMap.proj 2) := by
      refine ⟨self_mem_mk' _ _, ?_⟩
      dsimp only [line]
      rw [direction_mk', span_singleton_le_iff_mem]
      refine ⟨?_, LinearMap.mem_ker.mpr hz⟩
      have hinj : Function.Injective (LinearMap.toSpanSingleton K _ v) := by
        intro c d h
        simpa [hv] using congrFun h i
      rw [← LinearMap.range_toSpanSingleton, LinearMap.finrank_range_of_inj hinj,
        Module.finrank_self]
    simp only [L, forall_mem_insert, mem_singleton, forall_eq]
    exact ⟨hline 0 (by simp [a]) (by simp [a]), hline 1 (by simp [b]) (by simp [b]),
      hline 0 (by simp [a, b]) (by simp [a, b])⟩
  refine ⟨L, card_triple_eq_three_iff.mpr ?_, hL, ?_⟩
  · exact ⟨hne 1 (by simp [a]) (by simp [b]), hne 1 (by simp [a]) (by simp [a, b]),
      hne 0 (by simp [b]) (by simp [a, b])⟩
  · intro x hx
    have htop := isJoint_iff.mp hx _ fun ℓ hℓ _ ↦ (hL ℓ hℓ).2.2
    have h := LinearMap.congr_fun (LinearMap.ker_eq_top.mp htop) (1 : Fin 3 → K)
    simp at h

end TauCeti.Examples.Joints
