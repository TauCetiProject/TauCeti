/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Derivatives of a smooth function of `t` and a power of `t`

Let `0 ≤ β ≤ 1`, and let `Φ` be of class `C^m` on the closed rectangle `[0, T] × [0, T^β]`. The
function `t ↦ Φ(t, t^β)` is `C^m` on `(0, T]`, but for `0 < β < 1` its derivatives are in general
unbounded at `0`. For `0 ≤ β ≤ 1` the derivative of order `j`, `1 ≤ j ≤ m`, is at most a constant
times `t^(β - j)`, which for `0 < β < 1` is the growth of the derivative of `t^β` itself. Solutions
of weakly singular Volterra equations have this form, with `β = 1 - α` for a kernel with the
singularity `(t - s)^(-α)`.

## Main results

* `ContDiffOn.exists_norm_iteratedDerivWithin_comp_rpow_le`: the bound of the derivatives of
  `t ↦ Φ(t, t^β)` on `(0, T]`.
-/

public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T β : ℝ}

/-- On `(0, T]` the derivative of order `k` of `t^γ` is `O(t^(β - k))` for every `β ≤ γ`. -/
private theorem exists_norm_iteratedFDerivWithin_rpow_le (T : ℝ) {γ : ℝ} (hβγ : β ≤ γ) (k : ℕ) :
    ∃ C ≥ 0, ∀ t ∈ Ioc 0 T,
      ‖iteratedFDerivWithin ℝ k (fun t : ℝ ↦ t ^ γ) (Ioc 0 T) t‖ ≤ C * t ^ (β - k) := by
  refine ⟨|(descPochhammer ℝ k).eval γ| * |T| ^ (γ - β), by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Ioc 0 T) (Real.contDiffAt_rpow_const_of_ne ht0.ne') ht, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
    show γ - k = (γ - β) + (β - k) by ring, Real.rpow_add ht0, ← mul_assoc]
  gcongr
  exact ht.2.trans (le_abs_self T)

/-- On `(0, T]` the derivative of order `k` of `t ↦ (t, t^β)` is `O(t^(δ - k))` for `δ ≤ 1` and
`δ ≤ β`. -/
private theorem exists_norm_iteratedFDerivWithin_graph_rpow_le (T : ℝ) {δ : ℝ} (hδ : δ ≤ 1)
    (hδβ : δ ≤ β) (k : ℕ) :
    ∃ C ≥ 0, ∀ t ∈ Ioc 0 T,
      ‖iteratedFDerivWithin ℝ k (fun t : ℝ ↦ (t, t ^ β)) (Ioc 0 T) t‖ ≤ C * t ^ (δ - k) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_iteratedFDerivWithin_rpow_le T hδ k
  obtain ⟨C₂, -, h₂⟩ := exists_norm_iteratedFDerivWithin_rpow_le T hδβ k
  simp only [Real.rpow_one] at h₁
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  rw [iteratedFDerivWithin_prodMk (n := k) (f := fun t : ℝ ↦ t) contDiffWithinAt_id
    (Real.contDiffAt_rpow_const_of_ne ht0.ne').contDiffWithinAt (uniqueDiffOn_Ioc 0 T) ht le_rfl,
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le ((h₁ t ht).trans (by gcongr; exact le_max_left _ _))
    ((h₂ t ht).trans (by gcongr; exact le_max_right _ _))

private theorem contDiffOn_graph_rpow (T β : ℝ) (m : ℕ) :
    ContDiffOn ℝ m (fun t : ℝ ↦ (t, t ^ β)) (Ioc 0 T) :=
  contDiffOn_id.prodMk fun _ ht ↦
    (Real.contDiffAt_rpow_const_of_ne ht.1.ne').contDiffWithinAt

private theorem mapsTo_graph_rpow (T : ℝ) (hβ : 0 ≤ β) :
    MapsTo (fun t : ℝ ↦ (t, t ^ β)) (Ioc 0 T) (Icc 0 T ×ˢ Icc 0 (T ^ β)) := fun _ ht ↦
  ⟨Ioc_subset_Icc_self ht, Real.rpow_nonneg ht.1.le _, Real.rpow_le_rpow ht.1.le ht.2 hβ⟩

private theorem uniqueDiffOn_rectangle_rpow (hT : 0 < T) (β : ℝ) :
    UniqueDiffOn ℝ (Icc 0 T ×ˢ Icc 0 (T ^ β)) :=
  (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc (Real.rpow_pos_of_pos hT β))

/-- The derivative of order `k ≤ m` of `t ↦ Ψ(t, t^β)` is `O(t^(-k))` for `Ψ` of class `C^m`. -/
private theorem exists_norm_iteratedFDerivWithin_comp_graph_rpow_le (hβ0 : 0 ≤ β) {m k : ℕ}
    (hk : k ≤ m) {Ψ : ℝ × ℝ → E}
    (hΨ : ContDiffOn ℝ m Ψ (Icc 0 T ×ˢ Icc 0 (T ^ β))) :
    ∃ C ≥ 0, ∀ t ∈ Ioc 0 T,
      ‖iteratedFDerivWithin ℝ k (Ψ ∘ fun t : ℝ ↦ (t, t ^ β)) (Ioc 0 T) t‖ ≤ C * (t ^ k)⁻¹ := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, le_rfl, fun t ht ↦ absurd (ht.1.trans_le ht.2) hT.not_gt⟩
  have hU := uniqueDiffOn_rectangle_rpow hT β
  choose P hP using fun i : Fin (k + 1) ↦
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hΨ.continuousOn_iteratedFDerivWithin
        (by exact_mod_cast (Nat.le_of_lt_succ i.isLt).trans hk) hU)
  choose Q hQ0 hQ using exists_norm_iteratedFDerivWithin_graph_rpow_le T zero_le_one hβ0
  obtain ⟨P', hP'⟩ := (Set.finite_range P).bddAbove
  let A := 1 + ∑ i ∈ Finset.range (k + 1), Q i
  have hA : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hQ0 i)
  refine ⟨k.factorial * |P'| * A ^ k, by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  refine (norm_iteratedFDerivWithin_comp_le hΨ (contDiffOn_graph_rpow T β m) (by exact_mod_cast hk)
    hU (uniqueDiffOn_Ioc 0 T) (mapsTo_graph_rpow T hβ0) ht (C := |P'|) (D := A / t)
    (fun i hi ↦ (hP ⟨i, Nat.lt_succ_of_le hi⟩ _ (mapsTo_graph_rpow T hβ0 ht)).trans
      ((hP' (mem_range_self _)).trans (le_abs_self _))) fun i hi1 hi ↦ ?_).trans_eq
    (by rw [div_pow, div_eq_mul_inv, mul_assoc _ (A ^ k)])
  calc _ ≤ Q i * t ^ (0 - i : ℝ) := hQ i t ht
    _ = Q i / t ^ i := by rw [zero_sub, Real.rpow_neg ht0.le, Real.rpow_natCast, div_eq_mul_inv]
    _ ≤ A ^ i / t ^ i := by
      gcongr
      calc Q i ≤ ∑ i ∈ Finset.range (k + 1), Q i :=
          Finset.single_le_sum (fun i _ ↦ hQ0 i) (Finset.mem_range_succ_iff.2 hi)
        _ ≤ A := le_add_of_nonneg_left zero_le_one
        _ ≤ A ^ i := le_self_pow₀ hA (Nat.one_le_iff_ne_zero.1 hi1)
    _ = (A / t) ^ i := (div_pow _ _ _).symm

/-- The derivative of `t ↦ Φ(t, t^β)` on `(0, T]` is `Φ'(t, t^β)` applied to the derivative of
`t ↦ (t, t^β)`. -/
private theorem derivWithin_comp_graph_rpow (hβ : 0 ≤ β) {Φ : ℝ × ℝ → E}
    (hΦ : DifferentiableOn ℝ Φ (Icc 0 T ×ˢ Icc 0 (T ^ β))) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    derivWithin (Φ ∘ fun t : ℝ ↦ (t, t ^ β)) (Ioc 0 T) t =
      (fderivWithin ℝ Φ (Icc 0 T ×ˢ Icc 0 (T ^ β)) ∘ fun t : ℝ ↦ (t, t ^ β)) t
        (derivWithin (fun t : ℝ ↦ (t, t ^ β)) (Ioc 0 T) t) :=
  fderivWithin_comp_derivWithin t (hΦ _ (mapsTo_graph_rpow T hβ ht))
    ((contDiffOn_graph_rpow T β 1).differentiableOn (by simp) t ht) (mapsTo_graph_rpow T hβ)

/-- For `0 ≤ β ≤ 1` and `Φ` of class `C^m` on the closed rectangle `[0, T] × [0, T^β]`, the
derivative of order `j` of `t ↦ Φ(t, t^β)` on `(0, T]` is at most a constant times `t^(β - j)`,
for `1 ≤ j ≤ m`. -/
theorem ContDiffOn.exists_norm_iteratedDerivWithin_comp_rpow_le {m j : ℕ} {Φ : ℝ × ℝ → E}
    (hΦ : ContDiffOn ℝ m Φ (Icc 0 T ×ˢ Icc 0 (T ^ β))) (hβ : β ∈ Icc (0 : ℝ) 1)
    (hj : j ∈ Icc 1 m) :
    ∃ C ≥ 0, ∀ t ∈ Ioc 0 T,
      ‖iteratedDerivWithin j (fun t : ℝ ↦ Φ (t, t ^ β)) (Ioc 0 T) t‖ ≤ C * t ^ (β - j) := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, le_rfl, fun t ht ↦ absurd (ht.1.trans_le ht.2) hT.not_gt⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Set.mem_Icc.1 hj).1
  have hU := uniqueDiffOn_rectangle_rpow hT β
  have hs := uniqueDiffOn_Ioc 0 T
  let γ : ℝ → ℝ × ℝ := fun t ↦ (t, t ^ β)
  have hγ := contDiffOn_graph_rpow T β m
  have hm0 : m ≠ 0 := by have := (Set.mem_Icc.1 hj).2; lia
  have hΦ' : ContDiffOn ℝ k (fderivWithin ℝ Φ (Icc 0 T ×ˢ Icc 0 (T ^ β))) _ :=
    hΦ.fderivWithin hU (by exact_mod_cast hj.2)
  choose! P hP0 hP using fun i (hi : i ≤ k) ↦
    exists_norm_iteratedFDerivWithin_comp_graph_rpow_le hβ.1 hi hΦ'
  choose Q hQ0 hQ using exists_norm_iteratedFDerivWithin_graph_rpow_le T hβ.2 (le_refl β)
  refine ⟨∑ i ∈ Finset.range (k + 1), k.choose i * P i * Q (k - i + 1),
    Finset.sum_nonneg fun i hi ↦ ?_, fun t ht ↦ ?_⟩
  · have := hP0 i (Finset.mem_range_succ_iff.1 hi)
    have := hQ0 (k - i + 1)
    positivity
  have ht0 : 0 < t := ht.1
  have hγ' : ContDiffOn ℝ k (derivWithin γ (Ioc 0 T)) (Ioc 0 T) :=
    hγ.derivWithin hs (by exact_mod_cast hj.2)
  -- The function is `Φ ∘ γ`, by the definition of the composition.
  rw [show (fun t : ℝ ↦ Φ (t, t ^ β)) = Φ ∘ γ from rfl, iteratedDerivWithin_succ',
    iteratedDerivWithin_congr (fun t ht ↦ derivWithin_comp_graph_rpow hβ.1
      (hΦ.differentiableOn (by exact_mod_cast hm0)) ht) ht,
    ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  refine (norm_iteratedFDerivWithin_clm_apply (hΦ'.comp (contDiffOn_graph_rpow T β k)
    (mapsTo_graph_rpow T hβ.1)) hγ' hs ht le_rfl).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik := Finset.mem_range_succ_iff.1 hi
  have h₂ : ‖iteratedFDerivWithin ℝ (k - i) (derivWithin γ (Ioc 0 T)) (Ioc 0 T) t‖ ≤
      Q (k - i + 1) * t ^ (β - (k - i + 1 : ℕ)) := by
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, ← iteratedDerivWithin_succ',
      ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    exact hQ _ t ht
  have hpow : (t ^ i)⁻¹ * t ^ (β - (k - i + 1 : ℕ)) = t ^ (β - (k + 1 : ℕ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
    congr 1
    push_cast [hik]
    ring
  have := hP0 i hik
  calc _ ≤ k.choose i * (P i * (t ^ i)⁻¹) * (Q (k - i + 1) * t ^ (β - (k - i + 1 : ℕ))) := by
        gcongr
        exact hP i hik t ht
    _ = _ := by rw [← hpow]; ring
