/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# The Schwartz closed unit ball

This file defines the seminorm-normalized closed unit ball `schwartzUnitClosedBall E G N` of
Schwartz functions, used to normalize test functions in the grand maximal function. It is compared
with the class of Schwartz functions `φ` with `(1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m φ x‖ ≤ 1` for all
`x` and all `m ≤ N`: the ball contains this class
(`mem_schwartzUnitClosedBall_of_one_add_norm_pow_mul_norm_iteratedFDeriv_le`), and every function in
the ball satisfies the same bounds with `2 ^ N` in place of `1`
(`one_add_norm_pow_mul_norm_iteratedFDeriv_le_of_mem_schwartzUnitClosedBall`). This class is a
variant of the class `𝔉_N` of Stein's book, which bounds the partial derivatives `∂^β φ`, `|β| ≤ N`,
and not the norms of the full derivatives; no comparison with `𝔉_N` itself is proved here.

## Main declarations

* `TauCeti.schwartzUnitClosedBall`: the seminorm-normalized closed unit ball, defined as
  the closed unit ball of the finite supremum of `schwartzSeminormFamily ℝ E G` over `k, m ≤ N`,
  with membership, antitonicity, and two-sided comparison with the
  `(1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m φ x‖` normalization.
* `TauCeti.schwartzUnitClosedBall_eq_closedBall`: unfolding to `Seminorm.closedBall`.
* `TauCeti.exists_mem_schwartzUnitClosedBall_smul_eq`: every Schwartz function is the value of the
  defining seminorm times an element of the ball.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter III, §1.2.
-/

public section

namespace TauCeti

open scoped SchwartzMap

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The seminorm-normalized closed unit ball of `𝓢(E, G)`: the closed unit ball of the finite
supremum of `schwartzSeminormFamily ℝ E G` over `k, m ≤ N`. For its comparison with the
normalization `(1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m φ x‖ ≤ 1`, `m ≤ N`, see
`mem_schwartzUnitClosedBall_of_one_add_norm_pow_mul_norm_iteratedFDeriv_le` and
`one_add_norm_pow_mul_norm_iteratedFDeriv_le_of_mem_schwartzUnitClosedBall`. -/
noncomputable def schwartzUnitClosedBall (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (N : ℕ) : Set 𝓢(E, G) :=
  Seminorm.closedBall ((Finset.Iic (N, N)).sup (schwartzSeminormFamily ℝ E G)) 0 1

/-- Unfolding lemma for `TauCeti.schwartzUnitClosedBall`. -/
theorem schwartzUnitClosedBall_eq_closedBall (N : ℕ) :
    schwartzUnitClosedBall E G N =
      Seminorm.closedBall ((Finset.Iic (N, N)).sup (schwartzSeminormFamily ℝ E G)) 0 1 := (rfl)

/-- Membership in `schwartzUnitClosedBall`. -/
@[simp]
theorem mem_schwartzUnitClosedBall {N : ℕ} {φ : 𝓢(E, G)} :
    φ ∈ schwartzUnitClosedBall E G N ↔
      ∀ k ≤ N, ∀ m ≤ N, SchwartzMap.seminorm ℝ k m φ ≤ 1 := by
  rw [schwartzUnitClosedBall, Seminorm.closedBall_finset_sup_eq_iInter _ _ _ zero_le_one]
  simp only [Set.mem_iInter, Finset.mem_Iic, Seminorm.mem_closedBall_zero, Prod.forall,
    Prod.le_def, and_imp, SchwartzMap.schwartzSeminormFamily_apply]
  exact ⟨fun h k hk m hm => h k m hk hm, fun h k m hk hm => h k hk m hm⟩

/-- `schwartzUnitClosedBall` is antitone in the order `N`. -/
@[gcongr]
theorem schwartzUnitClosedBall_anti {M N : ℕ} (hMN : M ≤ N) :
    schwartzUnitClosedBall E G N ⊆ schwartzUnitClosedBall E G M :=
  Seminorm.closedBall_antitone <| Finset.sup_mono fun _ hp =>
    Finset.mem_Iic.2 ((Finset.mem_Iic.1 hp).trans (Prod.mk_le_mk.2 ⟨hMN, hMN⟩))

/-- Every Schwartz function `φ` is `p φ • ψ` for some `ψ ∈ schwartzUnitClosedBall E G N`, where `p`
is the finite supremum of `schwartzSeminormFamily ℝ E G` over `k, m ≤ N` that defines the ball. -/
theorem exists_mem_schwartzUnitClosedBall_smul_eq (N : ℕ) (φ : 𝓢(E, G)) :
    ∃ ψ ∈ schwartzUnitClosedBall E G N,
      (Finset.Iic (N, N)).sup (schwartzSeminormFamily ℝ E G) φ • ψ = φ := by
  have h0 : SchwartzMap.seminorm ℝ 0 0 φ ≤
      (Finset.Iic (N, N)).sup (schwartzSeminormFamily ℝ E G) φ := by
    rw [← SchwartzMap.schwartzSeminormFamily_apply]
    exact Seminorm.le_finset_sup_apply
      (Finset.mem_Iic.2 (Prod.mk_le_mk.2 ⟨Nat.zero_le N, Nat.zero_le N⟩))
  simp only [schwartzUnitClosedBall_eq_closedBall, Seminorm.mem_closedBall_zero]
  generalize (Finset.Iic (N, N)).sup (schwartzSeminormFamily ℝ E G) = p at h0 ⊢
  rcases eq_or_ne (p φ) 0 with h | h
  · have hφ : φ = 0 := by
      ext x
      simpa using (SchwartzMap.norm_le_seminorm ℝ φ x).trans (h0.trans h.le)
    exact ⟨0, by simp, by rw [smul_zero, hφ]⟩
  · refine ⟨(p φ)⁻¹ • φ, ?_, smul_inv_smul₀ h φ⟩
    rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg (apply_nonneg p φ), inv_mul_cancel₀ h]

/-- Every `φ ∈ schwartzUnitClosedBall E G N` satisfies the `(1 + ‖x‖) ^ N` derivative bound
`(1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m φ x‖ ≤ 2 ^ N` for all `m ≤ N` and `x : E`. -/
theorem one_add_norm_pow_mul_norm_iteratedFDeriv_le_of_mem_schwartzUnitClosedBall
    {N : ℕ} {φ : 𝓢(E, G)} (hφ : φ ∈ schwartzUnitClosedBall E G N) {m : ℕ} (hm : m ≤ N) (x : E) :
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m φ x‖ ≤ (2 : ℝ) ^ N := by
  rw [schwartzUnitClosedBall_eq_closedBall, Seminorm.mem_closedBall_zero] at hφ
  have hsup : (Finset.Iic (N, N)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) =
      (Finset.Iic (N, N)).sup (schwartzSeminormFamily ℝ E G) :=
    Finset.sup_congr rfl fun p _ => (SchwartzMap.schwartzSeminormFamily_apply ℝ E G p.1 p.2).symm
  refine (φ.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, N)) le_rfl hm x).trans ?_
  rw [hsup]
  exact mul_le_of_le_one_right (by positivity) hφ

/-- Every Schwartz function satisfying `(1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m φ x‖ ≤ 1` for all
`m ≤ N` and `x : E` belongs to `schwartzUnitClosedBall E G N`. -/
theorem mem_schwartzUnitClosedBall_of_one_add_norm_pow_mul_norm_iteratedFDeriv_le
    {N : ℕ} {φ : 𝓢(E, G)}
    (hφ : ∀ m ≤ N, ∀ x : E, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m φ x‖ ≤ 1) :
    φ ∈ schwartzUnitClosedBall E G N := by
  rw [mem_schwartzUnitClosedBall]
  intro k hk m hm
  refine SchwartzMap.seminorm_le_bound ℝ k m φ zero_le_one fun x => ?_
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m φ x‖
      ≤ (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ m φ x‖ := by
        gcongr
        exact le_add_of_nonneg_left zero_le_one
    _ ≤ (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m φ x‖ := by
        gcongr
        exact le_add_of_nonneg_right (norm_nonneg x)
    _ ≤ 1 := hφ m hm x

end TauCeti
