/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.NBody.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Lagrange-Jacobi identity and bounded motions

Along a solution `(x, v)` of the Newtonian `n`-body problem, the moment of inertia
`I = Σ mⱼ ‖xⱼ‖²` has derivative `2 Σ mⱼ ⟪xⱼ, vⱼ⟫`, and the virial `J = Σ mⱼ ⟪xⱼ, vⱼ⟫` has
derivative `2T - U`, with `T` the kinetic energy and `U` the force function. So `Ï = 4T - 2U`
(the first identity is `TauCeti.NBody.hasDerivWithinAt_inertia`). This holds for all real
masses and about every origin, because the forces sum to zero.

As a consequence, a solution on `[0, ∞)` with nonnegative masses, two of them positive, total
momentum `0` and bounded mutual distances has negative energy: otherwise `Ï ≥ ε > 0` and the
moment of inertia about the centre of mass would grow quadratically.

## Main statements

* `TauCeti.NBody.IsSolutionOn.hasDerivWithinAt_sum_mul_inner_sub`,
  `TauCeti.NBody.IsSolutionOn.hasDerivWithinAt_sum_mul_inner`: the **Lagrange-Jacobi identity**,
  the derivative `2T - U` of the virial about an arbitrary origin and about the origin.
* `TauCeti.NBody.IsSolutionOn.energy_neg_of_bounded`: bounded motions with total momentum `0`
  have negative energy.

## References

* S. B. Volchan, *Some insights from total collapse*, arXiv:0803.2258v1 (2008), the
  Lagrange-Jacobi lemma, p. 7, eq. (6), which reads `Ï' = 2T - U` for `I' = I/2`.
* R. Montgomery, *The three-body problem and the shape sphere*, arXiv:1402.0841v1 (2014),
  Exercise 3(B), p. 5, and Corollary 1, p. 7.
-/
public section

noncomputable section

namespace TauCeti.NBody

open Finset Metric Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

namespace IsSolutionOn

variable {m : Fin n → ℝ} {x v : ℝ → Fin n → E} {s : Set ℝ}

/-- **The Lagrange-Jacobi identity.** Along a solution, the virial `Σ mⱼ ⟪xⱼ - c, vⱼ⟫` about an
arbitrary origin `c` has derivative `2T - U`. With `hasDerivWithinAt_inertia` this gives
`Ï = 4T - 2U` for the moment of inertia about `c`. -/
theorem hasDerivWithinAt_sum_mul_inner_sub (h : IsSolutionOn m x v s) (c : E) {t : ℝ}
    (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ ∑ j, m j * ⟪x τ j - c, v τ j⟫)
      (2 * kineticEnergy m (v t) - forceFunction m (x t)) s t := by
  have hx := hasDerivWithinAt_pi.1 (h.hasDerivWithinAt_pos t ht)
  have hv := hasDerivWithinAt_pi.1 (h.hasDerivWithinAt_vel t ht)
  have hJ := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦
    (((hx j).sub_const c).inner ℝ (hv j)).const_mul (m j)
  convert hJ using 1
  have hE := sum_mul_inner_sub_newtonAccel m (x t) c
  simp only [mul_add, sum_add_distrib, real_inner_self_eq_norm_sq, kineticEnergy_def]
  linarith

/-- **The Lagrange-Jacobi identity** about the origin: along a solution, the virial
`Σ mⱼ ⟪xⱼ, vⱼ⟫` has derivative `2T - U`. -/
theorem hasDerivWithinAt_sum_mul_inner (h : IsSolutionOn m x v s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ ∑ j, m j * ⟪x τ j, v τ j⟫)
      (2 * kineticEnergy m (v t) - forceFunction m (x t)) s t := by
  simpa only [sub_zero] using h.hasDerivWithinAt_sum_mul_inner_sub 0 ht

/-- If the energy is nonnegative and the force function is at least `δ` on `[0, ∞)`, the
moment of inertia `I` about any origin `c` grows at least quadratically:
`I(t) ≥ I(0) + 2 K(0) t + δ t²`, with `K = Σ mⱼ ⟪xⱼ - c, vⱼ⟫` the virial about `c`. -/
private theorem inertia_sub_ge (h : IsSolutionOn m x v (Ici 0)) (c : E) {δ : ℝ}
    (hH : 0 ≤ energy m (x 0) (v 0)) (hU : ∀ t, 0 ≤ t → δ ≤ forceFunction m (x t)) {t : ℝ}
    (ht : 0 ≤ t) :
    inertia m (fun j ↦ x 0 j - c) + 2 * (∑ j, m j * ⟪x 0 j - c, v 0 j⟫) * t + δ * t ^ 2 ≤
      inertia m (fun j ↦ x t j - c) := by
  have hK (τ : ℝ) (hτ : τ ∈ Ici (0 : ℝ)) := h.hasDerivWithinAt_sum_mul_inner_sub c hτ
  -- The derivative `2T - U = 2H + U` of the virial `K` about `c` is at least `δ`.
  have hK' (τ : ℝ) (hτ : τ ∈ Ici (0 : ℝ)) :
      δ ≤ 2 * kineticEnergy m (v τ) - forceFunction m (x τ) := by
    have hE := energy_eq h ordConnected_Ici self_mem_Ici hτ
    rw [energy_def] at hE
    linarith [hU τ hτ]
  have hI (τ : ℝ) (hτ : τ ∈ Ici (0 : ℝ)) := hasDerivWithinAt_inertia m
    (hasDerivWithinAt_pi.2 fun j ↦
      (hasDerivWithinAt_pi.1 (h.hasDerivWithinAt_pos τ hτ) j).sub_const c)
  have hIci {τ : ℝ} (hτ : τ ∈ Ico 0 t) : Ici τ ⊆ Ici 0 := Ici_subset_Ici.2 hτ.1
  have hIcc : Icc 0 t ⊆ Ici 0 := Icc_subset_Ici_self
  -- First comparison: `K(τ) ≥ K(0) + δ τ` on `[0, t]`.
  have hKlow : ∀ τ ∈ Icc 0 t,
      ∑ j, m j * ⟪x 0 j - c, v 0 j⟫ + δ * τ ≤ ∑ j, m j * ⟪x τ j - c, v τ j⟫ :=
    image_le_of_deriv_right_le_deriv_boundary
      (f := fun τ ↦ ∑ j, m j * ⟪x 0 j - c, v 0 j⟫ + δ * τ) (f' := fun _ ↦ δ)
      (B := fun τ ↦ ∑ j, m j * ⟪x τ j - c, v τ j⟫) (by fun_prop)
      (fun τ _ ↦ by
        simpa using (((hasDerivAt_id' τ).const_mul δ).const_add
          (∑ j, m j * ⟪x 0 j - c, v 0 j⟫)).hasDerivWithinAt)
      (by simp) (fun τ hτ ↦ (hK τ (hIcc hτ)).continuousWithinAt.mono hIcc)
      (fun τ hτ ↦ (hK τ (hIci hτ self_mem_Ici)).mono (hIci hτ))
      (fun τ hτ ↦ hK' τ (hIci hτ self_mem_Ici))
  -- Second comparison: `I(τ) ≥ I(0) + 2 K(0) τ + δ τ²` on `[0, t]`.
  refine image_le_of_deriv_right_le_deriv_boundary
    (f := fun τ ↦ inertia m (fun j ↦ x 0 j - c) + 2 * (∑ j, m j * ⟪x 0 j - c, v 0 j⟫) * τ +
      δ * τ ^ 2) (B := fun τ ↦ inertia m (fun j ↦ x τ j - c))
    (f' := fun τ ↦ 2 * (∑ j, m j * ⟪x 0 j - c, v 0 j⟫) + 2 * δ * τ) (by fun_prop)
    (fun τ _ ↦ ?_) (by simp) (fun τ hτ ↦ (hI τ (hIcc hτ)).continuousWithinAt.mono hIcc)
    (fun τ hτ ↦ (hI τ (hIci hτ self_mem_Ici)).mono (hIci hτ))
    (fun τ hτ ↦ ?_) ⟨ht, le_rfl⟩
  · have hd := (((hasDerivAt_id' τ).const_mul (2 * ∑ j, m j * ⟪x 0 j - c, v 0 j⟫)).const_add
      (inertia m (fun j ↦ x 0 j - c))).add ((hasDerivAt_pow 2 τ).const_mul δ)
    convert hd.hasDerivWithinAt (s := Ici τ) using 1
    norm_num
    ring
  · linarith [hKlow τ (Ico_subset_Icc_self hτ)]

/-- **Bounded motions have negative energy.** Let `(x, v)` be a solution on `[0, ∞)` with
nonnegative masses, two of them positive, total momentum `0`, and all mutual distances bounded
on `[0, ∞)`. Then the energy is negative. -/
theorem energy_neg_of_bounded (h : IsSolutionOn m x v (Ici 0)) (hm : ∀ k, 0 ≤ m k)
    {i j : Fin n} (hij : i ≠ j) (hi : 0 < m i) (hj : 0 < m j)
    (hP : totalMomentum m (v 0) = 0) (hR : ∃ R, ∀ t, 0 ≤ t → ∀ k l, ‖x t k - x t l‖ ≤ R) :
    energy m (x 0) (v 0) < 0 := by
  obtain ⟨R, hR⟩ := hR
  have hM : 0 < ∑ k, m k := sum_pos' (fun k _ ↦ hm k) ⟨i, Finset.mem_univ i, hi⟩
  -- The centre of mass `c` stays fixed and lies within `R` of every body.
  have hc (t : ℝ) (ht : 0 ≤ t) (k : Fin n) : ‖x t k - univ.centerMass m (x 0)‖ ≤ R := by
    have hS := (totalMomentum_eq h ordConnected_Ici self_mem_Ici (mem_Ici.2 ht)).2
    rw [hP, smul_zero, add_zero] at hS
    have hfix : univ.centerMass m (x t) = univ.centerMass m (x 0) := by
      simp only [Finset.centerMass, hS]
    have hmem : univ.centerMass m (x t) ∈ closedBall (x t k) R :=
      (convex_closedBall _ _).centerMass_mem (fun l _ ↦ hm l) hM fun l _ ↦ by
        rw [mem_closedBall, dist_eq_norm]
        exact hR t ht l k
    rwa [mem_closedBall, dist_eq_norm, norm_sub_rev, hfix] at hmem
  have hI (t : ℝ) (ht : 0 ≤ t) :
      inertia m (fun k ↦ x t k - univ.centerMass m (x 0)) ≤ (∑ k, m k) * R ^ 2 := by
    rw [inertia_def, sum_mul]
    exact sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc t ht k) 2) (hm k)
  -- The force function is at least `δ = mᵢ mⱼ / R > 0`.
  have hr (t : ℝ) (ht : 0 ≤ t) : 0 < ‖x t i - x t j‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 ((h.injective t (mem_Ici.2 ht)).ne hij))
  have hRpos : 0 < R := (hr 0 le_rfl).trans_le (hR 0 le_rfl i j)
  have hδ : 0 < m i * m j / R := div_pos (mul_pos hi hj) hRpos
  have hU (t : ℝ) (ht : 0 ≤ t) : m i * m j / R ≤ forceFunction m (x t) :=
    (div_le_div_of_nonneg_left (mul_pos hi hj).le (hr t ht) (hR t ht i j)).trans
      (mul_div_norm_sub_le_forceFunction hm (x t) i j)
  -- Otherwise the moment of inertia about `c` grows quadratically, against its bound.
  by_contra hH
  set δ := m i * m j / R
  set K₀ := ∑ k, m k * ⟪x 0 k - univ.centerMass m (x 0), v 0 k⟫
  set B := (∑ k, m k) * R ^ 2
  have hB : 0 ≤ B := mul_nonneg hM.le (sq_nonneg R)
  set τ := (2 * |K₀| + B) / δ + 1
  have hτ : 1 ≤ τ := le_add_of_nonneg_left (div_nonneg (by positivity) hδ.le)
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ
  have hδτ : 2 * |K₀| + B + δ ≤ δ * τ := by
    rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one]
  -- `I(τ) ≥ I(0) + 2 K₀ τ + δ τ² ≥ 0 - 2 |K₀| τ + (2 |K₀| + B + δ) τ ≥ B + δ > B`.
  have hlow := inertia_sub_ge h (univ.centerMass m (x 0)) (not_lt.1 hH) hU hτ0
  have hI0 := inertia_nonneg hm (fun k ↦ x 0 k - univ.centerMass m (x 0))
  have hsq : (2 * |K₀| + B + δ) * τ ≤ δ * τ ^ 2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδτ hτ0
  linarith [hI τ hτ0, hsq, mul_le_mul_of_nonneg_right (neg_abs_le K₀) hτ0,
    le_mul_of_one_le_right hB hτ, le_mul_of_one_le_right hδ.le hτ]

end IsSolutionOn

end TauCeti.NBody
