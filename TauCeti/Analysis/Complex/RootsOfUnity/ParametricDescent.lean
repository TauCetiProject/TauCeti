/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RootsOfUnity.Descent
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Complex.PowSubstitution
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# `C¹` descent of rotation-invariant functions with a parameter

Let `G (z, w)` be a function of a complex variable `z` and a parameter `w` in a real normed space,
invariant under the rotations `z ↦ ζ z` by the `m`-th roots of unity. For each `w` it descends
through `z ↦ z ^ m` to a function `h (x, w)`, with `h (z ^ m, w) = G (z, w)`
(`TauCeti.descendPow`). This file studies the regularity of `h` jointly in `(x, w)` when `G` is
only real differentiable, so that the removable singularity theorem is not available at `x = 0`.

* Away from the origin `h` is as smooth as `G` (`TauCeti.contDiffAt_descendPow_prod`), with
  derivative `Dh (z ^ m, w) (v, v') = DG (z, w) ((m z ^ (m - 1))⁻¹ v, v')`
  (`TauCeti.hasFDerivAt_descendPow_prod`).
* If `G = o(‖z‖ ^ m)`, and its derivatives in `z` and in `w` are `o(‖z‖ ^ (m - 1))` and `o(1)`,
  uniformly in `w`, then `h` is `C¹` across `x = 0`, where it vanishes together with its
  derivative; moreover `h = o(‖x‖)` and `Dh = o(1)` uniformly in `w`
  (`TauCeti.IsLittleOPowProd.contDiffOn_descendPow`,
  `TauCeti.IsLittleOPowProd.norm_descendPow_le`,
  `TauCeti.IsLittleOPowProd.norm_fderiv_descendPow_le`).

The hypotheses of the second statement are collected in the predicate `TauCeti.IsLittleOPowProd`,
which is stable under finite sums. It is meant for corrections which make branched curves
polynomial: a branch `z ↦ (z ^ m, f z)` is modified by a function of `(z ^ m, w)`, which has to be
constructed on the `z`-plane.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {G : ℂ × P → E}

/-! ### Away from the origin -/

section Descent

variable [NeZero m]

/-- Near `(z ^ m, w)`, `z ≠ 0`, the descent of `G` is `G` composed with a branch of the `m`-th
root. -/
private theorem exists_descendPow_eventuallyEq {P E : Type*} [NormedAddCommGroup P]
    {G : ℂ × P → E} (hG : ∀ z w, ∀ ζ : rootsOfUnity m ℂ,
      G (ζ • z, w) = G (z, w)) {z : ℂ} (hz : z ≠ 0) (w : P) :
    ∃ ρ : ℂ → ℂ, AnalyticAt ℂ ρ (z ^ m) ∧ ρ (z ^ m) = z ∧
      HasDerivAt ρ (m * z ^ (m - 1))⁻¹ (z ^ m) ∧
      (fun p : ℂ × P ↦ descendPow m (fun u ↦ G (u, p.2)) p.1) =ᶠ[𝓝 (z ^ m, w)]
        fun p ↦ G (ρ p.1, p.2) := by
  obtain ⟨ρ, hρ, hρz, hρpow⟩ :=
    exists_analyticAt_pow_eq (NeZero.ne m) (pow_ne_zero m hz) (rfl : z ^ m = z ^ m)
  refine ⟨ρ, hρ, hρz, ?_, Eventually.of_forall fun p ↦ ?_⟩
  · have hd := hρ.differentiableAt.hasDerivAt
    have hpow : HasDerivAt (fun x ↦ ρ x ^ m) (m * z ^ (m - 1) * deriv ρ (z ^ m)) (z ^ m) := by
      simpa [hρz] using hd.fun_pow m
    have h1 : (m * z ^ (m - 1)) * deriv ρ (z ^ m) = 1 :=
      hpow.unique (by simpa only [hρpow] using hasDerivAt_id' (z ^ m))
    rwa [← eq_inv_of_mul_eq_one_right h1]
  · have h := descendPow_pow (m := m) (f := fun u ↦ G (u, p.2)) (u := ρ p.1)
      fun ζ ↦ hG _ _ ζ
    rwa [hρpow] at h

/-- Away from the origin, the descent through `z ↦ z ^ m` of a rotation-invariant function with a
parameter is as smooth as the function, jointly in the variable and the parameter. -/
theorem contDiffAt_descendPow_prod (hG : ∀ z w, ∀ ζ : rootsOfUnity m ℂ, G (ζ • z, w) = G (z, w))
    {n : WithTop ℕ∞} {z : ℂ} {w : P} (hz : z ≠ 0) (hGd : ContDiffAt ℝ n G (z, w)) :
    ContDiffAt ℝ n (fun p : ℂ × P ↦ descendPow m (fun u ↦ G (u, p.2)) p.1) (z ^ m, w) := by
  obtain ⟨ρ, hρ, hρz, -, heq⟩ := exists_descendPow_eventuallyEq hG hz w
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hρ' : ContDiffAt ℝ n (fun p : ℂ × P ↦ (ρ p.1, p.2)) (z ^ m, w) :=
    ((hρ.contDiffAt.restrict_scalars ℝ).comp (z ^ m, w) contDiffAt_fst).prodMk contDiffAt_snd
  exact ContDiffAt.comp (z ^ m, w) (by simpa only [hρz] using hGd) hρ'

/-- The derivative away from the origin of the descent through `z ↦ z ^ m` of a
rotation-invariant function with a parameter. -/
theorem hasFDerivAt_descendPow_prod
    (hG : ∀ z w, ∀ ζ : rootsOfUnity m ℂ, G (ζ • z, w) = G (z, w)) {z : ℂ} {w : P} (hz : z ≠ 0)
    {G' : ℂ × P →L[ℝ] E} (hGd : HasFDerivAt G G' (z, w)) :
    HasFDerivAt (fun p : ℂ × P ↦ descendPow m (fun u ↦ G (u, p.2)) p.1)
      (G' ∘L ((ContinuousLinearMap.mul ℝ ℂ (m * z ^ (m - 1))⁻¹).prodMap (.id ℝ P)))
      (z ^ m, w) := by
  obtain ⟨ρ, -, hρz, hρd, heq⟩ := exists_descendPow_eventuallyEq hG hz w
  refine HasFDerivAt.congr_of_eventuallyEq ?_ heq
  have hρ' : HasFDerivAt (𝕜 := ℝ) (fun p : ℂ × P ↦ (ρ p.1, p.2))
      ((ContinuousLinearMap.mul ℝ ℂ (m * z ^ (m - 1))⁻¹).prodMap (.id ℝ P)) (z ^ m, w) := by
    refine HasFDerivAt.prodMap (z ^ m, w) (f := ρ) (f₂ := id) ?_ (hasFDerivAt_id _)
    refine (hρd.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext
    simp [mul_comm]
  exact HasFDerivAt.comp (z ^ m, w) (by simpa only [hρz] using hGd) hρ'

end Descent

/-! ### Across the origin -/

/-- A function `G (z, w)` of a complex variable and a parameter is `o(‖z‖ ^ m)` **to first order**,
uniformly in the parameter: near `z = 0` it is `o(‖z‖ ^ m)`, and for `z ≠ 0` it is `C¹` with
derivative `o(‖z‖ ^ (m - 1))` in the direction of `z` and `o(1)` in the direction of `w`. These
are the functions which, if invariant under the `m`-th roots of unity, descend through
`z ↦ z ^ m` to a `C¹` function vanishing to first order at the origin
(`TauCeti.IsLittleOPowProd.contDiffOn_descendPow`). -/
structure IsLittleOPowProd (m : ℕ) (G : ℂ × P → E) : Prop where
  /-- The function is `o(‖z‖ ^ m)`, uniformly in the parameter. -/
  norm_le : ∀ ε > 0, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ w, ‖G (z, w)‖ ≤ ε * ‖z‖ ^ m
  /-- The function is `C¹` for `z ≠ 0` near the origin. -/
  contDiffAt : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ w, ContDiffAt ℝ 1 G (z, w)
  /-- The derivative is `o(‖z‖ ^ (m - 1))` along `z` and `o(1)` along the parameter. -/
  norm_fderiv_le : ∀ ε > 0, ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ w v,
    ‖fderiv ℝ G (z, w) v‖ ≤ ε * (‖z‖ ^ (m - 1) * ‖v.1‖ + ‖v.2‖)

namespace IsLittleOPowProd

/-- The zero function is `o(‖z‖ ^ m)` to first order. -/
theorem zero (m : ℕ) : IsLittleOPowProd m (fun _ : ℂ × P ↦ (0 : E)) where
  norm_le ε hε := .of_forall fun z _ ↦ by rw [norm_zero]; positivity
  contDiffAt := .of_forall fun _ _ ↦ contDiffAt_const
  norm_fderiv_le ε hε := .of_forall fun z _ v ↦ by
    rw [fderiv_const_apply, zero_apply, norm_zero]
    positivity

/-- Sums of functions that are `o(‖z‖ ^ m)` to first order are again so. -/
theorem add {G₁ G₂ : ℂ × P → E} (h₁ : IsLittleOPowProd m G₁) (h₂ : IsLittleOPowProd m G₂) :
    IsLittleOPowProd m (fun p ↦ G₁ p + G₂ p) where
  norm_le ε hε := by
    filter_upwards [h₁.norm_le _ (half_pos hε), h₂.norm_le _ (half_pos hε)] with z h h' w
    linarith [norm_add_le (G₁ (z, w)) (G₂ (z, w)), h w, h' w]
  contDiffAt := by
    filter_upwards [h₁.contDiffAt, h₂.contDiffAt] with z h h' w using (h w).add (h' w)
  norm_fderiv_le ε hε := by
    filter_upwards [h₁.norm_fderiv_le _ (half_pos hε), h₂.norm_fderiv_le _ (half_pos hε),
      h₁.contDiffAt, h₂.contDiffAt] with z h h' hd hd' w v
    rw [fderiv_fun_add ((hd w).differentiableAt one_ne_zero)
      ((hd' w).differentiableAt one_ne_zero), add_apply]
    linarith [norm_add_le (fderiv ℝ G₁ (z, w) v) (fderiv ℝ G₂ (z, w) v), h w v, h' w v]

/-- Finite sums of functions that are `o(‖z‖ ^ m)` to first order are again so. -/
theorem sum {ι : Type*} {s : Finset ι} {G : ι → ℂ × P → E}
    (h : ∀ i ∈ s, IsLittleOPowProd m (G i)) : IsLittleOPowProd m (fun p ↦ ∑ i ∈ s, G i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero m
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (s.mem_insert_self i)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

variable [NeZero m]

/-- The descent of a function that is `o(‖z‖ ^ m)` to first order is `o(‖x‖)`, uniformly in the
parameter. -/
theorem norm_descendPow_le (hG : IsLittleOPowProd m G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : ℂ), ∀ w, ‖descendPow m (fun u ↦ G (u, w)) x‖ ≤ ε * ‖x‖ := by
  have hroot : Tendsto (fun x : ℂ ↦ x ^ (m⁻¹ : ℂ)) (𝓝 0) (𝓝 0) := by
    have hm : ((m : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne m))
    have hre : 0 < ((m : ℂ)⁻¹).re := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
      exact inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_neZero m))
    simpa [Complex.zero_cpow hm] using (Complex.continuousAt_cpow_const_of_re_pos (z := 0)
      (by simp) hre).tendsto
  filter_upwards [hroot.eventually (hG.norm_le ε hε)] with x hx w
  rw [descendPow_apply]
  refine (hx w).trans_eq ?_
  rw [← norm_pow, Complex.cpow_nat_inv_pow x (NeZero.ne m)]

/-- The descent of a function that is `o(‖z‖ ^ m)` to first order has derivative `0` at the points
`(0, w)`. -/
theorem hasFDerivAt_descendPow_zero (hG : IsLittleOPowProd m G) (w : P) :
    HasFDerivAt (fun p : ℂ × P ↦ descendPow m (fun u ↦ G (u, p.2)) p.1)
      (0 : ℂ × P →L[ℝ] E) (0, w) := by
  have h0 : descendPow m (fun u ↦ G (u, w)) 0 = 0 := by
    simpa using (hG.norm_descendPow_le one_pos).self_of_nhds w
  refine .of_isLittleO <| Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  have hfst : Tendsto (Prod.fst : ℂ × P → ℂ) (𝓝 (0, w)) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [hfst.eventually (hG.norm_descendPow_le hε)] with p hp
  rw [h0, sub_zero, zero_apply, sub_zero]
  have hle : ‖p.1‖ ≤ ‖p - (0, w)‖ := by
    simpa only [Prod.fst_sub, sub_zero] using norm_fst_le (p - ((0 : ℂ), w))
  exact (hp p.2).trans (mul_le_mul_of_nonneg_left hle hε.le)

variable (hG : IsLittleOPowProd m G)
  (hinv : ∀ z w, ∀ ζ : rootsOfUnity m ℂ, G (ζ • z, w) = G (z, w))
include hG hinv

/-- The derivative of the descent of an invariant function that is `o(‖z‖ ^ m)` to first order
tends to `0` at the origin, uniformly in the parameter. -/
theorem norm_fderiv_descendPow_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : ℂ), ∀ w,
      ‖fderiv ℝ (fun p : ℂ × P ↦ descendPow m (fun u ↦ G (u, p.2)) p.1) (x, w)‖ ≤ ε := by
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ w,
      ‖fderiv ℝ (fun p : ℂ × P ↦ descendPow m (fun u ↦ G (u, p.2)) p.1) (z ^ m, w)‖ ≤ ε := by
    have h := (hG.contDiffAt.and (hG.norm_fderiv_le _ (half_pos hε)))
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with z hz w
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [zero_pow (NeZero.ne m), (hG.hasFDerivAt_descendPow_zero w).fderiv, norm_zero]
      exact hε.le
    obtain ⟨hd, hle⟩ := hz hz0
    rw [(hasFDerivAt_descendPow_prod hinv hz0
      ((hd w).differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v ↦ ?_
    refine (hle w _).trans ?_
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_neZero m
    have h1 : ‖z‖ ^ (m - 1) * ‖(m * z ^ (m - 1))⁻¹ * v.1‖ ≤ ‖v‖ := by
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_natCast, norm_pow]
      calc ‖z‖ ^ (m - 1) * ((m * ‖z‖ ^ (m - 1))⁻¹ * ‖v.1‖) = (m : ℝ)⁻¹ * ‖v.1‖ := by
            field_simp
        _ ≤ 1 * ‖v‖ := by
            gcongr
            exacts [inv_le_one_of_one_le₀ hm, norm_fst_le v]
        _ = ‖v‖ := one_mul _
    have h2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
    calc ε / 2 * (‖z‖ ^ (m - 1) * ‖(m * z ^ (m - 1))⁻¹ * v.1‖ + ‖v.2‖)
        ≤ ε / 2 * (‖v‖ + ‖v‖) := by gcongr
      _ = ε * ‖v‖ := by ring
  rw [← map_add_pow_nhds_zero (NeZero.ne m) 0]
  simpa only [zero_add, eventually_map] using hev

/-- **`C¹` descent.** The descent through `z ↦ z ^ m` of an invariant function that is
`o(‖z‖ ^ m)` to first order is `C¹` near the origin, for all values of the parameter. -/
theorem contDiffOn_descendPow :
    ∃ ρ > 0, ContDiffOn ℝ 1 (fun p : ℂ × P ↦ descendPow m (fun u ↦ G (u, p.2)) p.1)
      (Metric.ball 0 ρ ×ˢ univ) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_nhdsWithin_iff.1 hG.contDiffAt)
  have hoff : ∀ x ∈ Metric.ball (0 : ℂ) (r ^ m), x ≠ 0 → ∀ w,
      ContDiffAt ℝ 1 (fun p : ℂ × P ↦ descendPow m (fun u ↦ G (u, p.2)) p.1) (x, w) := by
    intro x hx hx0 w
    rw [← image_pow_ball (m := m) hr.le] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hz0 : z ≠ 0 := fun h0 ↦ hx0 (by simp [h0, NeZero.ne m])
    exact contDiffAt_descendPow_prod hinv hz0 (h z hz hz0 w)
  have hopen : IsOpen (Metric.ball (0 : ℂ) (r ^ m) ×ˢ (univ : Set P)) :=
    Metric.isOpen_ball.prod isOpen_univ
  refine ⟨r ^ m, pow_pos hr m, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_fderiv_of_isOpen hopen, contDiffOn_zero]
  refine ⟨?_, by simp, ?_⟩
  · rintro ⟨x, w⟩ ⟨hx, -⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · exact (hG.hasFDerivAt_descendPow_zero w).differentiableAt.differentiableWithinAt
    · exact ((hoff x hx hx0 w).differentiableAt one_ne_zero).differentiableWithinAt
  · rintro ⟨x, w⟩ ⟨hx, -⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, (hG.hasFDerivAt_descendPow_zero w).fderiv,
        tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
      intro ε hε
      have hfst : Tendsto (Prod.fst : ℂ × P → ℂ) (𝓝 (0, w)) (𝓝 0) := continuous_fst.tendsto _
      filter_upwards [hfst.eventually (hG.norm_fderiv_descendPow_le hinv (half_pos hε))] with p hp
      rw [dist_zero_right, norm_norm]
      exact (hp p.2).trans_lt (half_lt_self hε)
    · exact ((hoff x hx hx0 w).continuousAt_fderiv one_ne_zero).continuousWithinAt

end IsLittleOPowProd

end TauCeti
