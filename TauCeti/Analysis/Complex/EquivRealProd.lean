/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Vanishing order along the real coordinates of `ℂ`

A statement about maps on `ℝ × ℝ` is often proved by reading the domain as `ℂ` through
`Complex.equivRealProdCLM`. Vanishing to order `n` at `z₀`, measured by `‖z - z₀‖ⁿ`, is then
vanishing to order `n` at the corresponding point in the complex coordinate
(`TauCeti.isBigO_comp_equivRealProdCLM`). Translating by the real coordinates of `c` is
subtracting `c` (`TauCeti.norm_equivRealProdCLM_symm_sub_equivRealProdCLM`). The discs
`‖w‖ ≤ r`, read in the real coordinates, are compact
(`TauCeti.isCompact_setOf_norm_equivRealProdCLM_symm_le`), and the plane punctured at a point is
connected (`TauCeti.isConnected_setOf_equivRealProdCLM_symm_ne`). The Euclidean norm
`‖w‖` of the point `w` with real coordinates `z` has `‖w‖² = z.1² + z.2²`
(`TauCeti.sq_norm_equivRealProdCLM_symm`) and lies between the sup norm `‖z‖`
(`TauCeti.norm_le_norm_equivRealProdCLM_symm`) and twice it
(`TauCeti.norm_equivRealProdCLM_symm_le_two_mul`), so the disc `‖w‖ ≤ r` lies in the square
`‖z‖ ≤ r` (`TauCeti.setOf_norm_equivRealProdCLM_symm_le_subset_closedBall`), and distances to a
point compare in the same way (`TauCeti.norm_equivRealProdCLM_sub_le`,
`TauCeti.norm_sub_equivRealProdCLM_symm_le_two_mul`), so discs and punctured discs map into the
corresponding sup-norm balls (`TauCeti.mapsTo_equivRealProdCLM_ball`,
`TauCeti.mapsTo_equivRealProdCLM_ball_diff_singleton`). Punctured neighbourhoods correspond
(`TauCeti.map_equivRealProdCLM_nhdsNE`). Decay can be read off from a weight on the real
coordinates: if `‖f w‖² ≤ A ρ(z) + B` near `w₀`, where `z` is the point of `ℝ × ℝ` with complex
coordinate `w`, and `‖z - z₀‖² ρ(z) → 0`, then `‖w - w₀‖ ‖f w‖` is eventually small
(`TauCeti.eventually_norm_sub_mul_le_of_sq_le_mul_add`).

For a real normed space `E`, `TauCeti.imReProdEquiv E` reads `ℂ × E` in the real coordinates
`(im z, (re z, y))`, with the imaginary part first, as used for half-space and graph-chart
constructions over the complex plane.
-/

public section

open Asymptotics Filter Function Set Topology

namespace TauCeti

/-- Vanishing to order `n` at `z₀` is vanishing to order `n` in the complex coordinate
`Complex.equivRealProdCLM`. -/
theorem isBigO_comp_equivRealProdCLM {E : Type*} [Norm E] {ξ : ℝ × ℝ → E} {z₀ : ℝ × ℝ} {n : ℕ}
    (h₀ : ξ =O[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ n) :
    (ξ ∘ Complex.equivRealProdCLM) =O[𝓝 (Complex.equivRealProdCLM.symm z₀)]
      fun w ↦ (w - Complex.equivRealProdCLM.symm z₀) ^ n := by
  set e := Complex.equivRealProdCLM
  -- In the complex coordinate the vanishing order is measured by `‖e w - e w₀‖ ≤ ‖e‖ ‖w - w₀‖`.
  have h := h₀.comp_tendsto
    ((e.continuous.tendsto (e.symm z₀)).trans_eq (by rw [e.apply_symm_apply]))
  refine h.trans (IsBigO.of_bound (‖(e : ℂ →L[ℝ] ℝ × ℝ)‖ ^ n) (Eventually.of_forall fun w ↦ ?_))
  have hw : e w - z₀ = e (w - e.symm z₀) := by simp
  simp only [comp_apply, hw, norm_pow, norm_norm, ← mul_pow]
  gcongr
  exact (e : ℂ →L[ℝ] ℝ × ℝ).le_opNorm _

/-- Translating by the real coordinates of `c` is subtracting `c` in `ℂ`, so it moves the
distance to `c` to the norm. -/
theorem norm_equivRealProdCLM_symm_sub_equivRealProdCLM (z : ℝ × ℝ) (c : ℂ) :
    ‖Complex.equivRealProdCLM.symm (z - Complex.equivRealProdCLM c)‖ =
      ‖Complex.equivRealProdCLM.symm z - c‖ := by
  rw [map_sub, ContinuousLinearEquiv.symm_apply_apply]

/-- The discs `‖w‖ ≤ r` of the plane, read in the real coordinates `ℝ × ℝ`, are compact. -/
theorem isCompact_setOf_norm_equivRealProdCLM_symm_le (r : ℝ) :
    IsCompact {z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤ r} := by
  simpa [Metric.closedBall] using (Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage).2
    (isCompact_closedBall (0 : ℂ) r)

/-- The plane punctured at a point `w`, read in the real coordinates `ℝ × ℝ`, is connected. -/
theorem isConnected_setOf_equivRealProdCLM_symm_ne (w : ℂ) :
    IsConnected {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ w} := by
  have hS : {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ w} =
      ({Complex.equivRealProdCLM w} : Set (ℝ × ℝ))ᶜ := by
    ext z
    simp [ContinuousLinearEquiv.symm_apply_eq]
  rw [hS]
  refine isConnected_compl_singleton_of_one_lt_rank ?_ _
  rw [rank_prod', Module.rank_self, one_add_one_eq_two]
  exact Cardinal.one_lt_two

/-- The square of the Euclidean norm of the point of `ℂ` with real coordinates `z` is the sum
of the squares of the coordinates. -/
theorem sq_norm_equivRealProdCLM_symm (z : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm z‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

/-- The sup norm of the real coordinates `z` is at most the Euclidean norm of the corresponding
point of `ℂ`. -/
theorem norm_le_norm_equivRealProdCLM_symm (z : ℝ × ℝ) :
    ‖z‖ ≤ ‖Complex.equivRealProdCLM.symm z‖ := by
  simpa using Complex.equivRealProd_apply_le (Complex.equivRealProdCLM.symm z)

/-- The Euclidean norm of the point of `ℂ` with real coordinates `z` is at most twice the sup
norm of `z`. -/
theorem norm_equivRealProdCLM_symm_le_two_mul (z : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm z‖ ≤ 2 * ‖z‖ := by
  have hre : ‖Complex.equivRealProdCLM.symm z‖ ≤ |z.1| + |z.2| := by
    simpa using Complex.norm_le_abs_re_add_abs_im (Complex.equivRealProdCLM.symm z)
  have h₁ := norm_fst_le z
  have h₂ := norm_snd_le z
  rw [Real.norm_eq_abs] at h₁ h₂
  linarith

/-- The disc `‖w‖ ≤ r` of the plane, read in the real coordinates, lies in the square
`‖z‖ ≤ r` of the sup norm. -/
theorem setOf_norm_equivRealProdCLM_symm_le_subset_closedBall (r : ℝ) :
    {z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤ r} ⊆ Metric.closedBall 0 r :=
  fun z (hz : _ ≤ r) ↦ mem_closedBall_zero_iff.2 ((norm_le_norm_equivRealProdCLM_symm z).trans hz)

/-- The sup distance from the real coordinates of `w` to `p` is at most the distance from `w` to
the point of `ℂ` with real coordinates `p`. -/
theorem norm_equivRealProdCLM_sub_le (w : ℂ) (p : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM w - p‖ ≤ ‖w - Complex.equivRealProdCLM.symm p‖ := by
  simpa only [map_sub, ContinuousLinearEquiv.symm_apply_apply] using
    norm_le_norm_equivRealProdCLM_symm (Complex.equivRealProdCLM w - p)

/-- The distance from `w` to the point of `ℂ` with real coordinates `p` is at most twice the sup
distance from the real coordinates of `w` to `p`. -/
theorem norm_sub_equivRealProdCLM_symm_le_two_mul (w : ℂ) (p : ℝ × ℝ) :
    ‖w - Complex.equivRealProdCLM.symm p‖ ≤ 2 * ‖Complex.equivRealProdCLM w - p‖ := by
  simpa only [map_sub, ContinuousLinearEquiv.symm_apply_apply] using
    norm_equivRealProdCLM_symm_le_two_mul (Complex.equivRealProdCLM w - p)

/-- The real coordinates map the disc of radius `R` about the point of `ℂ` with real coordinates
`p` into the sup-norm ball of radius `R` about `p`. -/
theorem mapsTo_equivRealProdCLM_ball (p : ℝ × ℝ) (R : ℝ) :
    MapsTo Complex.equivRealProdCLM (Metric.ball (Complex.equivRealProdCLM.symm p) R)
      (Metric.ball p R) := fun w hw ↦
  mem_ball_iff_norm.2 ((norm_equivRealProdCLM_sub_le w p).trans_lt (mem_ball_iff_norm.1 hw))

/-- The real coordinates map the punctured disc of radius `R` about the point of `ℂ` with real
coordinates `p` into the punctured sup-norm ball of radius `R` about `p`. -/
theorem mapsTo_equivRealProdCLM_ball_diff_singleton (p : ℝ × ℝ) (R : ℝ) :
    MapsTo Complex.equivRealProdCLM
      (Metric.ball (Complex.equivRealProdCLM.symm p) R \ {Complex.equivRealProdCLM.symm p})
      (Metric.ball p R \ {p}) := fun _ hw ↦
  ⟨mapsTo_equivRealProdCLM_ball p R hw.1, fun h ↦
    hw.2 (Complex.equivRealProdCLM.symm_apply_eq.2 (mem_singleton_iff.1 h).symm).symm⟩

/-- The real coordinates map the punctured neighbourhoods of the point of `ℂ` with real
coordinates `p` to the punctured neighbourhoods of `p`. -/
theorem map_equivRealProdCLM_nhdsNE (p : ℝ × ℝ) :
    map Complex.equivRealProdCLM (𝓝[≠] (Complex.equivRealProdCLM.symm p)) = 𝓝[≠] p := by
  simpa using
    Complex.equivRealProdCLM.toHomeomorph.map_punctured_nhds_eq (Complex.equivRealProdCLM.symm p)

/-- **Decay from a weight.** Let `f : ℂ → W` satisfy `‖f w‖² ≤ A ρ(z) + B` on a set `T`, where `z`
is the point of `ℝ × ℝ` with complex coordinate `w` and `ρ(z) ≥ 0`. If `‖z - z₀‖² ρ(z) → 0` as
`z → z₀`, then near the point `w₀` with real coordinates `z₀`, `‖w - w₀‖ ‖f w‖ ≤ η` on `T`. -/
theorem eventually_norm_sub_mul_le_of_sq_le_mul_add {W : Type*} [SeminormedAddCommGroup W]
    {f : ℂ → W} {ρ : ℝ × ℝ → ℝ} {z₀ : ℝ × ℝ} {T : Set ℂ} {A B η : ℝ} (hA : 0 ≤ A) (hη : 0 < η)
    (hdecay : Tendsto (fun z ↦ ‖z - z₀‖ ^ 2 * ρ z) (𝓝[≠] z₀) (𝓝 0))
    (hρ : ∀ w ∈ T, 0 ≤ ρ (Complex.equivRealProdCLM w))
    (hbound : ∀ w ∈ T, ‖f w‖ ^ 2 ≤ A * ρ (Complex.equivRealProdCLM w) + B) :
    ∀ᶠ w in 𝓝[≠] Complex.equivRealProdCLM.symm z₀, w ∈ T →
      ‖w - Complex.equivRealProdCLM.symm z₀‖ * ‖f w‖ ≤ η := by
  rw [← map_equivRealProdCLM_nhdsNE] at hdecay
  set w₀ := Complex.equivRealProdCLM.symm z₀
  have hsq : Tendsto (fun w ↦ ‖w - w₀‖ ^ 2) (𝓝[≠] w₀) (𝓝 0) := by
    have h : Continuous fun w : ℂ ↦ ‖w - w₀‖ ^ 2 := by fun_prop
    simpa using (h.tendsto w₀).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun w ↦ A * (4 * (‖Complex.equivRealProdCLM w - z₀‖ ^ 2 *
      ρ (Complex.equivRealProdCLM w))) + B * ‖w - w₀‖ ^ 2) (𝓝[≠] w₀) (𝓝 0) := by
    simpa using (((tendsto_map'_iff.1 hdecay).const_mul 4).const_mul A).add (hsq.const_mul B)
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < η ^ 2))] with w hgw hw
  -- `‖w - w₀‖ ≤ 2 ‖z - z₀‖`, so `(‖w - w₀‖ ‖f w‖)² < η²`.
  have h4 : ‖w - w₀‖ ^ 2 ≤ 4 * ‖Complex.equivRealProdCLM w - z₀‖ ^ 2 := by
    have h : ‖w - w₀‖ ≤ 2 * ‖Complex.equivRealProdCLM w - z₀‖ :=
      norm_sub_equivRealProdCLM_symm_le_two_mul w z₀
    nlinarith [norm_nonneg (w - w₀), norm_nonneg (Complex.equivRealProdCLM w - z₀)]
  have hsq' : (‖w - w₀‖ * ‖f w‖) ^ 2 < η ^ 2 := by
    calc (‖w - w₀‖ * ‖f w‖) ^ 2 = ‖w - w₀‖ ^ 2 * ‖f w‖ ^ 2 := by ring
      _ ≤ ‖w - w₀‖ ^ 2 * (A * ρ (Complex.equivRealProdCLM w) + B) := by
          gcongr; exact hbound w hw
      _ = A * (‖w - w₀‖ ^ 2 * ρ (Complex.equivRealProdCLM w)) + B * ‖w - w₀‖ ^ 2 := by ring
      _ ≤ A * (4 * (‖Complex.equivRealProdCLM w - z₀‖ ^ 2 * ρ (Complex.equivRealProdCLM w))) +
          B * ‖w - w₀‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_right h4 (hρ w hw)
          exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) hA) _
      _ < η ^ 2 := hgw
  exact (lt_of_pow_lt_pow_left₀ 2 hη.le hsq').le

section ImReProd

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real coordinates `(im z, (re z, y))` of `ℂ × E`, with the imaginary part first. -/
noncomputable def imReProdEquiv : (ℂ × E) ≃L[ℝ] (ℝ × (ℝ × E)) :=
  ((Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ E)).trans (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ E)

variable {E}

@[simp]
theorem imReProdEquiv_apply (q : ℂ × E) :
    imReProdEquiv E q = (q.1.im, (q.1.re, q.2)) := by
  simp [imReProdEquiv]

@[simp]
theorem imReProdEquiv_symm_apply (w : ℝ × (ℝ × E)) :
    (imReProdEquiv E).symm w = (⟨w.2.1, w.1⟩, w.2.2) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, imReProdEquiv_apply]

end ImReProd

end TauCeti
