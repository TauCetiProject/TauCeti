/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.CylindricalEnd
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Convergence of the actions from vanishing energy on bands

Let `u` be a solution of the Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` on a
half-cylinder `s > a`, with values in a compact subset of a symplectic vector space `(V, ω)`, whose
loops converge uniformly to a closed `C¹` loop `x` as `s → ∞`. This file shows that the actions
`A_H(u(s, ·))` converge to `A_H(x)` if the integrals of `‖∂_s u‖²` over the bands
`[s - c, s + c] × [0, 1]` of fixed width tend to zero
(`TauCeti.SymplecticForm.tendsto_hamiltonianAction_of_tendsto_setLIntegral_enorm_fderiv_sq`).

Finite energy over the half-cylinder implies the hypothesis on the bands and is the usual
assumption. The weaker hypothesis applies to a solution `w + ξ` near a finite-energy solution `w`
with `ξ` in a Sobolev space `W^{1,p}` with `p ≠ 2`, whose energy is not known to be finite. By the
convergence of the actions and the energy identity it is.

Small energy over a band bounds the derivative in the middle of the band
(`TauCeti.SymplecticForm.exists_pos_forall_norm_fderiv_le_of_setLIntegral_floerEnergyDensity_le`),
so the loops of `u` far out have bounded speed. Loops of bounded speed that converge uniformly have
convergent actions.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the equivalence of finite energy and convergence at the ends.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V} {u : ℝ × ℝ → V} {a : ℝ}

/-- **Vanishing energy on far bands bounds the derivative of a Floer half-cylinder far out.** Let
`H` be a `C³`, `1`-periodic Hamiltonian and `J_t(x)` a `1`-periodic family of almost complex
structures, `C²` on an open set `W ⊆ ℝ × V` containing `ℝ × K` for a compact `K ⊆ V`, and tamed by
`ω` on `ℝ × K`. Let `u` be `C³` on the half-plane `s > a`, with `1`-periodic loops in `K`, solving
the Floer equation there. If the integrals of `‖∂_s u‖²` over the bands
`[s - c, s + c] × [0, 1]` tend to zero as `s → ∞` for every `c`, then `du` is bounded far out. -/
theorem exists_eventually_norm_fderiv_le_of_tendsto_setLIntegral_enorm_fderiv_sq
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hu : ContDiffOn ℝ 3 u (Ioi a ×ˢ univ)) (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (huK : ∀ s, a < s → ∀ t, u (s, t) ∈ K)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hband : ∀ c, Tendsto (fun s ↦ ∫⁻ z in Icc (s - c) (s + c) ×ˢ Icc 0 1,
      ‖fderiv ℝ u z (1, 0)‖ₑ ^ 2) atTop (𝓝 0)) :
    ∃ B, ∀ᶠ s in atTop, ∀ t, ‖fderiv ℝ u (s, t)‖ ≤ B := by
  obtain ⟨r, -, ε, hε, B, hB⟩ :=
    ω.exists_pos_forall_norm_fderiv_le_of_setLIntegral_floerEnergyDensity_le hH hHper hW hJ hJper
      hK hKW hJt
  obtain ⟨_, -, M, hM⟩ :=
    exists_pos_forall_mul_norm_sq_le_and_norm_le hK (hJ.continuousOn.mono hKW) hJper hJt
  set c : ℝ≥0 := ‖ω.toBilinForm.toContinuousBilinearMap‖₊ * M.toNNReal
  -- The energy density `ω(∂_s u, J ∂_s u)` is at most `c ‖∂_s u‖²`.
  have hdens (z : ℝ × ℝ) (hz : z ∈ Ioi a ×ˢ Icc (0 : ℝ) 1) :
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
        c * ‖fderiv ℝ u z (1, 0)‖ₑ ^ 2 := by
    set v := fderiv ℝ u z (1, 0)
    have hv : ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = ω v (J z.2 (u z) v) := by
      rw [floerEnergyDensity_eq_of_isComplexLinearMap ω (hfloer z hz),
        perturbedFDeriv_apply_stdComplexLineReal, hamiltonianVectorField_const, Pi.zero_apply,
        sub_zero, stdComplexLineReal_eq]
    have hle : ω v (J z.2 (u z) v) ≤ c * ‖v‖ ^ 2 := by
      have h₂ : ‖J z.2 (u z) v‖ ≤ M.toNNReal * ‖v‖ := ((hM z.2 _ (huK z.1 hz.1 z.2) v).2).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal M) (norm_nonneg v))
      calc _ ≤ ‖ω.toBilinForm.toContinuousBilinearMap‖ * ‖v‖ * (M.toNNReal * ‖v‖) :=
            ((le_abs_self _).trans (ω.abs_apply_le_opNorm_mul_norm_mul_norm v _)).trans (by gcongr)
        _ = c * ‖v‖ ^ 2 := by simp only [c, NNReal.coe_mul, coe_nnNorm]; ring
    rw [hv]
    refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
    rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_pow (norm_nonneg v), ofReal_norm]
  have hlim := ENNReal.Tendsto.const_mul (hband r) (.inr (ENNReal.coe_ne_top (r := c)))
  rw [mul_zero] at hlim
  refine ⟨B, ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hlim _ (ENNReal.ofReal_pos.2 hε),
    eventually_gt_atTop (a + r)] with s hs has t
  have hsub : Icc (s - r) (s + r) ⊆ Ioi a := fun σ hσ ↦ by
    rw [mem_Ioi]
    linarith [hσ.1]
  refine hB (p := (s, t)) isOpen_Ioi hsub hu hper huK hfloer (le_trans ?_ hs)
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hdens z ⟨hsub hz.1, hz.2⟩

/-- **The actions converge when the energy on far bands vanishes.** Let `u` be a Floer half-cylinder
as in
`TauCeti.SymplecticForm.exists_eventually_norm_fderiv_le_of_tendsto_setLIntegral_enorm_fderiv_sq`,
with the integrals of `‖∂_s u‖²` over the bands `[s - c, s + c] × [0, 1]` tending to zero as
`s → ∞`. If the loops of `u` converge uniformly to a closed `C¹` loop `x` as `s → ∞`, then their
actions converge to the action of `x`. The energy of `u` is not assumed to be finite. -/
theorem tendsto_hamiltonianAction_of_tendsto_setLIntegral_enorm_fderiv_sq
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hu : ContDiffOn ℝ 3 u (Ioi a ×ˢ univ)) (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (huK : ∀ s, a < s → ∀ t, u (s, t) ∈ K)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hband : ∀ c, Tendsto (fun s ↦ ∫⁻ z in Icc (s - c) (s + c) ×ˢ Icc 0 1,
      ‖fderiv ℝ u z (1, 0)‖ₑ ^ 2) atTop (𝓝 0))
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxper : x 1 = x 0)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop) :
    Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)) := by
  obtain ⟨B, hB⟩ := exists_eventually_norm_fderiv_le_of_tendsto_setLIntegral_enorm_fderiv_sq hH
    hHper hW hJ hJper hK hKW hJt hu hper huK hfloer hband
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hx.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1)
  have hO : IsOpen (Ioi a ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hud {s : ℝ} (hs : a < s) (t : ℝ) : DifferentiableAt ℝ u (s, t) :=
    (hu.contDiffAt (hO.mem_nhds (mk_mem_prod hs (mem_univ t)))).differentiableAt (by norm_num)
  have ha := eventually_gt_atTop a
  -- Both loops have speed at most `max B M`, so the difference of the actions tends to zero.
  have h := ω.tendsto_hamiltonianAction_sub_hamiltonianAction hH.continuous (L := max B M)
    (x := fun s t ↦ u (s, t)) (y := fun _ ↦ x) (x₀ := x) (l := atTop)
    (ha.mono fun s hs t _ ↦ (hasDerivAt_slice_right (hud hs t)).differentiableAt)
    (.of_forall fun _ t _ ↦ (hx.differentiable one_ne_zero) t)
    (ha.mono fun s hs ↦ (hu.of_le (by norm_num)).continuousOn_deriv_slice_right hO
      fun _ _ ↦ mk_mem_prod hs (mem_univ _))
    (.of_forall fun _ ↦ (hx.continuous_deriv le_rfl).continuousOn)
    (ha.mono fun s hs ↦ by simpa using hper s hs 0) (.of_forall fun _ ↦ hxper)
    ((ha.and hB).mono fun s hs t _ ↦ (norm_deriv_slice_right_le (hud hs.1 t)).trans
      ((hs.2 t).trans (le_max_left _ _)))
    (.of_forall fun _ t ht ↦ (hM t ht).trans (le_max_right _ _)) hux.tendstoUniformlyOn
    fun _ hu ↦ .of_forall fun _ _ _ ↦ refl_mem_uniformity hu
  simpa using h.add_const (ω.hamiltonianAction H x)

end TauCeti.SymplecticForm
