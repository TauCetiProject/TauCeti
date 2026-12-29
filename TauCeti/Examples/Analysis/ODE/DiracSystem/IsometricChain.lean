/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.DeBranges.IsometricChain
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Weight
import TauCeti.Analysis.ODE.DiracSystem.ZeroFree
import TauCeti.Examples.Analysis.Complex.DeBrangesChecks
import TauCeti.Examples.Analysis.ODE.DiracSystem.HermiteBiehler

/-!
# Checks for the isometric chain of de Branges spaces of a Dirac system

For `0 ≤ s ≤ t` the norms of `B(E(s, ·))` and `B(E(t, ·))` agree on `PW_s`
(`TauCeti.deBrangesNorm_diracHermiteBiehler_eq_of_mem_paleyWienerSpace`).

* **Reproducing kernels.** The kernel `K_s(w, ·)` of `B(E(s, ·))` is in `B(E(t, ·))`, with squared
  norm `K_s(w, w) ≤ K_t(w, w)`
  (`TauCeti.Examples.IsometricChain.memDeBranges_deBrangesKernel_and_norm_sq`,
  `TauCeti.Examples.IsometricChain.re_deBrangesKernel_self_mono`).
* **The weights differ.** For a real constant potential `c`, `|E(t, 0)|⁻² = e^{-2ct}`, so the
  weights at `x = 0` are different at different times if `c ≠ 0`
  (`TauCeti.Examples.IsometricChain.inv_norm_sq_const_ne`). Only the integrals against `|F|²`
  agree.
* **No potential on `(s, t)`.** The weights at times `s` and `t` then coincide
  (`TauCeti.Examples.IsometricChain.inv_norm_sq_eq_of_eq_zero`).
* **The weight need not be differentiable in time.** For `q = 1_{[0,1]}`,
  `|E(t, 0)|⁻² = e^{-2 min(t, 1)}`, with one-sided derivatives `-2e^{-2}` and `0` at `t = 1`
  (`TauCeti.Examples.IsometricChain.inv_norm_sq_indicator`,
  `TauCeti.Examples.IsometricChain.not_differentiableAt_inv_norm_sq_indicator`). This is why the
  chain is proved from the integrated identity.
-/

public section

open Complex MeasureTheory Set

namespace TauCeti.Examples.IsometricChain

variable {q : ℝ → ℂ} {s t : ℝ}

/-- For `t > 0` and `q` integrable on `[0, t]`, `E(t, ·)` is Hermite–Biehler. -/
private theorem isHermiteBiehler (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t) :
    IsHermiteBiehler (diracHermiteBiehler q t) :=
  funext (diracHermiteBiehler_def q t) ▸ isHermiteBiehler_diracFundamentalMatrix hq ht 0

/-- At time `0` the kernel is `0`, because `E(0, ·) = 1`. -/
private theorem deBrangesKernel_time_zero (q : ℝ → ℂ) (w : ℂ) :
    deBrangesKernel (diracHermiteBiehler q 0) w = 0 := by
  ext z
  rw [show diracHermiteBiehler q 0 = fun _ ↦ 1 from funext (diracHermiteBiehler_zero q),
    DeBranges.deBrangesKernel_const, Pi.zero_apply]

/-- The reproducing kernel `K_s(w, ·)` of `B(E(s, ·))` is in `B(E(t, ·))`, with squared norm
`K_s(w, w)`. -/
theorem memDeBranges_deBrangesKernel_and_norm_sq (hq : IntegrableOn q (Icc 0 t)) (hs : 0 ≤ s)
    (hst : s ≤ t) (w : ℂ) :
    MemDeBranges (diracHermiteBiehler q t) (deBrangesKernel (diracHermiteBiehler q s) w) ∧
      ((deBrangesNorm (diracHermiteBiehler q t)
          (deBrangesKernel (diracHermiteBiehler q s) w) ^ 2 : ℝ) : ℂ) =
        deBrangesKernel (diracHermiteBiehler q s) w w := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [deBrangesKernel_time_zero, deBrangesNorm_zero]
    exact ⟨mem_deBrangesSubmodule.1 (zero_mem _), by simp⟩
  have hE := isHermiteBiehler (hq.mono_set (Icc_subset_Icc_right hst)) hs
  have : Fact (IsHermiteBiehler (diracHermiteBiehler q s)) := ⟨hE⟩
  obtain ⟨h1, h2⟩ := memDeBranges_and_deBrangesNorm_diracHermiteBiehler_eq hq hs.le hst
    (hE.memDeBranges_deBrangesKernel w)
  refine ⟨h1, ?_⟩
  rw [h2, ← DeBrangesSpace.norm_kerFun_one_sq, DeBrangesSpace.norm_eq,
    DeBrangesSpace.toFun_kerFun_one]

/-- The diagonal `K_t(w, w)` of the reproducing kernel of `B(E(t, ·))` increases with `t`. -/
theorem re_deBrangesKernel_self_mono (hq : IntegrableOn q (Icc 0 t)) (hs : 0 ≤ s) (hst : s ≤ t)
    (w : ℂ) :
    (deBrangesKernel (diracHermiteBiehler q s) w w).re ≤
      (deBrangesKernel (diracHermiteBiehler q t) w w).re := by
  rcases hst.eq_or_lt with rfl | hst'
  · exact le_rfl
  have : Fact (IsHermiteBiehler (diracHermiteBiehler q t)) :=
    ⟨isHermiteBiehler hq (hs.trans_lt hst')⟩
  rcases hs.eq_or_lt with rfl | hs
  · rw [deBrangesKernel_time_zero, Pi.zero_apply, zero_re, ← DeBrangesSpace.norm_kerFun_one_sq,
      ofReal_re]
    positivity
  have : Fact (IsHermiteBiehler (diracHermiteBiehler q s)) :=
    ⟨isHermiteBiehler (hq.mono_set (Icc_subset_Icc_right hst)) hs⟩
  exact DeBrangesSpace.re_deBrangesKernel_self_le
    (fun _ ↦ memDeBranges_and_deBrangesNorm_diracHermiteBiehler_eq hq hs.le hst) w

/-- For a real constant potential `c`, the weight at `x = 0` is `|E(t, 0)|⁻² = e^{-2ct}`. -/
theorem inv_norm_sq_const (c t : ℝ) :
    (‖diracHermiteBiehler (fun _ ↦ (c : ℂ)) t 0‖ ^ 2)⁻¹ = Real.exp (-2 * (c * t)) := by
  rw [DiracSystem.diracHermiteBiehler_ofReal_const_spectralParam_zero, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul, ← Real.exp_neg]
  congr 1
  push_cast
  ring

/-- For a real constant potential `c ≠ 0`, the weights at `x = 0` at two different times are
different. -/
theorem inv_norm_sq_const_ne {c : ℝ} (hc : c ≠ 0) (hst : s ≠ t) :
    (‖diracHermiteBiehler (fun _ ↦ (c : ℂ)) t 0‖ ^ 2)⁻¹ ≠
      (‖diracHermiteBiehler (fun _ ↦ (c : ℂ)) s 0‖ ^ 2)⁻¹ := by
  rw [inv_norm_sq_const, inv_norm_sq_const, Real.exp_injective.ne_iff]
  exact fun h ↦ hst (mul_left_cancel₀ hc (by linarith))

/-- If `q = 0` on `(s, t)`, the weights at the times `s` and `t` coincide on the real line. -/
theorem inv_norm_sq_eq_of_eq_zero (hq : IntegrableOn q (Icc 0 t)) (hs : 0 ≤ s) (hst : s ≤ t)
    (h0 : ∀ r ∈ Ioo s t, q r = 0) (x : ℝ) :
    (‖diracHermiteBiehler q t x‖ ^ 2)⁻¹ = (‖diracHermiteBiehler q s x‖ ^ 2)⁻¹ := by
  have hE {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ t) :
      diracHermiteBiehler ((Icc 0 t).indicator q) r = diracHermiteBiehler q r :=
    diracHermiteBiehler_indicator_of_uIoc_subset
      (uIoc_of_le hr0 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr))
  rw [← hE (hs.trans hst) le_rfl, ← hE hs hst, ← sub_eq_zero,
    inv_norm_sq_diracHermiteBiehler_sub_eq_integral
      (((integrable_indicator_iff measurableSet_Icc).2 hq).locallyIntegrable.locallyIntegrableOn _)
      hs (hs.trans hst),
    intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by simp [indicator_apply, h0 r hr]

/-- For `q = 1_{[0,1]}` and `t ≥ 0`, the weight at `x = 0` is `|E(t, 0)|⁻² = e^{-2 min(t, 1)}`. -/
theorem inv_norm_sq_indicator (ht : 0 ≤ t) :
    (‖diracHermiteBiehler ((Icc 0 1).indicator fun _ ↦ 1) t 0‖ ^ 2)⁻¹ =
      Real.exp (-2 * min t 1) := by
  have h1 {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ 1) :
      (‖diracHermiteBiehler ((Icc 0 1).indicator fun _ ↦ 1) r 0‖ ^ 2)⁻¹ = Real.exp (-2 * r) := by
    rw [diracHermiteBiehler_indicator_of_uIoc_subset
      (uIoc_of_le h0 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr))]
    simpa using inv_norm_sq_const 1 r
  rcases le_total t 1 with h | h
  · rw [min_eq_left h, h1 ht h]
  · have hq : IntegrableOn ((Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℂ)) (Icc 0 t) :=
      ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))).integrableOn
    have h2 := inv_norm_sq_eq_of_eq_zero hq zero_le_one h
      (fun r hr ↦ indicator_of_notMem (fun h' : r ∈ Icc (0 : ℝ) 1 ↦ hr.1.not_ge h'.2) _) 0
    rw [ofReal_zero] at h2
    rw [min_eq_right h, h2, h1 zero_le_one le_rfl]

/-- For `q = 1_{[0,1]}` the weight `t ↦ |E(t, 0)|⁻²` has the left derivative `-2e^{-2}` and the
right derivative `0` at `t = 1`. -/
theorem hasDerivWithinAt_inv_norm_sq_indicator :
    HasDerivWithinAt
        (fun t : ℝ ↦ (‖diracHermiteBiehler ((Icc 0 1).indicator fun _ ↦ 1) t 0‖ ^ 2)⁻¹)
        (-2 * Real.exp (-2)) (Icc 0 1) 1 ∧
      HasDerivWithinAt
        (fun t : ℝ ↦ (‖diracHermiteBiehler ((Icc 0 1).indicator fun _ ↦ 1) t 0‖ ^ 2)⁻¹)
        0 (Ici 1) 1 := by
  constructor
  · have h : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2)) 1 := by
      simpa [mul_comm] using ((hasDerivAt_id (1 : ℝ)).const_mul (-2)).exp
    refine h.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
    · rw [inv_norm_sq_indicator ht.1, min_eq_left ht.2]
    · rw [inv_norm_sq_indicator zero_le_one, min_self]
  · refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (Real.exp (-2))).congr (fun t ht ↦ ?_) ?_
    · rw [inv_norm_sq_indicator (zero_le_one.trans ht), min_eq_right ht, mul_one]
    · rw [inv_norm_sq_indicator zero_le_one, min_self, mul_one]

/-- For `q = 1_{[0,1]}` the weight `t ↦ |E(t, 0)|⁻²` is not differentiable at `t = 1`. -/
theorem not_differentiableAt_inv_norm_sq_indicator :
    ¬ DifferentiableAt ℝ
      (fun t : ℝ ↦ (‖diracHermiteBiehler ((Icc 0 1).indicator fun _ ↦ 1) t 0‖ ^ 2)⁻¹) 1 := by
  intro h
  have h1 := (uniqueDiffOn_Icc_zero_one 1 (by simp)).eq_deriv _
    h.hasDerivAt.hasDerivWithinAt hasDerivWithinAt_inv_norm_sq_indicator.1
  have h2 := (uniqueDiffOn_Ici (1 : ℝ) 1 (by simp)).eq_deriv _
    h.hasDerivAt.hasDerivWithinAt hasDerivWithinAt_inv_norm_sq_indicator.2
  rw [h1] at h2
  linarith [Real.exp_pos (-2)]

end TauCeti.Examples.IsometricChain
