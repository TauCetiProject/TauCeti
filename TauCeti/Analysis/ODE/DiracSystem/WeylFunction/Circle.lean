/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction

/-!
# The boundary circle of a Weyl disc

Let `M_q(t, z) = [[A, B], [C, D]]` be the fundamental matrix of the Dirac system with potential `q`
(`TauCeti.diracFundamentalMatrix`), with Neumann solution `Θ = (A, C)` and Dirichlet solution
`Φ = (B, D)`, and for `w ∈ ℂ` write `(u, v) = Φ + wΘ = M_q(·, z) (w, 1)`. For `t > 0` and
`Im z > 0` the Weyl disc `D_t(z)` (`TauCeti.diracWeylDisc`) is the set of `w` with
`Im (conj u(t) v(t)) ≤ 0`, and it is a closed disc of positive radius
(`TauCeti.diracWeylDisc_eq_closedBall`).

* `TauCeti.mem_frontier_diracWeylDisc_iff`: the boundary circle of `D_t(z)` consists of the `w`
  with `Im (conj u(t) v(t)) = 0`, that is, with `u(t) / v(t) ∈ ℝ ∪ {∞}`. The function
  `w ↦ Im (conj u(t) v(t))` is a real quadratic function of `w` whose quadratic part is
  `|w|² Im (conj A C)`, and `Im (conj A(t, z) C(t, z)) = Im z ∫₀ᵗ |Θ(s, z)|² ds > 0`, so it is
  strictly convex and cannot attain the value `0` at an interior point of `D_t(z)`.
* `TauCeti.diracFundamentalMatrix_zero_zero_ne_zero`,
  `TauCeti.diracFundamentalMatrix_one_zero_ne_zero`: `A(t, z)` and `C(t, z)` do not vanish.
* `TauCeti.neg_div_one_zero_mem_frontier_diracWeylDisc`,
  `TauCeti.neg_div_zero_zero_mem_frontier_diracWeylDisc`: the points `-D(t, z) / C(t, z)`, where
  `v(t) = 0`, and `-B(t, z) / A(t, z)`, where `u(t) = 0`, lie on the boundary circle.
* `TauCeti.neg_div_mem_interior_diracWeylDisc`: the point `-E~(t, z) / E(t, z)`, where
  `u(t) - i v(t)` vanishes, lies in the interior of `D_t(z)`, since there `u = iv` with `v ≠ 0`
  and `Im (conj u v) = -|v|²`.

On the real axis the Hermite–Biehler functions `E = A - iC` and `E~ = B - iD`
(`TauCeti.diracHermiteBiehler`, `TauCeti.diracHermiteBiehlerDirichlet`) satisfy
`Im (-E~(t, x) / E(t, x)) = 1 / |E(t, x)|²` and `Im (E(t, x) / E~(t, x)) = 1 / |E~(t, x)|²`
(`TauCeti.im_neg_div_diracHermiteBiehler_ofReal`,
`TauCeti.im_div_diracHermiteBiehlerDirichlet_ofReal`), both by `det M_q(t, x) = 1`.

## References

* R. Romanov, *Canonical systems and de Branges spaces*, arXiv:1408.6022, §8, Theorem 15.
-/

public section

open MeasureTheory Set Matrix Complex ComplexConjugate Filter Topology Metric

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ} {z w : ℂ}

/-- The quadratic part of `w ↦ Im (conj (a w + b) (c w + d))` is `|w|² Im (conj a c)`. -/
private theorem im_conj_mul_add_add_sub (a b c d w h : ℂ) :
    (conj (a * (w + h) + b) * (c * (w + h) + d)).im +
        (conj (a * (w - h) + b) * (c * (w - h) + d)).im -
        2 * (conj (a * w + b) * (c * w + d)).im =
      2 * normSq h * (conj a * c).im := by
  simp only [normSq_apply, add_im, sub_im, mul_im, mul_re, add_re, sub_re, conj_re, conj_im]
  ring

/-- For `t > 0` and `Im z > 0`, `Im (conj A(t, z) C(t, z)) > 0`. -/
private theorem im_conj_mul_diracFundamentalMatrix_pos (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 < t) (hz : 0 < z.im) :
    0 < (conj (diracFundamentalMatrix q t z 0 0) * diracFundamentalMatrix q t z 1 0).im := by
  rw [im_conj_mul_diracFundamentalMatrix (uIcc_of_le ht.le ▸ hq)]
  exact mul_pos hz (integral_norm_sq_diracFundamentalMatrix_pos hq ht z 0)

/-- `A(t, z) ≠ 0` for `t > 0` and `Im z > 0`. -/
theorem diracFundamentalMatrix_zero_zero_ne_zero (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) : diracFundamentalMatrix q t z 0 0 ≠ 0 := fun h ↦ by
  simpa [h] using im_conj_mul_diracFundamentalMatrix_pos hq ht hz

/-- `C(t, z) ≠ 0` for `t > 0` and `Im z > 0`. -/
theorem diracFundamentalMatrix_one_zero_ne_zero (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) : diracFundamentalMatrix q t z 1 0 ≠ 0 := fun h ↦ by
  simpa [h] using im_conj_mul_diracFundamentalMatrix_pos hq ht hz

/-- **The boundary circle of a Weyl disc.** For `t > 0` and `Im z > 0`, `w` lies on the boundary
of `D_t(z)` iff the solution `(u, v) = Φ + wΘ` satisfies `Im (conj u(t) v(t)) = 0`. By
`TauCeti.diracWeylDisc_eq_closedBall` and `frontier_closedBall` this boundary is a circle. -/
theorem mem_frontier_diracWeylDisc_iff (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) :
    w ∈ frontier (diracWeylDisc q t z) ↔
      (conj ((diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0) *
        (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1).im = 0 := by
  set M := diracFundamentalMatrix q t z
  set g : ℂ → ℝ := fun w ↦ (conj (M 0 0 * w + M 0 1) * (M 1 0 * w + M 1 1)).im
  have hgM (w : ℂ) : (conj ((M *ᵥ ![w, 1]) 0) * (M *ᵥ ![w, 1]) 1).im = g w := by
    simp only [g, mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, mul_one]
  have hD : diracWeylDisc q t z = {w | g w ≤ 0} := by
    ext w
    rw [mem_diracWeylDisc_iff_im_conj_mul_nonpos (uIcc_of_le ht.le ▸ hq), hgM, mem_ofPred_eq]
  have hg : Continuous g := by fun_prop
  rw [hgM, hD]
  refine ⟨fun hw ↦ frontier_le_subset_eq hg continuous_const hw, fun hw ↦ ?_⟩
  refine ⟨subset_closure (show g w ≤ 0 from hw.le), fun hint ↦ ?_⟩
  -- At an interior point, `g` would be `≤ 0` at `w ± h`, contradicting strict convexity.
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior w hint
  set h : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hh : ‖h‖ < ε := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hmem (s : ℂ) (hs : ‖s‖ = ‖h‖) : g (w + s) ≤ 0 :=
    interior_subset (hball (by simpa [dist_eq_norm, hs] using hh))
  have h1 := hmem h rfl
  have h2 := hmem (-h) (norm_neg h)
  have hkey := im_conj_mul_add_add_sub (M 0 0) (M 0 1) (M 1 0) (M 1 1) w h
  have hpos := im_conj_mul_diracFundamentalMatrix_pos hq ht hz
  have hh0 : 0 < normSq h := normSq_pos.2 (ofReal_ne_zero.2 (by positivity))
  simp only [g, ← sub_eq_add_neg] at h1 h2 hw
  nlinarith [mul_pos hh0 hpos]

/-- For `t > 0` and `Im z > 0`, the point `-D(t, z) / C(t, z)`, where `v(t) = 0`, lies on the
boundary circle of the Weyl disc `D_t(z)`. -/
theorem neg_div_one_zero_mem_frontier_diracWeylDisc (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) :
    -diracFundamentalMatrix q t z 1 1 / diracFundamentalMatrix q t z 1 0 ∈
      frontier (diracWeylDisc q t z) := by
  rw [mem_frontier_diracWeylDisc_iff hq ht hz]
  simp [mulVec, dotProduct, Fin.sum_univ_two,
    mul_div_cancel₀ _ (diracFundamentalMatrix_one_zero_ne_zero hq ht hz)]

/-- For `t > 0` and `Im z > 0`, the point `-B(t, z) / A(t, z)`, where `u(t) = 0`, lies on the
boundary circle of the Weyl disc `D_t(z)`. -/
theorem neg_div_zero_zero_mem_frontier_diracWeylDisc (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) :
    -diracFundamentalMatrix q t z 0 1 / diracFundamentalMatrix q t z 0 0 ∈
      frontier (diracWeylDisc q t z) := by
  rw [mem_frontier_diracWeylDisc_iff hq ht hz]
  simp [mulVec, dotProduct, Fin.sum_univ_two,
    mul_div_cancel₀ _ (diracFundamentalMatrix_zero_zero_ne_zero hq ht hz)]

/-- For `t ≥ 0` and `Im z ≥ 0`, the solution `(u, v) = Φ + wΘ` at `w = -E~(t, z) / E(t, z)`
satisfies `Im (conj u(t) v(t)) < 0`: there `u = iv` with `v ≠ 0`, since `det M_q(t, z) = 1`. -/
theorem im_conj_mul_diracFundamentalMatrix_mulVec_neg_div_neg (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    (conj ((diracFundamentalMatrix q t z *ᵥ
        ![-diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z, 1]) 0) *
      (diracFundamentalMatrix q t z *ᵥ
        ![-diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z, 1]) 1).im < 0 := by
  have hE := diracHermiteBiehler_ne_zero hq ht hz
  have hdet := det_diracFundamentalMatrix (uIcc_of_le ht ▸ hq) z
  rw [det_fin_two] at hdet
  have hw : diracHermiteBiehlerDirichlet q t z +
      -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z *
        diracHermiteBiehler q t z = 0 := by
    rw [div_mul_cancel₀ _ hE, add_neg_cancel]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, mul_one]
  generalize -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z = w at hw ⊢
  rw [diracHermiteBiehler_def, diracHermiteBiehlerDirichlet_def] at hw
  set M := diracFundamentalMatrix q t z
  -- `u - iv = E~ + wE = 0`, so `u = iv`.
  have hu : M 0 0 * w + M 0 1 = I * (M 1 0 * w + M 1 1) := by linear_combination hw
  have hv : M 1 0 * w + M 1 1 ≠ 0 := fun hv ↦ by
    rw [hv, mul_zero] at hu
    have : (1 : ℂ) = 0 := by linear_combination -hdet + M 0 0 * hv - M 1 0 * hu
    exact one_ne_zero this
  rw [hu]
  have hn := normSq_pos.2 hv
  simp only [mul_im, mul_re, conj_re, conj_im, I_re, I_im, normSq_apply] at hn ⊢
  nlinarith

/-- For `t ≥ 0` and `Im z ≥ 0`, the point `-E~(t, z) / E(t, z)`, where `u(t) - i v(t)` vanishes,
lies in the interior of the Weyl disc `D_t(z)`, not on its boundary circle. -/
theorem neg_div_mem_interior_diracWeylDisc (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
    (hz : 0 ≤ z.im) :
    -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z ∈
      interior (diracWeylDisc q t z) := by
  set g : ℂ → ℝ := fun w ↦ (conj ((diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0) *
    (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1).im
  have hg : Continuous g := by
    simp only [g, mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, mul_one]
    fun_prop
  have hsub : {w | g w < 0} ⊆ diracWeylDisc q t z := fun w hw ↦
    (mem_diracWeylDisc_iff_im_conj_mul_nonpos (uIcc_of_le ht ▸ hq)).2 (le_of_lt hw)
  exact interior_mono hsub ((isOpen_lt hg continuous_const).interior_eq.symm ▸
    im_conj_mul_diracFundamentalMatrix_mulVec_neg_div_neg hq ht hz)

/-- On the real axis, `det M_q(t, x) = 1` gives `Im (E(t, x) conj E~(t, x)) = 1`. -/
private theorem im_diracHermiteBiehler_mul_conj_ofReal (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) (x : ℝ) :
    (diracHermiteBiehler q t x * conj (diracHermiteBiehlerDirichlet q t x)).im = 1 := by
  have h := congrArg im (diracHermiteBiehler_mul_conj_sub_mul_conj hq ht (x : ℂ))
  rw [conj_ofReal] at h
  simp only [sub_im, mul_im, conj_re, conj_im, I_re, I_im, re_ofNat, im_ofNat] at h ⊢
  linarith

/-- **The Weyl approximants on the real axis.** For real `x`,
`Im (-E~(t, x) / E(t, x)) = 1 / |E(t, x)|²`. -/
theorem im_neg_div_diracHermiteBiehler_ofReal (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
    (x : ℝ) :
    (-diracHermiteBiehlerDirichlet q t x / diracHermiteBiehler q t x).im =
      (‖diracHermiteBiehler q t x‖ ^ 2)⁻¹ := by
  have h := im_diracHermiteBiehler_mul_conj_ofReal hq ht x
  rw [← normSq_eq_norm_sq, div_im, ← sub_div, inv_eq_one_div]
  congr 1
  simp only [mul_im, conj_re, conj_im, neg_re, neg_im] at h ⊢
  linarith

/-- **The Dirichlet approximants on the real axis.** For real `x`,
`Im (E(t, x) / E~(t, x)) = 1 / |E~(t, x)|²`. -/
theorem im_div_diracHermiteBiehlerDirichlet_ofReal (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
    (x : ℝ) :
    (diracHermiteBiehler q t x / diracHermiteBiehlerDirichlet q t x).im =
      (‖diracHermiteBiehlerDirichlet q t x‖ ^ 2)⁻¹ := by
  have h := im_diracHermiteBiehler_mul_conj_ofReal hq ht x
  rw [← normSq_eq_norm_sq, div_im, ← sub_div, inv_eq_one_div]
  congr 1
  simp only [mul_im, conj_re, conj_im] at h ⊢
  linarith

end TauCeti
