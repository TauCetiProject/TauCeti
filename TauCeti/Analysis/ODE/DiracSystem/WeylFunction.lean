/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Reflection
public import TauCeti.Analysis.ODE.DiracSystem.ZeroFree
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Weyl discs and the Weyl function of the Dirac system

Let `q` be a potential and let `Θ = (A, C)` and `Φ = (B, D)` be the Neumann and Dirichlet solutions
of the Dirac system `Ω X' = z X - Q_q X`, the columns of the fundamental matrix
`M_q(t, z) = [[A, B], [C, D]]` (`TauCeti.diracFundamentalMatrix`). For `w ∈ ℂ` the solution
`Φ + wΘ = M_q(·, z) (w, 1)` is written `(u, v)`.

For `z` in the upper half-plane and `t ≥ 0`, the **Weyl disc** (`TauCeti.diracWeylDisc`) is
`D_t(z) = {w : Im z ∫₀ᵗ |Φ(s, z) + wΘ(s, z)|² ds ≤ Im w}`. By the Christoffel–Darboux identity
(`TauCeti.im_conj_mul_diracFundamentalMatrix_mulVec`), `Im (conj u(t) v(t))` equals
`-Im w + Im z ∫₀ᵗ |Φ + wΘ|²`, so `D_t(z)` is also described at the single time `t`:

* `TauCeti.mem_diracWeylDisc_iff_im_conj_mul_nonpos`: `w ∈ D_t(z)` iff `Im (conj u(t) v(t)) ≤ 0`;
* `TauCeti.mem_diracWeylDisc_iff_norm_le`: `w ∈ D_t(z)` iff `|E~(t, z) + w E(t, z)|` is at most
  `|E~#(t, z) + w E#(t, z)|`, for the Hermite–Biehler functions `E = A - iC` and `E~ = B - iD`
  (`TauCeti.diracHermiteBiehler`, `TauCeti.diracHermiteBiehlerDirichlet`), since `u - iv` and
  `u + iv` are `E~ + wE` and `E~# + wE#` at time `t`;
* `TauCeti.diracWeylDisc_eq_closedBall`: for `t > 0` and `Im z > 0`, `D_t(z)` is a closed disc of
  radius `1 / (2 Im z ∫₀ᵗ |Θ(s, z)|² ds)`, because `|E|² - |E#|² = 4 Im z ∫₀ᵗ |Θ|²` and
  `E E~# - E~ E# = 2i`;
* `TauCeti.neg_div_mem_diracWeylDisc`: the point `-E~(t, z) / E(t, z)`, where `u - iv` vanishes,
  lies in `D_t(z)`;
* `TauCeti.diracWeylDisc_subset_diracWeylDisc`: the discs decrease in `t`.

**The limit point property.** For `Im z > 0` the Neumann solution is not square-integrable on
`(0, ∞)` (`TauCeti.not_integrableOn_norm_sq_diracFundamentalMatrix`), so
`∫₀ᵗ |Θ(s, z)|² ds → ∞` (`TauCeti.tendsto_integral_norm_sq_diracFundamentalMatrix_atTop`), the
radii shrink to `0`, and the nested discs meet in a single point, the **Weyl function** `m(z)`
(`TauCeti.diracWeylFunction`, `TauCeti.iInter₂_diracWeylDisc_eq_singleton`). It is the unique
`w` for which `Φ + wΘ` is square-integrable on `(0, ∞)`
(`TauCeti.integrableOn_norm_sq_diracFundamentalMatrix_mulVec_iff`), `Im m(z) > 0`
(`TauCeti.im_diracWeylFunction_pos`), and `-E~(t, z) / E(t, z) → m(z)` as `t → ∞` with error at
most the diameter of `D_t(z)` (`TauCeti.norm_neg_div_sub_diracWeylFunction_le`,
`TauCeti.tendsto_neg_div_diracWeylFunction`). For the zero potential `m = i`
(`TauCeti.diracWeylFunction_zero_potential`).

The proof of the limit point property is the classical one. If `Θ` were square-integrable, pick
`w` in every disc; then `Φ + wΘ`, and hence `Φ`, would be square-integrable too, while
`1 = |AD - BC| ≤ (|A|² + |B|² + |C|² + |D|²) / 2` at every time, by `det M = 1`.

## References

* R. Romanov, *Canonical systems and de Branges spaces*, arXiv:1408.6022, §8, Theorem 15 and
  Lemma 23.
-/

public section

open MeasureTheory Set Matrix Complex ComplexConjugate Filter Topology Metric

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ} {z w : ℂ}

/-- The **Weyl disc** `D_t(z)` of the Dirac system with potential `q`: the set of `w ∈ ℂ` with
`Im z ∫₀ᵗ |Φ(s, z) + w Θ(s, z)|² ds ≤ Im w`, where `Θ = (A, C)` and `Φ = (B, D)` are the Neumann
and Dirichlet solutions, so that `Φ + wΘ = M_q(·, z) (w, 1)`. -/
def diracWeylDisc (q : ℝ → ℂ) (t : ℝ) (z : ℂ) : Set ℂ :=
  {w | z.im * ∫ s in (0 : ℝ)..t, (‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 1‖ ^ 2) ≤ w.im}

/-- Membership in the Weyl disc: `w ∈ D_t(z)` iff `Im z ∫₀ᵗ |Φ(s, z) + w Θ(s, z)|² ds ≤ Im w`. -/
@[simp]
theorem mem_diracWeylDisc :
    w ∈ diracWeylDisc q t z ↔
      z.im * ∫ s in (0 : ℝ)..t, (‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 0‖ ^ 2 +
        ‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 1‖ ^ 2) ≤ w.im :=
  Iff.rfl

/-- `w ∈ D_t(z)` exactly when the solution `(u, v) = Φ + wΘ` satisfies `Im (conj u v) ≤ 0` at time
`t`. -/
theorem mem_diracWeylDisc_iff_im_conj_mul_nonpos (hq : IntegrableOn q (uIcc 0 t)) :
    w ∈ diracWeylDisc q t z ↔
      (conj ((diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0) *
        (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1).im ≤ 0 := by
  have h := im_conj_mul_diracFundamentalMatrix_mulVec hq z ![w, 1]
  simp only [cons_val_zero, cons_val_one, mul_one, conj_im] at h
  rw [mem_diracWeylDisc, ← h]
  constructor <;> intro h' <;> linarith

/-- `w ∈ D_t(z)` exactly when `|E~(t, z) + w E(t, z)| ≤ |E~#(t, z) + w E#(t, z)|`, with the
Hermite–Biehler functions `E = A - iC`, `E~ = B - iD` and their reflections
`E#(t, z) = conj E(t, conj z)`, `E~#(t, z) = conj E~(t, conj z)`. -/
theorem mem_diracWeylDisc_iff_norm_le (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    w ∈ diracWeylDisc q t z ↔
      ‖diracHermiteBiehlerDirichlet q t z + w * diracHermiteBiehler q t z‖ ≤
        ‖conj (diracHermiteBiehlerDirichlet q t (conj z)) +
          w * conj (diracHermiteBiehler q t (conj z))‖ := by
  rw [mem_diracWeylDisc_iff_im_conj_mul_nonpos (uIcc_of_le ht ▸ hq),
    conj_diracHermiteBiehler_conj hq ht, conj_diracHermiteBiehlerDirichlet_conj hq ht,
    diracHermiteBiehler_def, diracHermiteBiehlerDirichlet_def,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, mul_one]
  -- With `(u, v) = Φ + wΘ` at time `t`, `|u - iv|² - |u + iv|² = 4 Im (conj u v)`.
  generalize diracFundamentalMatrix q t z 0 0 = a
  generalize diracFundamentalMatrix q t z 0 1 = b
  generalize diracFundamentalMatrix q t z 1 0 = c
  generalize diracFundamentalMatrix q t z 1 1 = d
  have key : ‖b - I * d + w * (a - I * c)‖ ^ 2 - ‖b + I * d + w * (a + I * c)‖ ^ 2 =
      4 * (conj (a * w + b) * (c * w + d)).im := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
      I_re, I_im, conj_re, conj_im]
    ring
  constructor <;> intro h <;> linarith

/-- The Weyl disc `D_t(z)` is closed. -/
theorem isClosed_diracWeylDisc (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    IsClosed (diracWeylDisc q t z) := by
  have h : diracWeylDisc q t z = {w | ‖diracHermiteBiehlerDirichlet q t z +
      w * diracHermiteBiehler q t z‖ ≤ ‖conj (diracHermiteBiehlerDirichlet q t (conj z)) +
        w * conj (diracHermiteBiehler q t (conj z))‖} :=
    Set.ext fun _ ↦ mem_diracWeylDisc_iff_norm_le hq ht
  rw [h]
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- In the closed upper half-plane, the point `-E~(t, z) / E(t, z)`, where `u - iv` vanishes for
the solution `(u, v) = Φ + wΘ`, lies in the Weyl disc `D_t(z)`. -/
theorem neg_div_mem_diracWeylDisc (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z ∈ diracWeylDisc q t z := by
  rw [mem_diracWeylDisc_iff_norm_le hq ht, div_mul_cancel₀ _ (diracHermiteBiehler_ne_zero hq ht hz),
    add_neg_cancel, norm_zero]
  exact norm_nonneg _

/-- **The Weyl disc is a disc.** For `t > 0` and `Im z > 0`, `D_t(z)` is the closed disc of radius
`1 / (2 Im z ∫₀ᵗ |Θ(s, z)|² ds)` centred at `-(conj E E~ - conj E# E~#) / (|E|² - |E#|²)`, with
`E = E(t, z)`, `E~ = E~(t, z)` and the reflections `E#(t, z) = conj E(t, conj z)`,
`E~#(t, z) = conj E~(t, conj z)`. -/
theorem diracWeylDisc_eq_closedBall (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t) (hz : 0 < z.im) :
    diracWeylDisc q t z = closedBall
      (-(conj (diracHermiteBiehler q t z) * diracHermiteBiehlerDirichlet q t z -
          diracHermiteBiehler q t (conj z) * conj (diracHermiteBiehlerDirichlet q t (conj z))) /
        (‖diracHermiteBiehler q t z‖ ^ 2 - ‖diracHermiteBiehler q t (conj z)‖ ^ 2 : ℝ))
      (2 * z.im * ∫ s in (0 : ℝ)..t,
        (‖diracFundamentalMatrix q s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 0‖ ^ 2))⁻¹ := by
  ext w
  rw [mem_diracWeylDisc_iff_norm_le hq ht.le, mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  -- `k = |E|² - |E#|² = 4 Im z ∫₀ᵗ |Θ|²` is positive, and `|E E~# - E~ E#| = |2i| = 2`.
  have hk := norm_sub_I_mul_sq_sub_norm_conj_sq_diracFundamentalMatrix hq ht.le z 0
  rw [← diracHermiteBiehler_def, ← diracHermiteBiehler_def, RCLike.norm_conj] at hk
  have hdet := diracHermiteBiehler_mul_conj_sub_mul_conj hq ht.le (z := z)
  have hpos := mul_pos hz (integral_norm_sq_diracFundamentalMatrix_pos hq ht z 0)
  generalize ∫ s in (0 : ℝ)..t,
    (‖diracFundamentalMatrix q s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 0‖ ^ 2) = J
    at hk hpos ⊢
  generalize diracHermiteBiehler q t z = b at hk hdet ⊢
  generalize diracHermiteBiehlerDirichlet q t z = a at hdet ⊢
  generalize diracHermiteBiehler q t (conj z) = d at hk hdet ⊢
  generalize diracHermiteBiehlerDirichlet q t (conj z) = c at hdet ⊢
  set k : ℝ := ‖b‖ ^ 2 - ‖d‖ ^ 2 with hk'
  have hk0 : 0 < k := by rw [hk, mul_assoc]; exact mul_pos four_pos hpos
  -- Completing the square: `k (|a + wb|² - |c + wd|²) = |kw + β|² - |bc - ad|²` for the
  -- reflected `c`, `d`, with `β = conj b a - conj d c` and `bc - ad = 2i`.
  have key : k * (‖a + w * b‖ ^ 2 - ‖conj c + w * conj d‖ ^ 2) =
      ‖(k : ℂ) * w + (conj b * a - d * conj c)‖ ^ 2 - ‖b * conj c - a * conj d‖ ^ 2 := by
    simp only [hk', ← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re,
      mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
    ring
  rw [hdet, norm_mul, Complex.norm_two, norm_I, mul_one] at key
  -- `|w - c₀| = |kw + β| / k` for the centre `c₀ = -β / k`, and the radius is `2 / k`.
  have hw : w - -(conj b * a - d * conj c) / (k : ℂ) =
      ((k : ℂ) * w + (conj b * a - d * conj c)) / k := by
    have : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk0.ne'
    field_simp
    ring
  have hr : (2 * z.im * J)⁻¹ = 2 / k := by
    rw [hk]
    field_simp
    ring
  rw [hw, norm_div, norm_real, Real.norm_of_nonneg hk0.le, hr, div_le_div_iff_of_pos_right hk0]
  have hN := norm_nonneg ((k : ℂ) * w + (conj b * a - d * conj c))
  generalize ‖(k : ℂ) * w + (conj b * a - d * conj c)‖ = N at key hN ⊢
  constructor <;> intro h
  · nlinarith
  · nlinarith

/-- `|Y(s)|² = |Y₀(s)|² + |Y₁(s)|²` for a solution `Y(s) = M(s, z) v` is interval integrable on
`[0, t]`. -/
private theorem intervalIntegrable_norm_sq_diracFundamentalMatrix_mulVec
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (z : ℂ) (v : Fin 2 → ℂ) :
    IntervalIntegrable (fun s ↦ ‖(diracFundamentalMatrix q s z *ᵥ v) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix q s z *ᵥ v) 1‖ ^ 2) volume 0 t := by
  have hc (i : Fin 2) := (continuous_apply i).comp_continuousOn
    (continuousOn_diracFundamentalMatrix_mulVec hq (left_mem_Icc.2 ht) z v)
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le ht]
  exact (((hc 0).norm).pow 2).add (((hc 1).norm).pow 2)

/-- **The Weyl discs are nested.** In the closed upper half-plane, `D_t(z) ⊆ D_s(z)` for
`0 ≤ s ≤ t`. -/
theorem diracWeylDisc_subset_diracWeylDisc {s : ℝ} (hq : IntegrableOn q (Icc 0 t)) (hs : 0 ≤ s)
    (hst : s ≤ t) (hz : 0 ≤ z.im) : diracWeylDisc q t z ⊆ diracWeylDisc q s z := fun w hw ↦ by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hz) hw
  exact intervalIntegral.integral_mono_interval le_rfl hs hst
    (Eventually.of_forall fun _ ↦ by positivity)
    (intervalIntegrable_norm_sq_diracFundamentalMatrix_mulVec hq (hs.trans hst) z _)

/-- In the upper half-plane, the Weyl discs `D_t(z)`, `t ≥ 0`, have a common point. -/
theorem exists_forall_mem_diracWeylDisc (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im) :
    ∃ w, ∀ t, 0 ≤ t → w ∈ diracWeylDisc q t z := by
  have hqT (T : ℝ) : IntegrableOn q (Icc 0 T) :=
    hq.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  -- The discs `D_{n + 1}(z)` are nested, nonempty and closed, and `D_1(z)` is compact.
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ ↦ diracWeylDisc q (n + 1) z)
    (fun n ↦ diracWeylDisc_subset_diracWeylDisc (hqT _) (by positivity) (by simp) hz.le)
    (fun n ↦ ⟨_, neg_div_mem_diracWeylDisc (hqT _) (by positivity) hz.le⟩)
    (by
      simp only [Nat.cast_zero, zero_add]
      rw [diracWeylDisc_eq_closedBall (hqT 1) one_pos hz]
      exact isCompact_closedBall _ _)
    (fun n ↦ isClosed_diracWeylDisc (hqT _) (by positivity))
  refine ⟨w, fun t ht ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact diracWeylDisc_subset_diracWeylDisc (hqT _) ht (by linarith) hz.le (mem_iInter.1 hw n)

/-- `|Y(s)|²` is almost everywhere strongly measurable on `(0, ∞)` for every solution
`Y(s) = M(s, z) v`. -/
private theorem aestronglyMeasurable_norm_sq_diracFundamentalMatrix_mulVec
    (hq : LocallyIntegrableOn q (Ici 0)) (z : ℂ) (v : Fin 2 → ℂ) :
    AEStronglyMeasurable (fun s ↦ ‖(diracFundamentalMatrix q s z *ᵥ v) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix q s z *ᵥ v) 1‖ ^ 2) (volume.restrict (Ioi 0)) := by
  have hc (i : Fin 2) := (continuous_apply i).comp_continuousOn
    (isDiracSolution_diracFundamentalMatrix_mulVec hq z v).continuousOn
  exact (((((hc 0).norm).pow 2).add (((hc 1).norm).pow 2)).mono Ioi_subset_Ici_self)
    |>.aestronglyMeasurable measurableSet_Ioi

/-- If `w` lies in every Weyl disc `D_t(z)`, `Im z > 0`, then `Φ + wΘ` is square-integrable on
`(0, ∞)`. -/
private theorem integrableOn_norm_sq_of_forall_mem_diracWeylDisc
    (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im)
    (hw : ∀ t, 0 ≤ t → w ∈ diracWeylDisc q t z) :
    IntegrableOn (fun s ↦ ‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 1‖ ^ 2) (Ioi 0) := by
  have hqT (T : ℝ) : IntegrableOn q (Icc 0 T) :=
    hq.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (w.im / z.im) 0
    (fun n ↦ ?_) tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le n.cast_nonneg).1
      (intervalIntegrable_norm_sq_diracFundamentalMatrix_mulVec (hqT n) n.cast_nonneg z _)
  · rw [intervalIntegral.integral_congr fun s _ ↦ Real.norm_of_nonneg (by positivity),
      le_div_iff₀ hz, mul_comm]
    exact hw n n.cast_nonneg

/-- At every time, `|A|² + |B|² + |C|² + |D|² ≥ 2` for the entries of the fundamental matrix,
because `AD - BC = 1`. -/
private theorem two_le_norm_sq_diracFundamentalMatrix (hq : IntegrableOn q (uIcc 0 t)) (z : ℂ) :
    2 ≤ ‖diracFundamentalMatrix q t z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q t z 1 0‖ ^ 2 +
      (‖diracFundamentalMatrix q t z 0 1‖ ^ 2 + ‖diracFundamentalMatrix q t z 1 1‖ ^ 2) := by
  have hdet := det_diracFundamentalMatrix hq z
  rw [det_fin_two] at hdet
  have h1 := congrArg norm hdet
  rw [norm_one] at h1
  have h2 : (1 : ℝ) ≤ _ := h1 ▸ norm_sub_le _ _
  rw [norm_mul, norm_mul] at h2
  nlinarith [sq_nonneg (‖diracFundamentalMatrix q t z 0 0‖ - ‖diracFundamentalMatrix q t z 1 1‖),
    sq_nonneg (‖diracFundamentalMatrix q t z 0 1‖ - ‖diracFundamentalMatrix q t z 1 0‖)]

/-- **The limit point property.** In the upper half-plane the Neumann solution `Θ = (A, C)` of
the Dirac system is not square-integrable on `(0, ∞)`. -/
theorem not_integrableOn_norm_sq_diracFundamentalMatrix (hq : LocallyIntegrableOn q (Ici 0))
    (hz : 0 < z.im) :
    ¬ IntegrableOn (fun s ↦ ‖diracFundamentalMatrix q s z 0 0‖ ^ 2 +
      ‖diracFundamentalMatrix q s z 1 0‖ ^ 2) (Ioi 0) := by
  intro hΘ
  have hqT (T : ℝ) : IntegrableOn q (Icc 0 T) :=
    hq.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  obtain ⟨w, hw⟩ := exists_forall_mem_diracWeylDisc hq hz
  have hY := integrableOn_norm_sq_of_forall_mem_diracWeylDisc hq hz hw
  simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, mul_one] at hY
  -- `Φ = (Φ + wΘ) - wΘ` is square-integrable too.
  have hΦ : IntegrableOn (fun s ↦ ‖diracFundamentalMatrix q s z 0 1‖ ^ 2 +
      ‖diracFundamentalMatrix q s z 1 1‖ ^ 2) (Ioi 0) := by
    refine ((hY.const_mul 2).add (hΘ.const_mul (2 * ‖w‖ ^ 2))).mono'
      (by simpa [mulVec, dotProduct, Fin.sum_univ_two] using
        aestronglyMeasurable_norm_sq_diracFundamentalMatrix_mulVec hq z ![0, 1])
      (Eventually.of_forall fun s ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (by positivity)]
    have h (i : Fin 2) := (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le
      (diracFundamentalMatrix q s z i 0 * w + diracFundamentalMatrix q s z i 1)
      (diracFundamentalMatrix q s z i 0 * w)) 2).trans add_sq_le
    simp only [add_sub_cancel_left, norm_mul, mul_pow] at h
    nlinarith [h 0, h 1]
  -- But `|Θ|² + |Φ|² ≥ 2` at every time, by `det M = 1`.
  have h2 : IntegrableOn (fun _ ↦ (2 : ℝ)) (Ioi (0 : ℝ)) :=
    (hΘ.add hΦ).mono' aestronglyMeasurable_const <| (ae_restrict_iff' measurableSet_Ioi).2 <|
      Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_two]
        exact two_le_norm_sq_diracFundamentalMatrix (uIcc_of_le (le_of_lt hs) ▸ hqT s) z
  rw [integrableOn_const_iff] at h2
  simp at h2

/-- In the upper half-plane, `∫₀ᵗ |Θ(s, z)|² ds → ∞` as `t → ∞`, for the Neumann solution
`Θ = (A, C)`. -/
theorem tendsto_integral_norm_sq_diracFundamentalMatrix_atTop
    (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
      (‖diracFundamentalMatrix q s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 0‖ ^ 2))
      atTop atTop := by
  have hqT (T : ℝ) : IntegrableOn q (Icc 0 T) :=
    hq.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  have hi (T : ℝ) (hT : 0 ≤ T) := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using
      intervalIntegrable_norm_sq_diracFundamentalMatrix_mulVec (hqT T) hT z ![1, 0]
  -- The integral is monotone in `t ≥ 0`; if it were bounded, `Θ` would be square-integrable.
  have hmono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      ∫ r in (0 : ℝ)..s, (‖diracFundamentalMatrix q r z 0 0‖ ^ 2 +
        ‖diracFundamentalMatrix q r z 1 0‖ ^ 2) ≤
      ∫ r in (0 : ℝ)..t, (‖diracFundamentalMatrix q r z 0 0‖ ^ 2 +
        ‖diracFundamentalMatrix q r z 1 0‖ ^ 2) :=
    intervalIntegral.integral_mono_interval le_rfl hs hst
      (Eventually.of_forall fun _ ↦ by positivity) (hi t (hs.trans hst))
  refine tendsto_atTop_atTop.2 fun B ↦ ?_
  by_contra! h
  refine not_integrableOn_norm_sq_diracFundamentalMatrix hq hz <|
    integrableOn_Ioi_of_intervalIntegral_norm_bounded B 0 (fun n ↦ ?_)
      tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le n.cast_nonneg).1 (hi n n.cast_nonneg)
  · obtain ⟨t, hnt, ht⟩ := h n
    rw [intervalIntegral.integral_congr fun s _ ↦ Real.norm_of_nonneg (by positivity)]
    exact (hmono n.cast_nonneg hnt).trans ht.le

/-- Two points of the Weyl disc `D_t(z)`, `t > 0`, `Im z > 0`, are at distance at most its diameter
`1 / (Im z ∫₀ᵗ |Θ(s, z)|² ds)`. -/
theorem norm_sub_le_of_mem_diracWeylDisc {w' : ℂ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) (hw : w ∈ diracWeylDisc q t z) (hw' : w' ∈ diracWeylDisc q t z) :
    ‖w - w'‖ ≤ (z.im * ∫ s in (0 : ℝ)..t,
      (‖diracFundamentalMatrix q s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 0‖ ^ 2))⁻¹ := by
  rw [diracWeylDisc_eq_closedBall hq ht hz, mem_closedBall] at hw hw'
  have h := (dist_triangle_right w w' _).trans (add_le_add hw hw')
  rw [dist_eq_norm] at h
  refine h.trans_eq ?_
  rw [← two_mul, mul_assoc, mul_inv, mul_inv_cancel_left₀ two_ne_zero]

/-- The **Weyl function** `m(z)` of the Dirac system with potential `q`. For `z` in the upper
half-plane and `q` locally integrable on `[0, ∞)` it is the unique point common to all Weyl discs
`D_t(z)`, `t ≥ 0` (`TauCeti.iInter₂_diracWeylDisc_eq_singleton`); outside the upper half-plane
its value is not meaningful. -/
noncomputable def diracWeylFunction (q : ℝ → ℂ) (z : ℂ) : ℂ :=
  Classical.epsilon fun w ↦ ∀ t, 0 ≤ t → w ∈ diracWeylDisc q t z

/-- The Weyl function lies in every Weyl disc. -/
theorem diracWeylFunction_mem_diracWeylDisc (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im)
    (ht : 0 ≤ t) : diracWeylFunction q z ∈ diracWeylDisc q t z :=
  Classical.epsilon_spec (exists_forall_mem_diracWeylDisc hq hz) t ht

/-- The Weyl function is the only point lying in every Weyl disc. -/
theorem eq_diracWeylFunction_of_forall_mem (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im)
    (hw : ∀ t, 0 ≤ t → w ∈ diracWeylDisc q t z) : w = diracWeylFunction q z := by
  have hqT (T : ℝ) : IntegrableOn q (Icc 0 T) :=
    hq.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  -- The diameters `1 / (Im z ∫₀ᵗ |Θ|²)` of the discs tend to `0`.
  have hlim := ((tendsto_integral_norm_sq_diracFundamentalMatrix_atTop hq hz).const_mul_atTop
    hz).inv_tendsto_atTop
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto hlim ?_))
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact norm_sub_le_of_mem_diracWeylDisc (hqT t) ht hz (hw t ht.le)
    (diracWeylFunction_mem_diracWeylDisc hq hz ht.le)

/-- **The limit point property.** In the upper half-plane the Weyl discs `D_t(z)`, `t ≥ 0`, meet in
the single point `m(z)`. -/
theorem iInter₂_diracWeylDisc_eq_singleton (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im) :
    ⋂ t ≥ (0 : ℝ), diracWeylDisc q t z = {diracWeylFunction q z} := by
  ext w
  simp only [mem_iInter₂, mem_singleton_iff, ge_iff_le]
  exact ⟨eq_diracWeylFunction_of_forall_mem hq hz,
    fun h t ht ↦ h ▸ diracWeylFunction_mem_diracWeylDisc hq hz ht⟩

/-- **The Weyl solution.** `Φ + m(z) Θ` is square-integrable on `(0, ∞)`, and `m(z)` is the only
`w` with `Φ + wΘ` square-integrable on `(0, ∞)`. -/
theorem integrableOn_norm_sq_diracFundamentalMatrix_mulVec_iff
    (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im) :
    IntegrableOn (fun s ↦ ‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 1‖ ^ 2) (Ioi 0) ↔ w = diracWeylFunction q z := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ integrableOn_norm_sq_of_forall_mem_diracWeylDisc hq hz
    fun t ht ↦ diracWeylFunction_mem_diracWeylDisc hq hz ht⟩
  by_contra hne
  have hm := integrableOn_norm_sq_of_forall_mem_diracWeylDisc hq hz
    fun t ht ↦ diracWeylFunction_mem_diracWeylDisc hq hz ht
  set m := diracWeylFunction q z
  simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, mul_one] at hw hm
  have hwm : 0 < ‖w - m‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  -- `Θ = ((Φ + wΘ) - (Φ + mΘ)) / (w - m)` would be square-integrable.
  refine not_integrableOn_norm_sq_diracFundamentalMatrix hq hz <|
    ((hw.add hm).const_mul (2 / ‖w - m‖ ^ 2)).mono'
      (by simpa [mulVec, dotProduct, Fin.sum_univ_two] using
        aestronglyMeasurable_norm_sq_diracFundamentalMatrix_mulVec hq z ![1, 0])
      (Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, le_div_iff₀ hwm]
  have h (i : Fin 2) := (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le
    (diracFundamentalMatrix q s z i 0 * w + diracFundamentalMatrix q s z i 1)
    (diracFundamentalMatrix q s z i 0 * m + diracFundamentalMatrix q s z i 1)) 2).trans add_sq_le
  simp only [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, mul_pow] at h
  nlinarith [h 0, h 1]

/-- The Weyl function lies in the upper half-plane. -/
theorem im_diracWeylFunction_pos (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im) :
    0 < (diracWeylFunction q z).im := by
  have hq1 : IntegrableOn q (Icc 0 1) :=
    hq.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  refine lt_of_lt_of_le (mul_pos hz ?_) (diracWeylFunction_mem_diracWeylDisc hq hz zero_le_one)
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_norm_sq_diracFundamentalMatrix_mulVec hq1 zero_le_one z _)
    (fun s hs ↦ ?_) one_pos
  -- `M(s, z) (m, 1) ≠ 0` since `det M(s, z) = 1`.
  have hY : diracFundamentalMatrix q s z *ᵥ ![diracWeylFunction q z, 1] ≠ 0 := fun h ↦ by
    have hdet := det_diracFundamentalMatrix (q := q) (t := s) (hq1.mono_set (by
      rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le)) z
    have := congrFun (eq_zero_of_mulVec_eq_zero (by simp [hdet]) h) 1
    simp at this
  refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne fun h ↦ hY ?_
  obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
  rw [sq_eq_zero_iff, norm_eq_zero] at h0 h1
  ext i
  fin_cases i <;> assumption

/-- **Approximation of the Weyl function.** For `t > 0` and `Im z > 0`, `-E~(t, z) / E(t, z)` is
within the diameter `1 / (Im z ∫₀ᵗ |Θ(s, z)|² ds)` of the Weyl disc `D_t(z)` from `m(z)`. -/
theorem norm_neg_div_sub_diracWeylFunction_le (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 < t)
    (hz : 0 < z.im) :
    ‖-diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z - diracWeylFunction q z‖ ≤
      (z.im * ∫ s in (0 : ℝ)..t,
        (‖diracFundamentalMatrix q s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 0‖ ^ 2))⁻¹ := by
  have hqt : IntegrableOn q (Icc 0 t) :=
    hq.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  exact norm_sub_le_of_mem_diracWeylDisc hqt ht hz (neg_div_mem_diracWeylDisc hqt ht.le hz.le)
    (diracWeylFunction_mem_diracWeylDisc hq hz ht.le)

/-- In the upper half-plane, `-E~(t, z) / E(t, z) → m(z)` as `t → ∞`. -/
theorem tendsto_neg_div_diracWeylFunction (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im) :
    Tendsto (fun t ↦ -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z) atTop
      (𝓝 (diracWeylFunction q z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_integral_norm_sq_diracFundamentalMatrix_atTop hq hz).const_mul_atTop
      hz).inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact norm_neg_div_sub_diracWeylFunction_le hq ht hz

/-- **The free Dirac system.** For the zero potential the Weyl function is `m(z) = i` in the upper
half-plane, since `-E~(t, z) / E(t, z) = i` for every `t ≥ 0`. -/
theorem diracWeylFunction_zero_potential (hz : 0 < z.im) : diracWeylFunction 0 z = I := by
  have hq : LocallyIntegrableOn (0 : ℝ → ℂ) (Ici 0) := locallyIntegrableOn_zero
  refine (eq_diracWeylFunction_of_forall_mem hq hz fun t ht ↦ ?_).symm
  have hqt : IntegrableOn (0 : ℝ → ℂ) (Icc 0 t) := integrableOn_zero
  have hE := diracHermiteBiehler_ne_zero hqt ht hz.le
  convert neg_div_mem_diracWeylDisc hqt ht hz.le using 1
  rw [eq_div_iff hE]
  simp only [diracHermiteBiehler_def, diracHermiteBiehlerDirichlet_def,
    diracFundamentalMatrix_zero_potential]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    neg_sub, sub_neg_eq_add]
  linear_combination (-sin (t * z)) * I_sq

end TauCeti
