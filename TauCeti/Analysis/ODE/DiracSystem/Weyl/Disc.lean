/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.ChristoffelDarboux
public import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Basic
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Reflection
import TauCeti.Analysis.ODE.DiracSystem.ZeroFree
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Finite-time Weyl discs of the Dirac system

The Weyl disc is the finite-energy inequality for the Dirichlet column plus a scalar
multiple of the Neumann column. It is a closed Euclidean disc of explicit radius at
positive time and spectral height, and decreases under extension of the time interval.
The two terminal coordinate zeros give boundary points. The quotient of the two
Hermite–Biehler functions gives an interior point.

## References

* R. Romanov, *Canonical systems and de Branges spaces*, arXiv:1408.6022, §8, Theorem 15.
-/

public section

open Complex Matrix MeasureTheory Set
open scoped ComplexConjugate Interval

namespace TauCeti

private theorem integrableOn_uIcc_of_Icc {q : ℝ → ℂ} {t : ℝ} (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) : IntegrableOn q (uIcc 0 t) := by
  rwa [uIcc_of_le ht]

/-- The finite-time Dirac Weyl set: the parameters `w` for which the solution
`X = M_q(·, z) (w, 1)` (the Dirichlet solution plus `w` times the Neumann solution) satisfies
`Im z ∫₀ᵗ |X(s)|² ds ≤ Im w`. For `t > 0` and `Im z > 0` it is a closed disc
(`TauCeti.exists_diracWeylDisc_eq_closedBall`); at `t = 0` it is the closed upper half-plane. -/
noncomputable def diracWeylDisc (q : ℝ → ℂ) (t : ℝ) (z : ℂ) : Set ℂ :=
  {w | z.im * ∫ r in (0 : ℝ)..t,
    (‖(diracFundamentalMatrix q r z *ᵥ ![w, 1]) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix q r z *ᵥ ![w, 1]) 1‖ ^ 2) ≤ w.im}

/-- Membership in the Weyl disc is the finite-energy inequality. -/
@[simp] theorem mem_diracWeylDisc {q : ℝ → ℂ} {t : ℝ} {z w : ℂ} :
    w ∈ diracWeylDisc q t z ↔ z.im * ∫ r in (0 : ℝ)..t,
        (‖(diracFundamentalMatrix q r z *ᵥ ![w, 1]) 0‖ ^ 2 +
          ‖(diracFundamentalMatrix q r z *ᵥ ![w, 1]) 1‖ ^ 2) ≤ w.im := by
  rw [diracWeylDisc, mem_ofPred_eq]

/-- At time zero the Weyl set is the entire closed upper half-plane. -/
@[simp] theorem diracWeylDisc_zero (q : ℝ → ℂ) (z : ℂ) :
    diracWeylDisc q 0 z = {w : ℂ | 0 ≤ w.im} := by
  ext w
  simp

/-- Weyl-disc membership is equivalent to nonpositive terminal symplectic flux. -/
theorem mem_diracWeylDisc_iff_terminal_flux_nonpos
    {q : ℝ → ℂ} {t : ℝ} {z w : ℂ} (hq : IntegrableOn q (uIcc 0 t)) :
    w ∈ diracWeylDisc q t z ↔
      (conj ((diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0) *
        (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1).im ≤ 0 := by
  rw [mem_diracWeylDisc, ← im_conj_mul_diracFundamentalMatrix_mulVec_sub hq z]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, conj_im]
  constructor <;> intro h <;> linarith

private theorem weyl_flux_entry (M : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) (i : Fin 2) :
    (M *ᵥ ![w, 1]) i = M i 1 + w * M i 0 := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one]
  ring

private theorem diracWeylDisc_geometry
    {q : ℝ → ℂ} {t : ℝ} {z : ℂ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) :
    let r := 1 / (2 * (z.im * ∫ s in (0 : ℝ)..t,
      (‖diracFundamentalMatrix q s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 0‖ ^ 2)))
    let flux := fun w ↦
      (conj ((diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0) *
        (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1).im
    ∃ c : ℂ, diracWeylDisc q t z = Metric.closedBall c r ∧
      (∀ w, w ∈ Metric.sphere c r ↔ flux w = 0) ∧
      (∀ w, w ∈ Metric.ball c r ↔ flux w < 0) := by
  dsimp only
  let M := diracFundamentalMatrix q t z
  let δ : ℝ := (conj (M 0 0) * M 1 0).im
  have hq' := integrableOn_uIcc_of_Icc hq ht.le
  have hδ : δ = z.im * ∫ r in (0 : ℝ)..t,
      (‖diracFundamentalMatrix q r z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q r z 1 0‖ ^ 2) :=
    im_conj_mul_diracFundamentalMatrix hq' z 0
  have hpos : 0 < δ := hδ ▸ mul_pos hz (integral_norm_sq_diracFundamentalMatrix_pos hq ht z 0)
  rw [← hδ]
  let c := imConjAffineMulCenter (M 0 0) (M 0 1) (M 1 0) (M 1 1)
  let r := 1 / (2 * δ)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hd : M.det = 1 := det_diracFundamentalMatrix hq' z
    rwa [Matrix.det_fin_two] at hd
  have hrad : δ * r ^ 2 = 1 / (4 * δ) := by
    dsimp only [r]
    field_simp [hpos.ne']
    ring
  have H (w : ℂ) : δ * ‖w - c‖ ^ 2 =
      (conj ((M *ᵥ ![w, 1]) 0) * (M *ᵥ ![w, 1]) 1).im + δ * r ^ 2 := by
    have he := im_conj_mul_mul_norm_sub_imConjAffineMulCenter_sq (M 0 1) (M 1 1) w hpos.ne'
    rw [hdet, norm_one, one_pow] at he
    rw [hrad, weyl_flux_entry, weyl_flux_entry]
    exact he
  refine ⟨c, Set.ext fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [mem_diracWeylDisc_iff_terminal_flux_nonpos hq', Metric.mem_closedBall, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg _) hr.le]
    have hiff : δ * ‖w - c‖ ^ 2 ≤ δ * r ^ 2 ↔
        (conj ((M *ᵥ ![w, 1]) 0) * (M *ᵥ ![w, 1]) 1).im ≤ 0 := by
      rw [H]
      constructor <;> intro h <;> linarith only [h]
    exact hiff.symm.trans (mul_le_mul_iff_of_pos_left hpos)
  · rw [Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hr.le]
    have hiff : δ * ‖w - c‖ ^ 2 = δ * r ^ 2 ↔
        (conj ((M *ᵥ ![w, 1]) 0) * (M *ᵥ ![w, 1]) 1).im = 0 := by
      rw [H]
      constructor <;> intro h <;> linarith only [h]
    exact ⟨fun h ↦ hiff.mp (congrArg (δ * ·) h),
      fun h ↦ mul_left_cancel₀ hpos.ne' (hiff.mpr h)⟩
  · rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le]
    have hiff : δ * ‖w - c‖ ^ 2 < δ * r ^ 2 ↔
        (conj ((M *ᵥ ![w, 1]) 0) * (M *ᵥ ![w, 1]) 1).im < 0 := by
      rw [H]
      constructor <;> intro h <;> linarith only [h]
    exact (mul_lt_mul_iff_of_pos_left hpos).symm.trans hiff

/-- At every positive time the Weyl disc is a closed Euclidean disc of radius
one over twice the spectral height times the integrated squared Neumann solution. -/
theorem exists_diracWeylDisc_eq_closedBall
    {q : ℝ → ℂ} {t : ℝ} {z : ℂ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) :
    ∃ c : ℂ, diracWeylDisc q t z =
      Metric.closedBall c (1 / (2 * (z.im * ∫ r in (0 : ℝ)..t,
        (‖diracFundamentalMatrix q r z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q r z 1 0‖ ^ 2)))):= by
  obtain ⟨c, hc, -, -⟩ := diracWeylDisc_geometry hq ht hz
  exact ⟨c, hc⟩

/-- The boundary of the finite Weyl disc is the zero level set of the terminal flux. -/
theorem mem_frontier_diracWeylDisc_iff_terminal_flux_eq_zero
    {q : ℝ → ℂ} {t : ℝ} {z w : ℂ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) :
    w ∈ frontier (diracWeylDisc q t z) ↔
      (conj ((diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0) *
        (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1).im = 0 := by
  obtain ⟨c, hc, hb, -⟩ := diracWeylDisc_geometry hq ht hz
  rw [hc, frontier_closedBall']
  exact hb w

/-- The interior of the finite Weyl disc is the region of strictly negative terminal flux. -/
theorem mem_interior_diracWeylDisc_iff_terminal_flux_neg
    {q : ℝ → ℂ} {t : ℝ} {z w : ℂ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) :
    w ∈ interior (diracWeylDisc q t z) ↔
      (conj ((diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0) *
        (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1).im < 0 := by
  obtain ⟨c, hc, -, hi⟩ := diracWeylDisc_geometry hq ht hz
  rw [hc, interior_closedBall']
  exact hi w

/-- The finite Weyl discs decrease as the time interval grows. -/
theorem diracWeylDisc_subset_of_le
    {q : ℝ → ℂ} {s t : ℝ} {z : ℂ} (hq : IntegrableOn q (Icc 0 t))
    (hs : 0 ≤ s) (hst : s ≤ t) (hz : 0 ≤ z.im) :
    diracWeylDisc q t z ⊆ diracWeylDisc q s z := by
  intro w hw
  let v : Fin 2 → ℂ := ![w, 1]
  have hm := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hs hst
    (.of_forall fun r ↦ add_nonneg (sq_nonneg ‖(diracFundamentalMatrix q r z *ᵥ v) 0‖)
      (sq_nonneg ‖(diracFundamentalMatrix q r z *ᵥ v) 1‖))
    (intervalIntegrable_norm_sq_diracFundamentalMatrix_mulVec hq (hs.trans hst) z v)
  exact mem_diracWeylDisc.mpr ((mul_le_mul_of_nonneg_left hm hz).trans (mem_diracWeylDisc.mp hw))

/-- The Weyl inequality is equivalent to comparing the Dirac Hermite–Biehler
linear combination with the corresponding reflected combination. -/
theorem mem_diracWeylDisc_iff_norm_diracHermiteBiehler_le
    {q : ℝ → ℂ} {t : ℝ} {z w : ℂ} (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t) :
    w ∈ diracWeylDisc q t z ↔
      ‖diracHermiteBiehlerDirichlet q t z + w * diracHermiteBiehler q t z‖ ≤
        ‖conj (diracHermiteBiehlerDirichlet q t (conj z)) +
          w * conj (diracHermiteBiehler q t (conj z))‖ := by
  have hi := hq.integrableOn_uIcc_of_Ici ht
  let v := diracFundamentalMatrix q t z *ᵥ ![w, 1]
  have hm : v 0 - I * v 1 =
      diracHermiteBiehlerDirichlet q t z + w * diracHermiteBiehler q t z := by
    simp only [v, weyl_flux_entry, diracHermiteBiehlerDirichlet_def, diracHermiteBiehler_def]
    ring
  have hp : v 0 + I * v 1 =
      conj (diracHermiteBiehlerDirichlet q t (conj z)) +
        w * conj (diracHermiteBiehler q t (conj z)) := by
    simp only [v, weyl_flux_entry, conj_diracHermiteBiehlerDirichlet_conj hq ht,
      conj_diracHermiteBiehler_conj hq ht]
    ring
  rw [mem_diracWeylDisc_iff_terminal_flux_nonpos hi, ← hm, ← hp,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hiff : ‖v 0 - I * v 1‖ ^ 2 ≤ ‖v 0 + I * v 1‖ ^ 2 ↔
      (conj (v 0) * v 1).im ≤ 0 := by
    rw [← sub_nonpos, norm_sub_I_mul_sq_sub_norm_add_I_mul_sq]
    constructor <;> intro h <;> linarith only [h]
  exact hiff.symm

/-- The finite Weyl disc at positive time and positive spectral height is contained
in the open upper half-plane. -/
theorem im_pos_of_mem_diracWeylDisc
    {q : ℝ → ℂ} {t : ℝ} {z w : ℂ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) (hw : w ∈ diracWeylDisc q t z) : 0 < w.im := by
  have hp := integral_norm_sq_diracFundamentalMatrix_mulVec_pos hq ht z
    (v := ![w, 1]) fun h ↦ by simpa using congrFun h 1
  exact (mul_pos hz hp).trans_le (mem_diracWeylDisc.mp hw)

/-- The terminal Möbius quotient is real or infinite exactly on the boundary
circle of the Weyl disc. -/
theorem mem_frontier_diracWeylDisc_iff_eq_zero_or_im_div_eq_zero
    {q : ℝ → ℂ} {t : ℝ} {z w : ℂ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) :
    let v := diracFundamentalMatrix q t z *ᵥ ![w, 1]
    w ∈ frontier (diracWeylDisc q t z) ↔ v 1 = 0 ∨ (v 0 / v 1).im = 0 := by
  dsimp only
  rw [mem_frontier_diracWeylDisc_iff_terminal_flux_eq_zero hq ht hz]
  generalize (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0 = u
  generalize (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1 = v
  by_cases hv : v = 0
  · simp [hv]
  · have hn : normSq v ≠ 0 := (normSq_pos.mpr hv).ne'
    simp only [hv, false_or, div_im, ← sub_div, div_eq_zero_iff, hn, or_false,
      mul_im, conj_re, conj_im]
    constructor <;> intro h <;> linarith only [h]

private theorem diracWeyl_neumann_entries_ne_zero
    {q : ℝ → ℂ} {t : ℝ} {z : ℂ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) :
    diracFundamentalMatrix q t z 0 0 ≠ 0 ∧ diracFundamentalMatrix q t z 1 0 ≠ 0 := by
  have hm := im_conj_mul_diracFundamentalMatrix (integrableOn_uIcc_of_Icc hq ht.le) z 0
  have hs := mul_pos hz (integral_norm_sq_diracFundamentalMatrix_pos hq ht z 0)
  rw [← hm] at hs
  constructor <;> intro hn <;> simp [hn] at hs

/-- The parameters that make either terminal coordinate vanish lie on the boundary. -/
theorem neg_div_mem_frontier_diracWeylDisc
    {q : ℝ → ℂ} {t : ℝ} {z : ℂ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) :
    let M := diracFundamentalMatrix q t z
    (-(M 1 1 / M 1 0)) ∈ frontier (diracWeylDisc q t z) ∧
      (-(M 0 1 / M 0 0)) ∈ frontier (diracWeylDisc q t z) := by
  dsimp only
  have h := diracWeyl_neumann_entries_ne_zero hq ht hz
  simp only [mem_frontier_diracWeylDisc_iff_terminal_flux_eq_zero hq ht hz, weyl_flux_entry,
    neg_mul, div_mul_cancel₀ _ h.1, div_mul_cancel₀ _ h.2, add_neg_cancel,
    map_zero, zero_mul, mul_zero, zero_im, and_self]

/-- The parameter annihilating the Hermite–Biehler linear combination belongs to the
interior of the finite Weyl disc. -/
theorem neg_diracHermiteBiehlerDirichlet_div_mem_interior_diracWeylDisc
    {q : ℝ → ℂ} {t : ℝ} {z : ℂ} (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 < t)
    (hz : 0 < z.im) :
    -(diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z) ∈
      interior (diracWeylDisc q t z) := by
  have hq' := hq.integrableOn_uIcc_of_Ici ht.le
  have hqI : IntegrableOn q (Icc 0 t) :=
    hq.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  rw [mem_interior_diracWeylDisc_iff_terminal_flux_neg hqI ht hz]
  set w := -(diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z)
  set v := diracFundamentalMatrix q t z *ᵥ ![w, 1]
  have hE := diracHermiteBiehler_ne_zero hq ht.le hz.le
  have hminus : v 0 - I * v 1 = 0 := by
    have he : v 0 - I * v 1 =
        diracHermiteBiehlerDirichlet q t z + w * diracHermiteBiehler q t z := by
      simp only [v, weyl_flux_entry, diracHermiteBiehler_def, diracHermiteBiehlerDirichlet_def]
      ring
    rw [he]
    simp only [w, neg_mul, div_mul_cancel₀ _ hE, add_neg_cancel]
  have h0 := sub_eq_zero.mp hminus
  have hv1 : v 1 ≠ 0 := fun hv ↦ diracFundamentalMatrix_mulVec_ne_zero hq' z
    (v := ![w, 1]) (fun h ↦ by simpa using congrFun h 1)
    (show v = 0 from funext fun i ↦ by fin_cases i <;> simp [h0, hv])
  rw [h0, map_mul, conj_I, mul_assoc, ← normSq_eq_conj_mul_self]
  simp only [mul_im, neg_re, I_re, ofReal_im, mul_zero, neg_im, I_im, ofReal_re, neg_one_mul,
    zero_add]
  exact neg_lt_zero.mpr (normSq_pos.mpr hv1)

end TauCeti
