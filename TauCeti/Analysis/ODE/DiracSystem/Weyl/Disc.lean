/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Basic
public import TauCeti.Analysis.ODE.DiracSystem.ChristoffelDarboux
public import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Basic
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Reflection
import TauCeti.Analysis.ODE.DiracSystem.ZeroFree
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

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

/-- The finite-time Dirac Weyl set: the parameters `w` for which the solution
`X = M_q(·, z) (w, 1)` (the Dirichlet solution plus `w` times the Neumann solution) satisfies
`Im z ∫₀ᵗ |X(s)|² ds ≤ Im w`. For `t > 0` and `Im z > 0` it is a closed disc
(`TauCeti.diracWeylDisc_eq_closedBall`); at `t = 0` it is the closed upper half-plane. -/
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
theorem mem_diracWeylDisc_iff_im_conj_mul_mulVec_nonpos
    {q : ℝ → ℂ} {t : ℝ} {z w : ℂ} (hq : IntegrableOn q (uIcc 0 t)) :
    w ∈ diracWeylDisc q t z ↔
      (conj ((diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0) *
        (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1).im ≤ 0 := by
  rw [mem_diracWeylDisc, ← im_conj_mul_diracFundamentalMatrix_mulVec_sub hq z]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, conj_im]
  constructor <;> intro h <;> linarith

private theorem diracWeylDisc_geometry
    {q : ℝ → ℂ} {t : ℝ} {z : ℂ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) :
    let r := 1 / (2 * (z.im * ∫ s in (0 : ℝ)..t,
      (‖diracFundamentalMatrix q s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 0‖ ^ 2)))
    let flux := fun w ↦
      (conj ((diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0) *
        (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1).im
    let c := imConjAffineMulCenter (diracFundamentalMatrix q t z 0 0)
      (diracFundamentalMatrix q t z 0 1) (diracFundamentalMatrix q t z 1 0)
      (diracFundamentalMatrix q t z 1 1)
    diracWeylDisc q t z = Metric.closedBall c r ∧
      (∀ w, w ∈ Metric.sphere c r ↔ flux w = 0) ∧
      (∀ w, w ∈ Metric.ball c r ↔ flux w < 0) := by
  intro r flux c
  let M := diracFundamentalMatrix q t z
  let δ : ℝ := (conj (M 0 0) * M 1 0).im
  have hq' : IntegrableOn q (uIcc 0 t) := by rwa [uIcc_of_le ht.le]
  have hδ : δ = z.im * ∫ r in (0 : ℝ)..t,
      (‖diracFundamentalMatrix q r z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q r z 1 0‖ ^ 2) :=
    im_conj_mul_diracFundamentalMatrix hq' z 0
  have hpos : 0 < δ := im_conj_mul_diracFundamentalMatrix_pos hq ht hz 0
  have hr' : r = 1 / (2 * δ) := by rw [hδ]
  have hr : 0 < r := by rw [hr']; positivity
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hd : M.det = 1 := det_diracFundamentalMatrix hq' z
    rwa [Matrix.det_fin_two] at hd
  have hrad : δ * r ^ 2 = 1 / (4 * δ) := by
    rw [hr']
    field_simp [hpos.ne']
    ring
  have H (w : ℂ) : δ * ‖w - c‖ ^ 2 =
      (conj ((M *ᵥ ![w, 1]) 0) * (M *ᵥ ![w, 1]) 1).im + δ * r ^ 2 := by
    have he := im_conj_mul_mul_norm_sub_imConjAffineMulCenter_sq (M 0 1) (M 1 1) w hpos.ne'
    rw [hdet, norm_one, one_pow] at he
    rw [hrad, mulVec_fin_two]
    simp only [cons_val_zero, cons_val_one, mul_one]
    convert he using 4
    · exact congrArg conj (by ring)
    · ring
  -- Multiplying by `δ > 0` and applying `H` turns each comparison of `‖w - c‖` with `r` into the
  -- same comparison of the terminal flux with zero.
  refine ⟨Set.ext fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr.le,
      ← mul_le_mul_iff_of_pos_left hpos, H w, add_le_iff_nonpos_left,
      mem_diracWeylDisc_iff_im_conj_mul_mulVec_nonpos hq']
  · rw [Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hr.le,
      ← mul_right_inj' hpos.ne', H w, add_eq_right]
  · rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
      ← mul_lt_mul_iff_of_pos_left hpos, H w, add_lt_iff_neg_right]

/-- At every positive time the Weyl disc is the closed Euclidean disc centred at
`Complex.imConjAffineMulCenter` of the terminal fundamental matrix entries, with radius
one over twice the spectral height times the integrated squared Neumann solution. -/
theorem diracWeylDisc_eq_closedBall
    {q : ℝ → ℂ} {t : ℝ} {z : ℂ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) :
    diracWeylDisc q t z = Metric.closedBall
      (imConjAffineMulCenter (diracFundamentalMatrix q t z 0 0) (diracFundamentalMatrix q t z 0 1)
        (diracFundamentalMatrix q t z 1 0) (diracFundamentalMatrix q t z 1 1))
      (1 / (2 * (z.im * ∫ r in (0 : ℝ)..t,
        (‖diracFundamentalMatrix q r z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q r z 1 0‖ ^ 2)))) :=
  (diracWeylDisc_geometry hq ht hz).1

/-- The boundary of the finite Weyl disc is the zero level set of the terminal flux. -/
theorem mem_frontier_diracWeylDisc_iff_im_conj_mul_mulVec_eq_zero
    {q : ℝ → ℂ} {t : ℝ} {z w : ℂ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) :
    w ∈ frontier (diracWeylDisc q t z) ↔
      (conj ((diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0) *
        (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1).im = 0 := by
  obtain ⟨hc, hb, -⟩ := diracWeylDisc_geometry hq ht hz
  rw [hc, frontier_closedBall']
  exact hb w

/-- The interior of the finite Weyl disc is the region of strictly negative terminal flux. -/
theorem mem_interior_diracWeylDisc_iff_im_conj_mul_mulVec_neg
    {q : ℝ → ℂ} {t : ℝ} {z w : ℂ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) :
    w ∈ interior (diracWeylDisc q t z) ↔
      (conj ((diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0) *
        (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1).im < 0 := by
  obtain ⟨hc, -, hi⟩ := diracWeylDisc_geometry hq ht hz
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

/-- The combination `X₀ - i X₁` of the solution `X = M_q(t, z) (w, 1)` is
`diracHermiteBiehlerDirichlet q t z + w * diracHermiteBiehler q t z`. -/
theorem diracFundamentalMatrix_mulVec_sub_I_mul (q : ℝ → ℂ) (t : ℝ) (z w : ℂ) :
    (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0 - I * (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1 =
      diracHermiteBiehlerDirichlet q t z + w * diracHermiteBiehler q t z := by
  simp only [mulVec_fin_two, cons_val_zero, cons_val_one, mul_one,
    diracHermiteBiehlerDirichlet_def, diracHermiteBiehler_def]
  ring

/-- The combination `X₀ + i X₁` of the solution `X = M_q(t, z) (w, 1)` is
`conj (diracHermiteBiehlerDirichlet q t (conj z)) + w * conj (diracHermiteBiehler q t (conj z))`,
the reflected counterpart of `TauCeti.diracFundamentalMatrix_mulVec_sub_I_mul`. -/
theorem diracFundamentalMatrix_mulVec_add_I_mul
    {q : ℝ → ℂ} {t : ℝ} (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t) (z w : ℂ) :
    (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0 + I * (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1 =
      conj (diracHermiteBiehlerDirichlet q t (conj z)) +
        w * conj (diracHermiteBiehler q t (conj z)) := by
  simp only [mulVec_fin_two, cons_val_zero, cons_val_one, mul_one,
    conj_diracHermiteBiehlerDirichlet_conj hq ht, conj_diracHermiteBiehler_conj hq ht]
  ring

/-- The Weyl inequality is equivalent to comparing the Dirac Hermite–Biehler
linear combination with the corresponding reflected combination. -/
theorem mem_diracWeylDisc_iff_norm_diracHermiteBiehlerDirichlet_add_mul_le
    {q : ℝ → ℂ} {t : ℝ} {z w : ℂ} (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t) :
    w ∈ diracWeylDisc q t z ↔
      ‖diracHermiteBiehlerDirichlet q t z + w * diracHermiteBiehler q t z‖ ≤
        ‖conj (diracHermiteBiehlerDirichlet q t (conj z)) +
          w * conj (diracHermiteBiehler q t (conj z))‖ := by
  have hi := hq.integrableOn_uIcc_of_Ici ht
  let v := diracFundamentalMatrix q t z *ᵥ ![w, 1]
  have hm : v 0 - I * v 1 =
      diracHermiteBiehlerDirichlet q t z + w * diracHermiteBiehler q t z :=
    diracFundamentalMatrix_mulVec_sub_I_mul q t z w
  have hp : v 0 + I * v 1 =
      conj (diracHermiteBiehlerDirichlet q t (conj z)) +
        w * conj (diracHermiteBiehler q t (conj z)) :=
    diracFundamentalMatrix_mulVec_add_I_mul hq ht z w
  rw [mem_diracWeylDisc_iff_im_conj_mul_mulVec_nonpos hi, ← hm, ← hp,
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
    w ∈ frontier (diracWeylDisc q t z) ↔ (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1 = 0 ∨
      ((diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0 /
        (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1).im = 0 := by
  rw [mem_frontier_diracWeylDisc_iff_im_conj_mul_mulVec_eq_zero hq ht hz]
  generalize (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0 = u
  generalize (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1 = v
  by_cases hv : v = 0
  · simp [hv]
  · have hn : normSq v ≠ 0 := (normSq_pos.mpr hv).ne'
    simp only [hv, false_or, div_im, ← sub_div, div_eq_zero_iff, hn, or_false,
      mul_im, conj_re, conj_im]
    constructor <;> intro h <;> linarith only [h]

/-- The parameters that make either terminal coordinate vanish lie on the boundary. -/
theorem neg_div_mem_frontier_diracWeylDisc
    {q : ℝ → ℂ} {t : ℝ} {z : ℂ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) :
    -(diracFundamentalMatrix q t z 1 1 / diracFundamentalMatrix q t z 1 0) ∈
        frontier (diracWeylDisc q t z) ∧
      -(diracFundamentalMatrix q t z 0 1 / diracFundamentalMatrix q t z 0 0) ∈
        frontier (diracWeylDisc q t z) := by
  -- Positive Neumann flux rules out a vanishing Neumann entry.
  have hs := im_conj_mul_diracFundamentalMatrix_pos hq ht hz 0
  have h0 : diracFundamentalMatrix q t z 0 0 ≠ 0 := fun hn ↦ by simp [hn] at hs
  have h1 : diracFundamentalMatrix q t z 1 0 ≠ 0 := fun hn ↦ by simp [hn] at hs
  simp only [mem_frontier_diracWeylDisc_iff_im_conj_mul_mulVec_eq_zero hq ht hz, mulVec_fin_two,
    cons_val_zero, cons_val_one, mul_one, mul_neg, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h1,
    neg_add_cancel, map_zero, zero_mul, mul_zero, zero_im, and_self]

/-- The parameter annihilating the Hermite–Biehler linear combination belongs to the
interior of the finite Weyl disc. -/
theorem neg_diracHermiteBiehlerDirichlet_div_diracHermiteBiehler_mem_interior_diracWeylDisc
    {q : ℝ → ℂ} {t : ℝ} {z : ℂ} (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 < t)
    (hz : 0 < z.im) :
    -(diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z) ∈
      interior (diracWeylDisc q t z) := by
  have hq' := hq.integrableOn_uIcc_of_Ici ht.le
  have hqI : IntegrableOn q (Icc 0 t) :=
    hq.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  rw [mem_interior_diracWeylDisc_iff_im_conj_mul_mulVec_neg hqI ht hz]
  set w := -(diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z)
  set v := diracFundamentalMatrix q t z *ᵥ ![w, 1]
  have hE := diracHermiteBiehler_ne_zero hq ht.le hz.le
  have hminus : v 0 - I * v 1 = 0 := by
    rw [diracFundamentalMatrix_mulVec_sub_I_mul q t z w]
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
