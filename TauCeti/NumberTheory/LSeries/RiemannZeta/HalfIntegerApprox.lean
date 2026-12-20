/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.LSeries.RiemannZeta.DirichletCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Analysis.MellinTransform.Sawtooth
import TauCeti.NumberTheory.LSeries.RiemannZeta.EulerMaclaurin

/-!
# Approximation of the Riemann zeta function at a half-integer cutoff

Letting the upper endpoint in the finite Dirichlet estimate tend to infinity gives
`TauCeti.riemannZeta_eq_partialSum_halfInteger` for `s ≠ 1` with `0 ≤ Re s`, by continuity
at fixed imaginary part on the boundary. The correction vanishes on the real axis
(`TauCeti.norm_riemannZeta_sub_partialSum_halfInteger_le_of_real`).

## References

* Alex Kontorovich, Terence Tao and contributors, *Prime Number Theorem and More*,
  [`proposition_dadaro` and its limit lemmas][PNT-half-integer]. We adapt the argument
  to Tau Ceti's Euler–Maclaurin formula and finite cutoff estimate.

[PNT-half-integer]: https://github.com/AxiomMath/PrimeNumberTheoremAnd/blob/d71f7b41560c1487cc6b9fbbe6914b55fd8aac13/PrimeNumberTheoremAnd/IEANTN/ZetaAppendix.lean#L5130-L5790
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real
open scoped Topology

namespace TauCeti

private def halfIntegerApprox (s : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + ((N + 1 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
    dirichletCutoffCorrection s (N + 1 / 2)

-- proof-specific: the estimate at a finite upper cutoff `b = M + N + 1 / 2`, before `M → ∞`
private theorem norm_riemannZeta_sub_halfIntegerApprox_le_add {s : ℂ} (hσ : 0 < s.re)
    (hs₁ : s ≠ 1) {N : ℕ} (ha : |s.im| / (2 * Real.pi) < (N : ℝ) + 1 / 2) (M : ℕ) :
    ‖riemannZeta s - halfIntegerApprox s N‖ ≤ ((N : ℝ) + 1 / 2) ^ (-s.re - 1) *
        dirichletCutoffErrorConstant s.re (s.im / (2 * Real.pi) / ((N : ℝ) + 1 / 2)) +
      ‖dirichletCutoffCorrection s (((M + N : ℕ) : ℝ) + 1 / 2)‖ +
      ‖s‖ * ((((M + N : ℕ) : ℝ) + 1 / 2) ^ (-s.re) / (2 * s.re)) := by
  have hζ := riemannZeta_eq_sum_add_integral_sawtooth_natCast_add_half (M + N) hσ hs₁
  set a : ℝ := (N : ℝ) + 1 / 2 with ha_def
  set b : ℝ := ((M + N : ℕ) : ℝ) + 1 / 2
  have hab : a ≤ b := by simp only [a, b, Nat.cast_add]; linarith [M.cast_nonneg (α := ℝ)]
  have hfin := norm_dirichletSum_sub_cutoffApprox_le hσ.le hs₁ hab ⟨N, by simp [a]⟩
    ⟨M + N, by simp [b]⟩ (by rwa [abs_div, abs_of_pos Real.two_pi_pos])
  have hint := norm_integral_sawtooth_mul_cpow_le (by positivity : 0 < b) hσ
  have hfl (k : ℕ) : ⌊(k : ℝ) + 1 / 2⌋₊ = k := by
    rw [one_div, natFloor_natCast_add_inv_two]
  -- `a` and `b` unfold to `N + 1 / 2` and `M + N + 1 / 2`, whose floors are `N` and `M + N`
  rw [show ⌊a⌋₊ = N from hfl N, show ⌊b⌋₊ = M + N from hfl (M + N)] at hfin
  -- Euler–Maclaurin at `b` minus the approximation at `a`, split at the two cutoffs
  have heq : riemannZeta s - halfIntegerApprox s N =
      ((∑ n ∈ Finset.Ioc N (M + N), (n : ℂ) ^ (-s)) -
        (((b : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s) +
          (dirichletCutoffCorrection s a - dirichletCutoffCorrection s b))) -
        dirichletCutoffCorrection s b -
        s * ∫ x in Set.Ioi b, (bernoulliFun 1 (Int.fract x) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    have hIcc (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := Finset.Icc_add_one_left_eq_Ioc 0 n
    have hb : ((M + N : ℕ) : ℂ) + 1 / 2 = (b : ℂ) := by simp [b]
    -- unfold `halfIntegerApprox` by its equation, naming its cutoff `a` so `ring` sees one atom
    rw [halfIntegerApprox.eq_1, ← ha_def]
    rw [hζ, hb, hIcc (M + N),
      ← Finset.sum_Ioc_consecutive _ (Nat.zero_le N) (Nat.le_add_left N M), ← hIcc N]
    field_simp [sub_ne_zero.mpr hs₁, sub_ne_zero.mpr hs₁.symm]
    ring
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  gcongr
  exact (norm_sub_le _ _).trans (by gcongr)

-- proof-specific: the case `0 < Re s`, letting the upper cutoff `M + N + 1 / 2` tend to `∞`
private theorem norm_riemannZeta_sub_halfIntegerApprox_le_of_re_pos {s : ℂ} (hσ : 0 < s.re)
    (hs₁ : s ≠ 1) {N : ℕ} (ha : |s.im| / (2 * Real.pi) < (N : ℝ) + 1 / 2) :
    ‖riemannZeta s - halfIntegerApprox s N‖ ≤ ((N : ℝ) + 1 / 2) ^ (-s.re - 1) *
      dirichletCutoffErrorConstant s.re (s.im / (2 * Real.pi) / ((N : ℝ) + 1 / 2)) := by
  have hb : Tendsto (fun M : ℕ ↦ ((M + N : ℕ) : ℝ) + 1 / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)).atTop_add tendsto_const_nhds
  refine ge_of_tendsto (x := atTop) ?_ (Eventually.of_forall
    (norm_riemannZeta_sub_halfIntegerApprox_le_add hσ hs₁ ha))
  -- the correction at `b` and the sawtooth tail beyond `b` both tend to `0`
  simpa only [Function.comp_def, norm_zero, zero_div, mul_zero, add_zero] using
    (tendsto_const_nhds.add
      ((tendsto_dirichletCutoffCorrection_atTop (by linarith)).comp hb).norm).add
      ((((tendsto_rpow_neg_atTop hσ).comp hb).div_const (2 * s.re)).const_mul ‖s‖)

-- proof-specific: continuity of the error at fixed `Im s`, used to shift `Re s` back to `s.re`
private theorem tendsto_norm_riemannZeta_sub_halfIntegerApprox {α : Type*} {l : Filter α}
    {s : ℂ} (hs₁ : s ≠ 1) (N : ℕ) {f : α → ℂ} (hf : Tendsto f l (𝓝 s))
    (him : ∀ x, (f x).im = s.im) :
    Tendsto (fun x ↦ ‖riemannZeta (f x) - halfIntegerApprox (f x) N‖) l
      (𝓝 ‖riemannZeta s - halfIntegerApprox s N‖) := by
  simp only [halfIntegerApprox.eq_1, dirichletCutoffCorrection_eq_neg_mul_cpow, him]
  set a : ℝ := (N : ℝ) + 1 / 2
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hζ := (differentiableAt_riemannZeta hs₁).continuousAt.tendsto.comp hf
  refine Tendsto.norm (hζ.sub (Tendsto.add (Tendsto.add ?_ ?_) ?_))
  · refine tendsto_finsetSum _ fun n hn ↦ ?_
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hn).1])
    exact (continuousAt_const_cpow hn0).tendsto.comp hf.neg
  · exact ((continuousAt_const_cpow ha0).tendsto.comp (tendsto_const_nhds.sub hf)).div
      (hf.sub tendsto_const_nhds) (sub_ne_zero.mpr hs₁)
  · exact ((continuousAt_const_cpow ha0).tendsto.comp hf.neg).const_mul _

/-- At `a = N + 1 / 2`, the zeta partial sum has a pole term, a cosecant correction at
`ϑ = Im s / (2πa)`, and an error bounded by `C / a ^ (Re s + 1)`. The formula for `C`,
including the value at `ϑ = 0`, is `TauCeti.dirichletCutoffErrorConstant_def`. -/
theorem riemannZeta_eq_partialSum_halfInteger {s : ℂ} (hσ : 0 ≤ s.re) (hs₁ : s ≠ 1) (N : ℕ)
    (ha : |s.im| / (2 * Real.pi) < (N : ℝ) + 1 / 2) :
    ∃ E : ℂ, riemannZeta s = ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) +
        ((N + 1 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) -
        I / 2 * ((1 / Real.sin (Real.pi * (s.im / (2 * Real.pi * (N + 1 / 2)))) -
          1 / (Real.pi * (s.im / (2 * Real.pi * (N + 1 / 2)))) : ℝ) : ℂ) *
          ((N + 1 / 2 : ℝ) : ℂ) ^ (-s) + E ∧
      ‖E‖ ≤ dirichletCutoffErrorConstant s.re (s.im / (2 * Real.pi * (N + 1 / 2))) /
        (N + 1 / 2 : ℝ) ^ (s.re + 1) := by
  refine ⟨riemannZeta s - halfIntegerApprox s N, ?_, ?_⟩
  · rw [halfIntegerApprox.eq_1, dirichletCutoffCorrection_eq_neg_mul_cpow, neg_mul,
      ← sub_eq_add_neg, add_sub_cancel]
  rw [← div_div s.im, ← inv_mul_eq_div _ (dirichletCutoffErrorConstant _ _),
    ← Real.rpow_neg (by positivity), neg_add']
  set a : ℝ := (N : ℝ) + 1 / 2
  -- apply the case `0 < Re s` at `s + δ` and let `δ → 0⁺`; this also covers `Re s = 0`
  have hf : Tendsto (fun δ : ℝ ↦ s + δ) (𝓝[>] 0) (𝓝 s) :=
    ((by fun_prop : Continuous fun δ : ℝ ↦ s + δ).tendsto' 0 s (by simp)).mono_left
      nhdsWithin_le_nhds
  have hE : Continuous fun σ : ℝ ↦
      a ^ (-σ - 1) * dirichletCutoffErrorConstant σ (s.im / (2 * Real.pi) / a) := by
    simp_rw [dirichletCutoffErrorConstant_def]
    split_ifs <;>
      exact (continuous_const.rpow (by fun_prop) fun _ ↦ Or.inl (by positivity)).mul (by fun_prop)
  refine le_of_tendsto_of_tendsto
    (tendsto_norm_riemannZeta_sub_halfIntegerApprox hs₁ N hf fun δ ↦ by simp)
    ((hE.tendsto s.re).comp ((continuous_re.tendsto s).comp hf)) ?_
  filter_upwards [self_mem_nhdsWithin, hf.eventually_ne hs₁] with δ (hδ : 0 < δ) hne
  have h := norm_riemannZeta_sub_halfIntegerApprox_le_of_re_pos (N := N)
    (by rw [add_re, ofReal_re]; linarith) hne (by rwa [add_im, ofReal_im, add_zero])
  rwa [add_im, ofReal_im, add_zero] at h

/-- On the real axis the correction vanishes and the error constant is `σ / 6`. -/
theorem norm_riemannZeta_sub_partialSum_halfInteger_le_of_real {σ : ℝ} (hσ : 0 ≤ σ) (hσ₁ : σ ≠ 1)
    (N : ℕ) :
    ‖riemannZeta (σ : ℂ) - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ)) +
        ((N + 1 / 2 : ℝ) : ℂ) ^ (1 - (σ : ℂ)) / ((σ : ℂ) - 1))‖ ≤
      σ / 6 / (N + 1 / 2 : ℝ) ^ (σ + 1) := by
  obtain ⟨E, hE, hbound⟩ := riemannZeta_eq_partialSum_halfInteger (s := (σ : ℂ))
    (by rwa [ofReal_re]) (by exact_mod_cast hσ₁) N
    (by simp only [ofReal_im, abs_zero, zero_div]; positivity)
  simp only [ofReal_im, zero_div, mul_zero, Real.sin_zero, div_zero, sub_self, ofReal_zero,
    zero_mul, sub_zero] at hE
  rw [hE, add_sub_cancel_left]
  rwa [ofReal_re, ofReal_im, zero_div, dirichletCutoffErrorConstant_zero] at hbound

end TauCeti
