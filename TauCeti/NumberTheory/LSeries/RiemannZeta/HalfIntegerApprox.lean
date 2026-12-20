/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.LSeries.RiemannZeta.DirichletCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.MellinTransform.Sawtooth
import TauCeti.NumberTheory.LSeries.RiemannZeta.EulerMaclaurin

/-!
# Approximation of the Riemann zeta function at a half-integer cutoff

Letting the upper cutoff `b = M + N + 1 / 2` tend to `∞` in the finite half-integer estimate
`TauCeti.norm_dirichletSum_sub_cutoffApprox_le`, against the Euler–Maclaurin continuation
`TauCeti.riemannZeta_eq_sum_add_integral_sawtooth_natCast_add_half`, bounds
`ζ(s) - (∑_{1 ≤ n ≤ N} n^(-s) + a^(1 - s) / (s - 1) + dirichletCutoffCorrection s a)` by
`a^(-σ - 1) * dirichletCutoffErrorConstant σ (Im s / (2πa))` for `σ = Re s > 0`, `s ≠ 1` and a
half-integer `a = N + 1 / 2 > |Im s| / (2π)`. Continuity in `Re s` at fixed `Im s` extends the
bound to `Re s = 0`.

## Main results

* `TauCeti.norm_riemannZeta_sub_halfIntegerApprox_le`: the approximation for `0 ≤ s.re`.

## References

* Alex Kontorovich, Terence Tao and contributors, *Prime Number Theorem and More*,
  [`proposition_dadaro`][PNT-half-integer] (with its `b → ∞` and `Re s = 0` helpers in
  [`IEANTN/ZetaAppendix.lean`][PNT-half-integer-steps]). The limit argument and continuity
  extension are adapted to Tau Ceti's own Euler–Maclaurin and finite-cutoff lemmas.

[PNT-half-integer]: https://github.com/AxiomMath/PrimeNumberTheoremAnd/blob/d71f7b41560c1487cc6b9fbbe6914b55fd8aac13/PrimeNumberTheoremAnd/IEANTN/ZetaAppendix.lean#L5770-L5790
[PNT-half-integer-steps]: https://github.com/AxiomMath/PrimeNumberTheoremAnd/blob/d71f7b41560c1487cc6b9fbbe6914b55fd8aac13/PrimeNumberTheoremAnd/IEANTN/ZetaAppendix.lean#L5130-L5769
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
  have hfl (k : ℕ) : ⌊(k : ℝ) + 1 / 2⌋₊ = k :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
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
  simp only [halfIntegerApprox.eq_1]
  set a : ℝ := (N : ℝ) + 1 / 2
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hpow {w : ℂ} (hw : w ≠ 0) (g : α → ℂ) (hg : Tendsto g l (𝓝 (-s))) :
      Tendsto (fun x ↦ w ^ g x) l (𝓝 (w ^ (-s))) :=
    (continuousAt_const_cpow hw).tendsto.comp hg
  have hζ := (differentiableAt_riemannZeta hs₁).continuousAt.tendsto.comp hf
  have hsum : Tendsto (fun x ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-f x)) l
      (𝓝 (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))) :=
    tendsto_finsetSum _ fun n hn ↦
      hpow (Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hn).1])) _ hf.neg
  have hpole : Tendsto (fun x ↦ (a : ℂ) ^ (1 - f x) / (f x - 1)) l
      (𝓝 ((a : ℂ) ^ (1 - s) / (s - 1))) :=
    ((continuousAt_const_cpow ha0).tendsto.comp (tendsto_const_nhds.sub hf)).div
      (hf.sub tendsto_const_nhds) (sub_ne_zero.mpr hs₁)
  -- at fixed `Im`, the correction is a constant multiple of `a ^ (-s)`
  have hcorr : Tendsto (fun x ↦ dirichletCutoffCorrection (f x) a) l
      (𝓝 (dirichletCutoffCorrection s a)) := by
    rw [dirichletCutoffCorrection_eq_neg_mul_cpow]
    exact ((hpow ha0 _ hf.neg).const_mul _).congr fun x ↦ by
      rw [dirichletCutoffCorrection_eq_neg_mul_cpow, him x]
  exact (hζ.sub ((hsum.add hpole).add hcorr)).norm

/-- **Approximation of `ζ` at a half-integer cutoff** (in terms of
`TauCeti.dirichletCutoffCorrection` and `TauCeti.dirichletCutoffErrorConstant`). For `s` with
`0 ≤ s.re`, `s ≠ 1`, and a half-integer `a = N + 1 / 2 > |s.im| / (2π)`:
`‖ζ(s) - (∑_{1 ≤ n ≤ N} n^(-s) + a^(1 - s) / (s - 1) + dirichletCutoffCorrection s a)‖ ≤`
`a^(-s.re - 1) * dirichletCutoffErrorConstant s.re (s.im / (2π) / a)`. -/
theorem norm_riemannZeta_sub_halfIntegerApprox_le {s : ℂ} (hσ : 0 ≤ s.re) (hs₁ : s ≠ 1) (N : ℕ)
    (ha : |s.im| / (2 * Real.pi) < (N : ℝ) + 1 / 2) :
    ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) +
        ((N + 1 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) + dirichletCutoffCorrection s (N + 1 / 2))‖ ≤
      (N + 1 / 2 : ℝ) ^ (-s.re - 1) *
        dirichletCutoffErrorConstant s.re (s.im / (2 * Real.pi) / (N + 1 / 2)) := by
  -- fold the explicit sum back into `halfIntegerApprox` by its equation, as the helpers state it
  rw [← halfIntegerApprox.eq_1]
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

end TauCeti
