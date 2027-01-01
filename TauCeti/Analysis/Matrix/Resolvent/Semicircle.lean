/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.SelfConsistency
public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform
import TauCeti.Analysis.Matrix.Resolvent.Stability
import TauCeti.MeasureTheory.Measure.ResolventTransform.Real

/-!
# Deterministic semicircle comparison for Hermitian resolvents

The spectral resolvent transform's deviation from the semicircle transform is bounded by
the mean absolute errors of the principal-minor quadratic forms, the normalized minor-trace
correction, and the mean absolute diagonal entry, with a factor depending on the imaginary
part of the spectral parameter. The diagonal term vanishes for matrices with zero diagonal.

If the compressed resolvents `Uᴴ (H k - z)⁻¹ U` of Hermitian matrices `H k` tend to `m(z) • 1` at
non-real `z`, where `m` is the semicircle transform, then the same limit holds at every real point
off the support of the semicircle law from which the eigenvalues of `H k` stay away
(`Matrix.tendsto_conjTranspose_mul_inv_sub_ofReal_smul_one_mul_semicircleReal`).
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped BigOperators NNReal Topology

namespace Matrix.IsHermitian

/-- The difference from the semicircle transform is controlled by the mean absolute
leave-one-out error, the principal-minor trace correction, and the mean absolute diagonal entry. -/
theorem norm_resolventTransform_spectralMeasure_sub_semicircleReal_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (v : ℝ≥0) :
    ‖resolventTransform (A.spectralMeasure hA : Measure ℝ) z -
      resolventTransform (TauCeti.Probability.semicircleReal 0 v) z‖ ≤
      z.im⁻¹ ^ 2 * ((𝔼 i, ‖A.minorQuadraticError i z v‖) +
        3 * (v : ℝ) / ((Fintype.card ι : ℝ) * z.im) + (𝔼 i, ‖A i i‖)) := by
  let m := resolventTransform (A.spectralMeasure hA : Measure ℝ) z
  let c := 3 * (v : ℝ) / ((Fintype.card ι : ℝ) * z.im)
  have hs := TauCeti.Probability.norm_sub_resolventTransform_semicircleReal_le
    (a := 0) (v := v) hz (w := m)
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
  rw [Complex.ofReal_zero, sub_zero] at hs
  have hentry (i : ι) :
      ‖(v : ℂ) * m - star (fun j : {j // j ≠ i} ↦ A j i) ⬝ᵥ
        (A.minorResolvent i z *ᵥ fun j : {j // j ≠ i} ↦ A j i)‖ ≤
      ‖A.minorQuadraticError i z v‖ + c := by
    rw [minorQuadraticError_def, norm_sub_rev]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (((v : ℂ) / (Fintype.card ι : ℂ)) * (A.minorResolvent i z).trace) _).trans
      (add_le_add le_rfl ?_)
    rw [div_eq_mul_inv, mul_assoc, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg v.coe_nonneg]
    have h := hA.norm_inv_card_mul_trace_minorResolvent_sub_resolventTransform_le hz.ne' i
    rw [abs_of_pos hz] at h
    exact (mul_le_mul_of_nonneg_left h v.coe_nonneg).trans_eq (by unfold c; ring)
  let E (i : ι) := ‖A.minorQuadraticError i z v‖ + c + ‖A i i‖
  have hres := hA.norm_resolventTransform_spectralMeasure_quadratic_le hz (v : ℂ)
  have hbound := hres.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ by
      rw [add_sub_assoc]
      exact (norm_add_le _ _).trans ((add_le_add le_rfl (hentry i)).trans_eq (add_comm ..)))
    (by positivity) : _ ≤ (z.im * Fintype.card ι)⁻¹ * ∑ i, E i)
  refine hs.trans ((div_le_div_of_nonneg_right hbound hz.le).trans_eq ?_)
  calc
    _ = z.im⁻¹ ^ 2 * (𝔼 i, E i) := by rw [Fintype.expect_eq_sum_div_card]; ring
    _ = _ := by simp only [E, Finset.expect_add_distrib, Fintype.expect_const, c]

/-- For a Hermitian matrix with zero diagonal, the difference from the semicircle transform is
controlled by the mean absolute leave-one-out error and the principal-minor trace correction. -/
theorem norm_resolventTransform_spectralMeasure_sub_semicircleReal_le_of_diag_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hdiag : A.diag = 0) {z : ℂ} (hz : 0 < z.im) (v : ℝ≥0) :
    ‖resolventTransform (A.spectralMeasure hA : Measure ℝ) z -
      resolventTransform (TauCeti.Probability.semicircleReal 0 v) z‖ ≤
      z.im⁻¹ ^ 2 * ((𝔼 i, ‖A.minorQuadraticError i z v‖) +
        3 * (v : ℝ) / ((Fintype.card ι : ℝ) * z.im)) := by
  have h (i : ι) : A i i = 0 := congrFun hdiag i
  simpa only [h, norm_zero, Finset.expect_const_zero, add_zero] using
    hA.norm_resolventTransform_spectralMeasure_sub_semicircleReal_le hz v

end Matrix.IsHermitian

/-- **The isotropic semicircle law extends to the real axis off the support.** Let `x` be a real
number off the support `[a - 2√v, a + 2√v]` of `semicircleReal a v`, and let the eigenvalues of the
Hermitian matrices `H k` eventually have distance at least `δ > 0` from `x`. If `Uᴴ (H k - z)⁻¹ U`
tends to `m(z) • 1` at every `z` near `x` in the upper half-plane, where `m` is the resolvent
transform of `semicircleReal a v`, then it does at `x`. The matrices `U k` need not be bounded. -/
theorem Matrix.tendsto_conjTranspose_mul_inv_sub_ofReal_smul_one_mul_semicircleReal {κ m : Type*}
    [DecidableEq m] {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {H : ∀ k, Matrix (ι k) (ι k) ℂ} (hH : ∀ k, (H k).IsHermitian) {U : ∀ k, Matrix (ι k) m ℂ}
    {a x δ : ℝ} {v : ℝ≥0} (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : ℂ) - (x : ℂ)‖)
    (hx : x ∉ Icc (a - 2 * √(v : ℝ)) (a + 2 * √(v : ℝ)))
    (hiso : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (x : ℂ), Tendsto (fun k ↦
      (U k)ᴴ * (H k - z • 1)⁻¹ * U k) l
        (𝓝 (resolventTransform (TauCeti.Probability.semicircleReal a v) z • 1))) :
    Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : ℂ) • 1)⁻¹ * U k) l
      (𝓝 (((resolventTransform (TauCeti.Probability.semicircleReal a v) x : ℝ) : ℂ) • 1)) := by
  have hcont : ContinuousAt
      (resolventTransform (TauCeti.Probability.semicircleReal a v) : ℂ → ℂ) (x : ℂ) := by
    refine (hasDerivAt_resolventTransform (x : ℂ) ?_).continuousAt
    rintro ⟨t, ht, htx⟩
    rw [Complex.coe_algebraMap, Complex.ofReal_inj] at htx
    exact hx (TauCeti.Probability.support_semicircleReal a v ▸ htx ▸ ht)
  have hne : (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_lt_im]
    simp
  rw [← Measure.resolventTransform_ofReal]
  exact tendsto_conjTranspose_mul_inv_sub_smul_one_mul_of_le_nhds hH hδ hgap
    nhdsWithin_le_nhds hiso ((hcont.tendsto.mono_left nhdsWithin_le_nhds).smul_const 1)
