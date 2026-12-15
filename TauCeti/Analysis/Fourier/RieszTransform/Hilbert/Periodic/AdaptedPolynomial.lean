/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.FrequencySeparation
public import TauCeti.Analysis.Fourier.Torus.FrequencySeparation

/-!
# Hilbert bounds for adapted trigonometric polynomials

A periodic Hilbert bound on mean-zero functions bounds signed sums of coordinate Hilbert
transforms on adapted mean-zero trigonometric polynomials, with the same constant. Applying
this twice bounds deterministic sign transforms of these polynomials by the square of that
constant. This is the polynomial form of the Hilbert-transform necessity estimate for UMD.

A term assigned to stage `j` has no frequencies above `j` and has a nonzero frequency in
coordinate `j`. Thus it depends only on the first `j + 1` coordinates and has conditional
mean zero in the last coordinate. Terms may repeat frequencies, and the number of stages
and the Banach fibre are arbitrary. All measures are Haar probability measures.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.4 (necessity of the UMD property).
-/

public noncomputable section

open MeasureTheory Filter
open Int (periodicHilbertSymbol)
open _root_.UnitAddTorus (mFourier)
open scoped Topology ENNReal NNReal

namespace LinearMap

variable {d : ℕ} {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A mean-zero periodic Hilbert bound controls signed coordinate Hilbert transforms
of adapted mean-zero polynomials on a product of circles, without increasing the bound. -/
theorem lpNorm_sum_mFourier_smul_periodicHilbertSymbol_le
    (H : Lp E p (AddCircle.haarAddCircle (T := 1)) →ₗ[ℂ]
      Lp E p (AddCircle.haarAddCircle (T := 1)))
    (hp : p ≠ ∞)
    (hH : ∀ f n, AddCircle.fourierCoeff (H f) n =
      periodicHilbertSymbol n • AddCircle.fourierCoeff f n)
    (C : ℝ≥0) (hC : ∀ f : Lp E p (AddCircle.haarAddCircle (T := 1)),
      AddCircle.fourierCoeff f 0 = 0 → ‖H f‖ ≤ C * ‖f‖)
    (r : Fin d → ℤ) (s : Finset ι) (j : ι → Fin d) (k : ι → Fin d → ℤ) (c : ι → E)
    (hr : ∀ i, r i = 1 ∨ r i = -1)
    (hk : ∀ b ∈ s, k b (j b) ≠ 0)
    (hupper : ∀ b ∈ s, ∀ i, j b < i → k b i = 0) :
    lpNorm (fun x : UnitAddTorus (Fin d) ↦
      ∑ b ∈ s, mFourier (k b) x • ((r (j b) : ℂ) • periodicHilbertSymbol (k b (j b)) • c b))
        p volume ≤
      C * lpNorm (fun x : UnitAddTorus (Fin d) ↦ ∑ b ∈ s, mFourier (k b) x • c b)
        p volume := by
  have hr0 : ∀ i, r i ≠ 0 := by intro i; grind [hr i]
  have hbound := H.eventually_norm_sum_fourierModeLp_le_of_periodicHilbert
    hH C hC r s j k c (fun b _ ↦ hr (j b)) hk hupper
  exact le_of_tendsto_of_tendsto
    (TauCeti.UnitAddTorus.tendsto_norm_sum_fourierModeLp_comp_mul_pow_zsmul
      r hr0 s k (fun b ↦ (r (j b) : ℂ) • periodicHilbertSymbol (k b (j b)) • c b) hp)
    ((TauCeti.UnitAddTorus.tendsto_norm_sum_fourierModeLp_comp_mul_pow_zsmul
      r hr0 s k c hp).const_mul (C : ℝ)) hbound

/-- A mean-zero periodic Hilbert bound `C` gives the deterministic sign-transform bound
`C²` for adapted mean-zero trigonometric polynomials. -/
theorem lpNorm_sum_mFourier_smul_sign_le_sq_of_periodicHilbert
    (H : Lp E p (AddCircle.haarAddCircle (T := 1)) →ₗ[ℂ]
      Lp E p (AddCircle.haarAddCircle (T := 1)))
    (hp : p ≠ ∞)
    (hH : ∀ f n, AddCircle.fourierCoeff (H f) n =
      periodicHilbertSymbol n • AddCircle.fourierCoeff f n)
    {C : ℝ≥0} (hC : ∀ f : Lp E p (AddCircle.haarAddCircle (T := 1)),
      AddCircle.fourierCoeff f 0 = 0 → ‖H f‖ ≤ C * ‖f‖)
    (r : Fin d → ℤ) (s : Finset ι) (j : ι → Fin d) (k : ι → Fin d → ℤ) (c : ι → E)
    (hr : ∀ i, r i = 1 ∨ r i = -1)
    (hk : ∀ b ∈ s, k b (j b) ≠ 0)
    (hupper : ∀ b ∈ s, ∀ i, j b < i → k b i = 0) :
    lpNorm (fun x : UnitAddTorus (Fin d) ↦
      ∑ b ∈ s, mFourier (k b) x • ((r (j b) : ℂ) • c b)) p volume ≤
      C ^ 2 * lpNorm (fun x : UnitAddTorus (Fin d) ↦ ∑ b ∈ s, mFourier (k b) x • c b)
        p volume := by
  have hfirst := H.lpNorm_sum_mFourier_smul_periodicHilbertSymbol_le hp hH C hC
    (fun _ ↦ 1) s j k c (fun _ ↦ Or.inl rfl) hk hupper
  have hsecond := H.lpNorm_sum_mFourier_smul_periodicHilbertSymbol_le hp hH C hC
    r s j k (fun b ↦ periodicHilbertSymbol (k b (j b)) • c b) hr hk hupper
  have heq (x : UnitAddTorus (Fin d)) :
      (∑ b ∈ s, mFourier (k b) x •
        ((r (j b) : ℂ) • periodicHilbertSymbol (k b (j b)) •
          periodicHilbertSymbol (k b (j b)) • c b)) =
        -(∑ b ∈ s, mFourier (k b) x • ((r (j b) : ℂ) • c b)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    rcases (hk b hb).lt_or_gt with hn | hn <;>
      simp [Int.periodicHilbertSymbol_of_neg, Int.periodicHilbertSymbol_of_pos, hn,
        smul_smul, Complex.I_mul_I]
  simp only [Int.cast_one, one_smul] at hfirst
  simp only [heq, lpNorm_fun_neg] at hsecond
  calc
    _ ≤ C * lpNorm (fun x : UnitAddTorus (Fin d) ↦
        ∑ b ∈ s, mFourier (k b) x • periodicHilbertSymbol (k b (j b)) • c b)
          p volume := hsecond
    _ ≤ C * (C * _) := mul_le_mul_of_nonneg_left hfirst C.coe_nonneg
    _ = _ := by ring

end LinearMap
