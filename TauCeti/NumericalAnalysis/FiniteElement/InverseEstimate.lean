/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# Local inverse estimates on shape-regular cells

Let `P̂` be a set of `Cˡ` functions on `ℝᵈ`, such as the reference space of shape functions of a
finite element, and for a `d`-simplex `K` of `ℝᵈ` let `P_K` be the functions `v` with
`v ∘ F_K ∈ P̂`, where `F_K` is the cell map from the reference simplex `K̂` onto `K`. Suppose that
`m ≤ l` and that an inverse inequality

`‖Dˡ w‖_{Lᵠ(K̂)} ≤ C₀ ‖Dᵐ w‖_{Lᵖ(K̂)}` for `w ∈ P̂`

holds on the reference simplex. Then the **local inverse estimate**

`‖Dˡ v‖_{Lᵠ(K)} ≤ C h_K ^ (m - l + d (1/q - 1/p)) ‖Dᵐ v‖_{Lᵖ(K)}` for `v ∈ P_K`

holds on every cell `K` with `h_K ≤ σ ρ_K`, with a constant `C` depending only on `C₀`, `l`, `m`,
`p`, `q`, `σ` and `d` (`TauCeti.exists_inverse_estimate_of_fullSimplex`). Here `h_K` is the
diameter of the closed cell, `ρ_K` that of its inscribed ball, derivatives are classical
(`iteratedFDeriv`), the norms are `eLpNorm` against Lebesgue measure on the closed cell, and
`1/p` is `0` at `p = ∞`.

The estimate is transferred from `K̂` to `K` by the affine scaling of the cell map: the `l`-th
derivative costs `‖J_K⁻¹‖ˡ ≲ h_K⁻ˡ`, the `m`-th one gains `‖J_K‖ᵐ ≲ h_Kᵐ`, and the change of
variables contributes `|det J_K| ^ (1/q - 1/p)` with `|det J_K| ≈ h_Kᵈ`, whatever the sign of
`1/q - 1/p`.

For the Lagrange element `P̂` is the space of polynomials of degree at most `k`, on which the
reference inverse inequality holds because the space is finite-dimensional, and `P_K` is the same
space, polynomials being invariant under affine changes of variables.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Lemma 12.1.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Lemma 4.5.3.
-/

public section

open Metric Set MeasureTheory Affine
open scoped ENNReal

namespace TauCeti

/-- If `a H ≤ D ≤ b H` with `a, H > 0`, then `D ^ t D⁻¹ ^ u ≤ (bˢ + aˢ) Hˢ` with `s = t - u`,
whatever the sign of `s`. -/
private theorem rpow_mul_inv_rpow_le {D H a b t u : ℝ} (hH : 0 < H) (ha : 0 < a)
    (h₁ : a * H ≤ D) (h₂ : D ≤ b * H) :
    D ^ t * D⁻¹ ^ u ≤ (b ^ (t - u) + a ^ (t - u)) * H ^ (t - u) := by
  have hD : 0 < D := (mul_pos ha hH).trans_le h₁
  have h₁' : a ≤ D / H := (le_div_iff₀ hH).2 h₁
  have h₂' : D / H ≤ b := (div_le_iff₀ hH).2 h₂
  have hx : (D / H) ^ (t - u) ≤ b ^ (t - u) + a ^ (t - u) := by
    rcases le_total 0 (t - u) with hs | hs
    · exact (Real.rpow_le_rpow (div_pos hD hH).le h₂' hs).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg ha.le _))
    · exact (Real.rpow_le_rpow_of_nonpos ha h₁' hs).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (ha.le.trans (h₁'.trans h₂')) _))
  rw [Real.inv_rpow hD.le, ← div_eq_mul_inv, ← Real.rpow_sub hD, ← div_mul_cancel₀ D hH.ne',
    Real.mul_rpow (div_pos hD hH).le hH.le]
  exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hH.le _)

/-- Transfer of an inverse inequality from the reference simplex to a cell `K`: an estimate
`‖Dˡ(v ∘ F_K)‖_{Lᵠ(K̂)} ≤ C₀ ‖Dᵐ(v ∘ F_K)‖_{Lᵖ(K̂)}` gives
`‖Dˡ v‖_{Lᵠ(K)} ≤ C₀ ‖J_K⁻¹‖ˡ ‖J_K‖ᵐ |det J_K|^(1/q - 1/p) ‖Dᵐ v‖_{Lᵖ(K)}`. -/
private theorem eLpNorm_iteratedFDeriv_le_of_comp_cellMap {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {v : EuclideanSpace ℝ (Fin d) → F} {l m : ℕ} (hv : ContDiff ℝ l v) (hml : m ≤ l)
    {p q : ℝ≥0∞} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (href : eLpNorm (iteratedFDeriv ℝ l (v ∘ K.cellMap)) q (volume.restrict (fullSimplex d)) ≤
      ENNReal.ofReal C₀ *
        eLpNorm (iteratedFDeriv ℝ m (v ∘ K.cellMap)) p (volume.restrict (fullSimplex d))) :
    eLpNorm (iteratedFDeriv ℝ l v) q (volume.restrict K.closedInterior) ≤
      ENNReal.ofReal (C₀ *
        ‖(K.cellJacobian.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ l *
        ‖(K.cellJacobian : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ m *
        (|(K.cellJacobian : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).det| ^
            (1 / q).toReal *
          |(K.cellJacobian : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).det|⁻¹ ^
            (1 / p).toReal)) *
        eLpNorm (iteratedFDeriv ℝ m v) p (volume.restrict K.closedInterior) := by
  set J := (K.cellJacobian : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  set Ji := (K.cellJacobian.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  set D := |J.det|
  have (k : ℕ) : SecondCountableTopologyEither (EuclideanSpace ℝ (Fin d))
      (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) F) :=
    secondCountableTopologyEither_of_left _ _
  have hcont : Continuous fun x ↦ iteratedFDeriv ℝ l v (K.cellMap x) :=
    (hv.continuous_iteratedFDeriv le_rfl).comp K.cellMap.continuous_of_finiteDimensional
  calc eLpNorm (iteratedFDeriv ℝ l v) q (volume.restrict K.closedInterior)
      = ENNReal.ofReal D ^ (1 / q).toReal *
          eLpNorm (iteratedFDeriv ℝ l v ∘ K.cellMap) q (volume.restrict (fullSimplex d)) :=
        K.eLpNorm_restrict_closedInterior_eq _ q
    _ ≤ ENNReal.ofReal D ^ (1 / q).toReal * (ENNReal.ofReal (‖Ji‖ ^ l) *
          eLpNorm (iteratedFDeriv ℝ l (v ∘ K.cellMap)) q (volume.restrict (fullSimplex d))) := by
        gcongr
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hcont.aestronglyMeasurable
          (ae_of_all _ fun x ↦ K.norm_iteratedFDeriv_cellMap_le v x l) q
    _ ≤ ENNReal.ofReal D ^ (1 / q).toReal * (ENNReal.ofReal (‖Ji‖ ^ l) * (ENNReal.ofReal C₀ *
          eLpNorm (iteratedFDeriv ℝ m (v ∘ K.cellMap)) p (volume.restrict (fullSimplex d)))) := by
        gcongr
    _ ≤ ENNReal.ofReal D ^ (1 / q).toReal * (ENNReal.ofReal (‖Ji‖ ^ l) * (ENNReal.ofReal C₀ *
          (ENNReal.ofReal (‖J‖ ^ m) * eLpNorm (iteratedFDeriv ℝ m v ∘ K.cellMap) p
            (volume.restrict (fullSimplex d))))) := by
        gcongr
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          ((K.contDiff_comp_cellMap_iff.2 hv).continuous_iteratedFDeriv
            (by exact_mod_cast hml)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ K.norm_iteratedFDeriv_comp_cellMap_le v x m) p
    _ = ENNReal.ofReal (C₀ * ‖Ji‖ ^ l * ‖J‖ ^ m * (D ^ (1 / q).toReal * D⁻¹ ^ (1 / p).toReal)) *
          eLpNorm (iteratedFDeriv ℝ m v) p (volume.restrict K.closedInterior) := by
        rw [K.eLpNorm_comp_cellMap, abs_inv, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
          ENNReal.toReal_nonneg, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 (abs_nonneg _))
          ENNReal.toReal_nonneg]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring

/-- **Local inverse estimate** on shape-regular cells. Let `P̂` be a set of `Cˡ` functions on `ℝᵈ`
with `d ≥ 1`, let `m ≤ l`, and suppose that `‖Dˡ w‖_{Lᵠ(K̂)} ≤ C₀ ‖Dᵐ w‖_{Lᵖ(K̂)}` for every
`w ∈ P̂` on the reference simplex `K̂`. Then for every real `σ` there is `C ≥ 0` such that for
every `d`-simplex `K` of `ℝᵈ` with `h_K ≤ σ ρ_K` and every function `v` with `v ∘ F_K ∈ P̂`,
`‖Dˡ v‖_{Lᵠ(K)} ≤ C h_K ^ (m - l + d (1/q - 1/p)) ‖Dᵐ v‖_{Lᵖ(K)}`. -/
theorem exists_inverse_estimate_of_fullSimplex {d : ℕ} [NeZero d] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Set (EuclideanSpace ℝ (Fin d) → F)} {l m : ℕ}
    (hX : ∀ w ∈ X, ContDiff ℝ l w) (hml : m ≤ l) {p q : ℝ≥0∞} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hC : ∀ w ∈ X,
      eLpNorm (iteratedFDeriv ℝ l w) q (volume.restrict (fullSimplex d)) ≤
        ENNReal.ofReal C₀ * eLpNorm (iteratedFDeriv ℝ m w) p (volume.restrict (fullSimplex d)))
    (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ v : EuclideanSpace ℝ (Fin d) → F, v ∘ K.cellMap ∈ X →
        eLpNorm (iteratedFDeriv ℝ l v) q (volume.restrict K.closedInterior) ≤
          ENNReal.ofReal (C * K.cellDiam ^ ((m : ℝ) - l + d * (q⁻¹.toReal - p⁻¹.toReal))) *
            eLpNorm (iteratedFDeriv ℝ m v) p (volume.restrict K.closedInterior) := by
  -- `‖J_K⁻¹‖ ≤ c / h_K` with `c = 4 diam K̂ σ`, and `|det J_K| / h_Kᵈ` lies in `[c⁻ᵈ, dᵈ]`.
  obtain ⟨c, hcdef⟩ : ∃ c, c = 4 * diam (fullSimplex d) * |σ| := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T, T = ((d : ℝ) ^ d) ^ ((1 / q).toReal - (1 / p).toReal) +
      ((c ^ d)⁻¹) ^ ((1 / q).toReal - (1 / p).toReal) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hcdef ▸ by positivity [diam_nonneg (s := fullSimplex d)]
  have hT0 : 0 ≤ T := by
    rw [hTdef]
    positivity
  refine ⟨C₀ * c ^ l * (d : ℝ) ^ m * T, by positivity, fun K hK v hv ↦ ?_⟩
  set h := K.cellDiam
  have hh : 0 < h := K.cellInball_pos.trans_le K.cellInball_le_cellDiam
  have hσ : 0 < σ := by nlinarith [K.cellInball_pos, K.cellInball_le_cellDiam]
  have hcσ : c = 4 * diam (fullSimplex d) * σ := by rw [hcdef, abs_of_pos hσ]
  have hc : 0 < c := hcσ ▸ by positivity [diam_fullSimplex_pos d]
  have hJi := hcσ ▸ K.norm_cellJacobian_symm_le_of_cellDiam_le hK
  have hDs := rpow_mul_inv_rpow_le (t := (1 / q).toReal) (u := (1 / p).toReal) (pow_pos hh d)
    (inv_pos.2 (pow_pos hc d))
    ((inv_mul_le_iff₀ (pow_pos hc d)).2 (hcσ ▸ K.cellDiam_pow_le_mul_abs_det_cellJacobian hK))
    (K.abs_det_cellJacobian_le.trans_eq (mul_pow _ _ _))
  rw [← hTdef] at hDs
  -- Transfer the reference estimate to `K` and bound the Jacobian factors by powers of `h_K`.
  refine (eLpNorm_iteratedFDeriv_le_of_comp_cellMap K
    (K.contDiff_comp_cellMap_iff.1 (hX _ hv)) hml hC₀ (hC _ hv)).trans ?_
  gcongr ENNReal.ofReal ?_ * _
  have hhr : h ^ ((m : ℝ) - l + d * (q⁻¹.toReal - p⁻¹.toReal)) =
      h ^ m / h ^ l * (h ^ d) ^ ((1 / q).toReal - (1 / p).toReal) := by
    rw [Real.rpow_add hh, Real.rpow_sub hh, Real.rpow_natCast_mul hh.le]
    simp only [Real.rpow_natCast, one_div]
  rw [hhr]
  calc _ ≤ C₀ * (c / h) ^ l * ((d : ℝ) * h) ^ m *
          (T * (h ^ d) ^ ((1 / q).toReal - (1 / p).toReal)) := by
        gcongr
        exact K.norm_cellJacobian_le
    _ = C₀ * c ^ l * (d : ℝ) ^ m * T *
          (h ^ m / h ^ l * (h ^ d) ^ ((1 / q).toReal - (1 / p).toReal)) := by
        rw [div_pow]
        field_simp
        ring

end TauCeti
