/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Field
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Assembly
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Affine
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Stability

/-!
# Sobolev stability of Raviart–Thomas interpolation

The degrees of freedom of the Raviart–Thomas element contain moments of the normal component on
the facets, so its canonical interpolant `Π` is not bounded in `L²`. It is bounded by one
derivative: on a cell `K` of diameter `h`,

`‖Π u‖_{Lᵖ(K)} ≤ C (‖u‖_{Lᵖ(K)} + h ‖Du‖_{Lᵖ(K)})`, for `1 ≤ p ≤ ∞`,

with a constant that depends on the shape of `K` but not on its size. This is enough to
interpolate the smooth solution of a divergence equation, and hence for the stability of mixed
methods.

On one simplex the bound follows from the `L¹` bounds on the degrees of freedom, since the trace
theorem in `W^{1,1}` controls the integral of `u` over the facets. The factor `h` comes from
scaling. The pullback `J_K⁻¹ (u ∘ F_K)` commutes with interpolation. Its norm is at most `‖J_K⁻¹‖`
times that of `u ∘ F_K`, and that of its derivative at most `‖J_K⁻¹‖ ‖J_K‖` times that of
`Du ∘ F_K`. Pushing the interpolant back to `K` applies `J_K` and costs another factor `‖J_K‖`. The
constants are then the condition number `‖J_K‖ ‖J_K⁻¹‖`, which shape regularity bounds, for `u`,
and its product with `‖J_K‖ ≲ h` for the derivative.

## Main results

* `Affine.Simplex.exists_norm_raviartThomasInterpolant_le_integral_norm_add_norm_fderiv`: the
  bound on a fixed simplex.
* `TauCeti.exists_eLpNorm_raviartThomasInterpolant_le`: the uniform bound on shape-regular cells.
* `TauCeti.SimplicialMesh.exists_enorm_brokenPolyFieldToL2_raviartThomasInterpolant_le`: the
  uniform `L²` bound on shape-regular meshes.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Chapter 14 (the Raviart–Thomas element) and Chapter 16 (local interpolation in `H(div)`).
-/

public section

noncomputable section

open MeasureTheory Metric Module MvPolynomial Set TauCeti TopologicalSpace
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Affine.Simplex

/-- **Stability of Raviart–Thomas interpolation in `W^{1,1}`, on a fixed simplex.** The canonical
interpolant of a continuous field `u` that is `C¹` on the closed simplex `K` is bounded there, in
the supremum norm, by `C ∫_K (‖u‖ + ‖Du‖)`. The constant may depend on `K`, the degree and the
measure. -/
theorem exists_norm_raviartThomasInterpolant_le_integral_norm_add_norm_fderiv
    {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d] (K : Simplex ℝ (EuclideanSpace ℝ ι) d)
    (hE : finrank ℝ (EuclideanSpace ℝ ι) = d) (μ : Measure (EuclideanSpace ℝ ι))
    [μ.IsAddHaarMeasure] (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : C(EuclideanSpace ℝ ι, EuclideanSpace ℝ ι),
      (∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x) → ∀ x ∈ K.closedInterior,
        ‖WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι
          ((K.raviartThomasInterpolant μ (K.affineSpan_eq_top hE) k u).val l) x‖ ≤
          C * ∫ y in K.closedInterior, (‖u y‖ + ‖fderiv ℝ u y‖) ∂μ := by
  obtain ⟨A, hA, hu⟩ :=
    K.exists_norm_raviartThomasInterpolant_le_of_integral_le μ (K.affineSpan_eq_top hE) k
  obtain ⟨B, hB, hf⟩ := K.exists_setIntegral_faceOpposite_norm_le hE μ
  refine ⟨A * (1 + B), by positivity, fun u hdu x hx ↦ ?_⟩
  set I := ∫ y in K.closedInterior, (‖u y‖ + ‖fderiv ℝ u y‖) ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  have hdcont : ContinuousOn (fderiv ℝ u) K.closedInterior := fun x hx ↦
    ((hdu x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hint {g : EuclideanSpace ℝ ι → ℝ} (hg : ContinuousOn g K.closedInterior) :
      IntegrableOn g K.closedInterior μ := hg.integrableOn_compact K.isCompact_closedInterior
  have hmeas := K.isCompact_closedInterior.isClosed.measurableSet
  rw [mul_assoc]
  refine hu u _ ?_ (fun i ↦ ?_) x hx
  · refine le_trans (setIntegral_mono_on (hint u.continuous.norm.continuousOn)
      (hint (u.continuous.norm.continuousOn.add hdcont.norm)) hmeas fun y _ ↦
        le_add_of_nonneg_right (norm_nonneg _)) ?_
    exact le_mul_of_one_le_left hI (le_add_of_nonneg_right hB)
  · -- The normal component `⟪u, n⟫` is a scalar `C¹` function, dominated by `u` with `|n| = 1`.
    set N := K.facetNormal i
    have hN : ‖N‖ = 1 := K.norm_facetNormal i
    have hc (y) (hy : y ∈ K.closedInterior) : ContDiffAt ℝ 1 (fun y ↦ ⟪u y, N⟫) y :=
      (hdu y hy).inner ℝ contDiffAt_const
    have hdc : ContinuousOn (fderiv ℝ fun y ↦ ⟪u y, N⟫) K.closedInterior := fun y hy ↦
      ((hc y hy).continuousAt_fderiv one_ne_zero).continuousWithinAt
    refine (hf _ hc i).trans ((mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (hint (.add (by fun_prop) hdc.norm)) (hint (u.continuous.norm.continuousOn.add hdcont.norm))
      hmeas fun y hy ↦ ?_) hB).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hI))
    refine add_le_add ((norm_inner_le_norm _ _).trans_eq (by rw [hN, mul_one])) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    rw [fderiv_inner_apply ℝ ((hdu y hy).differentiableAt one_ne_zero) (differentiableAt_const N),
      fderiv_const_apply, zero_apply, inner_zero_right, zero_add]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hN, mul_one]
    exact (fderiv ℝ u y).le_opNorm w

end Affine.Simplex

namespace TauCeti

variable {d : ℕ} [NeZero d]

local notation "𝔼" => EuclideanSpace ℝ (Fin d)
local notation "K̂" => refSimplex d

/-- The interpolant on `K` at `F_K x` is `J_K` applied to the interpolant on the reference
simplex, at `x`, of any continuous field `w` equal to the pullback `J_K⁻¹ (u ∘ F_K)` there. -/
private theorem raviartThomasInterpolant_cellMap (K : Affine.Simplex ℝ 𝔼 d) (k : ℕ)
    {u w : C(𝔼, 𝔼)} (hw : ∀ z ∈ fullSimplex d, w z = K.cellJacobian.symm (u (K.cellMap z)))
    (x : 𝔼) :
    (WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) ((K.raviartThomasInterpolant volume
        (K.affineSpan_eq_top finrank_euclideanSpace_fin) k u).val l) (K.cellMap x) : 𝔼) =
      K.cellJacobian (WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d)
        ((K̂.raviartThomasInterpolant volume
          (K̂.affineSpan_eq_top finrank_euclideanSpace_fin) k w).val l) x) := by
  let e : 𝔼 ≃ᵃ[ℝ] 𝔼 := AffineEquiv.ofBijective
    (K.cellMap_bijective (K.affineSpan_eq_top finrank_euclideanSpace_fin))
  have he (y : 𝔼) : e.linear.symm y = K.cellJacobian.symm y := by
    rw [LinearEquiv.symm_apply_eq]
    exact ((K.cellJacobian_apply _).symm.trans (K.cellJacobian.apply_symm_apply y)).symm
  have h := K̂.raviartThomasInterpolant_affine_pullback K e K.refSimplex_map_cellMap
    finrank_euclideanSpace_fin k
    (fun z hz ↦ (hw z (closedInterior_refSimplex (n := d) ▸ hz)).trans (he _).symm) x
  rw [he] at h
  exact (K.cellJacobian.symm_apply_eq).1 h.symm

/-- On a shape-regular cell, the interpolant is bounded pointwise by averages over the reference
simplex of the transported field and of its derivative, the latter weighted by the cell
diameter. -/
private theorem exists_norm_raviartThomasInterpolant_cellMap_le (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Affine.Simplex ℝ 𝔼 d, K.cellDiam ≤ σ * K.cellInball →
      ∀ u : C(𝔼, 𝔼), (∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x) → ∀ x ∈ fullSimplex d,
        ‖(WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) ((K.raviartThomasInterpolant volume
          (K.affineSpan_eq_top finrank_euclideanSpace_fin) k u).val l) (K.cellMap x) : 𝔼)‖ ≤
        C * ((∫ y in fullSimplex d, ‖u (K.cellMap y)‖) +
          K.cellDiam * ∫ y in fullSimplex d, ‖fderiv ℝ u (K.cellMap y)‖) := by
  obtain ⟨A, hA, hstab⟩ := K̂.exists_norm_raviartThomasInterpolant_le_integral_norm_add_norm_fderiv
    finrank_euclideanSpace_fin volume k
  let S : ℝ := d * (4 * diam (fullSimplex d) * |σ|)
  have hS : 0 ≤ S := by positivity
  refine ⟨S * A * (d + 1), mul_nonneg (mul_nonneg hS hA) (by positivity), fun K hK u hu x hx ↦ ?_⟩
  set J := (K.cellJacobian : 𝔼 →L[ℝ] 𝔼)
  set J' := (K.cellJacobian.symm : 𝔼 →L[ℝ] 𝔼)
  set h := K.cellDiam
  have hh : 0 ≤ h := K.cellDiam_nonneg
  have hF : Continuous K.cellMap := K.cellMap.continuous_of_finiteDimensional
  have hJ : ‖J‖ ≤ d * h := K.norm_cellJacobian_le
  have hJJ : ‖J‖ * ‖J'‖ ≤ S := (K.norm_cellJacobian_mul_norm_symm_le hK).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self σ) (by positivity))
      d.cast_nonneg)
  let w : C(𝔼, 𝔼) := ⟨fun z ↦ K.cellJacobian.symm (u (K.cellMap z)), by fun_prop⟩
  have hw (z) (hz : z ∈ K̂.closedInterior) : ContDiffAt ℝ 1 w z :=
    K.contDiffAt_cellJacobian_symm_comp_cellMap (hu _ (K.cellMap_image_fullSimplex ▸
      mem_image_of_mem _ (closedInterior_refSimplex (n := d) ▸ hz)))
  have hint : ∫ y in fullSimplex d, (‖w y‖ + ‖fderiv ℝ w y‖) ≤ _ :=
    K.setIntegral_norm_add_norm_fderiv_cellJacobian_symm_comp_cellMap_le
      (u.continuous.comp hF).aestronglyMeasurable
  set b := ∫ y in fullSimplex d, ‖u (K.cellMap y)‖
  set c := ∫ y in fullSimplex d, ‖fderiv ℝ u (K.cellMap y)‖
  have hb : 0 ≤ b := integral_nonneg fun _ ↦ norm_nonneg _
  have hc : 0 ≤ c := integral_nonneg fun _ ↦ norm_nonneg _
  have hP := hstab w hw x (closedInterior_refSimplex (n := d) ▸ hx)
  rw [closedInterior_refSimplex] at hP
  rw [raviartThomasInterpolant_cellMap K k (w := w) fun _ _ ↦ rfl]
  calc _ ≤ ‖J‖ * (A * (‖J'‖ * (b + ‖J‖ * c))) :=
        (J.le_opNorm _).trans (by gcongr; exact hP.trans (by gcongr))
    _ = ‖J‖ * ‖J'‖ * A * (b + ‖J‖ * c) := by ring
    _ ≤ S * A * ((d + 1) * (b + h * c)) := by
        gcongr
        calc b + ‖J‖ * c ≤ b + d * h * c := by gcongr
          _ ≤ (d + 1) * (b + h * c) := by nlinarith [mul_nonneg hh hc, d.cast_nonneg (α := ℝ)]
    _ = _ := by ring

omit [NeZero d] in
/-- Hölder's inequality between `L¹` and `Lᵖ` on the reference simplex. -/
private theorem ofReal_setIntegral_norm_fullSimplex_le {G : Type*} [NormedAddCommGroup G]
    {g : 𝔼 → G} (hg : ContinuousOn g (fullSimplex d)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ENNReal.ofReal (∫ y in fullSimplex d, ‖g y‖) ≤
      eLpNorm g p (volume.restrict (fullSimplex d)) *
        volume (fullSimplex d) ^ (1 - p.toReal⁻¹) := by
  have hi := hg.integrableOn_compact (μ := volume) (isCompact_fullSimplex d)
  rw [← hi.eLpNorm_one_eq_ofReal_integral_norm]
  simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hi.1

/-- **Uniform Sobolev stability of Raviart–Thomas interpolation.** Let a cell `K` of dimension `d`
have diameter `h` and inscribed ball diameter `ρ` with `h ≤ σ ρ`, and let `u` be a continuous field
that is `C¹` on the closed cell. For every `1 ≤ p ≤ ∞` its canonical Raviart–Thomas interpolant
satisfies `‖Π u‖_{Lᵖ(K)} ≤ C (‖u‖_{Lᵖ(K)} + h ‖Du‖_{Lᵖ(K)})`, where `C` depends only on `d`, the
degree `k` and `σ`, and not on `p`. -/
theorem exists_eLpNorm_raviartThomasInterpolant_le (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ≥0, ∀ K : Affine.Simplex ℝ 𝔼 d, K.cellDiam ≤ σ * K.cellInball →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ u : C(𝔼, 𝔼), (∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x) →
        eLpNorm (fun x ↦ (WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d)
          ((K.raviartThomasInterpolant volume
            (K.affineSpan_eq_top finrank_euclideanSpace_fin) k u).val l) x : 𝔼)) p
          (volume.restrict K.closedInterior) ≤
        C * (eLpNorm u p (volume.restrict K.closedInterior) +
          ENNReal.ofReal K.cellDiam *
            eLpNorm (fderiv ℝ u) p (volume.restrict K.closedInterior)) := by
  obtain ⟨A, hA, hpt⟩ := exists_norm_raviartThomasInterpolant_cellMap_le (d := d) k σ
  refine ⟨A.toNNReal * (volume (fullSimplex d)).toNNReal, fun K hK p hp u hu ↦ ?_⟩
  have hF : Continuous K.cellMap := K.cellMap.continuous_of_finiteDimensional
  have hu₁ := ofReal_setIntegral_norm_fullSimplex_le (u.continuous.comp hF).continuousOn hp
  have hu₂ := ofReal_setIntegral_norm_fullSimplex_le (K.continuousOn_fderiv_comp_cellMap hu) hp
  set V : 𝔼 → 𝔼 := fun x ↦ WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d)
    ((K.raviartThomasInterpolant volume
      (K.affineSpan_eq_top finrank_euclideanSpace_fin) k u).val l) x
  have hV : Continuous V := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦
    (MvPolynomial.contDiff_polynomialEvalₗ (n := 0) _).continuous)
  have hp0 : 0 ≤ 1 - p.toReal⁻¹ := by
    simpa using ENNReal.toReal_inv_sub_toReal_inv_le_one hp ⊤
  set m := volume (fullSimplex d)
  set N₁ := eLpNorm (u ∘ K.cellMap) p (volume.restrict (fullSimplex d))
  set N₂ := eLpNorm (fderiv ℝ u ∘ K.cellMap) p (volume.restrict (fullSimplex d))
  have hhat : eLpNorm (V ∘ K.cellMap) p (volume.restrict (fullSimplex d)) ≤
      ENNReal.ofReal A * m * (N₁ + ENNReal.ofReal K.cellDiam * N₂) := by
    refine (eLpNorm_le_of_ae_bound (hV.comp hF).aestronglyMeasurable
      ((ae_restrict_mem (isCompact_fullSimplex d).measurableSet).mono (hpt K hK u hu))).trans ?_
    rw [Measure.restrict_apply_univ, ENNReal.ofReal_mul hA, ENNReal.ofReal_add (by positivity)
      (mul_nonneg K.cellDiam_nonneg (by positivity)), ENNReal.ofReal_mul K.cellDiam_nonneg]
    calc _ ≤ m ^ p.toReal⁻¹ * (ENNReal.ofReal A * (N₁ * m ^ (1 - p.toReal⁻¹) +
          ENNReal.ofReal K.cellDiam * (N₂ * m ^ (1 - p.toReal⁻¹)))) := by
          gcongr
          exacts [hu₁, hu₂]
      _ = ENNReal.ofReal A * (m ^ p.toReal⁻¹ * m ^ (1 - p.toReal⁻¹)) *
          (N₁ + ENNReal.ofReal K.cellDiam * N₂) := by ring
      _ = _ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hp0, add_sub_cancel,
            ENNReal.rpow_one]
  rw [K.eLpNorm_restrict_closedInterior_eq V, K.eLpNorm_restrict_closedInterior_eq u,
    K.eLpNorm_restrict_closedInterior_eq (fderiv ℝ u), ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal,
    ENNReal.coe_toNNReal (isCompact_fullSimplex d).measure_lt_top.ne]
  exact (mul_le_mul_right hhat _).trans_eq (by ring)

namespace SimplicialMesh

/-- **Uniform `L²` stability of the mesh interpolant.** Let every cell of a mesh have diameter at
most `σ` times that of its inscribed ball, and let `u` be a continuous field that is `C¹` on the
closed mesh region `Ω`. The canonical Raviart–Thomas interpolant of `u` satisfies
`‖Π u‖_{L²(Ω)} ≤ C (‖u‖_{L²(Ω)} + h ‖Du‖_{L²(Ω)})`, where `h` is the mesh size and `C` depends only
on the dimension, the degree `k` and `σ`. -/
theorem exists_enorm_brokenPolyFieldToL2_raviartThomasInterpolant_le (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ≥0, ∀ M : SimplicialMesh d, (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ u : C(𝔼, 𝔼), (∀ x ∈ M.domain, ContDiffAt ℝ 1 u x) →
        ‖M.brokenPolyFieldToL2 fun i ↦ (M.raviartThomasInterpolant k u i).val‖ₑ ≤
          C * (eLpNorm u 2 (volume.restrict M.domain) +
            ENNReal.ofReal M.meshSize * eLpNorm (fderiv ℝ u) 2 (volume.restrict M.domain)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_raviartThomasInterpolant_le (d := d) k σ
  refine ⟨C, fun M hM u hu ↦ ?_⟩
  have hae := M.coeFn_brokenPolyFieldToL2 fun i ↦ (M.raviartThomasInterpolant k u i).val
  rw [Lp.eNorm_def]
  generalize ⇑(M.brokenPolyFieldToL2 fun i ↦ (M.raviartThomasInterpolant k u i).val) = V at hae ⊢
  rw [M.restrict_domainOpens]
  set h := ENNReal.ofReal M.meshSize
  let a (i : Fin M.numCells) := eLpNorm u 2 (volume.restrict (M.cell i).closedInterior)
  let b (i : Fin M.numCells) := eLpNorm (fderiv ℝ u) 2 (volume.restrict (M.cell i).closedInterior)
  have hcell (i) : eLpNorm V 2 (volume.restrict (M.cell i).closedInterior) ≤
      C * (a i + h * b i) := by
    have hi : V =ᵐ[volume.restrict (M.cell i).closedInterior] fun x ↦ WithLp.toLp 2 fun l ↦
        polynomialEvalₗ (Fin d) ((M.raviartThomasInterpolant k u i).val l) x :=
      (hae i).mono fun x hx ↦ PiLp.ext hx
    simp only [raviartThomasInterpolant_apply] at hi
    refine (eLpNorm_congr_ae hi).trans_le ((hC _ (hM i) one_le_two u fun x hx ↦
      hu x (M.closedInterior_subset_domain i hx)).trans ?_)
    gcongr
    rw [Affine.Simplex.cellDiam_def]
    exact ENNReal.ofReal_le_ofReal (M.diam_le_meshSize i)
  have hmul (c : ℝ≥0∞) (f : Fin M.numCells → ℝ≥0∞) :
      (∑ i, (c * f i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = c * (∑ i, f i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← Finset.mul_sum]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
    norm_num
  -- Sum the squares over the cells and use Minkowski's inequality.
  simp only [M.eLpNorm_two_restrict_domain_eq]
  calc _ ≤ (∑ i, (C * (a i + h * b i)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        gcongr with i
        exact hcell i
    _ = C * (∑ i, (a i + h * b i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hmul _ _
    _ ≤ C * ((∑ i, a i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) +
          (∑ i, (h * b i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) := by
        gcongr
        exact ENNReal.Lp_add_le _ _ _ one_le_two
    _ = _ := by rw [hmul]

end SimplicialMesh

end TauCeti
