/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
public import TauCeti.Analysis.MvPolynomial.Divergence
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.InverseEstimate
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm

/-!
# Local inverse estimates and discrete trace inequalities on shape-regular cells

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
reference inverse inequality holds because the space is finite-dimensional and, since `m ≤ l`,
every polynomial `w` with `Dᵐ w = 0` also has `Dˡ w = 0`, so that on it the seminorm `‖Dᵐ ·‖`
controls `‖Dˡ ·‖` (`TauCeti.exists_eLpNorm_iteratedFDeriv_le_mul_eLpNorm_iteratedFDeriv`). There
`P_K` is the same space, polynomials being invariant under affine changes of variables, which
gives the local inverse estimate for polynomials (`TauCeti.exists_inverse_estimate`). With
`m = l = 0` and `q = ∞` it bounds the values of a polynomial on the closed cell by its `Lᵖ` norm
(`TauCeti.exists_abs_apply_le_mul_lpNorm`), and with `l = 1`, `m = 0` and `p = q = 2` it bounds
the squared `L²` norm of the first derivative by `h_K⁻²` times that of the polynomial
(`TauCeti.exists_sq_cellDiam_mul_setIntegral_norm_fderiv_sq_le`). Applied to the components of a
polynomial flux `B ∇r`, this bounds `h_K² ‖div (B ∇r)‖²` by the energy `‖∇r‖²`
(`TauCeti.exists_sq_cellDiam_mul_setIntegral_polyDivergence_sq_le`).

At `l = 1`, `m = 0` and `p = q = ∞` this bounds the gradient of a polynomial pointwise by its
maximum (`TauCeti.exists_norm_gradient_le`).

The same two steps give the **discrete trace inequality** (`TauCeti.exists_discrete_trace`): for
`1 ≤ p ≤ ∞`, a polynomial `v` of degree at most `k` and a facet `F` of a cell `K` with
`h_K ≤ σ ρ_K`,

`‖v‖_{Lᵖ(F)} ≤ C h_K ^ (-1/p) ‖v‖_{Lᵖ(K)}`,

where `F` carries the `(d - 1)`-dimensional Hausdorff measure. On `K̂` the norm on a facet is
controlled by the norm on `K̂` by finite-dimensionality. The cell map carries the facets of `K̂`
onto those of `K` and is `‖J_K‖`-Lipschitz, so it costs at most `‖J_K‖ᵈ⁻¹ ≲ h_Kᵈ⁻¹` in the
`(d - 1)`-dimensional measure, while the volume changes by `|det J_K| ≈ h_Kᵈ`. Such inequalities
bound the face terms of nonconforming and discontinuous Galerkin methods.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Lemma 12.1, and Lemma 12.8 for the discrete trace inequality.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Lemma 4.5.3.
* D. A. Di Pietro and A. Ern, *Mathematical Aspects of Discontinuous Galerkin Methods*, Springer,
  2012, Lemma 1.46.
-/

public section

open Metric Set MeasureTheory Affine
open scoped ENNReal Gradient Matrix NNReal

namespace TauCeti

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
          (ae_of_all _ fun x ↦
            K.norm_iteratedFDeriv_le_pow_mul_norm_iteratedFDeriv_comp_cellMap v x l) q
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
  obtain ⟨T, hTdef⟩ : ∃ T, T = max (((c ^ d)⁻¹) ^ ((1 / q).toReal - (1 / p).toReal))
      (((d : ℝ) ^ d) ^ ((1 / q).toReal - (1 / p).toReal)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hcdef ▸ by positivity [diam_nonneg (s := fullSimplex d)]
  have hT0 : 0 ≤ T := by
    rw [hTdef]
    positivity
  refine ⟨C₀ * c ^ l * (d : ℝ) ^ m * T, by positivity, fun K hK v hv ↦ ?_⟩
  set h := K.cellDiam
  have hh : 0 < h := K.cellDiam_pos
  have hσ := K.pos_of_cellDiam_le_mul_cellInball hK
  have hcσ : c = 4 * diam (fullSimplex d) * σ := by rw [hcdef, abs_of_pos hσ]
  have hc : 0 < c := hcσ ▸ by positivity [diam_fullSimplex_pos d]
  have hJi := hcσ ▸ K.norm_cellJacobian_symm_le_of_cellDiam_le hK
  -- `|det J_K| ^ (1/q) |det J_K|⁻¹ ^ (1/p) = |det J_K| ^ (1/q - 1/p) ≤ T (h_Kᵈ) ^ (1/q - 1/p)`.
  have hDl := (inv_mul_le_iff₀ (pow_pos hc d)).2
    (hcσ ▸ K.cellDiam_pow_le_mul_abs_det_cellJacobian hK)
  have hD := K.abs_det_cellJacobian_pos
  have hDs : |(K.cellJacobian : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).det| ^
        (1 / q).toReal *
      |(K.cellJacobian : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).det|⁻¹ ^
        (1 / p).toReal ≤ T * (h ^ d) ^ ((1 / q).toReal - (1 / p).toReal) := by
    rw [Real.inv_rpow hD.le, ← div_eq_mul_inv, ← Real.rpow_sub hD, hTdef]
    exact Real.rpow_le_max_mul_rpow (inv_pos.2 (pow_pos hc d)) (pow_pos hh d).le hDl
      (K.abs_det_cellJacobian_le.trans_eq (mul_pow _ _ _)) _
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

/-- **Local inverse estimate** for polynomials on shape-regular cells. Let `m ≤ l`,
`1 ≤ p, q ≤ ∞` and `d ≥ 1`. For every real `σ` there is `C ≥ 0` such that for every `d`-simplex
`K` of `ℝᵈ` with `h_K ≤ σ ρ_K` and every polynomial `v` of total degree at most `k`,
`‖Dˡ v‖_{Lᵠ(K)} ≤ C h_K ^ (m - l + d (1/q - 1/p)) ‖Dᵐ v‖_{Lᵖ(K)}`. -/
theorem exists_inverse_estimate {d : ℕ} [NeZero d] (k : ℕ) {l m : ℕ} (hml : m ≤ l)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ v ∈ polynomialsDegLE (Fin d) k,
        eLpNorm (iteratedFDeriv ℝ l v) q (volume.restrict K.closedInterior) ≤
          ENNReal.ofReal (C * K.cellDiam ^ ((m : ℝ) - l + d * (q⁻¹.toReal - p⁻¹.toReal))) *
            eLpNorm (iteratedFDeriv ℝ m v) p (volume.restrict K.closedInterior) := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_iteratedFDeriv_le_mul_eLpNorm_iteratedFDeriv
    (fun v hv ↦ analyticOnNhd_of_mem_polynomialsDegLE hv) hml hp hq
    (μ := volume) (nonempty_interior_fullSimplex d) (ν := volume)
    (isCompact_fullSimplex d).isBounded (isCompact_fullSimplex d).measure_lt_top.ne
  obtain ⟨C, hC, hCK⟩ := exists_inverse_estimate_of_fullSimplex
    (fun w hw ↦ contDiff_of_mem_polynomialsDegLE hw) hml C₀.coe_nonneg
    (fun w hw ↦ by simpa only [ENNReal.ofReal_coe_nnreal] using hC₀ w hw) σ
  exact ⟨C, hC, fun K hK v hv ↦ hCK K hK v (comp_affineMap_mem_polynomialsDegLE hv K.cellMap)⟩

/-- **Pointwise inverse estimate.** Let `1 ≤ p ≤ ∞`. For every degree bound `k` and every real `σ`
there is `C ≥ 0` such that on every `d`-simplex `K` of `ℝᵈ` with `h_K ≤ σ ρ_K`, every polynomial
`v` of degree at most `k` satisfies `|v x| ≤ C h_K ^ (-d/p) ‖v‖_{Lᵖ(K)}` at every point `x` of the
closed cell. -/
theorem exists_abs_apply_le_mul_lpNorm {d : ℕ} [NeZero d] (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ v ∈ polynomialsDegLE (Fin d) k, ∀ x ∈ K.closedInterior,
        |v x| ≤ C * K.cellDiam ^ (-((d : ℝ) / p.toReal)) *
          lpNorm v p (volume.restrict K.closedInterior) := by
  obtain ⟨C, hC, hCK⟩ := exists_inverse_estimate (d := d) k le_rfl hp le_top σ (m := 0) (l := 0)
  refine ⟨C, hC, fun K hK v hv x hx ↦ ?_⟩
  have hcont := (contDiff_of_mem_polynomialsDegLE (n := 0) hv).continuous
  have hx' : x ∈ closure (interior K.closedInterior) := by
    rwa [← K.coe_cellOpen, K.closure_cellOpen
      (K.cellOpen_nonempty (K.affineSpan_eq_top finrank_euclideanSpace_fin))]
  have h := (hcont.continuousWithinAt.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior
    (μ := volume) hx').trans (by simpa only [eLpNorm_iteratedFDeriv_zero] using hCK K hK v hv)
  have hfin : eLpNorm v p (volume.restrict K.closedInterior) ≠ ∞ :=
    (hcont.continuousOn.memLp_restrict_of_subset_isCompact K.isCompact_closedInterior
      K.isClosed_closedInterior.measurableSet subset_rfl p).eLpNorm_ne_top
  have hexp : ((0 : ℕ) : ℝ) - (0 : ℕ) + d * ((⊤ : ℝ≥0∞)⁻¹.toReal - p⁻¹.toReal) =
      -((d : ℝ) / p.toReal) := by
    simp only [ENNReal.toReal_inv, ENNReal.inv_top, ENNReal.toReal_zero]
    ring
  rw [hexp] at h
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
  rwa [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (mul_nonneg hC (Real.rpow_nonneg K.cellDiam_nonneg _)), toReal_eLpNorm] at hr

/-- **Pointwise inverse estimate for the gradient** on shape-regular cells. For every real `σ`
there is `C ≥ 0` such that for every `d`-simplex `K` of `ℝᵈ` with `h_K ≤ σ ρ_K` and every
polynomial `v` of total degree at most `k` with `|v| ≤ B` on the closed cell, `‖∇v‖ ≤ C h_K⁻¹ B`
there. -/
theorem exists_norm_gradient_le (d : ℕ) [NeZero d] (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ v ∈ polynomialsDegLE (Fin d) k, ∀ B : ℝ,
        (∀ x ∈ K.closedInterior, |v x| ≤ B) →
        ∀ x ∈ K.closedInterior, ‖∇ v x‖ ≤ C * (K.cellDiam⁻¹ * B) := by
  obtain ⟨C, hC0, hC⟩ := exists_inverse_estimate (d := d) k (l := 1) (m := 0) zero_le_one
    (p := ∞) (q := ∞) le_top le_top σ
  refine ⟨C, hC0, fun K hK v hv B hB x hx ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
  have h := hC K hK v hv
  have hh := K.cellDiam_pos
  rw [eLpNorm_iteratedFDeriv_zero] at h
  have hvB : eLpNorm v ∞ (volume.restrict K.closedInterior) ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top
      (contDiff_of_mem_polynomialsDegLE (n := 0) hv).continuous.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound ?_
    exact (ae_restrict_iff' K.isClosed_closedInterior.measurableSet).2 (ae_of_all _ hB)
  have hcont : Continuous (iteratedFDeriv ℝ 1 v) :=
    (contDiff_of_mem_polynomialsDegLE (n := 1) hv).continuous_iteratedFDeriv le_rfl
  have hx' : x ∈ closure (interior K.closedInterior) := by
    rwa [← K.coe_cellOpen, K.closure_cellOpen
      (K.cellOpen_nonempty (K.affineSpan_eq_top finrank_euclideanSpace_fin))]
  have h1 : ‖iteratedFDeriv ℝ 1 v x‖ₑ ≤ ENNReal.ofReal (C * (K.cellDiam⁻¹ * B)) := by
    refine (hcont.continuousWithinAt.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior
      (μ := volume) hx').trans (h.trans ((mul_le_mul_right hvB _).trans_eq ?_))
    rw [← ENNReal.ofReal_mul (by positivity)]
    simp [Real.rpow_neg_one, mul_assoc]
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity), norm_iteratedFDeriv_one] at h1
  rwa [norm_gradient_eq_norm_fderiv]

/-- Transfer of a trace inequality from the reference simplex to a cell `K`: an estimate
`‖v ∘ F_K‖_{Lᵖ(F̂ᵢ)} ≤ C₀ ‖v ∘ F_K‖_{Lᵖ(K̂)}` on the facet `F̂ᵢ` of `K̂` opposite its vertex `i`
gives `‖v‖_{Lᵖ(Fᵢ)} ≤ (‖J_K‖ⁿ |det J_K|⁻¹) ^ (1/p) C₀ ‖v‖_{Lᵖ(K)}` on the facet `Fᵢ` of `K`, both
facets carrying the `n`-dimensional Hausdorff measure. -/
private theorem eLpNorm_faceOpposite_le_of_comp_cellMap {n : ℕ}
    (K : Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) (n + 1)) (i : Fin (n + 2))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : Continuous v) {p : ℝ≥0∞} {C₀ : ℝ≥0}
    (href : eLpNorm (v ∘ K.cellMap) p
        (μH[(n : ℝ)].restrict ((refSimplex (n + 1)).faceOpposite i).closedInterior) ≤
      C₀ * eLpNorm (v ∘ K.cellMap) p (volume.restrict (fullSimplex (n + 1)))) :
    eLpNorm v p (μH[(n : ℝ)].restrict (K.faceOpposite i).closedInterior) ≤
      ENNReal.ofReal ((‖(K.cellJacobian : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)))‖ ^ n *
        |(K.cellJacobian : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1))).det|⁻¹) ^ p⁻¹.toReal * C₀) *
        eLpNorm v p (volume.restrict K.closedInterior) := by
  set J := (K.cellJacobian : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
  -- The scaling factor in `ℝ≥0∞`, from the Hausdorff and Lebesgue measures, as a real number.
  have hJ : ((‖J‖₊ : ℝ≥0∞) ^ (n : ℝ)) ^ (1 / p).toReal * ENNReal.ofReal |J.det⁻¹| ^ (1 / p).toReal =
      ENNReal.ofReal ((‖J‖ ^ n * |J.det|⁻¹) ^ p⁻¹.toReal) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, one_div,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ ‖J‖ ^ n * |J.det|⁻¹)
        ENNReal.toReal_nonneg, ENNReal.ofReal_mul (by positivity), abs_inv,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_natCast, eNorm_eq_nnNorm]
  calc eLpNorm v p (μH[(n : ℝ)].restrict (K.faceOpposite i).closedInterior)
      ≤ ((‖J‖₊ : ℝ≥0∞) ^ (n : ℝ)) ^ (1 / p).toReal *
          eLpNorm (v ∘ K.cellMap) p (μH[(n : ℝ)].restrict
            ((refSimplex (n + 1)).faceOpposite i).closedInterior) := by
        rw [← K.cellMap_image_closedInterior_faceOpposite i]
        have hLip := K.lipschitzWith_cellMap.lipschitzOnWith
          (s := ((refSimplex (n + 1)).faceOpposite i).closedInterior)
        simpa only [one_smul] using hLip.eLpNorm_restrict_image_smul_hausdorffMeasure_le
          (c := 1) K.cellMap.continuous_of_finiteDimensional.aemeasurable n.cast_nonneg
          hv.aestronglyMeasurable p
    _ ≤ ((‖J‖₊ : ℝ≥0∞) ^ (n : ℝ)) ^ (1 / p).toReal *
          (C₀ * eLpNorm (v ∘ K.cellMap) p (volume.restrict (fullSimplex (n + 1)))) := by
        gcongr
    _ = _ := by
        rw [K.eLpNorm_comp_cellMap, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
          ← hJ]
        ring

/-- **Discrete trace inequality** on shape-regular cells. Let `1 ≤ p ≤ ∞` and `d ≥ 1`. For every
real `σ` there is `C ≥ 0` such that for every `d`-simplex `K` of `ℝᵈ` with `h_K ≤ σ ρ_K`, every
polynomial `v` of total degree at most `k` and every facet `F` of `K`,
`‖v‖_{Lᵖ(F)} ≤ C h_K ^ (-1/p) ‖v‖_{Lᵖ(K)}`, where `F` carries the `(d - 1)`-dimensional Hausdorff
measure. -/
theorem exists_discrete_trace {d : ℕ} [NeZero d] (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ v ∈ polynomialsDegLE (Fin d) k, ∀ i : Fin (d + 1),
        eLpNorm v p (μH[(d : ℝ) - 1].restrict (K.faceOpposite i).closedInterior) ≤
          ENNReal.ofReal (C * K.cellDiam ^ (-p⁻¹.toReal)) *
            eLpNorm v p (volume.restrict K.closedInterior) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne d)
  have hs : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
  simp only [hs]
  -- The trace inequality on each facet `F̂ᵢ` of the reference simplex, with a common constant `C₁`.
  have href (i : Fin (n + 2)) := exists_eLpNorm_iteratedFDeriv_le_mul_eLpNorm_iteratedFDeriv
    (fun v hv ↦ analyticOnNhd_of_mem_polynomialsDegLE (m := k) hv) le_rfl hp hp
    (μ := volume) (nonempty_interior_fullSimplex (n + 1)) (ν := μH[(n : ℝ)])
    ((refSimplex (n + 1)).faceOpposite i).isCompact_closedInterior.isBounded
    (((refSimplex (n + 1)).faceOpposite i).hausdorffMeasure_closedInterior_lt_top
      (by simp)).ne (l := 0)
  choose C₀ hC₀ using href
  simp only [eLpNorm_iteratedFDeriv_zero] at hC₀
  set C₁ := Finset.univ.sup C₀
  -- `‖J_K‖ ≤ (n + 1) h_K` and `|det J_K|⁻¹ ≤ c ^ (n + 1) / h_K ^ (n + 1)` bound the scaling
  -- factor, with `c = 4 diam K̂ σ`. The constant is stated with `|σ|` to be nonnegative for every
  -- `σ`; this changes nothing, since a cell with `h_K ≤ σ ρ_K` forces `σ > 0`.
  set c := 4 * Metric.diam (fullSimplex (n + 1)) * |σ|
  set t := p⁻¹.toReal
  refine ⟨C₁ * (((n + 1 : ℕ) : ℝ) ^ n * c ^ (n + 1)) ^ t, by positivity, fun K hK v hv i ↦ ?_⟩
  set J := (K.cellJacobian : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
  set h := K.cellDiam
  have hh : 0 < h := K.cellDiam_pos
  have hb : ‖J‖ ^ n * |J.det|⁻¹ ≤ ((n + 1 : ℕ) : ℝ) ^ n * c ^ (n + 1) * h⁻¹ :=
    K.pow_norm_cellJacobian_mul_inv_abs_det_le hK
  refine (eLpNorm_faceOpposite_le_of_comp_cellMap K i
    (contDiff_of_mem_polynomialsDegLE hv (n := 0)).continuous
    ((hC₀ i _ (comp_affineMap_mem_polynomialsDegLE hv K.cellMap)).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 (Finset.le_sup (Finset.mem_univ i))) _))).trans ?_
  gcongr ENNReal.ofReal ?_ * _
  calc (‖J‖ ^ n * |J.det|⁻¹) ^ t * C₁
      ≤ (((n + 1 : ℕ) : ℝ) ^ n * c ^ (n + 1) * h⁻¹) ^ t * C₁ := by gcongr
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hh.le,
          Real.rpow_neg hh.le]
        ring

/-- The squared L² discrete trace inequality with Euclidean surface measure. The diameter
on the left is that of the whole cell, even for a facet of smaller diameter. -/
theorem exists_cellDiam_mul_setIntegral_sq_le {d : ℕ} [NeZero d] (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ f ∈ polynomialsDegLE (Fin d) k, ∀ i : Fin (d + 1),
        K.cellDiam * (∫ x in (K.faceOpposite i).closedInterior, f x ^ 2 ∂μHE[d - 1]) ≤
          C ^ 2 * ∫ x in K.closedInterior, f x ^ 2 := by
  obtain ⟨B, hB, htrace⟩ := exists_discrete_trace (d := d) k (p := 2) one_le_two σ
  let a := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin (d - 1))))
    μH[((d - 1 : ℕ) : ℝ)]
  refine ⟨Real.sqrt a * B, by positivity, fun K hK f hf i ↦ ?_⟩
  have hc := (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous
  have hmem := K.memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hf (ENNReal.ofReal 2)
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hmem
  have ht := htrace K hK f hf i
  rw [← Nat.cast_pred (NeZero.pos d)] at ht
  have hd := K.cellDiam_pos
  have hsq := integral_rpow_le_mul_integral_rpow_of_eLpNorm_le
    (μ := μH[((d - 1 : ℕ) : ℝ)].restrict (K.faceOpposite i).closedInterior)
    (u := fun x ↦ ‖f x‖) (c := B * K.cellDiam ^ (-(2 : ℝ≥0∞)⁻¹.toReal))
    zero_lt_two (by positivity) (ae_of_all _ fun x ↦ norm_nonneg _)
    (ae_of_all _ fun x ↦ norm_nonneg _) hmem.norm
    (by simpa only [ENNReal.ofReal_ofNat, eLpNorm_norm f hc.aestronglyMeasurable] using ht)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hsq
  rw [mul_pow, ← Real.rpow_mul_natCast hd.le] at hsq
  norm_num [ENNReal.toReal_inv, Real.rpow_neg_one] at hsq
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq
    (NNReal.coe_nonneg a)) hd.le).trans_eq ?_
  field_simp

/-- The squared L² inverse estimate for the first derivative. For every degree bound `k` and every
real `σ` there is `C ≥ 0` such that `h_K² ‖Df‖²_{L²(K)} ≤ C² ‖f‖²_{L²(K)}` for every polynomial `f`
of degree at most `k` on every `d`-simplex `K` of `ℝᵈ` with `h_K ≤ σ ρ_K`. -/
theorem exists_sq_cellDiam_mul_setIntegral_norm_fderiv_sq_le {d : ℕ} [NeZero d] (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ f ∈ polynomialsDegLE (Fin d) k,
        K.cellDiam ^ 2 * (∫ x in K.closedInterior, ‖fderiv ℝ f x‖ ^ 2) ≤
          C ^ 2 * ∫ x in K.closedInterior, f x ^ 2 := by
  obtain ⟨C, hC, hinv⟩ := exists_inverse_estimate (d := d) k (l := 1) (m := 0) zero_le_one
    (p := 2) (q := 2) one_le_two one_le_two σ
  refine ⟨C, hC, fun K hK f hf ↦ ?_⟩
  have hd := K.cellDiam_pos
  have hc := (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous
  have hmem : MemLp f (ENNReal.ofReal 2) (volume.restrict K.closedInterior) :=
    hc.continuousOn.memLp_restrict_of_subset_isCompact K.isCompact_closedInterior
      K.isClosed_closedInterior.measurableSet subset_rfl _
  have hc1 := (contDiff_of_mem_polynomialsDegLE (n := 1) hf).continuous_iteratedFDeriv le_rfl
  have hi := hinv K hK f hf
  rw [eLpNorm_iteratedFDeriv_zero, sub_self, mul_zero, add_zero, Nat.cast_zero, Nat.cast_one,
    zero_sub, Real.rpow_neg_one] at hi
  have hsq := integral_rpow_le_mul_integral_rpow_of_eLpNorm_le
    (μ := volume.restrict K.closedInterior) (u := fun x ↦ ‖iteratedFDeriv ℝ 1 f x‖)
    (v := fun x ↦ ‖f x‖) (c := C * K.cellDiam⁻¹)
    zero_lt_two (by positivity) (ae_of_all _ fun x ↦ norm_nonneg _)
    (ae_of_all _ fun x ↦ norm_nonneg _) hmem.norm
    (by simpa only [ENNReal.ofReal_ofNat, eLpNorm_norm f hc.aestronglyMeasurable,
      eLpNorm_norm _ hc1.aestronglyMeasurable] using hi)
  simp only [Real.rpow_two, norm_iteratedFDeriv_one, Real.norm_eq_abs, sq_abs] at hsq
  refine (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq ?_
  field_simp

/-- **Inverse estimate for the divergence of a polynomial flux.** For every degree bound `k` and all
real `σ`, `Λ` there is `c ≥ 0` such that `h_K² ‖div (B ∇r)‖²_{L²(K)} ≤ c ‖∇r‖²_{L²(K)}` for every
`d`-simplex `K` of `ℝᵈ` with `h_K ≤ σ ρ_K`, every constant matrix `B` with `‖B‖ ≤ Λ` and every
polynomial `r` of degree at most `k`. -/
theorem exists_sq_cellDiam_mul_setIntegral_polyDivergence_sq_le (d : ℕ) [NeZero d] (k : ℕ)
    (σ Lam : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ (B : Matrix (Fin d) (Fin d) ℝ),
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ≤ Lam →
        ∀ r : MvPolynomial (Fin d) ℝ, r.totalDegree ≤ k →
          K.cellDiam ^ 2 * (∫ x in K.closedInterior, polynomialEvalₗ (Fin d)
            (polyDivergence (B.map MvPolynomial.C *ᵥ polyGradient r)) x ^ 2) ≤
          c * ∫ x in K.closedInterior, ‖∇ (polynomialEvalₗ (Fin d) r) x‖ ^ 2 := by
  obtain ⟨c, _, hinv⟩ := exists_sq_cellDiam_mul_setIntegral_norm_fderiv_sq_le (d := d) (k - 1) σ
  refine ⟨d * c ^ 2 * Lam ^ 2, by positivity, fun K hK B hB r hr ↦ ?_⟩
  set w : Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun l ↦ polynomialEvalₗ (Fin d) ((B.map MvPolynomial.C *ᵥ polyGradient r) l)
  have hw (x : EuclideanSpace ℝ (Fin d)) :
      Matrix.toEuclideanCLM (𝕜 := ℝ) B (∇ (polynomialEvalₗ (Fin d) r) x) =
        WithLp.toLp 2 fun l ↦ w l x := congrFun (r.toEuclideanCLM_gradient_polynomialEvalₗ B) x
  have hwmem (l : Fin d) : w l ∈ polynomialsDegLE (Fin d) (k - 1) := by
    convert inner_toEuclideanCLM_gradient_mem_polynomialsDegLE hr B (EuclideanSpace.single l 1)
      using 2 with x
    rw [hw, EuclideanSpace.inner_single_right]
    simp
  have hint {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
      IntegrableOn g K.closedInterior :=
    hg.continuousOn.integrableOn_compact K.isCompact_closedInterior
  have hwi (l : Fin d) : IntegrableOn (fun x ↦ w l x ^ 2) K.closedInterior :=
    hint ((MvPolynomial.contDiff_polynomialEvalₗ (n := 0) _).continuous.pow 2)
  have hdi (l : Fin d) : IntegrableOn (fun x ↦ ‖fderiv ℝ (w l) x‖ ^ 2) K.closedInterior :=
    hint (((MvPolynomial.contDiff_polynomialEvalₗ (n := 1) _).continuous_fderiv
      one_ne_zero).norm.pow 2)
  have hflux : ∑ l, ∫ x in K.closedInterior, w l x ^ 2 ≤
      Lam ^ 2 * ∫ x in K.closedInterior, ‖∇ (polynomialEvalₗ (Fin d) r) x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun l _ ↦ hwi l]
    refine Eq.trans_le ?_ (K.setIntegral_norm_toEuclideanCLM_gradient_sq_le hB r)
    simp only [hw, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  calc _ ≤ K.cellDiam ^ 2 *
        ∫ x in K.closedInterior, d * ∑ l, ‖fderiv ℝ (w l) x‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine setIntegral_mono
          (hint ((MvPolynomial.contDiff_polynomialEvalₗ (n := 0) _).continuous.pow 2))
          ((integrable_finsetSum _ fun l _ ↦ hdi l).const_mul _) fun x ↦ ?_
        simpa only [Fintype.card_fin] using sq_polynomialEvalₗ_polyDivergence_le _ x
    _ = d * ∑ l, K.cellDiam ^ 2 * ∫ x in K.closedInterior, ‖fderiv ℝ (w l) x‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ hdi l, ← Finset.mul_sum]
        ring
    _ ≤ d * ∑ l, c ^ 2 * ∫ x in K.closedInterior, w l x ^ 2 := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hinv K hK _ (hwmem l))
          d.cast_nonneg
    _ ≤ _ := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_assoc (d * c ^ 2)]
        gcongr

end TauCeti
