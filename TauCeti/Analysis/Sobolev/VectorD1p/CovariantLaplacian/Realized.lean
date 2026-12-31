/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.VectorD1p.CovariantLaplacian.Basic
public import TauCeti.Analysis.Sobolev.VectorD1p.Realized
import TauCeti.Analysis.Sobolev.Homogeneous.Laplacian

/-!
# The covariant Laplace equation with right-hand side in `\dot W^{-1,2}`

Let `E` be a Euclidean space of dimension `n > 2`, let `1/q + 1/n = 1/2`, and let `V` be a real
inner product space of finite dimension, with complexification `V_ℂ`. For a potential `A ∈ Lʳ`,
`1/r + 1/q = 1/2`, and a bilinear map `ρ : U → V → V` with every `ρ u` skew, the covariant Laplacian
`Δ_A = D^ℓ D_ℓ` is an isomorphism from `\dot H^1(E; V) = {B ∈ L^q : ∇B ∈ L²}` onto its dual
(`TauCeti.covariantLaplacianEquiv`). This file replaces the dual by the space of distributions
`\dot W^{-1,2}(E; V)`, the real elements of `\dot W^{-1,2}(E; V_ℂ)`: for every such `F` there is
exactly one `B ∈ \dot H^1(E; V)` with `Δ_A B = F`, and `B` depends continuously on `F`.

The equation `Δ_A B = F` is an identity of distributions: for every real test function `ψ` and
`v ∈ V`, `-∫ ⟪D_A B, D_A (ψ • v)⟫ = ⟪v, F ψ⟫`
(`TauCeti.covariantLaplacian_eq_realSobolevDualEquiv_iff_forall_testFunction`). For `A = 0` it is
the Poisson equation `Δ B = F` of tempered distributions
(`TauCeti.covariantLaplacian_zero_eq_realSobolevDualEquiv_iff_laplacian`). Then `B` is the image of
`F` under the Fourier multiplier by `-(4π²‖ξ‖²)⁻¹`, `ξ ≠ 0`
(`TauCeti.homogeneousLittlewoodPaleyBlock_eq_of_covariantLaplacian_zero_eq`), and
`‖|D| B‖_{L²} = ‖|D|^{-1} F‖_{L²}`. These statements about the equation do not need `ρ u` to be
skew.

## Main declarations

* `TauCeti.covariantLaplacianRealizedEquiv`: `Δ_A` as an isomorphism from `\dot H^1(E; V)` onto
  `\dot W^{-1,2}(E; V)`.
* `TauCeti.covariantLaplacian_eq_realSobolevDualEquiv_iff_forall_testFunction`: the equation
  `Δ_A B = F` in the sense of distributions.
* `TauCeti.covariantLaplacian_zero_eq_realSobolevDualEquiv_iff_laplacian`: the case `A = 0`.
* `TauCeti.exists_norm_covariantLaplacianRealizedEquiv_symm_apply_le`: the bound for the solution.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436 (2022),
  [arXiv:1709.08599](https://arxiv.org/abs/1709.08599), Section 4.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Module TemperedDistribution TopologicalSpace WithLp
open scoped Distributions ENNReal InnerProductSpace Laplacian SchwartzMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {φ : ContDiffBump (0 : E)}
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] [ENNReal.HolderTriple r q 2]

/-! ### The equation `Δ_A B = F` -/

/-- **The equation `Δ_A B = F` in the sense of distributions**: the weak equation for the functional
of `F ∈ \dot W^{-1,2}(E; V)` holds exactly when `-∫ ⟪D_A B, D_A (ψ • v)⟫ = ⟪v, F ψ⟫` for every real
test function `ψ` and every `v ∈ V`. -/
theorem covariantLaplacian_eq_realSobolevDualEquiv_iff_forall_testFunction (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (ρ : U →L[ℝ] V →L[ℝ] V)
    (A : Lp (E →L[ℝ] U) r (volume : Measure E)) (B : VectorD1p (volume : Measure E) ⊤ V q 2)
    (F : HomogeneousSobolevSpace.realSubmodule V φ (-1) 2) :
    covariantLaplacian ρ A B = VectorD1p.realSobolevDualEquiv V φ hq hexp F ↔
      ∀ (ψ : 𝓓((⊤ : Opens E), ℝ)) (v : V),
        covariantLaplacian ρ A B (VectorD1p.ofTestFunctionₗ volume ⊤ V q 2
          (TestFunction.postcompCLM (.toSpanSingleton ℝ v) ψ)) =
            ⟪v, complexificationReCLM V (toDistribution ⊤
              F.val.toDistr ψ)⟫_ℝ := by
  refine ⟨fun h ψ v ↦ by rw [h, VectorD1p.realSobolevDualEquiv_apply_ofTestFunctionₗ], fun h ↦ ?_⟩
  rw [covariantLaplacian_eq_iff_forall_testFunction hq hexp]
  intro χ
  rw [← TestFunction.sum_postcompCLM_toSpanSingleton_coord (Module.finBasis ℝ V) χ]
  simp only [map_sum, h, VectorD1p.realSobolevDualEquiv_apply_ofTestFunctionₗ]

/-- **For `A = 0` the covariant Laplace equation is the Poisson equation** `Δ B = F` of tempered
distributions. -/
theorem covariantLaplacian_zero_eq_realSobolevDualEquiv_iff_laplacian (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (ρ : U →L[ℝ] V →L[ℝ] V)
    (B : VectorD1p (volume : Measure E) ⊤ V q 2)
    (F : HomogeneousSobolevSpace.realSubmodule V φ (-1) 2) :
    covariantLaplacian ρ (0 : Lp (E →L[ℝ] U) r (volume : Measure E)) B =
        VectorD1p.realSobolevDualEquiv V φ hq hexp F ↔
      Δ (VectorD1p.toRealSubmodule φ hq hexp B).val.toDistr =
        F.val.toDistr := by
  have key (F' : HomogeneousSobolevSpace.realSubmodule V φ (-1) 2)
      (h : F'.val.toDistr =
        Δ (VectorD1p.toRealSubmodule φ hq hexp B).val.toDistr) :
      covariantLaplacian ρ (0 : Lp (E →L[ℝ] U) r (volume : Measure E)) B =
        VectorD1p.realSobolevDualEquiv V φ hq hexp F' := by
    ext w
    rw [covariantLaplacian_apply_apply, covariantDerivL_zero,
      VectorD1p.realSobolevDualEquiv_apply_of_toDistr_eq_laplacian hq hexp h]
  refine ⟨fun h ↦ ?_, fun h ↦ key F h.symm⟩
  obtain ⟨F', hF'⟩ := VectorD1p.exists_realSubmodule_toDistr_eq_laplacian (φ := φ) hq hexp B
  rw [← hF', (VectorD1p.realSobolevDualEquiv V φ hq hexp).injective ((key F' hF').symm.trans h)]

/-- **For `A = 0` the solution is given by a Fourier multiplier.** If `Δ_0 B = F`, then
`Pⱼ B = -|D|^{-2} Pⱼ F` for every `j`, where `-|D|^{-2} Pⱼ` is the Fourier multiplier by
`-(4π²‖ξ‖²)⁻¹ ψⱼ ξ`. -/
theorem homogeneousLittlewoodPaleyBlock_eq_of_covariantLaplacian_zero_eq {hq : q ≠ ∞}
    {hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹} {ρ : U →L[ℝ] V →L[ℝ] V}
    {B : VectorD1p (volume : Measure E) ⊤ V q 2}
    {F : HomogeneousSobolevSpace.realSubmodule V φ (-1) 2}
    (h : covariantLaplacian ρ (0 : Lp (E →L[ℝ] U) r (volume : Measure E)) B =
      VectorD1p.realSobolevDualEquiv V φ hq hexp F) (j : ℤ) :
    homogeneousLittlewoodPaleyBlock _ φ j
        (VectorD1p.toRealSubmodule φ hq hexp B).val.toDistr =
      -rieszDerivBlock _ φ (-2) j F.val.toDistr :=
  HomogeneousSobolevSpace.homogeneousLittlewoodPaleyBlock_eq_neg_rieszDerivBlock
    ((covariantLaplacian_zero_eq_realSobolevDualEquiv_iff_laplacian hq hexp ρ B F).1 h) j

/-- For `A = 0`, a solution `B` of `Δ_0 B = F` satisfies `‖|D| B‖_{L²} = ‖|D|^{-1} F‖_{L²}`. -/
theorem norm_toRealSubmodule_eq_of_covariantLaplacian_zero_eq {hq : q ≠ ∞}
    {hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹} {ρ : U →L[ℝ] V →L[ℝ] V}
    {B : VectorD1p (volume : Measure E) ⊤ V q 2}
    {F : HomogeneousSobolevSpace.realSubmodule V φ (-1) 2}
    (h : covariantLaplacian ρ (0 : Lp (E →L[ℝ] U) r (volume : Measure E)) B =
      VectorD1p.realSobolevDualEquiv V φ hq hexp F) :
    ‖VectorD1p.toRealSubmodule φ hq hexp B‖ = ‖F‖ :=
  HomogeneousSobolevSpace.norm_eq_of_laplacian_toDistr_eq (by norm_num)
    ((covariantLaplacian_zero_eq_realSobolevDualEquiv_iff_laplacian hq hexp ρ B F).1 h)

/-! ### The isomorphism -/

variable (φ) in
/-- **The covariant Laplacian as an isomorphism onto `\dot W^{-1,2}(E; V)`**, from
`\dot H^1(E; V) = {B ∈ L^q : ∇B ∈ L²}`, for the Sobolev conjugate `q` of `2`, a potential `A ∈ Lʳ`
of any size and a bilinear map `ρ` with every `ρ u` skew. The space `\dot W^{-1,2}(E; V)` consists
of the real elements of `\dot W^{-1,2}(E; V_ℂ)`. -/
def covariantLaplacianRealizedEquiv {ρ : U →L[ℝ] V →L[ℝ] V} (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0)
    (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (A : Lp (E →L[ℝ] U) r (volume : Measure E)) :
    VectorD1p (volume : Measure E) ⊤ V q 2 ≃L[ℝ]
      HomogeneousSobolevSpace.realSubmodule V φ (-1) 2 :=
  (covariantLaplacianEquiv hρ hq hexp A).trans (VectorD1p.realSobolevDualEquiv V φ hq hexp).symm

/-- The equation `Δ_A B = F` in `\dot W^{-1,2}(E; V)` is the weak equation in the dual of
`\dot H^1(E; V)` for the functional of `F`. -/
theorem covariantLaplacianRealizedEquiv_eq_iff {ρ : U →L[ℝ] V →L[ℝ] V}
    (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0) (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (A : Lp (E →L[ℝ] U) r (volume : Measure E)) (B : VectorD1p (volume : Measure E) ⊤ V q 2)
    (F : HomogeneousSobolevSpace.realSubmodule V φ (-1) 2) :
    covariantLaplacianRealizedEquiv φ hρ hq hexp A B = F ↔
      covariantLaplacian ρ A B = VectorD1p.realSobolevDualEquiv V φ hq hexp F := by
  rw [covariantLaplacianRealizedEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_eq, covariantLaplacianEquiv_apply]

/-- The functional of `covariantLaplacianRealizedEquiv φ hρ hq hexp A B` is `Δ_A B`, as an element
of the dual of `\dot H^1(E; V)`. -/
@[simp]
theorem realSobolevDualEquiv_covariantLaplacianRealizedEquiv_apply {ρ : U →L[ℝ] V →L[ℝ] V}
    (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0) (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (A : Lp (E →L[ℝ] U) r (volume : Measure E)) (B : VectorD1p (volume : Measure E) ⊤ V q 2) :
    VectorD1p.realSobolevDualEquiv V φ hq hexp (covariantLaplacianRealizedEquiv φ hρ hq hexp A B) =
      covariantLaplacian ρ A B :=
  ((covariantLaplacianRealizedEquiv_eq_iff hρ hq hexp A B _).1 rfl).symm

/-- The inverse of `TauCeti.covariantLaplacianRealizedEquiv` solves the covariant Laplace equation
`Δ_A B = F`. -/
@[simp]
theorem covariantLaplacian_covariantLaplacianRealizedEquiv_symm_apply {ρ : U →L[ℝ] V →L[ℝ] V}
    (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0) (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (A : Lp (E →L[ℝ] U) r (volume : Measure E))
    (F : HomogeneousSobolevSpace.realSubmodule V φ (-1) 2) :
    covariantLaplacian ρ A ((covariantLaplacianRealizedEquiv φ hρ hq hexp A).symm F) =
      VectorD1p.realSobolevDualEquiv V φ hq hexp F :=
  (covariantLaplacianRealizedEquiv_eq_iff hρ hq hexp A _ F).1
    (ContinuousLinearEquiv.apply_symm_apply _ F)

variable (U V r φ) in
/-- **The bound for the solution of `Δ_A B = F`** by the norm `‖|D|^{-1} F‖_{L²}`: there is a
constant `C`, which depends neither on `ρ` nor on the potential, with `‖B‖ ≤ C K² ‖F‖`, where `K` is
the constant `ContinuousLinearMap.covariantSobolevConst` of `ρ` and `A`, linear in `‖A‖_r`. -/
theorem exists_norm_covariantLaplacianRealizedEquiv_symm_apply_le (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ : U →L[ℝ] V →L[ℝ] V} (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0)
      (A : Lp (E →L[ℝ] U) r (volume : Measure E))
      (F : HomogeneousSobolevSpace.realSubmodule V φ (-1) 2),
        ‖(covariantLaplacianRealizedEquiv φ hρ hq hexp A).symm F‖ ≤
          C * covariantSobolevConst ρ A ^ 2 * ‖F‖ := by
  set e := (VectorD1p.realSobolevDualEquiv V φ hq hexp).toContinuousLinearMap
  refine ⟨‖e‖, e.opNorm_nonneg, fun {ρ} hρ A F ↦ ?_⟩
  calc ‖(covariantLaplacianRealizedEquiv φ hρ hq hexp A).symm F‖
      ≤ covariantSobolevConst ρ A ^ 2 * ‖covariantLaplacian ρ A
          ((covariantLaplacianRealizedEquiv φ hρ hq hexp A).symm F)‖ :=
        norm_le_mul_norm_covariantLaplacian hρ hq hexp A _
    _ = covariantSobolevConst ρ A ^ 2 * ‖e F‖ := by
        rw [covariantLaplacian_covariantLaplacianRealizedEquiv_symm_apply,
          ContinuousLinearEquiv.coe_coe]
    _ ≤ covariantSobolevConst ρ A ^ 2 * (‖e‖ * ‖F‖) := by
        gcongr
        exact e.le_opNorm F
    _ = ‖e‖ * covariantSobolevConst ρ A ^ 2 * ‖F‖ := by ring

end TauCeti
