/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.CovariantLaplacian.Basic
public import TauCeti.Analysis.Sobolev.VectorD1p.CovariantLaplacian.Realized

/-!
# The covariant Laplace equation of a connection with right-hand side in `\dot H^{-1}`

Let `S` be a compact matrix structure group with Lie algebra `𝔤`, let `E` be a Euclidean space of
dimension four, and let `A ∈ \dot H^1(E; E →L[ℝ] 𝔤)` be a connection of any size. The space
`\dot H^{-1}(E; 𝔤)` consists of the `𝔤`-valued distributions `F` with `|D|^{-1} F ∈ L²`, normed by
`‖|D|^{-1} F‖_{L²}`: the real elements of `\dot W^{-1,2}(E; 𝔤_ℂ)`
(`TauCeti.HomogeneousSobolevSpace.realSubmodule`). For every `F ∈ \dot H^{-1}(E; 𝔤)` there is
exactly one `B ∈ \dot H^1(E; 𝔤)` with

`Δ_A B = D^ℓ D_ℓ B = F`

in the sense of distributions, and `‖B‖_{\dot H^1} ≤ C (1 + ‖A‖_{\dot H^1})² ‖F‖_{\dot H^{-1}}`,
with `C` depending only on `S`, `E` and the bump function that defines the Littlewood–Paley blocks
(`TauCeti.CompactMatrixStructureGroup.exists_forall_exists_norm_le_and_covariantLaplacian_eq_iff`).

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.covariantLaplacianRealizedEquiv`: `Δ_A` as an isomorphism
  from `\dot H^1(E; 𝔤)` onto `\dot H^{-1}(E; 𝔤)`, with
  `TauCeti.CompactMatrixStructureGroup.covariantLaplacianRealizedEquiv_eq_iff`.
* `TauCeti.CompactMatrixStructureGroup.covariantLaplacianRealizedEquiv_zero_eq_iff_laplacian`: for
  `A = 0` the equation is the Poisson equation `Δ B = F`.
* `TauCeti.CompactMatrixStructureGroup.exists_forall_exists_norm_le_and_covariantLaplacian_eq_iff`:
  existence, uniqueness and the bound for the solution.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436 (2022),
  [arXiv:1709.08599](https://arxiv.org/abs/1709.08599), Section 4.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Module TemperedDistribution TopologicalSpace WithLp
open scoped Distributions ENNReal InnerProductSpace Laplacian SchwartzMap

namespace TauCeti.CompactMatrixStructureGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {φ : ContDiffBump (0 : E)}

variable (φ) in
/-- **The covariant Laplacian as an isomorphism** from `\dot H^1(E; 𝔤)` onto `\dot H^{-1}(E; 𝔤)`,
for every connection `A ∈ \dot H^1(E; E →L[ℝ] 𝔤)` on a four-dimensional Euclidean space `E`. -/
def covariantLaplacianRealizedEquiv (hE : finrank ℝ E = 4)
    (A : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2) :
    VectorD1p (volume : Measure E) ⊤ S.NormedLieAlgebra 4 2 ≃L[ℝ]
      HomogeneousSobolevSpace.realSubmodule S.NormedLieAlgebra φ (-1) 2 :=
  TauCeti.covariantLaplacianRealizedEquiv φ S.inner_lieL_self_right ENNReal.ofNat_ne_top
    (by rw [hE, Nat.cast_ofNat, ENNReal.inv_four_add_inv_four])
    (VectorD1p.valueTopL volume (E →L[ℝ] S.NormedLieAlgebra) 4 2 A)

/-- The equation `Δ_A B = F` in `\dot H^{-1}(E; 𝔤)` is the weak equation in the dual of
`\dot H^1(E; 𝔤)` for the functional of `F`. -/
theorem covariantLaplacianRealizedEquiv_eq_iff (hE : finrank ℝ E = 4)
    (A : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2)
    (B : VectorD1p (volume : Measure E) ⊤ S.NormedLieAlgebra 4 2)
    (F : HomogeneousSobolevSpace.realSubmodule S.NormedLieAlgebra φ (-1) 2) :
    S.covariantLaplacianRealizedEquiv φ hE A B = F ↔
      S.covariantLaplacian A B = VectorD1p.realSobolevDualEquiv S.NormedLieAlgebra φ (q := 4)
        ENNReal.ofNat_ne_top (by rw [hE, Nat.cast_ofNat, ENNReal.inv_four_add_inv_four]) F := by
  rw [covariantLaplacianRealizedEquiv, TauCeti.covariantLaplacianRealizedEquiv_eq_iff,
    covariantLaplacian_def]

/-- The functional of `S.covariantLaplacianRealizedEquiv φ hE A B` is `Δ_A B`, as an element of the
dual of `\dot H^1(E; 𝔤)`. -/
@[simp]
theorem realSobolevDualEquiv_covariantLaplacianRealizedEquiv_apply (hE : finrank ℝ E = 4)
    (A : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2)
    (B : VectorD1p (volume : Measure E) ⊤ S.NormedLieAlgebra 4 2) :
    VectorD1p.realSobolevDualEquiv S.NormedLieAlgebra φ (q := 4) ENNReal.ofNat_ne_top
        (by rw [hE, Nat.cast_ofNat, ENNReal.inv_four_add_inv_four])
        (S.covariantLaplacianRealizedEquiv φ hE A B) = S.covariantLaplacian A B :=
  ((S.covariantLaplacianRealizedEquiv_eq_iff hE A B _).1 rfl).symm

/-- The inverse of `covariantLaplacianRealizedEquiv` solves the covariant Laplace equation
`Δ_A B = F`. -/
@[simp]
theorem covariantLaplacian_covariantLaplacianRealizedEquiv_symm_apply (hE : finrank ℝ E = 4)
    (A : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2)
    (F : HomogeneousSobolevSpace.realSubmodule S.NormedLieAlgebra φ (-1) 2) :
    S.covariantLaplacian A ((S.covariantLaplacianRealizedEquiv φ hE A).symm F) =
      VectorD1p.realSobolevDualEquiv S.NormedLieAlgebra φ (q := 4) ENNReal.ofNat_ne_top
        (by rw [hE, Nat.cast_ofNat, ENNReal.inv_four_add_inv_four]) F :=
  (S.covariantLaplacianRealizedEquiv_eq_iff hE A _ F).1
    (ContinuousLinearEquiv.apply_symm_apply _ F)

/-- **The equation `Δ_A B = F` in the sense of distributions**: it holds exactly when
`-∫ ⟪D_A B, D_A (ψ • X)⟫ = ⟪X, F ψ⟫` for every real test function `ψ` and every `X ∈ 𝔤`. -/
theorem covariantLaplacianRealizedEquiv_eq_iff_forall_testFunction (hE : finrank ℝ E = 4)
    (A : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2)
    (B : VectorD1p (volume : Measure E) ⊤ S.NormedLieAlgebra 4 2)
    (F : HomogeneousSobolevSpace.realSubmodule S.NormedLieAlgebra φ (-1) 2) :
    S.covariantLaplacianRealizedEquiv φ hE A B = F ↔
      ∀ (ψ : 𝓓((⊤ : Opens E), ℝ)) (X : S.NormedLieAlgebra),
        S.covariantLaplacian A B (VectorD1p.ofTestFunctionₗ volume ⊤ S.NormedLieAlgebra 4 2
          (TestFunction.postcompCLM (.toSpanSingleton ℝ X) ψ)) =
            ⟪X, complexificationReCLM S.NormedLieAlgebra (toDistribution ⊤
              F.val.toDistr ψ)⟫_ℝ := by
  rw [covariantLaplacianRealizedEquiv_eq_iff, covariantLaplacian_def]
  exact covariantLaplacian_eq_realSobolevDualEquiv_iff_forall_testFunction _ _ _ _ B F

/-- **For `A = 0` the covariant Laplace equation is the Poisson equation** `Δ B = F` of tempered
distributions. -/
theorem covariantLaplacianRealizedEquiv_zero_eq_iff_laplacian (hE : finrank ℝ E = 4)
    (B : VectorD1p (volume : Measure E) ⊤ S.NormedLieAlgebra 4 2)
    (F : HomogeneousSobolevSpace.realSubmodule S.NormedLieAlgebra φ (-1) 2) :
    S.covariantLaplacianRealizedEquiv φ hE 0 B = F ↔
      Δ ((complexificationOfRealₗᵢ S.NormedLieAlgebra).toContinuousLinearMap.compLp
        (VectorD1p.valueTopL volume S.NormedLieAlgebra 4 2 B) :
          𝓢'(E, WithLp 2 (Complexification S.NormedLieAlgebra))) =
        F.val.toDistr := by
  rw [covariantLaplacianRealizedEquiv_eq_iff, covariantLaplacian_def, map_zero,
    covariantLaplacian_zero_eq_realSobolevDualEquiv_iff_laplacian,
    VectorD1p.toDistr_toRealSubmodule]

variable (φ) in
/-- **The covariant Laplace equation in dimension four.** For every connection
`A ∈ \dot H^1(E; E →L[ℝ] 𝔤)` and every `F ∈ \dot H^{-1}(E; 𝔤)` there is exactly one
`B ∈ \dot H^1(E; 𝔤)` with `Δ_A B = F` in the sense of distributions, and
`‖B‖_{\dot H^1} ≤ C (1 + ‖A‖_{\dot H^1})² ‖F‖_{\dot H^{-1}}`, where `C` does not depend on `A`
and `F`. -/
theorem exists_forall_exists_norm_le_and_covariantLaplacian_eq_iff (hE : finrank ℝ E = 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2)
      (F : HomogeneousSobolevSpace.realSubmodule S.NormedLieAlgebra φ (-1) 2),
      ∃ B : VectorD1p (volume : Measure E) ⊤ S.NormedLieAlgebra 4 2,
        ‖B‖ ≤ C * (1 + ‖A‖) ^ 2 * ‖F‖ ∧
        ∀ B' : VectorD1p (volume : Measure E) ⊤ S.NormedLieAlgebra 4 2,
          (∀ (ψ : 𝓓((⊤ : Opens E), ℝ)) (X : S.NormedLieAlgebra),
            S.covariantLaplacian A B' (VectorD1p.ofTestFunctionₗ volume ⊤ S.NormedLieAlgebra 4 2
              (TestFunction.postcompCLM (.toSpanSingleton ℝ X) ψ)) =
                ⟪X, complexificationReCLM S.NormedLieAlgebra (toDistribution ⊤
                  F.val.toDistr ψ)⟫_ℝ) ↔ B' = B := by
  obtain ⟨C, _, hC⟩ := S.exists_covariantSobolevConst_le (volume : Measure E)
  obtain ⟨D, hD, h⟩ := exists_norm_covariantLaplacianRealizedEquiv_symm_apply_le φ
    S.NormedLieAlgebra S.NormedLieAlgebra 4 (q := 4) ENNReal.ofNat_ne_top
    (by rw [hE, Nat.cast_ofNat, ENNReal.inv_four_add_inv_four])
  refine ⟨D * C ^ 2, by positivity, fun A F ↦
    ⟨(S.covariantLaplacianRealizedEquiv φ hE A).symm F, ?_, fun B' ↦ ?_⟩⟩
  · calc _ ≤ D * covariantSobolevConst (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra)
          (VectorD1p.valueTopL volume (E →L[ℝ] S.NormedLieAlgebra) 4 2 A) ^ 2 * ‖F‖ :=
          h S.inner_lieL_self_right _ F
      _ ≤ D * (C * (1 + ‖A‖)) ^ 2 * ‖F‖ := by
          gcongr
          exacts [(covariantSobolevConst_pos _ _).le, hC A]
      _ = D * C ^ 2 * (1 + ‖A‖) ^ 2 * ‖F‖ := by ring
  · rw [← covariantLaplacianRealizedEquiv_eq_iff_forall_testFunction,
      ContinuousLinearEquiv.eq_symm_apply]

end TauCeti.CompactMatrixStructureGroup
