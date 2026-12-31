/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.StructureGroup.Basic
public import TauCeti.Analysis.Sobolev.VectorD1p.CovariantLaplacian.Basic
public import TauCeti.Data.ENNReal.Holder
public import TauCeti.Data.ENNReal.Inv
public import TauCeti.Topology.Algebra.Lie.Bracket

/-!
# The covariant Laplacian of a connection on a four-dimensional Euclidean space

Let `S` be a compact matrix structure group with Lie algebra `𝔤`, and let `E` be a Euclidean space
of dimension four. The homogeneous Sobolev space `\dot H^1(E; W) = {u ∈ L⁴ : ∇u ∈ L²}`, with norm
`‖u‖_{L⁴} + ‖∇u‖_{L²}`, is `TauCeti.VectorD1p μ ⊤ W 4 2`. For a connection
`A ∈ \dot H^1(E; E →L[ℝ] 𝔤)` this file specialises `ContinuousLinearMap.covariantDerivL` and
`ContinuousLinearMap.covariantLaplacian` to the Lie bracket, with `D_j B = ∂_j B + [A_j, B]` and
`Δ_A = D^ℓ D_ℓ`, and proves:

* `D_A` is bounded from `\dot H^1(E; 𝔤)` to `L²`;
* the covariant diamagnetic inequality `|∇|B|| ≤ |D_A B|`;
* `‖B‖_{\dot H^1} ≤ C (1 + ‖A‖_{\dot H^1}) ‖D_A B‖_{L²}`, where `C` depends only on `S`, `E`
  and `μ`;
* `Δ_A` is an isomorphism from `\dot H^1(E; 𝔤)` onto its dual, and
  `‖B‖_{\dot H^1} ≤ (C (1 + ‖A‖_{\dot H^1}))² ‖Δ_A B‖`.

The connection need not be small. The inner product of `𝔤` is invariant under `Ad`, so `[X, ·]` is
skew, and this is the only property of the bracket that the bounds use.

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.covariantDerivL`,
  `TauCeti.CompactMatrixStructureGroup.covariantLaplacian`: `D_A` and `Δ_A`.
* `TauCeti.CompactMatrixStructureGroup.exists_norm_le_mul_norm_covariantDerivL`: the bound of `B` by
  `D_A B`.
* `TauCeti.CompactMatrixStructureGroup.covariantLaplacianEquiv`: `Δ_A` is an isomorphism.
* `TauCeti.CompactMatrixStructureGroup.exists_norm_le_mul_norm_covariantLaplacian`: the bound of `B`
  by `Δ_A B`.
* `TauCeti.CompactMatrixStructureGroup.covariantLaplacian_Ad`: covariance under constant gauge
  transformations.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436 (2022),
  [arXiv:1709.08599](https://arxiv.org/abs/1709.08599), Section 4.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Module TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal

namespace TauCeti.CompactMatrixStructureGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)

/-- The bracket as a continuous bilinear map is skew: `⟪[X, Y], Y⟫ = 0`. -/
theorem inner_lieL_self (X Y : S.NormedLieAlgebra) :
    ⟪lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra X Y, Y⟫_ℝ = 0 := by
  rw [lieL_apply, inner_lie_self_right]

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}

section Definition

variable [IsFiniteMeasureOnCompacts μ]

/-- The **covariant derivative** `D_A B = ∇B + [A, B]` of a connection
`A ∈ {A ∈ L⁴ : ∇A ∈ L²}`, as a bounded map from `{B ∈ L⁴ : ∇B ∈ L²}` to `L²`. In coordinates
`D_j B = ∂_j B + [A_j, B]`. -/
def covariantDerivL (A : VectorD1p μ ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2) :
    VectorD1p μ ⊤ S.NormedLieAlgebra 4 2 →L[ℝ] Lp (E →L[ℝ] S.NormedLieAlgebra) 2 μ :=
  ContinuousLinearMap.covariantDerivL (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra)
    (VectorD1p.valueTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2 A)

/-- The **covariant Laplacian** `Δ_A = D^ℓ D_ℓ` of a connection `A ∈ {A ∈ L⁴ : ∇A ∈ L²}`, as a
bounded map from `{B ∈ L⁴ : ∇B ∈ L²}` to its dual. -/
def covariantLaplacian (A : VectorD1p μ ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2) :
    VectorD1p μ ⊤ S.NormedLieAlgebra 4 2 →L[ℝ]
      StrongDual ℝ (VectorD1p μ ⊤ S.NormedLieAlgebra 4 2) :=
  ContinuousLinearMap.covariantLaplacian (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra)
    (VectorD1p.valueTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2 A)

variable (A : VectorD1p μ ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2)
  (B B' : VectorD1p μ ⊤ S.NormedLieAlgebra 4 2)

/-- The covariant derivative of a connection is `ContinuousLinearMap.covariantDerivL` for the Lie
bracket. -/
theorem covariantDerivL_def :
    S.covariantDerivL A =
      ContinuousLinearMap.covariantDerivL (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra)
        (VectorD1p.valueTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2 A) := (rfl)

/-- The covariant Laplacian of a connection is `ContinuousLinearMap.covariantLaplacian` for the Lie
bracket. -/
theorem covariantLaplacian_def :
    S.covariantLaplacian A =
      ContinuousLinearMap.covariantLaplacian (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra)
        (VectorD1p.valueTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2 A) := (rfl)

/-- **The formula for the covariant derivative**: at almost every `x`,
`(D_A B)(x) e = (∇B)(x) e + [A x e, B x]` for every direction `e`. -/
theorem ae_covariantDerivL_apply :
    ∀ᵐ x ∂μ, ∀ e, S.covariantDerivL A B x e =
      VectorD1p.weakFDerivTopL μ S.NormedLieAlgebra 4 2 B x e +
        ⁅VectorD1p.valueTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2 A x e,
          VectorD1p.valueTopL μ S.NormedLieAlgebra 4 2 B x⁆ := by
  rw [covariantDerivL_def]
  filter_upwards [ContinuousLinearMap.ae_covariantDerivL_apply
    (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra)
    (VectorD1p.valueTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2 A) B] with x hx e
  rw [hx e, lieL_apply]

/-- **The covariant derivative is bounded** from `\dot H^1` to `L²`:
`‖D_A B‖_{L²} ≤ (1 + c ‖A‖) ‖B‖`, where `c` is the norm of the Lie bracket. -/
theorem norm_covariantDerivL_apply_le :
    ‖S.covariantDerivL A B‖ ≤
      (1 + ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖ * ‖A‖) * ‖B‖ := by
  rw [covariantDerivL_def]
  refine (ContinuousLinearMap.norm_covariantDerivL_apply_le _ _ B).trans ?_
  gcongr
  rw [VectorD1p.norm_valueTopL]
  exact VectorD1p.norm_valueL_le A

/-- **The covariant Laplacian in weak form**: `(Δ_A B)(B') = -∫ ⟪D_A B, D_A B'⟫`. -/
theorem covariantLaplacian_apply_apply :
    S.covariantLaplacian A B B' =
      -∫ x, (S.covariantDerivL A B x).hilbertSchmidtInner (S.covariantDerivL A B' x) ∂μ := by
  rw [covariantLaplacian_def, covariantDerivL_def]
  exact ContinuousLinearMap.covariantLaplacian_apply_apply _ _ B B'

/-- **Covariance under constant gauge transformations**:
`D_{Ad(g) A} (Ad(g) B) = Ad(g) (D_A B)`. -/
theorem covariantDerivL_Ad (g : S.group) :
    S.covariantDerivL
        ((compL ℝ E S.NormedLieAlgebra S.NormedLieAlgebra
          (S.Ad g).toLinearIsometry.toContinuousLinearMap).compVectorD1pL μ ⊤ 4 2 A)
        ((S.Ad g).toLinearIsometry.toContinuousLinearMap.compVectorD1pL μ ⊤ 4 2 B) =
      (compL ℝ E S.NormedLieAlgebra S.NormedLieAlgebra
        (S.Ad g).toLinearIsometry.toContinuousLinearMap).compLp (S.covariantDerivL A B) := by
  rw [covariantDerivL_def, covariantDerivL_def, valueTopL_compVectorD1pL]
  exact ContinuousLinearMap.covariantDerivL_compVectorD1pL _ _ B fun X Y ↦ by
    rw [lieL_apply, lieL_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, S.Ad_lie]

/-- **Covariance of the covariant Laplacian under constant gauge transformations**:
`(Δ_{Ad(g) A} (Ad(g) B))(Ad(g) B') = (Δ_A B)(B')`. -/
theorem covariantLaplacian_Ad (g : S.group) :
    S.covariantLaplacian
        ((compL ℝ E S.NormedLieAlgebra S.NormedLieAlgebra
          (S.Ad g).toLinearIsometry.toContinuousLinearMap).compVectorD1pL μ ⊤ 4 2 A)
        ((S.Ad g).toLinearIsometry.toContinuousLinearMap.compVectorD1pL μ ⊤ 4 2 B)
        ((S.Ad g).toLinearIsometry.toContinuousLinearMap.compVectorD1pL μ ⊤ 4 2 B') =
      S.covariantLaplacian A B B' := by
  rw [covariantLaplacian_def, covariantLaplacian_def, valueTopL_compVectorD1pL]
  exact ContinuousLinearMap.covariantLaplacian_compVectorD1pL _ _ B B'
    (S.Ad g).toLinearIsometry fun X Y ↦ by
    rw [lieL_apply, lieL_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, S.Ad_lie]

end Definition

variable [μ.IsAddHaarMeasure]

/-- **The covariant diamagnetic inequality** `|∇|B|| ≤ |D_A B|` for `B ∈ \dot H^1(E; 𝔤)`: the
function `|B|` is an element `w` of `\dot H^1(E; ℝ)`, and `‖∇w(x)‖ ≤ ‖(D_A B)(x)‖` at almost
every `x`. -/
theorem exists_valueTopL_ae_eq_norm_and_norm_weakFDerivTopL_le_norm_covariantDerivL
    (A : VectorD1p μ ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2)
    (B : VectorD1p μ ⊤ S.NormedLieAlgebra 4 2) :
    ∃ w : VectorD1p μ ⊤ ℝ 4 2,
      (∀ᵐ x ∂μ, VectorD1p.valueTopL μ ℝ 4 2 w x =
        ‖VectorD1p.valueTopL μ S.NormedLieAlgebra 4 2 B x‖) ∧
        ∀ᵐ x ∂μ, ‖VectorD1p.weakFDerivTopL μ ℝ 4 2 w x‖ ≤ ‖S.covariantDerivL A B x‖ := by
  rw [covariantDerivL_def]
  exact TauCeti.exists_valueTopL_ae_eq_norm_and_norm_weakFDerivTopL_le_norm_covariantDerivL
    S.inner_lieL_self _ B

/-- **For `A = 0` the covariant Laplacian is the Laplacian**: `Δ_0 B` is the distribution
`φ ↦ ∫ ⟪B, Δφ⟫` on test functions. -/
theorem covariantLaplacian_zero_apply_ofTestFunctionₗ (B : VectorD1p μ ⊤ S.NormedLieAlgebra 4 2)
    (φ : 𝓓((⊤ : Opens E), S.NormedLieAlgebra)) :
    S.covariantLaplacian (0 : VectorD1p μ ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2) B
        (VectorD1p.ofTestFunctionₗ μ ⊤ S.NormedLieAlgebra 4 2 φ) =
      ∫ x, ⟪VectorD1p.valueTopL μ S.NormedLieAlgebra 4 2 B x,
        LineDeriv.laplacianCLM ℝ E 𝓓((⊤ : Opens E), S.NormedLieAlgebra) φ x⟫_ℝ ∂μ := by
  rw [covariantLaplacian_def, map_zero]
  exact ContinuousLinearMap.covariantLaplacian_zero_apply_ofTestFunctionₗ _ B φ

/-! ### Dimension four -/

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- In dimension four, `4` is the Sobolev conjugate of `2`. -/
private theorem inv_four_add_inv_finrank (hE : finrank ℝ E = 4) :
    (4 : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹ := by
  rw [hE, Nat.cast_ofNat, ENNReal.inv_four_add_inv_four]

variable (μ) in
/-- The constant `ContinuousLinearMap.covariantSobolevConst` of the Lie bracket and a connection `A`
is at most `C (1 + ‖A‖)`, where `C` depends only on the structure group, the space and the
measure. -/
theorem exists_covariantSobolevConst_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : VectorD1p μ ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2,
      covariantSobolevConst (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra)
        (VectorD1p.valueTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2 A) ≤ C * (1 + ‖A‖) := by
  set c : ℝ := ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖
  set K : ℝ := ((SNormLESNormFDerivOfEqConst ℝ μ (2 : ℝ≥0∞).toReal : ℝ≥0) : ℝ)
  refine ⟨K + 1 + c * K, by positivity, fun A ↦ ?_⟩
  have hA : ‖VectorD1p.valueTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2 A‖ ≤ ‖A‖ := by
    rw [VectorD1p.norm_valueTopL]
    exact VectorD1p.norm_valueL_le A
  rw [covariantSobolevConst_def]
  calc K + 1 + c * ‖VectorD1p.valueTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2 A‖ * K
      ≤ K + 1 + c * ‖A‖ * K := by gcongr
    _ ≤ K + 1 + c * ‖A‖ * K + (c * K + (K + 1) * ‖A‖) :=
        le_add_of_nonneg_right (by positivity)
    _ = (K + 1 + c * K) * (1 + ‖A‖) := by ring

variable (μ) in
/-- **The bound by the covariant derivative in dimension four.** There is a constant `C`, depending
only on the structure group, the space and the measure, with
`‖B‖_{\dot H^1} ≤ C (1 + ‖A‖_{\dot H^1}) ‖D_A B‖_{L²}` for all `A` and `B`. The norm of `\dot H^1`
is `‖B‖_{L⁴} + ‖∇B‖_{L²}`. -/
theorem exists_norm_le_mul_norm_covariantDerivL (hE : finrank ℝ E = 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : VectorD1p μ ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2)
      (B : VectorD1p μ ⊤ S.NormedLieAlgebra 4 2),
      ‖B‖ ≤ C * (1 + ‖A‖) * ‖S.covariantDerivL A B‖ := by
  obtain ⟨C, hC, h⟩ := S.exists_covariantSobolevConst_le μ
  refine ⟨C, hC, fun A B ↦ ?_⟩
  have hB := norm_le_mul_norm_covariantDerivL S.inner_lieL_self ENNReal.ofNat_ne_top
    (inv_four_add_inv_finrank hE) (VectorD1p.valueTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2 A) B
  rw [← covariantSobolevConst_def, ← covariantDerivL_def] at hB
  exact hB.trans (mul_le_mul_of_nonneg_right (h A) (norm_nonneg _))

/-- **The covariant Laplacian is an isomorphism** from `\dot H^1(E; 𝔤)` onto its dual, for every
connection `A ∈ \dot H^1(E; E →L[ℝ] 𝔤)` on a four-dimensional Euclidean space `E`. -/
def covariantLaplacianEquiv (hE : finrank ℝ E = 4)
    (A : VectorD1p μ ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2) :
    VectorD1p μ ⊤ S.NormedLieAlgebra 4 2 ≃L[ℝ]
      StrongDual ℝ (VectorD1p μ ⊤ S.NormedLieAlgebra 4 2) :=
  TauCeti.covariantLaplacianEquiv S.inner_lieL_self ENNReal.ofNat_ne_top
    (inv_four_add_inv_finrank hE) (VectorD1p.valueTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2 A)

/-- The isomorphism `covariantLaplacianEquiv` applies the covariant Laplacian. -/
@[simp]
theorem covariantLaplacianEquiv_apply (hE : finrank ℝ E = 4)
    (A : VectorD1p μ ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2)
    (B : VectorD1p μ ⊤ S.NormedLieAlgebra 4 2) :
    S.covariantLaplacianEquiv hE A B = S.covariantLaplacian A B := by
  rw [covariantLaplacianEquiv, TauCeti.covariantLaplacianEquiv_apply, covariantLaplacian_def]

/-- The inverse of `covariantLaplacianEquiv` solves the covariant Laplace equation:
`B = (S.covariantLaplacianEquiv hE A).symm F` satisfies `Δ_A B = F`. -/
@[simp]
theorem covariantLaplacian_covariantLaplacianEquiv_symm_apply (hE : finrank ℝ E = 4)
    (A : VectorD1p μ ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2)
    (F : StrongDual ℝ (VectorD1p μ ⊤ S.NormedLieAlgebra 4 2)) :
    S.covariantLaplacian A ((S.covariantLaplacianEquiv hE A).symm F) = F := by
  rw [← S.covariantLaplacianEquiv_apply hE, ContinuousLinearEquiv.apply_symm_apply]

/-- The inverse of `covariantLaplacianEquiv` recovers `B` from `Δ_A B`. -/
@[simp]
theorem covariantLaplacianEquiv_symm_covariantLaplacian_apply (hE : finrank ℝ E = 4)
    (A : VectorD1p μ ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2)
    (B : VectorD1p μ ⊤ S.NormedLieAlgebra 4 2) :
    (S.covariantLaplacianEquiv hE A).symm (S.covariantLaplacian A B) = B := by
  rw [← S.covariantLaplacianEquiv_apply hE, ContinuousLinearEquiv.symm_apply_apply]

variable (μ) in
/-- **The bound by the covariant Laplacian in dimension four.** There is a constant `C`, depending
only on the structure group, the space and the measure, with
`‖B‖_{\dot H^1} ≤ (C (1 + ‖A‖_{\dot H^1}))² ‖Δ_A B‖` for all `A` and `B`, where the norm of `Δ_A B`
is that of the dual of `\dot H^1(E; 𝔤)`. -/
theorem exists_norm_le_mul_norm_covariantLaplacian (hE : finrank ℝ E = 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : VectorD1p μ ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2)
      (B : VectorD1p μ ⊤ S.NormedLieAlgebra 4 2),
      ‖B‖ ≤ (C * (1 + ‖A‖)) ^ 2 * ‖S.covariantLaplacian A B‖ := by
  obtain ⟨C, hC, h⟩ := S.exists_covariantSobolevConst_le μ
  refine ⟨C, hC, fun A B ↦ ?_⟩
  have hB := norm_le_mul_norm_covariantLaplacian S.inner_lieL_self ENNReal.ofNat_ne_top
    (inv_four_add_inv_finrank hE) (VectorD1p.valueTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2 A) B
  rw [← covariantLaplacian_def] at hB
  exact hB.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (covariantSobolevConst_pos _ _).le (h A) 2) (norm_nonneg _))

/-- **The variational characterisation**: `B` minimises `∫ ½ |D_A B|² + F(B)` exactly when
`Δ_A B = F`. -/
theorem isMinOn_covariantEnergy_iff (A : VectorD1p μ ⊤ (E →L[ℝ] S.NormedLieAlgebra) 4 2)
    (F : StrongDual ℝ (VectorD1p μ ⊤ S.NormedLieAlgebra 4 2))
    (B : VectorD1p μ ⊤ S.NormedLieAlgebra 4 2) :
    IsMinOn (fun B ↦ (∫ x, (S.covariantDerivL A B x).hilbertSchmidtNorm ^ 2 ∂μ) / 2 + F B)
      Set.univ B ↔ S.covariantLaplacian A B = F := by
  rw [covariantDerivL_def, covariantLaplacian_def]
  exact ContinuousLinearMap.isMinOn_covariantEnergy_iff _ _ F B

end TauCeti.CompactMatrixStructureGroup
