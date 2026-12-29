/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Analysis.Sobolev.VectorD1p.CovariantDeriv
import TauCeti.Analysis.InnerProductSpace.Renorming
import TauCeti.Analysis.InnerProductSpace.Variational.Forcing
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Variational.QuadraticEnergy
import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt

/-!
# The covariant Laplacian on the homogeneous Sobolev space

Let `D_A B = ∇B + ρ(A, B)` be the covariant derivative (`ContinuousLinearMap.covariantDerivL`)
for a potential `A ∈ Lʳ` and a bounded bilinear map `ρ : U → V → V`. On
`X = {B ∈ L^q : ∇B ∈ L²}`, where `1/r + 1/q = 1/2`, this file defines the **covariant Laplacian**
`Δ_A = D^ℓ D_ℓ` as the bounded map from `X` to its dual

`(Δ_A B)(B') = -∫ ⟪D_A B, D_A B'⟫`,

where linear maps are paired by the Hilbert–Schmidt inner product, `⟪S, T⟫ = ∑_j ⟪S e_j, T e_j⟫`.

If `q` is the Sobolev conjugate of `2` and every `ρ u` is skew, then the energy `∫ |D_A B|²` is
coercive on `X` for potentials of any size, by the covariant diamagnetic inequality
(`TauCeti.norm_le_mul_norm_covariantDerivL`). Hence `Δ_A` is an isomorphism from `X` onto its dual,
by the Lax–Milgram theorem, and `B` solves `Δ_A B = F` exactly when it minimises
`∫ ½ |D_A B|² + F(B)`. For `A = 0` it is the Laplacian in the sense of distributions.

The norm of `X` is not given by an inner product. The Lax–Milgram theorem is therefore used in the
form for a coercive form on a Banach space (`TauCeti.CoerciveHermitianForm.dualForcing`).

## Main declarations

* `ContinuousLinearMap.covariantEnergyForm`: the symmetric form `(B, B') ↦ ∫ ⟪D_A B, D_A B'⟫`,
  coercive by `TauCeti.isCoercive_covariantEnergyForm`.
* `ContinuousLinearMap.covariantLaplacian`: the covariant Laplacian `Δ_A`, with
  `ContinuousLinearMap.covariantLaplacian_apply_apply` and its symmetry
  `ContinuousLinearMap.covariantLaplacian_comm`.
* `ContinuousLinearMap.covariantLaplacian_compVectorD1pL`: covariance under constant linear
  isometries.
* `ContinuousLinearMap.covariantLaplacian_zero_apply_ofTestFunctionₗ`: `Δ_0 B` is the distribution
  `φ ↦ ∫ ⟪B, Δφ⟫`.
* `TauCeti.covariantLaplacianEquiv`: **`Δ_A` is an isomorphism**, with the bound
  `TauCeti.norm_le_mul_norm_covariantLaplacian`. Its inverse solves `Δ_A B = F`
  (`TauCeti.covariantLaplacian_covariantLaplacianEquiv_symm_apply`).
* `ContinuousLinearMap.isMinOn_covariantEnergy_iff`: the variational characterisation of the
  solution.
* `TauCeti.covariantLaplacian_eq_iff_forall_testFunction`: the equation `Δ_A B = F` may be tested
  on `C_c^∞(E; V)`.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436 (2022),
  [arXiv:1709.08599](https://arxiv.org/abs/1709.08599), Section 4.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Module TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] [ENNReal.HolderTriple r q 2]

/-! ### The energy form and the covariant Laplacian -/

section Definition

variable [IsFiniteMeasureOnCompacts μ]

/-- The **energy form** `(B, B') ↦ ∫ ⟪D_A B, D_A B'⟫` of the covariant derivative on
`{B ∈ L^q : ∇B ∈ L²}`, where linear maps are paired by the Hilbert–Schmidt inner product. -/
def _root_.ContinuousLinearMap.covariantEnergyForm (ρ : U →L[ℝ] V →L[ℝ] V)
    (A : Lp (E →L[ℝ] U) r μ) :
    VectorD1p μ ⊤ V q 2 →L[ℝ] VectorD1p μ ⊤ V q 2 →L[ℝ] ℝ :=
  ((hilbertSchmidtInnerSL (W := E) (V := V)).lpPairing μ 2 2).bilinearComp
    (covariantDerivL ρ A) (covariantDerivL ρ A)

/-- The **covariant Laplacian** `Δ_A = D^ℓ D_ℓ`, as a map from `{B ∈ L^q : ∇B ∈ L²}` to its dual:
`(Δ_A B)(B') = -∫ ⟪D_A B, D_A B'⟫`. -/
def _root_.ContinuousLinearMap.covariantLaplacian (ρ : U →L[ℝ] V →L[ℝ] V)
    (A : Lp (E →L[ℝ] U) r μ) :
    VectorD1p μ ⊤ V q 2 →L[ℝ] StrongDual ℝ (VectorD1p μ ⊤ V q 2) :=
  -covariantEnergyForm ρ A

variable (ρ : U →L[ℝ] V →L[ℝ] V) (A : Lp (E →L[ℝ] U) r μ) (B B' : VectorD1p μ ⊤ V q 2)

/-- The energy form is `∫ ⟪D_A B, D_A B'⟫`. -/
theorem _root_.ContinuousLinearMap.covariantEnergyForm_apply_apply :
    covariantEnergyForm ρ A B B' =
      ∫ x, (covariantDerivL ρ A B x).hilbertSchmidtInner (covariantDerivL ρ A B' x) ∂μ := by
  simp only [covariantEnergyForm, bilinearComp_apply, lpPairing_eq_integral,
    hilbertSchmidtInnerSL_apply, hilbertSchmidtInnerL_apply]

/-- On the diagonal, the energy form is `∫ |D_A B|²`, with pointwise Hilbert–Schmidt norms. -/
theorem _root_.ContinuousLinearMap.covariantEnergyForm_apply_self :
    covariantEnergyForm ρ A B B = ∫ x, (covariantDerivL ρ A B x).hilbertSchmidtNorm ^ 2 ∂μ := by
  simp only [covariantEnergyForm_apply_apply, hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]

/-- The energy form is symmetric. -/
theorem _root_.ContinuousLinearMap.covariantEnergyForm_comm :
    covariantEnergyForm ρ A B B' = covariantEnergyForm ρ A B' B := by
  rw [covariantEnergyForm_apply_apply, covariantEnergyForm_apply_apply]
  exact integral_congr_ae (.of_forall fun x ↦ hilbertSchmidtInner_comm _ _)

/-- The energy form is nonnegative on the diagonal. -/
theorem _root_.ContinuousLinearMap.covariantEnergyForm_self_nonneg :
    0 ≤ covariantEnergyForm ρ A B B := by
  rw [covariantEnergyForm_apply_self]
  positivity

/-- The energy bounds the `L²` norm of the covariant derivative, taken with the operator norm at
each point: `‖D_A B‖² ≤ ∫ |D_A B|²`. -/
theorem _root_.ContinuousLinearMap.norm_covariantDerivL_sq_le_covariantEnergyForm :
    ‖covariantDerivL ρ A B‖ ^ 2 ≤ covariantEnergyForm ρ A B B := by
  rw [covariantEnergyForm_apply_self]
  exact Lp.norm_sq_le_integral_sq_hilbertSchmidtNorm _

/-- The covariant Laplacian is minus the energy form. -/
theorem _root_.ContinuousLinearMap.covariantLaplacian_apply_eq_neg :
    covariantLaplacian ρ A B B' = -covariantEnergyForm ρ A B B' := by
  rw [covariantLaplacian, neg_apply, neg_apply]

/-- **The covariant Laplacian in weak form**: `(Δ_A B)(B') = -∫ ⟪D_A B, D_A B'⟫`. -/
theorem _root_.ContinuousLinearMap.covariantLaplacian_apply_apply :
    covariantLaplacian ρ A B B' =
      -∫ x, (covariantDerivL ρ A B x).hilbertSchmidtInner (covariantDerivL ρ A B' x) ∂μ := by
  rw [covariantLaplacian_apply_eq_neg, covariantEnergyForm_apply_apply]

/-- The covariant Laplacian is symmetric. -/
theorem _root_.ContinuousLinearMap.covariantLaplacian_comm :
    covariantLaplacian ρ A B B' = covariantLaplacian ρ A B' B := by
  rw [covariantLaplacian_apply_eq_neg, covariantLaplacian_apply_eq_neg, covariantEnergyForm_comm]

/-- **Covariance of the covariant Laplacian under constant linear isometries.** If
`L (ρ u v) = ρ' (M u) (L v)` for a linear isometry `L`, then
`(Δ_{M A} (L B))(L B') = (Δ_A B)(B')`. -/
theorem _root_.ContinuousLinearMap.covariantLaplacian_compVectorD1pL {U' V' : Type*}
    [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup V']
    [InnerProductSpace ℝ V'] [CompleteSpace V']
    {ρ' : U' →L[ℝ] V' →L[ℝ] V'} {M : U →L[ℝ] U'} (L : V →ₗᵢ[ℝ] V')
    (hL : ∀ u v, L (ρ u v) = ρ' (M u) (L v)) :
    covariantLaplacian ρ' ((compL ℝ E U U' M).compLp A)
        (L.toContinuousLinearMap.compVectorD1pL μ ⊤ q 2 B)
        (L.toContinuousLinearMap.compVectorD1pL μ ⊤ q 2 B') =
      covariantLaplacian ρ A B B' := by
  have hL' (u : U) (v : V) :
      L.toContinuousLinearMap (ρ u v) = ρ' (M u) (L.toContinuousLinearMap v) := by
    simpa only [LinearIsometry.coe_toContinuousLinearMap] using hL u v
  rw [covariantLaplacian_apply_apply, covariantLaplacian_apply_apply,
    covariantDerivL_compVectorD1pL ρ A B hL', covariantDerivL_compVectorD1pL ρ A B' hL']
  refine congrArg Neg.neg (integral_congr_ae ?_)
  filter_upwards [(compL ℝ E V V' L.toContinuousLinearMap).coeFn_compLp (covariantDerivL ρ A B),
    (compL ℝ E V V' L.toContinuousLinearMap).coeFn_compLp (covariantDerivL ρ A B')] with x h h'
  rw [h, h', compL_apply, compL_apply, hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ E),
    hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ E)]
  simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap, L.inner_map_map]

end Definition

section Haar

variable [μ.IsAddHaarMeasure]

/-- **For `A = 0` the covariant Laplacian is the Laplacian**: `Δ_0 B` is the distribution
`φ ↦ ∫ ⟪B, Δφ⟫` on test functions. -/
theorem _root_.ContinuousLinearMap.covariantLaplacian_zero_apply_ofTestFunctionₗ
    [FiniteDimensional ℝ V] (ρ : U →L[ℝ] V →L[ℝ] V) (B : VectorD1p μ ⊤ V q 2)
    (φ : 𝓓((⊤ : Opens E), V)) :
    covariantLaplacian ρ (0 : Lp (E →L[ℝ] U) r μ) B (VectorD1p.ofTestFunctionₗ μ ⊤ V q 2 φ) =
      ∫ x, ⟪VectorD1p.valueTopL μ V q 2 B x,
        LineDeriv.laplacianCLM ℝ E 𝓓((⊤ : Opens E), V) φ x⟫_ℝ ∂μ := by
  have h : ∫ x, (VectorD1p.weakFDerivTopL μ V q 2 B x).hilbertSchmidtInner
      (TestFunction.ambientToLp ℝ 2 μ (TestFunction.fderivCLM ℝ ⊤ ⊤ φ) x) ∂μ =
        ∫ x, (VectorD1p.weakFDerivTopL μ V q 2 B x).hilbertSchmidtInner
          (fderiv ℝ (φ : E → V) x) ∂μ :=
    integral_congr_ae ((TestFunction.coeFn_ambientToLp_fderivCLM (p := 2) (ν := μ) (k := ⊤)
      le_top φ).mono fun x hx ↦ by simp only [hx])
  rw [covariantLaplacian_apply_apply, covariantDerivL_zero,
    VectorD1p.weakFDerivTopL_ofTestFunctionₗ, h, (VectorD1p.hasWeakFDerivOn_top
      B).integral_hilbertSchmidtInner_fderiv_eq_neg_integral_inner_laplacianCLM φ, neg_neg]

/-- **The equation `Δ_A B = F` may be tested on `C_c^∞(E; V)`**, since the test functions are dense
in `{B ∈ L^q : ∇B ∈ L²}`. -/
theorem covariantLaplacian_eq_iff_forall_testFunction [FiniteDimensional ℝ V] (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (ρ : U →L[ℝ] V →L[ℝ] V)
    (A : Lp (E →L[ℝ] U) r μ) (B : VectorD1p μ ⊤ V q 2)
    (F : StrongDual ℝ (VectorD1p μ ⊤ V q 2)) :
    covariantLaplacian ρ A B = F ↔ ∀ φ : 𝓓((⊤ : Opens E), V),
      covariantLaplacian ρ A B (VectorD1p.ofTestFunctionₗ μ ⊤ V q 2 φ) =
        F (VectorD1p.ofTestFunctionₗ μ ⊤ V q 2 φ) := by
  refine ⟨fun h φ ↦ by rw [h], fun h ↦ DFunLike.coe_injective ?_⟩
  exact (VectorD1p.denseRange_ofTestFunctionₗ hq hexp).equalizer
    (covariantLaplacian ρ A B).continuous F.continuous (funext h)

/-! ### The isomorphism -/

variable {ρ : U →L[ℝ] V →L[ℝ] V}

/-- The constant `K = C + 1 + ‖ρ‖ ‖A‖_r C` in the bound `‖B‖ ≤ K ‖D_A B‖_{L²}`
(`TauCeti.norm_le_mul_norm_covariantDerivL`), where `C` is the constant of the Sobolev inequality
for real functions on `E` with gradient in `L²`. -/
def _root_.ContinuousLinearMap.covariantSobolevConst (ρ : U →L[ℝ] V →L[ℝ] V)
    (A : Lp (E →L[ℝ] U) r μ) : ℝ :=
  SNormLESNormFDerivOfEqConst ℝ μ (2 : ℝ≥0∞).toReal + 1 +
    ‖ρ‖ * ‖A‖ * SNormLESNormFDerivOfEqConst ℝ μ (2 : ℝ≥0∞).toReal

omit [CompleteSpace V] [Fact (1 ≤ r)] in
/-- The value of `ContinuousLinearMap.covariantSobolevConst`. -/
theorem _root_.ContinuousLinearMap.covariantSobolevConst_def (ρ : U →L[ℝ] V →L[ℝ] V)
    (A : Lp (E →L[ℝ] U) r μ) :
    covariantSobolevConst ρ A = SNormLESNormFDerivOfEqConst ℝ μ (2 : ℝ≥0∞).toReal + 1 +
      ‖ρ‖ * ‖A‖ * SNormLESNormFDerivOfEqConst ℝ μ (2 : ℝ≥0∞).toReal := (rfl)

omit [CompleteSpace V] [Fact (1 ≤ r)] in
/-- The constant `ContinuousLinearMap.covariantSobolevConst` is positive. -/
theorem _root_.ContinuousLinearMap.covariantSobolevConst_pos (ρ : U →L[ℝ] V →L[ℝ] V)
    (A : Lp (E →L[ℝ] U) r μ) :
    0 < covariantSobolevConst ρ A := by
  rw [covariantSobolevConst_def]
  -- `r` may be less than `1` here, so `Lp` need not be a normed group.
  have hA : 0 ≤ ‖A‖ := ENNReal.toReal_nonneg.trans_eq (Lp.norm_def A).symm
  positivity

/-- **Coercivity of the covariant energy**: `‖B‖² ≤ K² ∫ |D_A B|²`, for potentials of any size. -/
theorem norm_sq_le_mul_covariantEnergyForm (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (A : Lp (E →L[ℝ] U) r μ)
    (B : VectorD1p μ ⊤ V q 2) :
    ‖B‖ ^ 2 ≤ covariantSobolevConst ρ A ^ 2 * covariantEnergyForm ρ A B B := by
  have h : ‖B‖ ≤ covariantSobolevConst ρ A * ‖covariantDerivL ρ A B‖ := by
    rw [covariantSobolevConst_def]
    exact norm_le_mul_norm_covariantDerivL hρ hq hexp A B
  calc ‖B‖ ^ 2 ≤ (covariantSobolevConst ρ A * ‖covariantDerivL ρ A B‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg B) h 2
    _ = covariantSobolevConst ρ A ^ 2 * ‖covariantDerivL ρ A B‖ ^ 2 := mul_pow _ _ _
    _ ≤ covariantSobolevConst ρ A ^ 2 * covariantEnergyForm ρ A B B :=
        mul_le_mul_of_nonneg_left (norm_covariantDerivL_sq_le_covariantEnergyForm ρ A B)
          (sq_nonneg _)

/-- **The covariant energy form is coercive**, for potentials of any size. -/
theorem isCoercive_covariantEnergyForm (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (A : Lp (E →L[ℝ] U) r μ) :
    IsCoercive (covariantEnergyForm ρ A :
      VectorD1p μ ⊤ V q 2 →L[ℝ] VectorD1p μ ⊤ V q 2 →L[ℝ] ℝ) := by
  have hK : 0 < covariantSobolevConst ρ A ^ 2 := pow_pos (covariantSobolevConst_pos ρ A) 2
  refine ⟨(covariantSobolevConst ρ A ^ 2)⁻¹, inv_pos.2 hK, fun B ↦ ?_⟩
  rw [mul_assoc, ← sq, inv_mul_le_iff₀ hK]
  exact norm_sq_le_mul_covariantEnergyForm hρ hq hexp A B

/-- The equation `Δ_A B = F` is the weak equation of the covariant energy form for the functional
`-F`, so its only solution is the one given by the Lax–Milgram theorem. -/
private theorem covariantLaplacian_eq_iff_eq_dualForcing {A : Lp (E →L[ℝ] U) r μ}
    (hc : IsCoercive (covariantEnergyForm ρ A :
      VectorD1p μ ⊤ V q 2 →L[ℝ] VectorD1p μ ⊤ V q 2 →L[ℝ] ℝ))
    {B : VectorD1p μ ⊤ V q 2} {F : StrongDual ℝ (VectorD1p μ ⊤ V q 2)} :
    covariantLaplacian ρ A B = F ↔ B = hc.coerciveHermitianForm.dualForcing (-F) := by
  rw [CoerciveHermitianForm.eq_dualForcing_iff, ContinuousLinearMap.ext_iff]
  refine forall_congr' fun B' ↦ ?_
  -- The energy form is symmetric, so it is its own symmetric part.
  rw [hc.coerciveHermitianForm_form_apply, covariantEnergyForm_comm ρ A B', add_self_div_two,
    covariantLaplacian_apply_eq_neg, neg_apply, neg_eq_iff_eq_neg]

/-- **The bound for the covariant Laplace equation**: `‖B‖ ≤ K² ‖Δ_A B‖`, where the norm of `Δ_A B`
is that of the dual of `{B ∈ L^q : ∇B ∈ L²}` and `K` is linear in `‖A‖_r`
(`ContinuousLinearMap.covariantSobolevConst_def`). -/
theorem norm_le_mul_norm_covariantLaplacian (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (A : Lp (E →L[ℝ] U) r μ)
    (B : VectorD1p μ ⊤ V q 2) :
    ‖B‖ ≤ covariantSobolevConst ρ A ^ 2 * ‖covariantLaplacian ρ A B‖ := by
  have hK : 0 < covariantSobolevConst ρ A ^ 2 := pow_pos (covariantSobolevConst_pos ρ A) 2
  have hc := isCoercive_covariantEnergyForm hρ hq hexp A
  have h := hc.coerciveHermitianForm.norm_dualForcing_le (inv_pos.2 hK) (fun B' ↦ by
    rw [RCLike.re_to_real, hc.coerciveHermitianForm_form_apply, add_self_div_two,
      inv_mul_le_iff₀ hK]
    exact norm_sq_le_mul_covariantEnergyForm hρ hq hexp A B') (-covariantLaplacian ρ A B)
  rwa [← (covariantLaplacian_eq_iff_eq_dualForcing hc).1 rfl, inv_inv, norm_neg] at h

/-- **Uniqueness**: the covariant Laplacian is injective. -/
theorem covariantLaplacian_injective (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (A : Lp (E →L[ℝ] U) r μ) :
    Function.Injective
      (covariantLaplacian ρ A : VectorD1p μ ⊤ V q 2 → StrongDual ℝ (VectorD1p μ ⊤ V q 2)) := by
  have hc := isCoercive_covariantEnergyForm hρ hq hexp A
  intro B B' h
  rw [(covariantLaplacian_eq_iff_eq_dualForcing hc).1 h,
    ← (covariantLaplacian_eq_iff_eq_dualForcing hc).1 rfl]

/-- **Existence**: for every bounded functional `F` on `{B ∈ L^q : ∇B ∈ L²}` the equation
`Δ_A B = F` has a solution, by the Lax–Milgram theorem for the covariant energy. -/
theorem covariantLaplacian_surjective (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (A : Lp (E →L[ℝ] U) r μ) :
    Function.Surjective
      (covariantLaplacian ρ A : VectorD1p μ ⊤ V q 2 → StrongDual ℝ (VectorD1p μ ⊤ V q 2)) :=
  fun _ ↦ ⟨_, (covariantLaplacian_eq_iff_eq_dualForcing
    (isCoercive_covariantEnergyForm hρ hq hexp A)).2 rfl⟩

/-- **The covariant Laplacian is an isomorphism** from `{B ∈ L^q : ∇B ∈ L²}` onto its dual, for the
Sobolev conjugate `q` of `2`, a potential `A ∈ Lʳ` of any size and a bilinear map `ρ` with every
`ρ u` skew. -/
def covariantLaplacianEquiv (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (A : Lp (E →L[ℝ] U) r μ) :
    VectorD1p μ ⊤ V q 2 ≃L[ℝ] StrongDual ℝ (VectorD1p μ ⊤ V q 2) :=
  ContinuousLinearEquiv.ofBijective (covariantLaplacian ρ A)
    (LinearMap.ker_eq_bot.2 (covariantLaplacian_injective hρ hq hexp A))
    (LinearMap.range_eq_top.2 (covariantLaplacian_surjective hρ hq hexp A))

/-- The isomorphism `TauCeti.covariantLaplacianEquiv` applies the covariant Laplacian. -/
@[simp]
theorem covariantLaplacianEquiv_apply (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (A : Lp (E →L[ℝ] U) r μ)
    (B : VectorD1p μ ⊤ V q 2) :
    covariantLaplacianEquiv hρ hq hexp A B = covariantLaplacian ρ A B := (rfl)

/-- The inverse of `TauCeti.covariantLaplacianEquiv` solves the covariant Laplace equation:
`B = (covariantLaplacianEquiv hρ hq hexp A).symm F` satisfies `Δ_A B = F`. -/
@[simp]
theorem covariantLaplacian_covariantLaplacianEquiv_symm_apply (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0)
    (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (A : Lp (E →L[ℝ] U) r μ)
    (F : StrongDual ℝ (VectorD1p μ ⊤ V q 2)) :
    covariantLaplacian ρ A ((covariantLaplacianEquiv hρ hq hexp A).symm F) = F := by
  rw [← covariantLaplacianEquiv_apply hρ hq hexp, ContinuousLinearEquiv.apply_symm_apply]

/-- The inverse of `TauCeti.covariantLaplacianEquiv` recovers `B` from `Δ_A B`. -/
@[simp]
theorem covariantLaplacianEquiv_symm_covariantLaplacian_apply (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0)
    (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (A : Lp (E →L[ℝ] U) r μ)
    (B : VectorD1p μ ⊤ V q 2) :
    (covariantLaplacianEquiv hρ hq hexp A).symm (covariantLaplacian ρ A B) = B := by
  rw [← covariantLaplacianEquiv_apply hρ hq hexp, ContinuousLinearEquiv.symm_apply_apply]

/-- The solution `B` of `Δ_A B = F` satisfies `‖B‖ ≤ K² ‖F‖`. -/
theorem norm_covariantLaplacianEquiv_symm_apply_le (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (A : Lp (E →L[ℝ] U) r μ)
    (F : StrongDual ℝ (VectorD1p μ ⊤ V q 2)) :
    ‖(covariantLaplacianEquiv hρ hq hexp A).symm F‖ ≤
      covariantSobolevConst ρ A ^ 2 * ‖F‖ := by
  have h := norm_le_mul_norm_covariantLaplacian hρ hq hexp A
    ((covariantLaplacianEquiv hρ hq hexp A).symm F)
  rwa [covariantLaplacian_covariantLaplacianEquiv_symm_apply] at h

end Haar

/-- **The variational characterisation of the covariant Laplace equation**: `B` minimises
`∫ ½ |D_A B|² + F(B)` exactly when `Δ_A B = F`. The sign is that of `Δ_A = D^ℓ D_ℓ`. -/
theorem _root_.ContinuousLinearMap.isMinOn_covariantEnergy_iff [IsFiniteMeasureOnCompacts μ]
    (ρ : U →L[ℝ] V →L[ℝ] V) (A : Lp (E →L[ℝ] U) r μ)
    (F : StrongDual ℝ (VectorD1p μ ⊤ V q 2))
    (B : VectorD1p μ ⊤ V q 2) :
    IsMinOn (fun B ↦ (∫ x, (covariantDerivL ρ A B x).hilbertSchmidtNorm ^ 2 ∂μ) / 2 + F B)
      Set.univ B ↔ covariantLaplacian ρ A B = F := by
  have h := (covariantEnergyForm ρ A).isMinOn_iff_forall_apply_eq
    (.id ℝ (VectorD1p μ ⊤ V q 2)) (covariantEnergyForm_comm ρ A)
    (fun B ↦ covariantEnergyForm_self_nonneg ρ A B) 0 (-F) B
  simp only [zero_add, ContinuousLinearMap.id_apply, neg_apply, sub_neg_eq_add,
    covariantEnergyForm_apply_self] at h
  rw [h, ContinuousLinearMap.ext_iff]
  refine forall_congr' fun B' ↦ ?_
  rw [covariantLaplacian_apply_eq_neg, neg_eq_iff_eq_neg]

end TauCeti
