/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.PolynomialCyclicScalarization.Core
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet
public import TauCeti.Analysis.ODE.Complex.System
public import TauCeti.Analysis.Calculus.IteratedDeriv.Wronskian
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.ODE.Complex.OrdinaryPoint

/-!
# Local solution spaces for polynomial cyclic scalarization

This file completes the local scalarization extension described in
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, accepted in
TauCetiRoadmap PR #5007. The frozen accepted-files packet has SHA256
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`.

It constructs the linear equivalence between the local solution space
`matrixODESolutionSpace B V` of the system and the solution space of the bundled scalar equation
`scalarEquation B ℓ hV hB hℓ hdet`, proves the initial-jet statement, and derives the Wronskian,
normalized-derivative, and changing-weight Serre-basis consequences from the cyclic construction
in the imported core module. On a positive disc both solution spaces have dimension `d + 1`
(`LinearEquation.finrank_solutionSpace_of_eq_eball`; see the example after
`localSolutionLinearEquiv`).
-/

@[expose] public noncomputable section

open Complex Finset Matrix UpperHalfPlane
open scoped BigOperators ContDiff ENNReal Manifold ModularForm Topology

namespace TauCeti.PolynomialCyclicScalarization

/-- On an open domain, the zero extension of a local system solution solves the system. -/
theorem hasDerivAt_extend_of_mem_matrixODESolutionSpace {d : ℕ}
    {B : ℂ → Matrix (Fin d) (Fin d) ℂ} {V : Set ℂ} (hV : IsOpen V)
    (X : matrixODESolutionSpace B V) {z : ℂ} (hz : z ∈ V) :
    HasDerivAt (Function.extend Subtype.val X.val 0)
      (B z *ᵥ Function.extend Subtype.val X.val 0 z) z := by
  obtain ⟨Y, hY, hd⟩ := mem_matrixODESolutionSpace_iff.mp X.property
  have heq : Function.extend Subtype.val X.val 0 =ᶠ[𝓝 z] Y := by
    filter_upwards [hV.mem_nhds hz] with w hw
    exact (Subtype.val_injective.extend_apply X.val 0 ⟨w, hw⟩).trans (hY ⟨w, hw⟩).symm
  rw [heq.eq_of_nhds]
  exact (hd z hz).congr_of_eventuallyEq heq

/-- Scalarization of the zero extension, as a complex-linear map from local system solutions to
local solutions of `scalarEquation`. -/
def scalarizationLinearMap {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1)) {V : Set ℂ}
    (hV : IsOpen V) (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun z ↦ ℓ z i) V)
    (hdet : ∀ z ∈ V, (cyclicMatrix B ℓ z).det ≠ 0) :
    matrixODESolutionSpace B V →ₗ[ℂ] (scalarEquation B ℓ hV hB hℓ hdet).solutionSpace where
  toFun X := (scalarize_isSolution B ℓ hV hB hℓ hdet
    fun _ hz ↦ hasDerivAt_extend_of_mem_matrixODESolutionSpace hV X hz).toSolutionSpace
  map_add' X Y := by
    refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun z ↦ ?_))
    simp [scalarize, dotProduct_add]
  map_smul' c X := by
    refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun z ↦ ?_))
    simp [scalarize, dotProduct_smul]

/-- The scalarization map evaluates to the scalarization of the system solution. -/
theorem scalarizationLinearMap_apply {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1)) {V : Set ℂ}
    (hV : IsOpen V) (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun z ↦ ℓ z i) V)
    (hdet : ∀ z ∈ V, (cyclicMatrix B ℓ z).det ≠ 0) (X : matrixODESolutionSpace B V) (z : V) :
    (scalarizationLinearMap B ℓ hV hB hℓ hdet X).val.val z = ℓ z ⬝ᵥ X.val z := by
  simp [scalarizationLinearMap, scalarize]

/-- Exact complex-linear equivalence between local system solutions and local solutions of the
scalar equation: scalarization of the zero extension, inverted by reconstruction from the
scalar jet. -/
def localSolutionLinearEquiv {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1)) {V : Set ℂ}
    (hV : IsOpen V) (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun z ↦ ℓ z i) V)
    (hdet : ∀ z ∈ V, (cyclicMatrix B ℓ z).det ≠ 0) :
    matrixODESolutionSpace B V ≃ₗ[ℂ] (scalarEquation B ℓ hV hB hℓ hdet).solutionSpace where
  toLinearMap := scalarizationLinearMap B ℓ hV hB hℓ hdet
  invFun f := matrixODESolutionSpace.of B V (reconstruct B ℓ (HolomorphicFunctions.extend f.val))
    fun _ hz ↦ reconstruct_hasDerivAt B ℓ hV hB hℓ hdet
      (((scalarEquation B ℓ hV hB hℓ hdet).mem_solutionSpace f.val).mp f.property) hz
  left_inv X := by
    have hX : ∀ z ∈ V, HasDerivAt (Function.extend Subtype.val X.val 0)
        (B z *ᵥ Function.extend Subtype.val X.val 0 z) z :=
      fun _ hz ↦ hasDerivAt_extend_of_mem_matrixODESolutionSpace hV X hz
    refine Subtype.ext (funext fun z ↦ ?_)
    rw [matrixODESolutionSpace.of_apply]
    change reconstruct B ℓ (HolomorphicFunctions.extend
      (scalarize_isSolution B ℓ hV hB hℓ hdet hX).toSolutionSpace.val) z = X.val z
    rw [reconstruct_congr B ℓ ((scalarize_isSolution B ℓ hV hB hℓ hdet
        hX).eqOn_extend_toSolutionSpace.eventuallyEq_of_mem (hV.mem_nhds z.property)),
      reconstruct_scalarize_on B ℓ _ V hV hB hℓ hX z z.property (hdet z z.property)]
    exact Subtype.val_injective.extend_apply X.val 0 z
  right_inv f := by
    refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun z ↦ ?_))
    change (scalarizationLinearMap B ℓ hV hB hℓ hdet _).val.val z = _
    rw [scalarizationLinearMap_apply, matrixODESolutionSpace.of_apply]
    exact (scalarize_reconstruct B ℓ _ z (hdet z z.property) d.succ_pos).trans
      (HolomorphicFunctions.extend_apply _ z)

/- On a positive disc, the system and the scalar equation both have dimension `d + 1`. -/
example {d : ℕ} (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1))
    (z₀ : ℂ) (r : ℝ≥0∞) (hr : 0 < r)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) (Metric.eball z₀ r))
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun z ↦ ℓ z i) (Metric.eball z₀ r))
    (hdet : ∀ z ∈ Metric.eball z₀ r, (cyclicMatrix B ℓ z).det ≠ 0) :
    Module.finrank ℂ (scalarEquation B ℓ Metric.isOpen_eball hB hℓ hdet).solutionSpace = d + 1 ∧
      Module.finrank ℂ (matrixODESolutionSpace B (Metric.eball z₀ r)) = d + 1 := by
  have h := LinearEquation.finrank_solutionSpace_of_eq_eball
    (scalarEquation B ℓ Metric.isOpen_eball hB hℓ hdet) hr rfl
  exact ⟨h, (localSolutionLinearEquiv B ℓ Metric.isOpen_eball hB hℓ hdet).finrank_eq.trans h⟩

/-- At the normalization center, scalar initial jets are exactly the vector coordinates; all
hypotheses are local to the prescribed open domain. -/
theorem scalarize_initialJet_on {d : ℕ} (U : Set ℂ) (hU : IsOpen U)
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (z₀ : ℂ) (hz₀ : z₀ ∈ U)
    (X : ℂ → Fin d → ℂ) (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) U)
    (hX : ∀ z ∈ U, HasDerivAt X (B z *ᵥ X z) z) (j : Fin d) :
    iteratedDeriv j
      (scalarize (polynomialCovector (matrixJetAt B z₀) z₀) X) z₀ = X z₀ j := by
  classical
  rw [iteratedDeriv_scalarize_on B _ X U hU hB
    (fun i ↦ (polynomialCovector_contDiff _ z₀ i).contDiffOn) hX j z₀ hz₀]
  change rowIter B (polynomialCovector (matrixJetAt B z₀) z₀) j z₀ ⬝ᵥ X z₀ = X z₀ j
  rw [rowIter_polynomialCovector_at_center B z₀
    (fun p q ↦ (hB p q z₀ hz₀).contDiffAt (hU.mem_nhds hz₀)) j]
  simp only [basisRow, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    simp [hval]
  · simp

/-- The actual derivative matrix of scalarized solution columns is the cyclic gauge times the
original solution matrix. The regularity and system equation are local to the open domain. -/
theorem scalarJetMatrix_eq_cyclicMatrix_mul {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d)
    (Ψ : ℂ → Matrix (Fin d) (Fin d) ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun w ↦ B w i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun w ↦ ℓ w i) V)
    (hΨ : ∀ j, ∀ w ∈ V, HasDerivAt (fun u k ↦ Ψ u k j) (B w *ᵥ fun k ↦ Ψ w k j) w)
    (z : ℂ) (hz : z ∈ V) :
    (fun i j : Fin d ↦ iteratedDeriv i (scalarize ℓ (fun w k ↦ Ψ w k j)) z) =
      cyclicMatrix B ℓ z * Ψ z := by
  ext i j
  rw [iteratedDeriv_scalarize_on B ℓ (fun w k ↦ Ψ w k j) V hV hB hℓ (hΨ j) i z hz]
  rfl

/-- The Wronskian of the actual scalarized solution columns factors as `det C det Ψ`. -/
theorem scalarWronskian_eq_det_mul {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d)
    (Ψ : ℂ → Matrix (Fin d) (Fin d) ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun w ↦ B w i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun w ↦ ℓ w i) V)
    (hΨ : ∀ j, ∀ w ∈ V, HasDerivAt (fun u k ↦ Ψ u k j) (B w *ᵥ fun k ↦ Ψ w k j) w)
    (z : ℂ) (hz : z ∈ V) :
    derivWronskian (fun j ↦ scalarize ℓ (fun w k ↦ Ψ w k j)) z =
      (cyclicMatrix B ℓ z).det * (Ψ z).det := by
  rw [derivWronskian_apply, ← Matrix.det_transpose]
  change Matrix.det (fun i j : Fin d ↦ iteratedDeriv i (scalarize ℓ (fun w k ↦ Ψ w k j)) z) = _
  rw [scalarJetMatrix_eq_cyclicMatrix_mul B ℓ Ψ V hV hB hℓ hΨ z hz, Matrix.det_mul]

/-- Coefficients for converting a normalized equation
`Dᵈy + Σ j, a_j Dʲy = 0` to ordinary derivatives, where `D = (2πi)⁻¹ d/dz`. -/
def ordinaryCoeffFromNormalized (d j : ℕ) (a : ℂ) : ℂ :=
  (2 * Real.pi * I) ^ (d - j) * a

@[simp]
theorem ordinaryCoeffFromNormalized_self (d : ℕ) (a : ℂ) :
    ordinaryCoeffFromNormalized d d a = a := by
  simp [ordinaryCoeffFromNormalized]

/-- Coefficients for converting an ordinary monic equation to normalized derivatives. -/
def normalizedCoeffFromOrdinary (d j : ℕ) (a : ℂ) : ℂ :=
  ((2 * Real.pi * I)⁻¹) ^ (d - j) * a

/-- Converting normalized coefficients to ordinary derivatives and back is exact. -/
@[simp]
theorem normalizedCoeffFromOrdinary_ordinaryCoeffFromNormalized (d j : ℕ) (a : ℂ) :
    normalizedCoeffFromOrdinary d j (ordinaryCoeffFromNormalized d j a) = a := by
  have hq := Complex.two_pi_I_ne_zero
  simp only [normalizedCoeffFromOrdinary, ordinaryCoeffFromNormalized]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_mul]

/-- Converting ordinary coefficients to normalized derivatives and back is exact. -/
@[simp]
theorem ordinaryCoeffFromNormalized_normalizedCoeffFromOrdinary (d j : ℕ) (a : ℂ) :
    ordinaryCoeffFromNormalized d j (normalizedCoeffFromOrdinary d j a) = a := by
  have hq := Complex.two_pi_I_ne_zero
  simp only [normalizedCoeffFromOrdinary, ordinaryCoeffFromNormalized]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_mul]

/-! ### Normalized derivatives and the changing-weight Serre basis -/

/-- On the upper half-plane, the normalized iterates of `y` are the scaled ordinary iterated
derivatives of `y`. Only the germ of `y` at `z` matters. -/
theorem iterate_normalizedDerivOfComplex_apply_coe (y : ℂ → ℂ) (n : ℕ) (z : UpperHalfPlane) :
    (Derivative.normalizedDerivOfComplex^[n] (fun w ↦ y w)) z =
      ((2 * Real.pi * I)⁻¹) ^ n * iteratedDeriv n y z := by
  rw [TauCeti.iterate_normalizedDerivOfComplex_apply]
  congr 1
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, coe_mk]

/-- The actual monic normalized equation is equivalent, in both directions, to the ordinary
monic equation with converted coefficients. -/
theorem normalized_monic_equation_iff_ordinary (y : ℂ → ℂ) (d : ℕ)
    (a : Fin d → ℂ) (z : UpperHalfPlane) :
    ((Derivative.normalizedDerivOfComplex^[d] (fun w ↦ y w)) z +
      ∑ j, a j * (Derivative.normalizedDerivOfComplex^[j] (fun w ↦ y w)) z = 0) ↔
    (iteratedDeriv d y z +
      ∑ j : Fin d, ordinaryCoeffFromNormalized d j (a j) * iteratedDeriv j y z = 0) := by
  have hq := Complex.two_pi_I_ne_zero
  have heq : (2 * Real.pi * I) ^ d *
      ((Derivative.normalizedDerivOfComplex^[d] (fun w ↦ y w)) z +
        ∑ j, a j * (Derivative.normalizedDerivOfComplex^[j] (fun w ↦ y w)) z) =
      iteratedDeriv d y z +
        ∑ j : Fin d, ordinaryCoeffFromNormalized d j (a j) * iteratedDeriv j y z := by
    simp_rw [iterate_normalizedDerivOfComplex_apply_coe]
    rw [mul_add, mul_sum]
    congr 1
    · rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_mul]
    · apply Finset.sum_congr rfl
      intro j _
      rw [ordinaryCoeffFromNormalized, pow_sub₀ _ hq (by omega), ← inv_pow]
      ring
  rw [← heq, mul_eq_zero]
  simp only [pow_ne_zero _ hq, false_or]

/-- The actual local scalarization equation also holds in normalized derivatives, with the
inverse coefficient conversion. -/
theorem scalarize_satisfies_normalized_equation_on {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1))
    (X : ℂ → Fin (d + 1) → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun w ↦ B w i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun w ↦ ℓ w i) V)
    (hX : ∀ w ∈ V, HasDerivAt X (B w *ᵥ X w) w)
    (z : UpperHalfPlane) (hz : (z : ℂ) ∈ V) (hdet : (cyclicMatrix B ℓ z).det ≠ 0) :
    (Derivative.normalizedDerivOfComplex^[d + 1] (fun w ↦ scalarize ℓ X w)) z +
      ∑ j : Fin (d + 1), normalizedCoeffFromOrdinary (d + 1) j (scalarEquationCoeff B ℓ z j) *
        (Derivative.normalizedDerivOfComplex^[j] (fun w ↦ scalarize ℓ X w)) z = 0 := by
  apply (normalized_monic_equation_iff_ordinary (scalarize ℓ X) (d + 1)
    (fun j ↦ normalizedCoeffFromOrdinary (d + 1) j (scalarEquationCoeff B ℓ z j)) z).mpr
  simp only [ordinaryCoeffFromNormalized_normalizedCoeffFromOrdinary]
  exact scalarize_satisfies_equation_on B ℓ X V hV hB hℓ hX z hz hdet

/-- Unique coefficients in the changing-weight Serre basis `serreIter k i`, obtained from
coefficients in the normalized-derivative basis through the unit triangular jet coordinate change
`normalizedCovariantJetMatrix`. Both vectors include the monic coefficient in degree `d`. -/
def serreCoeffFromNormalized (k : ℤ) (d : ℕ)
    (a : UpperHalfPlane → Fin (d + 1) → ℂ) (z : UpperHalfPlane) : Fin (d + 1) → ℂ :=
  (a z) ᵥ* (normalizedCovariantJetMatrix k (d + 1) z)⁻¹

/-- The converted Serre coefficients reproduce the original normalized coefficients. -/
theorem serreCoeffFromNormalized_vecMul (k : ℤ) (d : ℕ)
    (a : UpperHalfPlane → Fin (d + 1) → ℂ) (z : UpperHalfPlane) :
    (serreCoeffFromNormalized k d a z) ᵥ* normalizedCovariantJetMatrix k (d + 1) z = a z := by
  rw [serreCoeffFromNormalized, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (by rw [normalizedCovariantJetMatrix_det]; exact isUnit_one),
    Matrix.vecMul_one]

/-- The basis change preserves the top coefficient; hence monic normalized equations become
monic equations in the changing-weight Serre basis. -/
@[simp]
theorem serreCoeffFromNormalized_last (k : ℤ) (d : ℕ)
    (a : UpperHalfPlane → Fin (d + 1) → ℂ) (z : UpperHalfPlane) :
    serreCoeffFromNormalized k d a z (Fin.last d) = a z (Fin.last d) := by
  have h := congrFun (serreCoeffFromNormalized_vecMul k d a z) (Fin.last d)
  change (∑ i, serreCoeffFromNormalized k d a z i *
      normalizedCovariantJetMatrix k (d + 1) z i (Fin.last d)) = a z (Fin.last d) at h
  rw [Finset.sum_eq_single (Fin.last d)] at h
  · simpa using h
  · intro i _ hi
    rw [normalizedCovariantJetMatrix_apply_eq_zero_of_lt k (d + 1) z i (Fin.last d)
      (Fin.lt_last_iff_ne_last.mpr hi), mul_zero]
  · simp

/-- The changing-weight Serre-basis conversion is unique. -/
theorem serreCoeffFromNormalized_unique (k : ℤ) (d : ℕ)
    (a : UpperHalfPlane → Fin (d + 1) → ℂ) (z : UpperHalfPlane)
    (b : Fin (d + 1) → ℂ)
    (hb : b ᵥ* normalizedCovariantJetMatrix k (d + 1) z = a z) :
    b = serreCoeffFromNormalized k d a z := by
  rw [serreCoeffFromNormalized, ← hb, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ (by rw [normalizedCovariantJetMatrix_det]; exact isUnit_one),
    Matrix.vecMul_one]

/-- Conversion of coefficients preserves the actual differential expression in the
changing-weight Serre basis. Only the germ of `F` at `z` is used: `F ∘ ofComplex` is analytic at
`z`, which holds for every function holomorphic on a neighbourhood of `z`. -/
theorem serreCoeffFromNormalized_equation {F : UpperHalfPlane → ℂ}
    (k : ℤ) (d : ℕ) (a : UpperHalfPlane → Fin (d + 1) → ℂ) (z : UpperHalfPlane)
    (hF : AnalyticAt ℂ (F ∘ ofComplex) (z : ℂ)) :
    (∑ i, serreCoeffFromNormalized k d a z i * serreIter k i F z) =
      ∑ j, a z j * (Derivative.normalizedDerivOfComplex^[j] F) z := by
  have hjet (i : Fin (d + 1)) : serreIter k i F z =
      (normalizedCovariantJetMatrix k (d + 1) z).mulVec
        (fun j : Fin (d + 1) ↦ (Derivative.normalizedDerivOfComplex^[(j : ℕ)] F) z) i := by
    rw [← normalizedCovariantJetEquiv_apply,
      normalizedCovariantJetEquiv_apply_normalizedJet k (d + 1) F z hF]
  change serreCoeffFromNormalized k d a z ⬝ᵥ (fun i : Fin (d + 1) ↦ serreIter k i F z) =
    a z ⬝ᵥ fun j : Fin (d + 1) ↦ (Derivative.normalizedDerivOfComplex^[(j : ℕ)] F) z
  rw [funext hjet, Matrix.dotProduct_mulVec, serreCoeffFromNormalized_vecMul]

/-- The converted changing-weight Serre equation and normalized equation are equivalent in
both directions at `z`, for any `F` whose germ at `z` is holomorphic. -/
theorem serreCoeffFromNormalized_equation_iff {F : UpperHalfPlane → ℂ}
    (k : ℤ) (d : ℕ) (a : UpperHalfPlane → Fin (d + 1) → ℂ) (z : UpperHalfPlane)
    (hF : AnalyticAt ℂ (F ∘ ofComplex) (z : ℂ)) :
    (∑ i, serreCoeffFromNormalized k d a z i * serreIter k i F z) = 0 ↔
      (∑ j, a z j * (Derivative.normalizedDerivOfComplex^[j] F) z) = 0 := by
  rw [serreCoeffFromNormalized_equation k d a z hF]

/-- The actual local scalarization satisfies the converted changing-weight Serre equation at
every point of the upper half-plane lying in the open domain. The required holomorphy of the
scalarization near `z` is derived from the local hypotheses on `V`. -/
theorem scalarize_satisfies_serre_equation_on {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1))
    (X : ℂ → Fin (d + 1) → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun w ↦ B w i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun w ↦ ℓ w i) V)
    (hX : ∀ w ∈ V, HasDerivAt X (B w *ᵥ X w) w)
    (k : ℤ) (z : UpperHalfPlane) (hz : (z : ℂ) ∈ V)
    (hdet : (cyclicMatrix B ℓ z).det ≠ 0) :
    let a : UpperHalfPlane → Fin (d + 2) → ℂ := fun w ↦ Fin.lastCases 1
      (fun j ↦ normalizedCoeffFromOrdinary (d + 1) j (scalarEquationCoeff B ℓ w j))
    ∑ i, serreCoeffFromNormalized k (d + 1) a z i *
      serreIter k i (fun w ↦ scalarize ℓ X w) z = 0 := by
  dsimp only
  have hdiff : DifferentiableOn ℂ (scalarize ℓ X) V := fun w hw ↦
    (hasDerivAt_scalarize B ℓ X w
      (fun i ↦ ((hℓ i w hw).contDiffAt (hV.mem_nhds hw)).differentiableAt (by simp))
      (hX w hw)).differentiableAt.differentiableWithinAt
  have hF : AnalyticAt ℂ ((fun w : UpperHalfPlane ↦ scalarize ℓ X w) ∘ ofComplex) (z : ℂ) := by
    refine (hdiff.analyticAt (hV.mem_nhds hz)).congr ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, coe_mk]
  rw [serreCoeffFromNormalized_equation k (d + 1) _ z hF, Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, one_mul]
  rw [add_comm]
  exact scalarize_satisfies_normalized_equation_on B ℓ X V hV hB hℓ hX z hz hdet

end TauCeti.PolynomialCyclicScalarization
