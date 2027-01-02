/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ExteriorSystem
public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.Algebra.BigOperators.ZPow
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Analysis.Complex.Taylor.Basic
public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.CuspIndicial
public import Mathlib.Analysis.Analytic.OfScalars

/-!
# Actual exterior-power systems for graded covariant jets

This module connects the exterior algebra to actual changing-weight Serre jets, the graded slash
law of a fundamental jet matrix, and normally convergent cusp expansions of exterior minors.
-/

public noncomputable section

open Finset Matrix
open Set.powersetCard (ofFinEmbEquiv mem_range_ofFinEmbEquiv_symm_iff_mem
  sum_comp_ofFinEmbEquiv_symm prod_comp_ofFinEmbEquiv_symm)
open UpperHalfPlane Real Complex
open TauCeti.ModularCovariantDifferentialEquations (monicSerreOperator monicSerreOperator_apply)
open scoped BigOperators ENNReal Manifold

namespace TauCeti

/-! ### Actual changing-weight Serre jets -/

/-- The subring of holomorphic functions on the upper half-plane.  The normalized derivative is
a derivation on this subring; it is deliberately not asserted to be a derivation on all
functions. -/
@[expose] public def upperHalfPlaneMDiffSubring : Subring (ℍ → ℂ) where
  carrier := {f | MDiff f}
  zero_mem' := mdifferentiable_const
  one_mem' := mdifferentiable_const
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.neg
  mul_mem' hf hg := hf.mul hg

/-- A holomorphic function on the upper half-plane, with its pointwise ring structure. -/
public abbrev UpperHalfPlaneMDiff := upperHalfPlaneMDiffSubring

/-- The additive normalized derivative on holomorphic functions. -/
@[expose] public noncomputable def normalizedDerivMDiffAddHom :
    UpperHalfPlaneMDiff →+ UpperHalfPlaneMDiff where
  toFun f := ⟨Derivative.normalizedDerivOfComplex f,
    Derivative.normalizedDerivOfComplex_mdifferentiable f.property⟩
  map_zero' := by
    apply Subtype.ext
    exact Derivative.normalizedDerivOfComplex_const 0
  map_add' f g := Subtype.ext (Derivative.normalizedDerivOfComplex_add f g f.property g.property)

/-- The normalized derivative, restricted to holomorphic functions. -/
@[expose] public noncomputable def normalizedDerivMDiff :
    Derivation ℤ UpperHalfPlaneMDiff UpperHalfPlaneMDiff where
  toFun := normalizedDerivMDiffAddHom
  map_add' := normalizedDerivMDiffAddHom.map_add
  map_smul' n f := normalizedDerivMDiffAddHom.map_zsmul n f
  map_one_eq_zero' := by
    apply Subtype.ext
    exact Derivative.normalizedDerivOfComplex_const 1
  leibniz' f g := by
    apply Subtype.ext
    change Derivative.normalizedDerivOfComplex ((f : ℍ → ℂ) * (g : ℍ → ℂ)) =
      (f : ℍ → ℂ) * Derivative.normalizedDerivOfComplex g +
        (g : ℍ → ℂ) * Derivative.normalizedDerivOfComplex f
    rw [Derivative.normalizedDerivOfComplex_mul f g f.property g.property]
    ring

/-- The weight-`k` Serre derivative as an operation on holomorphic functions. -/
@[expose] public noncomputable def serreDerivativeMDiff (k : ℂ) (f : UpperHalfPlaneMDiff) :
    UpperHalfPlaneMDiff :=
  ⟨Derivative.serreDerivative k f,
    Derivative.serreDerivative_mdifferentiable k
      (show MDiff (f : ℍ → ℂ) from f.property)⟩

/-- Pointwise formula for the Serre derivative on the holomorphic-function subring. -/
@[simp]
public theorem serreDerivativeMDiff_apply (k : ℂ) (f : UpperHalfPlaneMDiff) (z : ℍ) :
    (serreDerivativeMDiff k f : ℍ → ℂ) z =
      (normalizedDerivMDiff f : ℍ → ℂ) z -
        k * 12⁻¹ * EisensteinSeries.E2 z * (f : ℍ → ℂ) z := by
  change Derivative.serreDerivative k (f : ℍ → ℂ) z =
    Derivative.normalizedDerivOfComplex (f : ℍ → ℂ) z -
      k * 12⁻¹ * EisensteinSeries.E2 z * (f : ℍ → ℂ) z
  exact Derivative.serreDerivative_apply k f z

/-- The changing-weight Serre iterates of each solution, bundled as a matrix of holomorphic
functions. -/
@[expose] public def serreJetMatrix (s : ℕ) (k : ℤ) (y : Fin t → UpperHalfPlaneMDiff) :
    Matrix (Fin s) (Fin t) UpperHalfPlaneMDiff :=
  Matrix.of fun j q ↦ ⟨serreIter k j (y q), mdifferentiable_serreIter (y q).property k j⟩

private theorem serreJetMatrix_companion (k : ℤ)
    (b : Fin s → UpperHalfPlaneMDiff) (y : Fin t → UpperHalfPlaneMDiff)
    (hy : ∀ q, monicSerreOperator s (fun l ↦ (b l : ℍ → ℂ)) (serreIter k · (y q)) = 0)
    (j : Fin s) (q : Fin t) :
    serreDerivativeMDiff (k + 2 * (j.val : ℤ) : ℤ) (serreJetMatrix s k y j q) =
      (covariantCompanionMatrix b * serreJetMatrix s k y) j q := by
  classical
  apply Subtype.ext
  funext z
  -- `serreIter_succ` states the step weight in `ℂ`; the bundled derivative casts it from `ℤ`.
  have hw : (((k + 2 * (j.val : ℤ) : ℤ)) : ℂ) = (k : ℂ) + 2 * (j.val : ℂ) := by push_cast; rfl
  by_cases h : j.val + 1 < s
  · let j' : Fin s := ⟨j.val + 1, h⟩
    have hm : (covariantCompanionMatrix b * serreJetMatrix s k y) j q =
        serreJetMatrix s k y j' q := by
      rw [Matrix.mul_apply]
      simp [covariantCompanionMatrix_of_not_last _ _ _ h, ite_mul, j']
    rw [hm]
    change Derivative.serreDerivative _ (serreIter k j (y q)) z =
      serreIter k (j.val + 1) (y q) z
    rw [hw]
    exact congr_fun (serreIter_succ k j (y q)).symm z
  · have hlast : j.val + 1 = s := by omega
    have hzero := congr_fun (hy q) z
    rw [monicSerreOperator_apply] at hzero
    have hderiv := congr_fun (serreIter_succ k j (y q)).symm z
    rw [hlast] at hderiv
    change Derivative.serreDerivative _ (serreIter k j (y q)) z = _
    rw [hw, hderiv, Matrix.mul_apply]
    simp only [covariantCompanionMatrix, h, ↓reduceDIte, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left (by simpa [serreJetMatrix] using hzero)

/-- A constant holomorphic function, kept inside the honest holomorphic function ring. -/
@[expose] public noncomputable def constantMDiff (c : ℂ) : UpperHalfPlaneMDiff :=
  ⟨fun _ => c, mdifferentiable_const⟩

/-- The holomorphic Eisenstein series `E₂` as an element of the holomorphic function ring. -/
@[expose] public noncomputable def eisensteinE2MDiff : UpperHalfPlaneMDiff :=
  ⟨EisensteinSeries.E2, E2_mdifferentiable⟩

/-- The `E₂` correction converting the weight-`k+2j` Serre derivative of row `j` into the
normalized derivative. -/
@[expose] public noncomputable def serreWeightCorrection
    (k : ℤ) (j : Fin s) : UpperHalfPlaneMDiff :=
  constantMDiff (((k + 2 * (j.val : ℤ) : ℤ) : ℂ) * 12⁻¹) * eisensteinE2MDiff

/-- The normalized-derivative companion matrix of the actual Serre jet. -/
public noncomputable def normalizedSerreJetMatrix (k : ℤ)
    (b : Fin s → UpperHalfPlaneMDiff) : Matrix (Fin s) (Fin s) UpperHalfPlaneMDiff :=
  covariantCompanionMatrix b + diagonal (serreWeightCorrection k)

/-- Conversion between normalized and Serre derivatives inside the holomorphic function ring. -/
public theorem normalizedDerivMDiff_eq_serreDerivativeMDiff
    (w : ℂ) (f : UpperHalfPlaneMDiff) :
    normalizedDerivMDiff f =
      serreDerivativeMDiff w f + constantMDiff (w * 12⁻¹) * eisensteinE2MDiff * f := by
  apply Subtype.ext
  funext z
  change Derivative.normalizedDerivOfComplex (f : ℍ → ℂ) z =
    Derivative.serreDerivative w (f : ℍ → ℂ) z +
      (w * 12⁻¹) * EisensteinSeries.E2 z * (f : ℍ → ℂ) z
  rw [Derivative.serreDerivative_apply]
  ring

/-- The normalized derivative of the actual jet matrix is its companion action with the exact
row-dependent Eisenstein correction. -/
public theorem serreJetMatrix_map_normalizedDeriv (k : ℤ)
    (b : Fin s → UpperHalfPlaneMDiff) (y : Fin t → UpperHalfPlaneMDiff)
    (hy : ∀ q, monicSerreOperator s (fun l ↦ (b l : ℍ → ℂ)) (serreIter k · (y q)) = 0) :
    (serreJetMatrix s k y).map normalizedDerivMDiff =
      normalizedSerreJetMatrix k b * serreJetMatrix s k y := by
  ext j q
  rw [Matrix.map_apply, normalizedDerivMDiff_eq_serreDerivativeMDiff,
    serreJetMatrix_companion k b y hy, normalizedSerreJetMatrix, Matrix.add_mul,
    Matrix.add_apply, Matrix.diagonal_mul]
  simp [serreWeightCorrection, mul_assoc]

/-- The row corrections induce precisely the `E₂` correction for the total exterior
coordinate weight. -/
public theorem exteriorSystemMatrix_serreWeightCorrection (k : ℤ) (s r : ℕ) :
    exteriorSystemMatrix (r := r) (diagonal (serreWeightCorrection (s := s) k)) =
      diagonal (fun I : Set.powersetCard (Fin s) r =>
        constantMDiff (((exteriorCoordinateWeight k I : ℤ) : ℂ) * 12⁻¹) *
          eisensteinE2MDiff) := by
  classical
  rw [exteriorSystemMatrix_diagonal]
  congr 1
  funext I
  apply Subtype.ext
  funext _z
  simp only [serreWeightCorrection, constantMDiff, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, eisensteinE2MDiff, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
    Finset.sum_apply, Pi.mul_apply]
  simp_rw [mul_assoc]
  rw [← Finset.sum_mul, ← sum_comp_ofFinEmbEquiv_symm I]
  have hweight := congrArg (fun w : ℤ => (w : ℂ))
    (exteriorCoordinateWeight_eq_sum_orderEmb k I)
  push_cast at hweight
  rw [hweight]

/-- Every compound minor of actual solutions of a monic Serre equation satisfies the weighted
exterior system. The correction term is the Serre weight of the selected rows. -/
public theorem actualSerreJetMinor_exteriorCovariantSystem
    (k : ℤ) (b : Fin s → UpperHalfPlaneMDiff) (y : Fin t → UpperHalfPlaneMDiff)
    (hy : ∀ q, monicSerreOperator s (fun l ↦ (b l : ℍ → ℂ)) (serreIter k · (y q)) = 0)
    (I : Set.powersetCard (Fin s) r) (J : Set.powersetCard (Fin t) r) :
    serreDerivativeMDiff (exteriorCoordinateWeight k I : ℤ)
        ((serreJetMatrix s k y).compound r I J) =
      (exteriorCovariantJetMatrix b r * (serreJetMatrix s k y).compound r) I J := by
  let P := serreJetMatrix s k y
  let c (S : Set.powersetCard (Fin s) r) :=
    constantMDiff (((exteriorCoordinateWeight k S : ℤ) : ℂ) * 12⁻¹) * eisensteinE2MDiff
  have hA : exteriorSystemMatrix (r := r) (normalizedSerreJetMatrix k b) =
      exteriorCovariantJetMatrix b r + diagonal c := by
    rw [normalizedSerreJetMatrix, exteriorSystemMatrix_add,
      exteriorSystemMatrix_serreWeightCorrection]
    rfl
  have hD : (P.compound r).map normalizedDerivMDiff =
      (exteriorCovariantJetMatrix b r + diagonal c) * P.compound r := by
    rw [map_compound_derivation, serreJetMatrix_map_normalizedDeriv k b y hy,
      ← exteriorSystemMatrix_mul_compound, hA]
  have h := congrArg (fun M : Matrix (Set.powersetCard (Fin s) r) (Set.powersetCard (Fin t) r)
      UpperHalfPlaneMDiff ↦ M I J) hD
  change normalizedDerivMDiff (P.compound r I J) = _ at h
  rw [normalizedDerivMDiff_eq_serreDerivativeMDiff, Matrix.add_mul, Matrix.add_apply,
    Matrix.diagonal_mul] at h
  exact add_right_cancel h

private theorem compound_graded_right_action [Field R]
    (a : R) (ha : a ≠ 0) (k : ℤ) (P Q : Matrix (Fin s) (Fin s) R) :
    (diagonal (fun i : Fin s ↦ a ^ (k + 2 * i.val : ℤ)) * P * Q).compound r =
      diagonal (fun I : Set.powersetCard (Fin s) r ↦ a ^ exteriorCoordinateWeight k I) *
        P.compound r * Q.compound r := by
  rw [Matrix.compound_mul, Matrix.compound_mul, Matrix.compound_diagonal]
  congr 2
  apply congrArg Matrix.diagonal
  funext I
  rw [← prod_comp_ofFinEmbEquiv_symm I, exteriorCoordinateWeight_eq_sum_orderEmb,
    Finset.prod_zpow_eq_zpow_sum_of_isUnit _ ha.isUnit]

/-- A graded transformation law for a square fundamental jet matrix.  Unlike a fixed-weight
vector-valued modular form, every jet row carries its own weight `k + 2i`. -/
public structure GradedFundamentalMatrixSlashLaw {G X : Type*} [Field R]
    (k : ℤ) (factor : G → X → R) (act : G → X → X)
    (rho : G → Matrix (Fin s) (Fin s) R)
    (Psi : Matrix (Fin s) (Fin s) (X → R)) : Prop where
  factor_ne_zero : ∀ g x, factor g x ≠ 0
  law : ∀ g x,
    Psi.map (fun f ↦ f (act g x)) =
      diagonal (fun i : Fin s ↦ factor g x ^ (k + 2 * i.val : ℤ)) *
        Psi.map (fun f ↦ f x) * rho g

/-- The exterior fundamental matrix inherits the exact graded coordinate factors and the
exterior representation. -/
public theorem GradedFundamentalMatrixSlashLaw.exterior
    {G X : Type*} [Field R] (k : ℤ) (factor : G → X → R) (act : G → X → X)
    (rho : G → Matrix (Fin s) (Fin s) R)
    (Psi : Matrix (Fin s) (Fin s) (X → R))
    (hPsi : GradedFundamentalMatrixSlashLaw k factor act rho Psi)
    (r : ℕ) (g : G) (x : X) :
    (Psi.map (fun f ↦ f (act g x))).compound r =
      diagonal (fun I : Set.powersetCard (Fin s) r ↦
        factor g x ^ exteriorCoordinateWeight k I) *
          (Psi.map (fun f ↦ f x)).compound r * (rho g).compound r := by
  rw [hPsi.law g x]
  exact compound_graded_right_action (factor g x) (hPsi.factor_ne_zero g x) k _ _

/-- The minor indexed by `I` and `J` is holomorphic wherever the selected entries are. -/
public theorem differentiableOn_compound_eval
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ)) (U : Set ℂ) (I : Set.powersetCard (Fin s) r)
    (J : Set.powersetCard (Fin t) r)
    (hF : ∀ i j, DifferentiableOn ℂ (F (ofFinEmbEquiv.symm I i) (ofFinEmbEquiv.symm J j)) U) :
    DifferentiableOn ℂ (fun q ↦ (F.map (fun f ↦ f q)).compound r I J) U := by
  simp only [Matrix.compound_apply]
  exact Matrix.differentiable_det.comp_differentiableOn
    (differentiableOn_pi.mpr fun i ↦ differentiableOn_pi.mpr (hF i))

/-- Each compound minor admits its Taylor series on any positive disc common to the selected
entry expansions. -/
public theorem exteriorMinorExpansion
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ)) (I : Set.powersetCard (Fin s) r)
    (J : Set.powersetCard (Fin t) r) (ρ : ℝ≥0∞) (hρ : 0 < ρ)
    (c : Fin r → Fin r → ℕ → ℂ)
    (hF : ∀ i j, HasFPowerSeriesOnBall (F (ofFinEmbEquiv.symm I i) (ofFinEmbEquiv.symm J j))
      (FormalMultilinearSeries.ofScalars ℂ (c i j)) 0 ρ) :
    HasFPowerSeriesOnBall (fun q ↦ (F.map (fun f ↦ f q)).compound r I J)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (n.factorial : ℂ)⁻¹ *
        iteratedDeriv n (fun q ↦ (F.map (fun f ↦ f q)).compound r I J) 0) 0 ρ := by
  exact (differentiableOn_compound_eval F _ I J fun i j ↦
    (hF i j).analyticOnNhd.differentiableOn).hasFPowerSeriesOnBall_ofScalars_eball hρ

/-- The determinants of entrywise Taylor truncations converge pointwise to the compound
minor at each point of the common disc. -/
public theorem tendsto_exteriorMinor_matrixCutoff
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ)) (c : Fin s → Fin t → ℕ → ℂ)
    (q : ℂ) (I : Set.powersetCard (Fin s) r) (J : Set.powersetCard (Fin t) r)
    (hF : ∀ i j, HasSum (fun n ↦ c (ofFinEmbEquiv.symm I i) (ofFinEmbEquiv.symm J j) n * q ^ n)
      (F (ofFinEmbEquiv.symm I i) (ofFinEmbEquiv.symm J j) q)) :
    Filter.Tendsto
      (fun N ↦ (Matrix.of fun i j ↦ ∑ n ∈ range N, c i j n * q ^ n).compound r I J)
      Filter.atTop (nhds ((F.map (fun f ↦ f q)).compound r I J)) := by
  simp only [Matrix.compound_apply]
  refine continuous_id.matrix_det.continuousAt.tendsto.comp ?_
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    (hF i j).tendsto_sum_nat

end TauCeti

end
