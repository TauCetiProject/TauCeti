/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ExteriorSystem
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Analytic.OfScalars

/-!
# Actual exterior-power systems for graded covariant jets

This module connects the exterior algebra to actual changing-weight Serre jets, the graded slash
law of a fundamental jet matrix, and normally convergent cusp expansions of exterior minors.
-/

public noncomputable section

open Finset Matrix
open UpperHalfPlane Real Complex
open scoped BigOperators Manifold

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

/-- Successive changing-weight Serre derivatives of a holomorphic function. -/
@[expose] public noncomputable def serreJet (k : ℤ) (y : UpperHalfPlaneMDiff) :
    ℕ → UpperHalfPlaneMDiff
  | 0 => y
  | n + 1 => serreDerivativeMDiff (k + 2 * (n : ℤ) : ℤ) (serreJet k y n)

/-- The zeroth changing-weight Serre jet is the original function. -/
@[simp]
public theorem serreJet_zero (k : ℤ) (y : UpperHalfPlaneMDiff) : serreJet k y 0 = y := rfl

/-- The successor jet applies the Serre derivative at the successively shifted weight. -/
@[simp]
public theorem serreJet_succ (k : ℤ) (y : UpperHalfPlaneMDiff) (n : ℕ) :
    serreJet k y (n + 1) =
      serreDerivativeMDiff (k + 2 * (n : ℤ) : ℤ) (serreJet k y n) := rfl

/-- A holomorphic solution of a monic order-`s+1` Serre MLDE.  Its coefficients have already
been supplied as actual holomorphic functions; the equation itself, rather than an assumed
first-order jet system, is the only differential hypothesis. -/
public structure IsMonicSerreMLDESolution (k : ℤ)
    (b : Fin (s + 1) → UpperHalfPlaneMDiff) (y : UpperHalfPlaneMDiff) : Prop where
  equation :
    serreDerivativeMDiff (k + 2 * (s : ℤ) : ℤ) (serreJet k y s) =
      -∑ l, b l * serreJet k y l.val

/-- The actual covariant jet tuple attached to a holomorphic function. -/
public noncomputable def serreJetVector (k : ℤ) (y : UpperHalfPlaneMDiff) :
    Fin (s + 1) → UpperHalfPlaneMDiff := fun j => serreJet k y j.val

/-- A monic Serre MLDE gives the weighted first-order companion equation for its actual
changing-weight jet tuple. -/
public theorem IsMonicSerreMLDESolution.serreJetVector_equation
    {k : ℤ} {b : Fin (s + 1) → UpperHalfPlaneMDiff} {y : UpperHalfPlaneMDiff}
    (hy : IsMonicSerreMLDESolution k b y) (j : Fin (s + 1)) :
    serreDerivativeMDiff (k + 2 * (j.val : ℤ) : ℤ) (serreJetVector k y j) =
      ∑ l, covariantCompanionMatrix b j l * serreJetVector k y l := by
  by_cases hj : j.val + 1 < s + 1
  · simp [serreJetVector, covariantCompanionMatrix, hj, serreJet_succ]
  · have hjval : j.val = s := by omega
    have _hjlast : j = Fin.last s := Fin.ext (by simpa using hjval)
    subst j
    simpa [serreJetVector, covariantCompanionMatrix] using hy.equation

/-- A solution minor formed directly in an arbitrary differential ring. -/
public def solutionMinorRing [CommRing S] (v : Fin s → Fin r → S)
    (I : ExteriorIndex s r) : S :=
  (of fun i q => v (I.orderEmb i) q).det

/-- The ambient first-order system for columns over a differential ring. -/
public structure IsDerivationSystemRing [CommRing S] (D : Derivation ℤ S S)
    (A : Matrix (Fin s) (Fin s) S) (v : Fin s → S) : Prop where
  equation : ∀ i, D (v i) = ∑ l, A i l * v l

/-- Minors of actual solution columns over a differential ring satisfy the induced exterior
system.  This is the ring-level form used below for holomorphic Serre jets. -/
public theorem derivation_solutionMinorRing_exteriorSystem [CommRing S]
    (D : Derivation ℤ S S) (A : Matrix (Fin s) (Fin s) S)
    (v : Fin s → Fin (n + 1) → S)
    (hv : ∀ q, IsDerivationSystemRing D A (fun i => v i q))
    (I : ExteriorIndex s (n + 1)) :
    D (solutionMinorRing v I) =
      ∑ J, exteriorSystemMatrix A I J * solutionMinorRing v J := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) S := of fun i q => v (I.orderEmb i) q
  have hrows :
      D M.det = ∑ p : Fin (n + 1), ∑ l : Fin s, A (I.orderEmb p) l *
        (M.updateRow p fun q => v l q).det := by
    rw [Derivation.det_updateRow]
    apply sum_congr rfl
    intro p _
    have hrow : (fun q => D (M p q)) = fun q => ∑ l, A (I.orderEmb p) l * v l q := by
      funext q
      exact (hv q).equation (I.orderEmb p)
    rw [hrow]
    exact det_updateRow_fintype_sum_smul M p (fun l => A (I.orderEmb p) l) (fun l q => v l q)
  rw [solutionMinorRing, hrows, exteriorSystemMatrix_mul, ← sum_orderEmb I]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro l _
  have hj := I.orderEmb_mem p
  rw [dite_eq_left hj]
  by_cases hl : l ∈ erase I.val (I.orderEmb p)
  · rw [dite_eq_left hl]
    have hlI : l ∈ I.val := mem_of_mem_erase hl
    have hlrange : l ∈ Set.range I.orderEmb := by
      rw [ExteriorIndex.orderEmb, Finset.range_orderEmbOfFin]
      exact hlI
    obtain ⟨p', hp'⟩ := hlrange
    have hne : p' ≠ p := by
      intro _h
      subst p'
      exact (Finset.notMem_erase (I.orderEmb p) I.val) (hp' ▸ hl)
    have hzero : (M.updateRow p fun q => v l q).det = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      funext q
      simp [M, Matrix.updateRow_ne hne, hp']
    rw [hzero]
    simp
  · rw [solutionMinor_updateRow_eq_replacementSign v I p l hl]
    rw [dite_eq_right hl]
    unfold solutionMinorRing
    ring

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

/-- The original monic Serre MLDE implies an ordinary normalized-derivative first-order system
for its actual jets, with the exact row-dependent `E₂` correction. -/
public theorem IsMonicSerreMLDESolution.normalizedSerreJetSystem
    {k : ℤ} {b : Fin (s + 1) → UpperHalfPlaneMDiff} {y : UpperHalfPlaneMDiff}
    (hy : IsMonicSerreMLDESolution k b y) :
    IsDerivationSystemRing normalizedDerivMDiff (normalizedSerreJetMatrix k b)
      (serreJetVector k y) := by
  classical
  constructor
  intro j
  rw [normalizedDerivMDiff_eq_serreDerivativeMDiff,
    hy.serreJetVector_equation]
  unfold normalizedSerreJetMatrix
  simp_rw [Matrix.add_apply, add_mul]
  rw [sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [serreWeightCorrection]
  · intro _l _ hlj
    simp [Ne.symm hlj]
  · simp

/-- The row corrections induce precisely the `E₂` correction for the total exterior
coordinate weight. -/
public theorem exteriorSystemMatrix_serreWeightCorrection (k : ℤ) (s r : ℕ) :
    exteriorSystemMatrix (r := r) (diagonal (serreWeightCorrection (s := s) k)) =
      diagonal (fun I : ExteriorIndex s r =>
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
  rw [← Finset.sum_mul, ← sum_orderEmb I]
  have hweight := congrArg (fun w : ℤ => (w : ℂ))
    (exteriorCoordinateWeight_eq_sum_orderEmb k I)
  push_cast at hweight
  rw [hweight]

/-- The actual exterior minor of changing-weight Serre jets. -/
public noncomputable def actualSerreJetMinor (k : ℤ)
    (y : Fin r → UpperHalfPlaneMDiff) (I : ExteriorIndex (s + 1) r) : UpperHalfPlaneMDiff :=
  solutionMinorRing (fun i q => serreJetVector (s := s) k (y q) i) I

/-- Every positive-rank minor of actual solutions of one monic Serre MLDE satisfies the full
weighted exterior covariant system.  The `E₂` terms are derived and cancel at the exact
coordinate weight; no ambient jet system is assumed. -/
public theorem actualSerreJetMinor_exteriorCovariantSystem
    (k : ℤ) (b : Fin (s + 1) → UpperHalfPlaneMDiff)
    (y : Fin (n + 1) → UpperHalfPlaneMDiff)
    (hy : ∀ q, IsMonicSerreMLDESolution k b (y q))
    (I : ExteriorIndex (s + 1) (n + 1)) :
    serreDerivativeMDiff (exteriorCoordinateWeight k I : ℤ)
        (actualSerreJetMinor k y I) =
      ∑ J, exteriorCovariantJetMatrix b (n + 1) I J * actualSerreJetMinor k y J := by
  classical
  let v : Fin (s + 1) → Fin (n + 1) → UpperHalfPlaneMDiff :=
    fun i q => serreJetVector k (y q) i
  let A := normalizedSerreJetMatrix k b
  let c : ExteriorIndex (s + 1) (n + 1) → UpperHalfPlaneMDiff := fun J =>
    constantMDiff (((exteriorCoordinateWeight k J : ℤ) : ℂ) * 12⁻¹) * eisensteinE2MDiff
  have hv : ∀ q, IsDerivationSystemRing normalizedDerivMDiff A (fun i => v i q) := by
    intro q
    exact (hy q).normalizedSerreJetSystem
  have hD := derivation_solutionMinorRing_exteriorSystem normalizedDerivMDiff A v hv I
  have hmatrix : exteriorSystemMatrix (r := n + 1) A =
      exteriorCovariantJetMatrix b (n + 1) + diagonal c := by
    unfold A normalizedSerreJetMatrix exteriorCovariantJetMatrix c
    rw [exteriorSystemMatrix_add, exteriorSystemMatrix_serreWeightCorrection]
  rw [hmatrix] at hD
  simp only [Matrix.add_apply, add_mul, sum_add_distrib, Matrix.diagonal_apply] at hD
  have hdiag : (∑ J : ExteriorIndex (s + 1) (n + 1),
      (if I = J then c I else 0) * solutionMinorRing v J) =
      c I * solutionMinorRing v I := by simp
  rw [hdiag] at hD
  have hminor (J : ExteriorIndex (s + 1) (n + 1)) :
      solutionMinorRing v J = actualSerreJetMinor k y J := by rfl
  simp_rw [hminor] at hD
  dsimp [c] at hD
  change normalizedDerivMDiff (actualSerreJetMinor k y I) = _ at hD
  rw [normalizedDerivMDiff_eq_serreDerivativeMDiff] at hD
  linear_combination hD

universe u_1 u_2 u_3 u_4

/-- Evaluate a matrix whose entries are functions at one point. -/
public def matrixFunctionEval {ι : Type u_1} {κ : Type u_2}
    {X : Type u_3} {R : Type u_4}
    (M : Matrix ι κ (X → R)) (x : X) : Matrix ι κ R :=
  fun i j ↦ M i j x

/-- Algebraic form of the graded exterior slash calculation.  Row factors combine according to
the exterior coordinate weight, while the right representation becomes its compound matrix. -/
public theorem exteriorMatrix_graded_right_action [Field R]
    (a : R) (ha : a ≠ 0) (k : ℤ)
    (Psi Psi' rho : Matrix (Fin s) (Fin s) R)
    (hPsi : Psi' =
      diagonal (fun i : Fin s ↦ a ^ (k + 2 * i.val : ℤ)) * Psi * rho) :
    exteriorMatrix r Psi' =
      diagonal (fun I : ExteriorIndex s r ↦ a ^ exteriorCoordinateWeight k I) *
        exteriorMatrix r Psi * exteriorMatrix r rho := by
  let d : Fin s → R := fun i ↦ a ^ (k + 2 * i.val : ℤ)
  have hdiag : exteriorMatrix r (diagonal d) =
      diagonal (fun I : ExteriorIndex s r ↦ a ^ exteriorCoordinateWeight k I) := by
    rw [exteriorMatrix_diagonal]
    congr 1
    funext I
    exact prod_zpow_covariantJetWeight a ha k I
  calc
    exteriorMatrix r Psi' = exteriorMatrix r (diagonal d * Psi * rho) := by
      rw [hPsi]
    _ = exteriorMatrix r (diagonal d * Psi) * exteriorMatrix r rho :=
      exteriorMatrix_mul _ _
    _ = (exteriorMatrix r (diagonal d) * exteriorMatrix r Psi) *
        exteriorMatrix r rho := by
      rw [exteriorMatrix_mul]
    _ = _ := by rw [hdiag]

/-- A graded transformation law for a square fundamental jet matrix.  Unlike a fixed-weight
vector-valued modular form, every jet row carries its own weight `k + 2i`. -/
public structure GradedFundamentalMatrixSlashLaw {G X : Type*} [Field R]
    (k : ℤ) (factor : G → X → R) (act : G → X → X)
    (rho : G → Matrix (Fin s) (Fin s) R)
    (Psi : Matrix (Fin s) (Fin s) (X → R)) : Prop where
  factor_ne_zero : ∀ g x, factor g x ≠ 0
  law : ∀ g x,
    matrixFunctionEval Psi (act g x) =
      diagonal (fun i : Fin s ↦ factor g x ^ (k + 2 * i.val : ℤ)) *
        matrixFunctionEval Psi x * rho g

/-- The exterior fundamental matrix inherits the exact graded coordinate factors and the
exterior representation. -/
public theorem GradedFundamentalMatrixSlashLaw.exterior
    {G X : Type*} [Field R] (k : ℤ) (factor : G → X → R) (act : G → X → X)
    (rho : G → Matrix (Fin s) (Fin s) R)
    (Psi : Matrix (Fin s) (Fin s) (X → R))
    (hPsi : GradedFundamentalMatrixSlashLaw k factor act rho Psi)
    (r : ℕ) (g : G) (x : X) :
    exteriorMatrix r (matrixFunctionEval Psi (act g x)) =
      diagonal (fun I : ExteriorIndex s r ↦
        factor g x ^ exteriorCoordinateWeight k I) *
          exteriorMatrix r (matrixFunctionEval Psi x) * exteriorMatrix r (rho g) := by
  exact exteriorMatrix_graded_right_action (factor g x) (hPsi.factor_ne_zero g x) k
    (matrixFunctionEval Psi x) (matrixFunctionEval Psi (act g x)) (rho g) (hPsi.law g x)

/-- Normally convergent coefficient data are kept separate from the formal minor coefficients. -/
public structure NormallyConvergentExpansion (f : ℂ → ℂ) where
  /-- The coefficients of the convergent power-series expansion. -/
  coeff : ℕ → ℂ
  /-- A positive radius on which the expansion converges to the function. -/
  radius : ℝ
  radius_pos : 0 < radius
  hasSum : ∀ q : ℂ, ‖q‖ < radius → HasSum (fun n ↦ coeff n * q ^ n) (f q)

/-- Finite cutoffs of a normally convergent expansion. -/
public def NormallyConvergentExpansion.cutoff {f : ℂ → ℂ}
    (h : NormallyConvergentExpansion f) (N : ℕ) (q : ℂ) : ℂ :=
  ∑ n ∈ range N, h.coeff n * q ^ n

/-- The finite cutoffs converge to the supplied function throughout the certified disc. -/
public theorem NormallyConvergentExpansion.tendsto_cutoff {f : ℂ → ℂ}
    (h : NormallyConvergentExpansion f) (q : ℂ) (hq : ‖q‖ < h.radius) :
    Filter.Tendsto (fun N ↦ h.cutoff N q) Filter.atTop (nhds (f q)) := by
  exact (h.hasSum q hq).tendsto_sum_nat

/-- Entrywise finite cutoffs of a normally convergent matrix expansion. -/
public def normallyConvergentMatrixCutoff
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ))
    (hF : ∀ i j, NormallyConvergentExpansion (F i j))
    (N : ℕ) (q : ℂ) : Matrix (Fin s) (Fin t) ℂ :=
  fun i j ↦ (hF i j).cutoff N q

/-- The power series of a normally convergent expansion, as a formal multilinear series. -/
public def NormallyConvergentExpansion.series {f : ℂ → ℂ} (h : NormallyConvergentExpansion f) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ h.coeff

/-- A normally convergent expansion is a power-series expansion of `f` at `0` on its disc. -/
public theorem NormallyConvergentExpansion.hasFPowerSeriesOnBall {f : ℂ → ℂ}
    (h : NormallyConvergentExpansion f) :
    HasFPowerSeriesOnBall f h.series 0 (ENNReal.ofReal h.radius) := by
  have hrad : ENNReal.ofReal h.radius ≤ h.series.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρ' : (ρ : ℝ) < h.radius := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff h.radius_pos] at hρ
    refine h.series.le_radius_of_tendsto (l := 0) ?_
    have hzero := (h.hasSum (ρ : ℂ) (by simpa using hρ')).summable.tendsto_atTop_zero.norm
    simpa [NormallyConvergentExpansion.series, FormalMultilinearSeries.ofScalars_norm,
      norm_mul, norm_pow] using hzero
  refine ⟨hrad, by simpa using h.radius_pos, fun {y} hy ↦ ?_⟩
  have hy' : ‖y‖ < h.radius := by
    simpa [edist_dist, ENNReal.ofReal_lt_ofReal_iff h.radius_pos] using hy
  simpa [NormallyConvergentExpansion.series, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, mul_comm] using h.hasSum y hy'

/-- A function with a normally convergent expansion is holomorphic on its disc. -/
public theorem NormallyConvergentExpansion.differentiableOn {f : ℂ → ℂ}
    (h : NormallyConvergentExpansion f) : DifferentiableOn ℂ f (Metric.ball 0 h.radius) := by
  refine h.hasFPowerSeriesOnBall.analyticOnNhd.differentiableOn.mono fun y hy ↦ ?_
  simpa [edist_dist, ENNReal.ofReal_lt_ofReal_iff h.radius_pos] using hy

/-- The coefficients of a normally convergent expansion are determined by the function: any two
expansions of `f` have the same coefficients, whatever their radii. -/
public theorem NormallyConvergentExpansion.coeff_eq {f : ℂ → ℂ}
    (h h' : NormallyConvergentExpansion f) : h.coeff = h'.coeff :=
  FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (h.hasFPowerSeriesOnBall.hasFPowerSeriesAt.eq_formalMultilinearSeries
      h'.hasFPowerSeriesOnBall.hasFPowerSeriesAt)

/-- A function holomorphic on a disc about `0` has a normally convergent expansion on that disc,
given by its Taylor coefficients. -/
@[expose] public def NormallyConvergentExpansion.ofDifferentiableOn {f : ℂ → ℂ} {ρ : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ)) (hρ : 0 < ρ) :
    NormallyConvergentExpansion f where
  coeff n := (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  radius := ρ
  radius_pos := hρ
  hasSum q hq := by
    have hsum := Complex.hasSum_taylorSeries_on_ball hf (z := q) (by simpa using hq)
    convert hsum using 2 with n
    simp only [sub_zero, smul_eq_mul]
    ring

/-- A common positive radius for the entrywise expansions of a finite matrix. -/
public def normallyConvergentMatrixRadius
    {F : Matrix (Fin s) (Fin t) (ℂ → ℂ)} (hF : ∀ i j, NormallyConvergentExpansion (F i j)) :
    ℝ :=
  Finset.univ.fold min 1 fun p : Fin s × Fin t ↦ (hF p.1 p.2).radius

/-- The common radius is positive. -/
public theorem normallyConvergentMatrixRadius_pos
    {F : Matrix (Fin s) (Fin t) (ℂ → ℂ)} (hF : ∀ i j, NormallyConvergentExpansion (F i j)) :
    0 < normallyConvergentMatrixRadius hF := by
  rw [normallyConvergentMatrixRadius, Finset.lt_fold_min]
  exact ⟨one_pos, fun p _ ↦ (hF p.1 p.2).radius_pos⟩

/-- The common radius is at most the radius of every entry. -/
public theorem normallyConvergentMatrixRadius_le
    {F : Matrix (Fin s) (Fin t) (ℂ → ℂ)} (hF : ∀ i j, NormallyConvergentExpansion (F i j))
    (i : Fin s) (j : Fin t) :
    normallyConvergentMatrixRadius hF ≤ (hF i j).radius := by
  rw [normallyConvergentMatrixRadius, Finset.fold_min_le]
  exact Or.inr ⟨(i, j), Finset.mem_univ _, le_rfl⟩

/-- Functions holomorphic on a fixed set form a subring of all functions. -/
private def differentiableOnSubring (U : Set ℂ) : Subring (ℂ → ℂ) where
  carrier := {g | DifferentiableOn ℂ g U}
  zero_mem' := differentiableOn_const 0
  one_mem' := differentiableOn_const 1
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.neg
  mul_mem' hf hg := hf.mul hg

/-- Exterior minors of a matrix of holomorphic functions are holomorphic. -/
public theorem differentiableOn_exteriorMinor_matrixFunctionEval
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ)) (U : Set ℂ)
    (hF : ∀ i j, DifferentiableOn ℂ (F i j) U) (I : ExteriorIndex s r) (J : ExteriorIndex t r) :
    DifferentiableOn ℂ (fun q ↦ exteriorMinor (matrixFunctionEval F q) I J) U := by
  let G : Matrix (Fin r) (Fin r) (differentiableOnSubring U) :=
    fun i j ↦ ⟨F (I.orderEmb i) (J.orderEmb j), hF _ _⟩
  have hG : (fun q ↦ exteriorMinor (matrixFunctionEval F q) I J) =
      ((G.det : differentiableOnSubring U) : ℂ → ℂ) := by
    funext q
    change _ = ((Pi.evalRingHom (fun _ : ℂ ↦ ℂ) q).comp
      (differentiableOnSubring U).subtype) G.det
    rw [RingHom.map_det]
    rfl
  rw [hG]
  exact G.det.property

/-- The genuine normally convergent expansion of an exterior minor on the common disc of the
entrywise expansions.  Its coefficients do not depend on any truncation, and by
`NormallyConvergentExpansion.coeff_eq` they are the unique expansion coefficients of the minor. -/
@[expose] public def exteriorMinorExpansion
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ))
    (hF : ∀ i j, NormallyConvergentExpansion (F i j))
    (I : ExteriorIndex s r) (J : ExteriorIndex t r) :
    NormallyConvergentExpansion (fun q ↦ exteriorMinor (matrixFunctionEval F q) I J) :=
  .ofDifferentiableOn
    (differentiableOn_exteriorMinor_matrixFunctionEval F _
      (fun i j ↦ (hF i j).differentiableOn.mono
        (Metric.ball_subset_ball (normallyConvergentMatrixRadius_le hF i j))) I J)
    (normallyConvergentMatrixRadius_pos hF)

/-- The expansion of the minor is valid on the whole common disc. -/
public theorem exteriorMinorExpansion_radius
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ))
    (hF : ∀ i j, NormallyConvergentExpansion (F i j))
    (I : ExteriorIndex s r) (J : ExteriorIndex t r) :
    (exteriorMinorExpansion F hF I J).radius = normallyConvergentMatrixRadius hF := rfl

/-- Determinants of entrywise finite truncations converge pointwise to the exterior minor
throughout the common disc.  The genuine expansion of the minor itself, with coefficients
independent of any truncation, is `exteriorMinorExpansion`. -/
public theorem tendsto_exteriorMinor_normallyConvergentMatrixCutoff
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ))
    (hF : ∀ i j, NormallyConvergentExpansion (F i j))
    (q : ℂ) (hq : ∀ i j, ‖q‖ < (hF i j).radius)
    (I : ExteriorIndex s r) (J : ExteriorIndex t r) :
    Filter.Tendsto
      (fun N ↦ exteriorMinor (normallyConvergentMatrixCutoff F hF N q) I J)
      Filter.atTop
      (nhds (exteriorMinor (matrixFunctionEval F q) I J)) := by
  unfold exteriorMinor
  refine continuous_id.matrix_det.continuousAt.tendsto.comp ?_
  change Filter.Tendsto
    (fun N i j ↦ normallyConvergentMatrixCutoff F hF N q (I.orderEmb i) (J.orderEmb j))
    Filter.atTop
    (nhds (fun i j ↦ matrixFunctionEval F q (I.orderEmb i) (J.orderEmb j)))
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    (hF (I.orderEmb i) (J.orderEmb j)).tendsto_cutoff q
      (hq (I.orderEmb i) (J.orderEmb j))

end TauCeti

end
