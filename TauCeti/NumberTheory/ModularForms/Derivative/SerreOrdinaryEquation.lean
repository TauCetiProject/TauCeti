/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95@gmail.com
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.SerreOrdinaryIterate
public import TauCeti.Analysis.ODE.Complex.LinearEquation
public import TauCeti.LinearAlgebra.Matrix.Triangular
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Ordinary equations for actual Serre iterates

A positive-order monic equation in the changing-weight Serre iterates becomes an ordinary
linear equation on an open regular domain in the upper half-plane. The recursively computed
ordinary coefficients have the constant nonzero leading term `(2πi)⁻ˢ`. The existing ordinary
linear-equation normalization and initial-jet theory therefore apply to the actual covariant
equation, without requiring holomorphic extensions outside the chosen domain.
The coefficient expansion and the exact jet map provide
the missing actual Serre interfaces for that existing ordinary theory. General companion-system
existence and regular-domain solution comparison stay with their existing suppliers.
-/

@[expose] public noncomputable section

open UpperHalfPlane Set
open scoped Manifold Topology

namespace TauCeti

/-- Ordinary-derivative coefficients of the actual monic covariant operator. -/
def covariantOrdinaryCoeff (k : ℤ) (s : ℕ) (b : Fin s → ℍ → ℂ) (m : ℕ) : ℍ → ℂ :=
  serreOrdinaryCoeff k s m + ∑ j, b j * serreOrdinaryCoeff k j m

/-- Lower covariant iterates cannot alter the leading ordinary derivative. -/
theorem covariantOrdinaryCoeff_leading (k : ℤ) (s : ℕ) (b : Fin s → ℍ → ℂ) :
    covariantOrdinaryCoeff k s b s =
      fun _ ↦ ((2 * Real.pi * Complex.I)⁻¹ : ℂ) ^ s := by
  funext τ
  have hsum : (∑ j : Fin s, b j τ * serreOrdinaryCoeff k j s τ) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [congrFun (serreOrdinaryCoeff_eq_zero k j.isLt) τ, Pi.zero_apply, mul_zero]
  simpa only [covariantOrdinaryCoeff, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, hsum,
    add_zero] using congrFun (serreOrdinaryCoeff_diagonal k s) τ

/-- The ordinary leading coefficient is nonzero at every point, including every regular domain. -/
theorem covariantOrdinaryCoeff_leading_ne_zero (k : ℤ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) (τ : ℍ) : covariantOrdinaryCoeff k s b s τ ≠ 0 := by
  rw [congrFun (covariantOrdinaryCoeff_leading k s b) τ]
  apply pow_ne_zero
  apply inv_ne_zero
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero

/-- The covariant operator equals its actual ordinary-derivative expansion at every
holomorphic germ; no equation or analyticity outside that germ is assumed. -/
theorem serreIter_monic_sum_eq_sum_ordinary (k : ℤ) (s : ℕ) (b : Fin s → ℍ → ℂ)
    (f : ℍ → ℂ) (τ : ℍ) (hf : AnalyticAt ℂ (f ∘ ofComplex) (τ : ℂ)) :
    (serreIter k s f + ∑ j, b j * serreIter k j f) τ = ∑ m ∈ Finset.range (s + 1),
      covariantOrdinaryCoeff k s b m τ * iteratedDeriv m (f ∘ ofComplex) (τ : ℂ) := by
  have hex (j : ℕ) (hj : j ≤ s) : serreIter k j f τ =
      ∑ m ∈ Finset.range (s + 1),
        serreOrdinaryCoeff k j m τ * iteratedDeriv m (f ∘ ofComplex) (τ : ℂ) := by
    rw [serreIter_eq_sum_ordinary k j f τ hf]
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj))
    intro m hm hnot
    have hjm : j < m := by
      have hmj : j + 1 ≤ m := by simpa only [Finset.mem_range, not_lt] using hnot
      omega
    rw [congrFun (serreOrdinaryCoeff_eq_zero k hjm) τ, Pi.zero_apply, zero_mul]
  simp only [covariantOrdinaryCoeff, Pi.add_apply, Pi.mul_apply,
    Finset.sum_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hex s le_rfl]
  simp_rw [hex _ (Nat.le_of_lt (Fin.isLt _)), Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Holomorphic covariant coefficients produce holomorphic ordinary coefficients on any
open regular domain; no holomorphic extension outside that domain is required. -/
theorem differentiableOn_covariantOrdinaryCoeff {U : TopologicalSpace.Opens ℂ}
    (hU : (U : Set ℂ) ⊆ {z | 0 < z.im}) (k : ℤ) (s : ℕ) (b : Fin s → ℍ → ℂ)
    (hb : ∀ j, DifferentiableOn ℂ (b j ∘ ofComplex) U) (m : ℕ) :
    DifferentiableOn ℂ (covariantOrdinaryCoeff k s b m ∘ ofComplex) U := by
  have hc (j m : ℕ) : DifferentiableOn ℂ (serreOrdinaryCoeff k j m ∘ ofComplex) U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (mdifferentiable_serreOrdinaryCoeff k j m)).mono hU
  have h : DifferentiableOn ℂ
      ((serreOrdinaryCoeff k s m ∘ ofComplex) + ∑ j : Fin s,
        (b j ∘ ofComplex) * (serreOrdinaryCoeff k j m ∘ ofComplex)) U :=
    (hc s m).add (DifferentiableOn.sum fun j (_ : j ∈ Finset.univ) ↦
      (hb j).mul (hc j m))
  have heq : (covariantOrdinaryCoeff k s b m ∘ ofComplex) =
      (serreOrdinaryCoeff k s m ∘ ofComplex) + ∑ j : Fin s,
        (b j ∘ ofComplex) * (serreOrdinaryCoeff k j m ∘ ofComplex) := by
    funext z
    simp only [covariantOrdinaryCoeff, Function.comp_apply, Pi.add_apply, Pi.mul_apply,
      Finset.sum_apply]
  rw [heq]
  exact h

/-- The actual ordinary equation associated to a positive-order covariant equation on an
open domain contained in the upper half-plane. Normalization uses the canonical ODE supplier. -/
def covariantOrdinaryEquation {U : TopologicalSpace.Opens ℂ} {s : ℕ}
    (hs : 0 < s) (hU : (U : Set ℂ) ⊆ {z | 0 < z.im}) (k : ℤ)
    (b : Fin s → ℍ → ℂ) (hb : ∀ j, DifferentiableOn ℂ (b j ∘ ofComplex) U) :
    LinearEquation U s :=
  LinearEquation.ofLeadingNeZero hs
    (fun m ↦ covariantOrdinaryCoeff k s b m ∘ ofComplex)
    (fun m ↦ differentiableOn_covariantOrdinaryCoeff hU k s b hb m)
    (fun z _ ↦ covariantOrdinaryCoeff_leading_ne_zero k s b (ofComplex z))

/-- The actual change from ordinary initial jets to covariant initial jets. -/
def covariantJetMatrix (k : ℤ) (s : ℕ) (τ : ℍ) : Matrix (Fin s) (Fin s) ℂ :=
  fun i j ↦ serreOrdinaryCoeff k i j τ

/-- The jet coordinate matrix is triangular, with its exact nonzero diagonal product. -/
theorem covariantJetMatrix_det (k : ℤ) (s : ℕ) (τ : ℍ) :
    (covariantJetMatrix k s τ).det =
      ∏ j : Fin s, ((2 * Real.pi * Complex.I)⁻¹ : ℂ) ^ (j : ℕ) := by
  rw [Matrix.det_eq_prod_diag_of_apply_eq_zero_of_not_le (fun i j hij ↦ ?_)]
  · apply Finset.prod_congr rfl
    intro j hj
    exact congrFun (serreOrdinaryCoeff_diagonal k j) τ
  · exact congrFun (serreOrdinaryCoeff_eq_zero k (show (i : ℕ) < j from lt_of_not_ge hij)) τ

/-- Covariant initial jets and ordinary initial jets have an invertible coordinate change. -/
theorem covariantJetMatrix_det_ne_zero (k : ℤ) (s : ℕ) (τ : ℍ) :
    (covariantJetMatrix k s τ).det ≠ 0 := by
  rw [covariantJetMatrix_det]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply pow_ne_zero
  apply inv_ne_zero
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero

/-- The exact linear equivalence from ordinary to covariant initial jets. -/
def covariantJetEquiv (k : ℤ) (s : ℕ) (τ : ℍ) : (Fin s → ℂ) ≃ₗ[ℂ] (Fin s → ℂ) :=
  Matrix.toLinearEquiv (Pi.basisFun ℂ (Fin s)) (covariantJetMatrix k s τ)
    (isUnit_iff_ne_zero.mpr (covariantJetMatrix_det_ne_zero k s τ))

/-- At a point of the regular domain, the ordinary expansion applies to a locally analytic
complex representative restricted to the upper half-plane. -/
theorem serreIter_monic_sum_ofComplex_eq_sum {U : TopologicalSpace.Opens ℂ}
    (hU : (U : Set ℂ) ⊆ {z | 0 < z.im}) (k : ℤ) (s : ℕ) (b : Fin s → ℍ → ℂ)
    (y : ℂ → ℂ) (hy : AnalyticOnNhd ℂ y U) {z : ℂ} (hz : z ∈ U) :
    (serreIter k s (fun τ ↦ y τ) + ∑ j, b j * serreIter k j (fun τ ↦ y τ))
      (ofComplex z) =
      ∑ m : Fin (s + 1), covariantOrdinaryCoeff k s b m (ofComplex z) *
        iteratedDeriv m y z := by
  have he : ((fun τ : ℍ ↦ y τ) ∘ ofComplex) =ᶠ[𝓝 z] y := by
    filter_upwards [U.isOpen.mem_nhds hz] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos (hU hw)]
  have hf : AnalyticAt ℂ ((fun τ : ℍ ↦ y τ) ∘ ofComplex) z :=
    (hy z hz).congr he.symm
  have h := serreIter_monic_sum_eq_sum_ordinary k s b (fun τ ↦ y τ) (ofComplex z)
    (by simpa only [ofComplex_apply_of_im_pos (hU hz)] using hf)
  rw [Fin.sum_univ_eq_sum_range (fun m ↦
    covariantOrdinaryCoeff k s b m (ofComplex z) * iteratedDeriv m y z) (s + 1)]
  simpa only [ofComplex_apply_of_im_pos (hU hz), he.iteratedDeriv_eq] using h

/-- Exact solutionhood of the normalized ordinary equation is the original covariant equation
on the regular domain, rather than an externally supplied ordinary stand-in. -/
theorem covariantOrdinaryEquation_isSolution_iff {U : TopologicalSpace.Opens ℂ} {s : ℕ}
    (hs : 0 < s) (hU : (U : Set ℂ) ⊆ {z | 0 < z.im}) (k : ℤ)
    (b : Fin s → ℍ → ℂ) (hb : ∀ j, DifferentiableOn ℂ (b j ∘ ofComplex) U)
    (y : ℂ → ℂ) : (covariantOrdinaryEquation hs hU k b hb).IsSolution y ↔
      AnalyticOnNhd ℂ y U ∧ ∀ z ∈ U,
        (serreIter k s (fun τ ↦ y τ) + ∑ j, b j * serreIter k j (fun τ ↦ y τ))
      (ofComplex z) = 0 := by
  rw [covariantOrdinaryEquation, LinearEquation.isSolution_ofLeadingNeZero_iff]
  refine and_congr_right fun hy ↦ forall₂_congr fun z hz ↦ ?_
  rw [serreIter_monic_sum_ofComplex_eq_sum hU k s b y hy hz]
  rfl

/-- The triangular coordinate equivalence gives exactly the actual covariant initial jets. -/
theorem covariantJetEquiv_apply_ordinaryJet (k : ℤ) (s : ℕ) (f : ℍ → ℂ) (τ : ℍ)
    (hf : AnalyticAt ℂ (f ∘ ofComplex) (τ : ℂ)) :
    covariantJetEquiv k s τ (fun m ↦ iteratedDeriv m (f ∘ ofComplex) (τ : ℂ)) =
      fun (j : Fin s) ↦ serreIter k j f τ := by
  unfold covariantJetEquiv
  rw [Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply',
    Matrix.mulVecLin_apply]
  ext j
  simp only [Matrix.mulVec, dotProduct, covariantJetMatrix]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦
    serreOrdinaryCoeff k j m τ * iteratedDeriv m (f ∘ ofComplex) (τ : ℂ)) s,
    serreIter_eq_sum_ordinary k j f τ hf]
  symm
  apply Finset.sum_subset (Finset.range_mono j.isLt)
  intro m hm hnot
  have hjm : (j : ℕ) < m := by
    have h : (j : ℕ) + 1 ≤ m := by simpa only [Finset.mem_range, not_lt] using hnot
    omega
  rw [congrFun (serreOrdinaryCoeff_eq_zero k hjm) τ, Pi.zero_apply, zero_mul]

/-- For a locally analytic complex representative, the coordinate equivalence records the
covariant jets at the same regular point. -/
theorem covariantJetEquiv_apply_ofComplex {U : TopologicalSpace.Opens ℂ}
    (hU : (U : Set ℂ) ⊆ {z | 0 < z.im}) (k : ℤ) (s : ℕ) (y : ℂ → ℂ)
    (hy : AnalyticOnNhd ℂ y U) {z : ℂ} (hz : z ∈ U) :
    covariantJetEquiv k s (ofComplex z) (fun m ↦ iteratedDeriv m y z) =
      fun (j : Fin s) ↦ serreIter k j (fun τ ↦ y τ) (ofComplex z) := by
  have he : ((fun τ : ℍ ↦ y τ) ∘ ofComplex) =ᶠ[𝓝 z] y := by
    filter_upwards [U.isOpen.mem_nhds hz] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos (hU hw)]
  have hf : AnalyticAt ℂ ((fun τ : ℍ ↦ y τ) ∘ ofComplex) z :=
    (hy z hz).congr he.symm
  simpa only [ofComplex_apply_of_im_pos (hU hz), he.iteratedDeriv_eq] using
    covariantJetEquiv_apply_ordinaryJet k s (fun τ ↦ y τ) (ofComplex z)
      (by simpa only [ofComplex_apply_of_im_pos (hU hz)] using hf)

end TauCeti
