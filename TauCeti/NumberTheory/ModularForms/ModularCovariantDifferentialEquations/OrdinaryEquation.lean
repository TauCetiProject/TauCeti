/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95@gmail.com
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.OrdinaryIterate
public import TauCeti.Analysis.ODE.Complex.Continuation
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Ordinary equations for Serre iterates

A positive-order monic equation in the changing-weight Serre iterates becomes an ordinary
linear equation on an open subset of the upper half-plane. The recursively computed ordinary
coefficients have constant leading term `(2πi)⁻ˢ`. This file provides the coefficient expansion,
the normalized `LinearEquation`, its solution characterization, and pointwise transport
for complex representatives. No holomorphic extension outside the chosen open subset
is required.

On a simply connected open subset `U` of the upper half-plane, the covariant initial jets at any
point `a ∈ U` parametrize the solution space (`TauCeti.covariantInitialJetEquiv`): the ordinary
initial-jet isomorphism `TauCeti.LinearEquation.initialJetEquivOfIsSimplyConnected` composed with
the triangular jet change `TauCeti.covariantJetEquiv`. Its components are the changing-weight
Serre iterates at `a` (`TauCeti.covariantInitialJetEquiv_apply`).
-/

public noncomputable section

open UpperHalfPlane Set
open scoped Manifold Topology

namespace TauCeti

/-- Ordinary-derivative coefficients of the monic covariant operator. -/
def covariantOrdinaryCoeff (k : ℂ) (s : ℕ) (b : Fin s → ℍ → ℂ) (m : ℕ) : ℍ → ℂ :=
  serreOrdinaryCoeff k s m + ∑ j, b j * serreOrdinaryCoeff k j m

/-- Pointwise ordinary coefficients of the monic covariant operator. -/
theorem covariantOrdinaryCoeff_apply (k : ℂ) (s : ℕ) (b : Fin s → ℍ → ℂ) (m : ℕ) (τ : ℍ) :
    covariantOrdinaryCoeff k s b m τ =
      serreOrdinaryCoeff k s m τ + ∑ j, b j τ * serreOrdinaryCoeff k j m τ := by
  simp only [covariantOrdinaryCoeff, Pi.add_apply, Finset.sum_apply, Pi.mul_apply]

/-- No ordinary derivative above the covariant operator order occurs. -/
theorem covariantOrdinaryCoeff_eq_zero (k : ℂ) {s m : ℕ} (b : Fin s → ℍ → ℂ) (h : s < m) :
    covariantOrdinaryCoeff k s b m = 0 := by
  funext τ
  rw [covariantOrdinaryCoeff_apply, congrFun (serreOrdinaryCoeff_eq_zero k h) τ,
    Pi.zero_apply, zero_add]
  apply Finset.sum_eq_zero
  intro j _
  rw [congrFun (serreOrdinaryCoeff_eq_zero k (lt_trans j.isLt h)) τ, Pi.zero_apply, mul_zero]

/-- Lower covariant iterates cannot alter the leading ordinary derivative. -/
@[simp] theorem covariantOrdinaryCoeff_leading (k : ℂ) (s : ℕ) (b : Fin s → ℍ → ℂ) :
    covariantOrdinaryCoeff k s b s =
      fun _ ↦ ((2 * Real.pi * Complex.I)⁻¹ : ℂ) ^ s := by
  funext τ
  have hsum : (∑ j : Fin s, b j τ * serreOrdinaryCoeff k j s τ) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [congrFun (serreOrdinaryCoeff_eq_zero k j.isLt) τ, Pi.zero_apply, mul_zero]
  simpa only [covariantOrdinaryCoeff, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, hsum,
    add_zero] using congrFun (serreOrdinaryCoeff_self k s) τ

/-- The ordinary leading coefficient is nonzero at every point of `ℍ`. -/
theorem covariantOrdinaryCoeff_leading_ne_zero (k : ℂ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) (τ : ℍ) : covariantOrdinaryCoeff k s b s τ ≠ 0 := by
  rw [congrFun (covariantOrdinaryCoeff_leading k s b) τ]
  exact pow_ne_zero _ (inv_ne_zero Complex.two_pi_I_ne_zero)

/-- The covariant operator equals its ordinary-derivative expansion at every
holomorphic germ; no equation or analyticity outside that germ is assumed. -/
theorem serreIter_monic_sum_eq_sum_ordinary (k : ℂ) (s : ℕ) (b : Fin s → ℍ → ℂ)
    (f : ℍ → ℂ) (τ : ℍ) (hf : AnalyticAt ℂ (f ∘ ofComplex) (τ : ℂ)) :
    (serreIter k s f + ∑ j, b j * serreIter k j f) τ = ∑ m ∈ Finset.range (s + 1),
      covariantOrdinaryCoeff k s b m τ * iteratedDeriv m (f ∘ ofComplex) (τ : ℂ) := by
  have hex (j : ℕ) (hj : j ≤ s) : serreIter k j f τ =
      ∑ m ∈ Finset.range (s + 1),
        serreOrdinaryCoeff k j m τ * iteratedDeriv m (f ∘ ofComplex) (τ : ℂ) :=
    serreIter_eq_sum_range_ordinary k j (s + 1) f τ (Nat.lt_succ_of_le hj) hf
  simp only [covariantOrdinaryCoeff, Pi.add_apply, Pi.mul_apply,
    Finset.sum_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hex s le_rfl]
  simp_rw [hex _ (Nat.le_of_lt (Fin.isLt _)), Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Holomorphic covariant coefficients produce holomorphic ordinary coefficients on any
open subset of the upper half-plane; no holomorphic extension outside that domain is required. -/
theorem differentiableOn_covariantOrdinaryCoeff {U : TopologicalSpace.Opens ℂ}
    (hU : (U : Set ℂ) ⊆ {z | 0 < z.im}) (k : ℂ) (s : ℕ) (b : Fin s → ℍ → ℂ)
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

/-- The ordinary equation is `LinearEquation.ofLeadingNeZero` applied to
`covariantOrdinaryCoeff k s b`. Its lower coefficients are divided by `(2πi)⁻ˢ`. -/
def covariantOrdinaryEquation {U : TopologicalSpace.Opens ℂ} {s : ℕ}
    (hs : 0 < s) (hU : (U : Set ℂ) ⊆ {z | 0 < z.im}) (k : ℂ)
    (b : Fin s → ℍ → ℂ) (hb : ∀ j, DifferentiableOn ℂ (b j ∘ ofComplex) U) :
    LinearEquation U s :=
  LinearEquation.ofLeadingNeZero hs
    (fun m ↦ covariantOrdinaryCoeff k s b m ∘ ofComplex)
    (fun m ↦ differentiableOn_covariantOrdinaryCoeff hU k s b hb m)
    (fun z _ ↦ covariantOrdinaryCoeff_leading_ne_zero k s b (ofComplex z))

/-- Normalized lower coefficients of the ordinary equation. -/
@[simp] theorem covariantOrdinaryEquation_coeff_apply {U : TopologicalSpace.Opens ℂ} {s : ℕ}
    (hs : 0 < s) (hU : (U : Set ℂ) ⊆ {z | 0 < z.im}) (k : ℂ)
    (b : Fin s → ℍ → ℂ) (hb : ∀ j, DifferentiableOn ℂ (b j ∘ ofComplex) U)
    (j : Fin s) (z : U) :
    ((covariantOrdinaryEquation hs hU k b hb).coeff j).val z =
      covariantOrdinaryCoeff k s b j (ofComplex z) / ((2 * Real.pi * Complex.I)⁻¹ : ℂ) ^ s := by
  rw [covariantOrdinaryEquation, LinearEquation.ofLeadingNeZero_coeff_apply]
  simp only [Function.comp_apply, Fin.val_castSucc, Fin.val_last]
  rw [congrFun (covariantOrdinaryCoeff_leading k s b) (ofComplex z)]

/-- At a point with positive imaginary part, the ordinary expansion applies to an analytic
complex germ restricted to the upper half-plane. -/
theorem serreIter_monic_sum_ofComplex_eq_sum (k : ℂ) (s : ℕ) (b : Fin s → ℍ → ℂ)
    (y : ℂ → ℂ) {z : ℂ} (hz : 0 < z.im) (hy : AnalyticAt ℂ y z) :
    (serreIter k s (fun τ ↦ y τ) + ∑ j, b j * serreIter k j (fun τ ↦ y τ))
      (ofComplex z) =
      ∑ m : Fin (s + 1), covariantOrdinaryCoeff k s b m (ofComplex z) *
        iteratedDeriv m y z := by
  have hf := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex_of_im_pos y hz hy
  have he : ((fun τ : ℍ ↦ y τ) ∘ ofComplex) =ᶠ[𝓝 z] y :=
    (eventuallyEq_coe_comp_ofComplex hz).fun_comp y
  have h := serreIter_monic_sum_eq_sum_ordinary k s b (fun τ ↦ y τ) (ofComplex z) hf
  rw [Fin.sum_univ_eq_sum_range (fun m ↦
    covariantOrdinaryCoeff k s b m (ofComplex z) * iteratedDeriv m y z) (s + 1)]
  simpa only [ofComplex_apply_of_im_pos hz, he.iteratedDeriv_eq] using h

/-- `y` solves the normalized ordinary equation iff it is analytic on `U` and the monic
covariant equation `serreIter k s y + ∑ j, b j * serreIter k j y = 0` holds
at every point of `U`. -/
theorem isSolution_covariantOrdinaryEquation_iff {U : TopologicalSpace.Opens ℂ} {s : ℕ}
    (hs : 0 < s) (hU : (U : Set ℂ) ⊆ {z | 0 < z.im}) (k : ℂ)
    (b : Fin s → ℍ → ℂ) (hb : ∀ j, DifferentiableOn ℂ (b j ∘ ofComplex) U)
    (y : ℂ → ℂ) : (covariantOrdinaryEquation hs hU k b hb).IsSolution y ↔
      AnalyticOnNhd ℂ y U ∧ ∀ z ∈ U,
        (serreIter k s (fun τ ↦ y τ) + ∑ j, b j * serreIter k j (fun τ ↦ y τ))
      (ofComplex z) = 0 := by
  rw [covariantOrdinaryEquation, LinearEquation.isSolution_ofLeadingNeZero_iff]
  refine and_congr_right fun hy ↦ forall₂_congr fun z hz ↦ ?_
  rw [serreIter_monic_sum_ofComplex_eq_sum k s b y (hU hz) (hy z hz)]
  rfl

/-- For an analytic complex germ at a point with positive imaginary part, the coordinate
 equivalence records the covariant jets at that point. -/
theorem covariantJetEquiv_apply_ofComplex (k : ℂ) (s : ℕ) (y : ℂ → ℂ)
    {z : ℂ} (hz : 0 < z.im) (hy : AnalyticAt ℂ y z) :
    covariantJetEquiv k s (ofComplex z) (fun m ↦ iteratedDeriv m y z) =
      fun (j : Fin s) ↦ serreIter k j (fun τ ↦ y τ) (ofComplex z) := by
  have hf := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex_of_im_pos y hz hy
  have he : ((fun τ : ℍ ↦ y τ) ∘ ofComplex) =ᶠ[𝓝 z] y :=
    (eventuallyEq_coe_comp_ofComplex hz).fun_comp y
  simpa only [ofComplex_apply_of_im_pos hz, he.iteratedDeriv_eq] using
    covariantJetEquiv_apply_ordinaryJet k s (fun τ ↦ y τ) (ofComplex z) hf

/-- Initial covariant jets parametrize the solutions of the monic Serre equation on a simply
connected open subset `U` of the upper half-plane, at any point `a ∈ U`. This is the ordinary
initial-jet equivalence at `a` followed by the triangular Serre change of coordinates. -/
def covariantInitialJetEquiv {U : TopologicalSpace.Opens ℂ} {a : ℂ} {s : ℕ}
    (hsc : IsSimplyConnected (U : Set ℂ)) (ha : a ∈ U) (hs : 0 < s)
    (hU : (U : Set ℂ) ⊆ {z | 0 < z.im}) (k : ℂ) (b : Fin s → ℍ → ℂ)
    (hb : ∀ j, DifferentiableOn ℂ (b j ∘ ofComplex) U) :
    (covariantOrdinaryEquation hs hU k b hb).solutionSpace ≃ₗ[ℂ] (Fin s → ℂ) :=
  ((covariantOrdinaryEquation hs hU k b hb).initialJetEquivOfIsSimplyConnected hsc ha).trans
    (covariantJetEquiv k s (ofComplex a))

/-- The covariant initial jet of a solution has the changing-weight Serre iterates at `a` as
components. -/
@[simp]
theorem covariantInitialJetEquiv_apply {U : TopologicalSpace.Opens ℂ} {a : ℂ} {s : ℕ}
    (hsc : IsSimplyConnected (U : Set ℂ)) (ha : a ∈ U) (hs : 0 < s)
    (hU : (U : Set ℂ) ⊆ {z | 0 < z.im}) (k : ℂ) (b : Fin s → ℍ → ℂ)
    (hb : ∀ j, DifferentiableOn ℂ (b j ∘ ofComplex) U)
    (f : (covariantOrdinaryEquation hs hU k b hb).solutionSpace) :
    covariantInitialJetEquiv hsc ha hs hU k b hb f =
      fun j : Fin s ↦
        serreIter k j (fun τ ↦ HolomorphicFunctions.extend f.val τ) (ofComplex a) := by
  have hf : AnalyticAt ℂ (HolomorphicFunctions.extend f.val) a :=
    HolomorphicFunctions.analyticOnNhd_extend Subset.rfl f.val a ha
  have hj : (covariantOrdinaryEquation hs hU k b hb).initialJet ha f =
      fun j : Fin s ↦ iteratedDeriv j (HolomorphicFunctions.extend f.val) a :=
    funext fun j ↦ (covariantOrdinaryEquation hs hU k b hb).initialJet_apply ha f j
  rw [covariantInitialJetEquiv, LinearEquiv.trans_apply,
    LinearEquation.initialJetEquivOfIsSimplyConnected_apply, hj]
  exact covariantJetEquiv_apply_ofComplex k s _ (hU ha) hf

end TauCeti
