/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Coleman.TwistedEvaluation
public import TauCeti.NumberTheory.Cyclotomic.PadicTower.Comparison
public import TauCeti.NumberTheory.Padics.Module
import TauCeti.RingTheory.DeltaRing.PadicInt

/-!
# Coleman interpolation over the p-adic integers

In a Hausdorff algebraically closed extension of ℚₚ with continuous addition and
ℤₚ-action, Coleman interpolation identifies norm-compatible units with norm-fixed
series units. Under the level identifications the inverse evaluates at the chosen roots
minus one. Over a normed extension these values are given by `powerSeriesEval`.
See Coleman, *Division Values in Local Fields*, Theorem 16, and
Rodrigues Jacinto and Williams, *An introduction to p-adic L-functions*,
Lemma 10.9 and Theorem 10.13.
-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology
namespace TauCeti.padicCyclotomicField
variable (p : ℕ) [Fact p.Prime] (Ω : Type*)
local notation "K" => padicCyclotomicField p Ω
local notation "O" n:max => integralClosure ℤ_[p] (K n)

section Topological
variable [Field Ω] [Algebra ℚ_[p] Ω] [IsAlgClosed Ω] [Algebra ℤ_[p] Ω]
  [IsScalarTower ℤ_[p] ℚ_[p] Ω] [TopologicalSpace Ω] [T2Space Ω] [ContinuousAdd Ω]
  [ContinuousSMul ℤ_[p] Ω]

/-- Coleman's topological group isomorphism over the p-adic integers, transported
from the integral levels with the identity coefficient automorphism. -/
noncomputable def colemanInterpolation : unitNormLimit p Ω ≃ₜ* frobeniusNormFixedUnits ℤ_[p] p :=
  (unitNormLimitEquiv p Ω).trans
    ((Coleman.colemanInterpolation p ℤ_[p] Ω PadicInt.prime_p (RingEquiv.refl _)
      (by rw [RingEquiv.toRingHom_refl']; exact isFrobeniusLift_id_padicInt)).trans
      ((ContinuousMulEquiv.refl _).ofSubgroups _ _
        (by rw [correctedNormFixedUnits_refl]; exact Subgroup.map_id _)))

/-- Evaluating the interpolant gives the corresponding coordinate under `levelEquiv`. -/
@[simp] theorem eval_colemanInterpolation (u : unitNormLimit p Ω) (n : ℕ) :
    Coleman.eval p ℤ_[p] Ω (hΩ := NeZero.of_faithfulSMul ℚ_[p] Ω p) n
      (colemanInterpolation p Ω u : ℤ_[p]⟦X⟧ˣ) = levelEquiv p Ω n (u.val n) := by
  simp [colemanInterpolation]

/-- Under `levelEquiv`, each coordinate of inverse interpolation is evaluation. -/
@[simp] theorem levelEquiv_colemanInterpolation_symm (f : frobeniusNormFixedUnits ℤ_[p] p) (n : ℕ) :
    levelEquiv p Ω n (((colemanInterpolation p Ω).symm f).val n) =
      Coleman.eval p ℤ_[p] Ω (hΩ := NeZero.of_faithfulSMul ℚ_[p] Ω p) n f.val := by
  rw [← eval_colemanInterpolation, ContinuousMulEquiv.apply_symm_apply]

/-- The signed roots interpolate to `1 + X` at odd primes and `-(1 + X)` at 2. -/
@[simp] theorem colemanInterpolation_signedRoot :
    ((colemanInterpolation p Ω (signedRoot p Ω) : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧) =
      (-1) ^ (p + 1) * (1 + X) := by
  have h : unitNormLimitEquiv p Ω (signedRoot p Ω) =
      Coleman.signedRoot p ℤ_[p] Ω PadicInt.prime_p := by ext n; simp
  rw [colemanInterpolation, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.coe_ofSubgroups_apply, ContinuousMulEquiv.refl_apply, h,
    Coleman.colemanInterpolation_signedRoot]

/-- The evaluations at all levels characterize the interpolant among integral series. -/
theorem colemanInterpolation_eq_iff_eval (u : unitNormLimit p Ω) (f : ℤ_[p]⟦X⟧) :
    ((colemanInterpolation p Ω u : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧) = f ↔
      ∀ n, Coleman.eval p ℤ_[p] Ω (hΩ := NeZero.of_faithfulSMul ℚ_[p] Ω p) n f =
        levelEquiv p Ω n (u.val n) := by
  simp [colemanInterpolation, Coleman.colemanInterpolation_eq_iff]

end Topological

variable [NormedField Ω] [NormedAlgebra ℚ_[p] Ω] [IsAlgClosed Ω] [Algebra ℤ_[p] Ω]
  [IsScalarTower ℤ_[p] ℚ_[p] Ω]

/-- The tower values determine the interpolant among all integral power series. -/
theorem colemanInterpolation_eq_iff (u : unitNormLimit p Ω) (f : ℤ_[p]⟦X⟧) :
    ((colemanInterpolation p Ω u : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧) = f ↔
      ∀ n, powerSeriesEval p Ω n f = (u.val n).val := by
  simp only [colemanInterpolation_eq_iff_eval, ← levelEquiv_powerSeriesEval,
    (levelEquiv p Ω _).injective.eq_iff]

/-- Evaluation of the interpolating series recovers each coordinate. -/
@[simp] theorem powerSeriesEval_colemanInterpolation (u : unitNormLimit p Ω) (n : ℕ) :
    powerSeriesEval p Ω n (colemanInterpolation p Ω u : ℤ_[p]⟦X⟧ˣ) = (u.val n).val :=
  (levelEquiv p Ω n).injective (by simp)

/-- The inverse map sends a series to its values on the tower. -/
@[simp] theorem coe_colemanInterpolation_symm (f : frobeniusNormFixedUnits ℤ_[p] p) (n : ℕ) :
    (((colemanInterpolation p Ω).symm f).val n : O n) = powerSeriesEval p Ω n f.val :=
  (levelEquiv p Ω n).injective (by simp)

end TauCeti.padicCyclotomicField
