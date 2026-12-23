/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Coleman.TwistedEvaluation
public import TauCeti.NumberTheory.LocalField.Unramified.Padic

/-!
# Coleman interpolation over a finite unramified extension of the p-adic field

Arithmetic Frobenius on the integers gives the coefficient automorphism.
At level `n`, its root-fixing extension acts `n` times on the input coordinate.
The ambient algebraically closed field is Hausdorff with continuous addition and a faithful,
continuous scalar action. On Teichmüller lifts arithmetic Frobenius acts by p-th powers.
See Coleman, *Division Values in Local Fields*, Theorem 16 and Corollary 17.
-/

public section

open ValuativeRel PowerSeries
open scoped PowerSeries.WithPiTopology
namespace TauCeti.Coleman
variable (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra ℚ_[p] E] [ValuativeExtension ℚ_[p] E]
  [IsUnramified ℚ_[p] E]
open TauCeti.IsUnramified
local notation "σ" => AlgEquiv.toRingEquiv (integerFrobenius ℚ_[p] E)

/-- The corrected norm fixes the Teichmüller constants. -/
theorem units_map_C_teichmuller_mem_correctedNormFixedUnits (a : 𝓀[E]ˣ) :
    Units.map (C : 𝒪[E] →+* 𝒪[E]⟦X⟧).toMonoidHom (teichmuller 𝒪[E] a) ∈
      correctedNormFixedUnits p σ := by
  rw [units_map_C_mem_correctedNormFixedUnits_iff p _ (.of_ne_zero (prime_natCast p E).ne_zero)]
  rw [coe_teichmuller_apply, AlgEquiv.coe_toRingEquiv, integerFrobenius_teichmullerLift,
    _root_.Padic.natCard_residueField]

variable (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra 𝒪[E] Ω] [FaithfulSMul 𝒪[E] Ω]
  [TopologicalSpace Ω] [T2Space Ω] [ContinuousAdd Ω] [ContinuousSMul 𝒪[E] Ω]

/-- The topological interpolation isomorphism for an unramified p-adic field. -/
noncomputable def unramifiedInterpolation :
    unitNormLimit p 𝒪[E] Ω ≃ₜ* correctedNormFixedUnits p σ :=
  colemanInterpolation p 𝒪[E] Ω (prime_natCast p E) σ (isFrobeniusLift_integerFrobenius p E)

/-- Unramified interpolation specializes Coleman interpolation to arithmetic Frobenius. -/
theorem unramifiedInterpolation_def :
    unramifiedInterpolation p E Ω =
      colemanInterpolation p 𝒪[E] Ω (prime_natCast p E) σ
        (isFrobeniusLift_integerFrobenius p E) := (rfl)

local notation "hpΩ" => @NeZero.of_faithfulSMul 𝒪[E] Ω _ _ _ _ _ p
  (NeZero.mk (Prime.ne_zero (prime_natCast p E)))

/-- Twisted evaluation cancels unramified interpolation on each unit coordinate. -/
@[simp] theorem twistedEval_unramifiedInterpolation (u : unitNormLimit p 𝒪[E] Ω) (n : ℕ) :
    twistedEval p 𝒪[E] Ω (hΩ := hpΩ) σ n
      (unramifiedInterpolation p E Ω u) = u.val n := by
  rw [unramifiedInterpolation_def, twistedEval_colemanInterpolation]

/-- Evaluating the interpolant at level `n` applies the root-fixing lift of arithmetic
Frobenius `n` times to the input coordinate. -/
@[simp] theorem eval_unramifiedInterpolation (u : unitNormLimit p 𝒪[E] Ω) (n : ℕ) :
    eval p 𝒪[E] Ω (hΩ := hpΩ) n (unramifiedInterpolation p E Ω u : 𝒪[E]⟦X⟧ˣ) =
      (liftEquiv p 𝒪[E] Ω (prime_natCast p E) σ n)^[n] (u.val n).val := by
  rw [unramifiedInterpolation_def, eval_colemanInterpolation]

/-- The twisted values at all levels characterize the unramified interpolant
among all integral power series. -/
theorem unramifiedInterpolation_eq_iff (u : unitNormLimit p 𝒪[E] Ω) (f : 𝒪[E]⟦X⟧) :
    ((unramifiedInterpolation p E Ω u : 𝒪[E]⟦X⟧ˣ) : 𝒪[E]⟦X⟧) = f ↔
      ∀ n, eval p 𝒪[E] Ω (hΩ := hpΩ) n f =
        (liftEquiv p 𝒪[E] Ω (prime_natCast p E) σ n)^[n] (u.val n).val := by
  rw [unramifiedInterpolation_def, colemanInterpolation_eq_iff]

/-- Inverse interpolation applies the root-fixing lift of inverse arithmetic Frobenius
`n` times to the series value at level `n`. -/
@[simp] theorem coe_unramifiedInterpolation_symm
    (f : correctedNormFixedUnits p σ) (n : ℕ) :
    ((unramifiedInterpolation p E Ω).symm f).val n =
      twistedEval p 𝒪[E] Ω (hΩ := hpΩ) σ n f := by
  rw [unramifiedInterpolation_def, coe_colemanInterpolation_symm]

/-- The system attached to a Teichmüller constant has the inverse twists on its coordinates. -/
@[simp↓] theorem coe_unramifiedInterpolation_symm_teichmuller (a : 𝓀[E]ˣ) (n : ℕ) :
    (((unramifiedInterpolation p E Ω).symm
      ⟨_, units_map_C_teichmuller_mem_correctedNormFixedUnits p E a⟩).val n : level p 𝒪[E] Ω n) =
        algebraMap 𝒪[E] (level p 𝒪[E] Ω n)
          ((σ).symm^[n] (teichmullerLift E a)) := by
  have h : Function.Semiconj (algebraMap 𝒪[E] (level p 𝒪[E] Ω n)) (σ).symm
      (liftEquiv p 𝒪[E] Ω (prime_natCast p E) σ n).symm := by
    intro x
    rw [liftEquiv_symm, liftEquiv_algebraMap]
  rw [coe_unramifiedInterpolation_symm, coe_twistedEval p 𝒪[E] Ω (prime_natCast p E),
    h.iterate_right n]
  simp

end TauCeti.Coleman
