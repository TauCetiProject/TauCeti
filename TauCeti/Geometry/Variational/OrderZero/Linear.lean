/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.OrderZero.Bracket
public import TauCeti.Topology.Algebra.Support

/-!
# Linear smearings of the phase field

The density `σ(X(x), y)` defines an integral whenever its value at the reference
is compactly supported. The Hamiltonian field is `X` itself, so the domain test
is strictly stronger. Compactly supported smearings act by translations and have
constant mutual brackets.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace TauCeti.OrderZero

variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b X Y : S → E} (σ : SymplecticForm E)
  (hX : ContDiff ℝ ∞ X) (hb : HasCompactSupport (fun x ↦ σ (X x) (b x)))

/-- The density `(x, y) ↦ σ (X x) y`, with compact support required only along `b`. -/
def linearDensity : densities b := by
  let L := σ.toBilinForm.toContinuousBilinearMap
  exact ⟨fun x y ↦ σ (X x) y, mem_densities_iff.mpr
    ⟨(L.contDiff.comp (hX.comp contDiff_fst)).clm_apply contDiff_snd, hb⟩⟩

@[simp] theorem linearDensity_apply (x : S) (y : E) :
    (linearDensity σ hX hb).val x y = σ (X x) y :=
  (rfl)

theorem verticalDeriv_linearDensity (x : S) (y : E) :
    verticalDeriv b (linearDensity σ hX hb) x y =
      σ.toBilinForm.toContinuousBilinearMap (X x) := by
  rw [verticalDeriv_apply]
  exact (σ.toBilinForm.toContinuousBilinearMap (X x)).hasFDerivAt.fderiv

variable [FiniteDimensional ℝ S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {μ : Measure S} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

@[simp] theorem hamiltonianField_linearDensity (hne : (sections b).Nonempty) (s : S → E) :
    hamiltonianField σ ((integralMap μ b).rangeRestrict (linearDensity σ hX hb)) hne s =
      X := by
  funext x
  rw [hamiltonianField_integralMap]
  exact σ.hamiltonianVectorField_apply_left (X x) (s x)

/-- A linear density is admissible exactly when its smearing field has compact support. -/
theorem linearDensity_mem_admissible_iff (hne : (sections b).Nonempty) :
    (integralMap μ b).rangeRestrict (linearDensity σ hX hb) ∈ admissible μ hne ↔
      HasCompactSupport X := by
  rw [mem_admissible_iff, ← hasCompactSupport_hamiltonianField_iff σ _ hne
    (EventuallyEq.rfl : b =ᶠ[coclosedCompact S] b), hamiltonianField_linearDensity]

variable (μ) (hne : (sections b).Nonempty) (hc : HasCompactSupport X)

/-- A linear observable generating translation by a compact perturbation. -/
def smear : admissible μ hne :=
  ⟨_, (linearDensity_mem_admissible_iff σ hX (b := b)
    (hc.mono_of_eq_zero fun x hx ↦ by simp [hx]) hne).mpr hc⟩

variable {μ hne}

theorem smear_val :
    (smear σ hX μ hne hc).val =
      (integralMap μ b).rangeRestrict (linearDensity σ hX
        (hc.mono_of_eq_zero fun x hx ↦ by simp [hx])) :=
  (rfl)

@[simp] theorem smear_apply (t : sections b) :
    (smear σ hX μ hne hc).val.val t = ∫ x, σ (X x) (t.val x) ∂μ := by
  rw [smear_val, LinearMap.codRestrict_apply, integralMap_apply]
  simp only [linearDensity_apply]

@[simp] theorem hamiltonianField_smear (s : S → E) :
    hamiltonianField σ (smear σ hX μ hne hc).val hne s = X := by
  rw [smear_val, hamiltonianField_linearDensity]

/-- The integrated bracket density of `F` with the smearing of `X` is
`∫ x, euler μ hne F x (t x) (X x) ∂μ`. -/
theorem integralMap_bracketDensity_smear (F : LinearMap.range (integralMap μ b))
    (t : sections b) :
    integralMap μ b (bracketDensity σ F (smear σ hX μ hne hc)) t =
      ∫ x, euler μ hne F x (t.val x) (X x) ∂μ := by
  rw [integralMap_bracketDensity_apply, hamiltonianField_smear]

/-- Bracketing with a compact smearing integrates the Euler covector against its field. -/
theorem bracket_smear (F : admissible μ hne) (t : sections b) :
    (bracket σ F (smear σ hX μ hne hc)).val.val t =
      ∫ x, euler μ hne F.val x (t.val x) (X x) ∂μ := by
  rw [bracket_val, LinearMap.codRestrict_apply, integralMap_bracketDensity_smear]

/-- Two compact smearings have a constant bracket, the integrated symplectic pairing. -/
theorem bracket_smear_smear (hY : ContDiff ℝ ∞ Y) (hk : HasCompactSupport Y)
    (t : sections b) :
    (bracket σ (smear σ hX μ hne hc) (smear σ hY μ hne hk)).val.val t =
      ∫ x, σ (X x) (Y x) ∂μ := by
  rw [bracket_smear]
  apply integral_congr_ae
  filter_upwards with x
  rw [← apply_hamiltonianField σ _ hne t.val x (Y x), hamiltonianField_smear]

end TauCeti.OrderZero
