/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.OrderZero.Bracket

/-!
# Linear probes of the phase field

The density `σ(X(x), y)` defines an integral whenever its value at the reference
is compactly supported. The Hamiltonian field is `X` itself, so the domain test
is strictly stronger. Compactly supported probes act by translations and have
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

/-- Linear in the field, with the support condition imposed only on the value
at the reference. -/
def linearDensity : densities b := by
  let L := σ.toBilinForm.toContinuousBilinearMap
  exact ⟨fun x y ↦ σ (X x) y,
    (L.contDiff.comp (hX.comp contDiff_fst)).clm_apply contDiff_snd, hb⟩

theorem linearDensity_apply (x : S) (y : E) :
    (linearDensity σ hX hb).val x y = σ (X x) y :=
  (rfl)

theorem vertical_linearDensity (x : S) (y : E) :
    vertical b (linearDensity σ hX hb) x y =
      σ.toBilinForm.toContinuousBilinearMap (X x) := by
  rw [vertical_apply]
  exact (σ.toBilinForm.toContinuousBilinearMap (X x)).hasFDerivAt.fderiv

variable [FiniteDimensional ℝ S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {μ : Measure S} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

theorem hamiltonianField_linearDensity (hne : (sections b).Nonempty) (s : S → E) :
    hamiltonianField σ ((integralMap μ b).rangeRestrict (linearDensity σ hX hb)) hne s =
      X := by
  funext x
  rw [hamiltonianField_apply, euler_integralMap, vertical_linearDensity]
  exact σ.isInvertible_toContinuousBilinearMap.inverse_apply_self _

theorem linearDensity_mem_admissible_iff (hne : (sections b).Nonempty) :
    (integralMap μ b).rangeRestrict (linearDensity σ hX hb) ∈ admissible μ hne ↔
      HasCompactSupport X := by
  rw [mem_admissible_iff, ← hasCompactSupport_hamiltonianField_iff σ _ hne
    (EventuallyEq.rfl : b =ᶠ[coclosedCompact S] b), hamiltonianField_linearDensity]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [OpensMeasurableSpace S] in
private theorem compact_pairing (hc : HasCompactSupport X) (b : S → E) :
    HasCompactSupport (fun x ↦ σ (X x) (b x)) := by
  rw [hasCompactSupport_iff_eventuallyEq]
  filter_upwards [hasCompactSupport_iff_eventuallyEq.mp hc] with x hx
  change X x = 0 at hx
  simp [hx]

variable (μ) (hne : (sections b).Nonempty) (hc : HasCompactSupport X)

/-- A linear observable generating translation by a compact perturbation. -/
def smear : admissible μ hne :=
  ⟨_, (linearDensity_mem_admissible_iff σ hX (compact_pairing σ hc b) hne).mpr hc⟩

variable {μ hne}

theorem smear_apply (t : sections b) :
    (smear σ hX μ hne hc).val.val t = ∫ x, σ (X x) (t.val x) ∂μ := by
  change integralMap μ b (linearDensity σ hX (compact_pairing σ hc b)) t = _
  simp only [integralMap_apply, linearDensity_apply]

theorem hamiltonianField_smear (s : S → E) :
    hamiltonianField σ (smear σ hX μ hne hc).val hne s = X :=
  hamiltonianField_linearDensity σ hX (compact_pairing σ hc b) hne s

theorem bracket_smear (F : admissible μ hne) (t : sections b) :
    (bracket σ F (smear σ hX μ hne hc)).val.val t =
      ∫ x, euler μ hne F.val x (t.val x) (X x) ∂μ := by
  rw [bracket_apply, hamiltonianField_smear]

theorem bracket_smear_smear (hY : ContDiff ℝ ∞ Y) (hk : HasCompactSupport Y)
    (t : sections b) :
    (bracket σ (smear σ hX μ hne hc) (smear σ hY μ hne hk)).val.val t =
      ∫ x, σ (X x) (Y x) ∂μ := by
  rw [bracket_smear]
  apply integral_congr_ae
  filter_upwards with x
  rw [← apply_hamiltonianField σ _ hne t.val x (Y x), hamiltonianField_smear]

end TauCeti.OrderZero
