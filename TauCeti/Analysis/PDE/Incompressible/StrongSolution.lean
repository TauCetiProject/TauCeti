/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakLaplacianLp
public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
public import TauCeti.Data.ENNReal.Inv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.GraphStep.SobolevEmbedding

/-!
# Strong solutions of the Navier–Stokes equations

A weak solution `u` of the Navier–Stokes equations on `(a, b)` is *strong*
(`TauCeti.IsNavierStokesStrongSolution`) if its gradient lies in `L^∞(a, b; L²)` and its
Laplacian, in the sense of distributions, lies in `L²(a, b; L²)`. On the whole space a field of
`L²` whose Laplacian lies in `L²` is a field of `H²`, so the strong solutions are the weak
solutions in `L^∞(a, b; H¹) ∩ L²(a, b; H²)`.

In dimension three Sobolev's inequality `‖u‖₆ ≤ C ‖∇u‖₂` puts every time-dependent field of
`H¹_σ` with gradient in `L^∞(L²)`, in particular a strong solution, in `L^∞(L⁶)`
(`TauCeti.exists_memLp_top_six_of_memLp_weakFDerivL`), and so a strong solution in
`L⁴(a, b; L⁶)` on the bounded interval `(a, b)`
(`TauCeti.IsNavierStokesStrongSolution.exists_memLp_four_six`). Strong solutions restrict to
shorter intervals (`TauCeti.IsNavierStokesStrongSolution.mono`). This is the Prodi–Serrin class
with `(q, r) = (4, 6)`, since `2 / 4 + 3 / 6 = 1`, so weak–strong uniqueness applies to strong
solutions in dimension three.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set TopologicalSpace SolenoidalW1p
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Strong solutions of the Navier–Stokes equations** on `(a, b)`: weak solutions whose gradient
lies in `L^∞(a, b; L²)` and whose Laplacian, in the sense of distributions, lies in
`L²(a, b; L²)`. On the whole space `{u ∈ L² : Δu ∈ L²}` is `H²`, so these are the weak solutions
in `L^∞(a, b; H¹) ∩ L²(a, b; H²)`. -/
structure IsNavierStokesStrongSolution (ν : ℝ) (f : ℝ → Lp E 2 (volume : Measure E))
    (u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) (a b : ℝ)
    (u : ℝ → SolenoidalW1p E 2 (volume : Measure E)) : Prop
    extends IsNavierStokesWeakSolution ν f u₀ a b u where
  /-- The gradient of a strong solution lies in `L^∞(a, b; L²)`. -/
  memLp_weakFDerivL_top :
    MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) ∞ (volume.restrict (Ioo a b))
  /-- The Laplacian of a strong solution lies in `L²(a, b; L²)`. -/
  exists_memLp_laplacian : ∃ L : ℝ → Lp E 2 (volume : Measure E),
    MemLp L 2 (volume.restrict (Ioo a b)) ∧ ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), L t) ∈ (weakLaplacianLp E E 2).graph

/-- **Sobolev's inequality along a time-dependent field.** In dimension three, a time-dependent
field `u` of `H¹_σ` whose gradient lies in `L^∞(L²)` agrees at every time with a function in
`L^∞(L⁶)`, by Sobolev's inequality `‖u‖₆ ≤ C ‖∇u‖₂`
(`TauCeti.WeakDerivStep.norm_sobolevEmbeddingTopL_apply_le`). -/
theorem exists_memLp_top_six_of_memLp_weakFDerivL (hd : finrank ℝ E = 3) {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {u : α → SolenoidalW1p E 2 (volume : Measure E)}
    (hu : AEStronglyMeasurable u μ) (hDu : MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) ∞ μ) :
    ∃ w : α → Lp E 6 (volume : Measure E), MemLp w ∞ μ ∧
      ∀ t, ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] w t := by
  have hexp : (6 : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹ := by
    rw [hd, ← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  set S := WeakDerivStep.sobolevEmbeddingTopL (F := E) ENNReal.ofNat_ne_top hexp
  refine ⟨fun t ↦ S (subtypeₗᵢ E 2 volume (u t)),
    hDu.of_le_mul (c := sobolevConst (finrank ℝ E) (2 : ℝ≥0∞).toReal)
      ((S.continuous.comp (subtypeₗᵢ E 2 volume).continuous).comp_aestronglyMeasurable hu)
      (.of_forall fun t ↦ ?_), fun t ↦ ?_⟩
  · have h := WeakDerivStep.norm_sobolevEmbeddingTopL_apply_le ENNReal.ofNat_ne_top hexp
      (subtypeₗᵢ E 2 volume (u t))
    rwa [norm_weakFDeriv_subtypeₗᵢ] at h
  · rw [← coeFn_prev_subtypeₗᵢ]
    exact (WeakDerivStep.coeFn_sobolevEmbeddingTopL _ _ _).symm

namespace IsNavierStokesStrongSolution

variable {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}

/-- **Restriction in time.** A strong solution on `(a, b)` is a strong solution on `(a, b')` for
every `b' ≤ b`. -/
theorem mono (h : IsNavierStokesStrongSolution ν f u₀ a b u) {b' : ℝ} (hb : b' ≤ b) :
    IsNavierStokesStrongSolution ν f u₀ a b' u where
  toIsNavierStokesWeakSolution := h.toIsNavierStokesWeakSolution.mono hb
  memLp_weakFDerivL_top := h.memLp_weakFDerivL_top.mono_measure
    (Measure.restrict_mono (Ioo_subset_Ioo_right hb) le_rfl)
  exists_memLp_laplacian := by
    obtain ⟨L, hL, hLu⟩ := h.exists_memLp_laplacian
    exact ⟨L, hL.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hb) le_rfl),
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hb) hLu⟩

/-- **A strong solution in dimension three lies in the Prodi–Serrin class `(q, r) = (4, 6)`.** By
Sobolev's inequality `‖u‖₆ ≤ C ‖∇u‖₂`, a strong solution agrees almost everywhere on `(a, b)` with
a function in `L^∞(a, b; L⁶)` (`TauCeti.exists_memLp_top_six_of_memLp_weakFDerivL`), which lies in
`L⁴(a, b; L⁶)` because `(a, b)` is bounded. The exponents satisfy `2 / 4 + 3 / 6 = 1`. -/
theorem exists_memLp_four_six (hd : finrank ℝ E = 3)
    (h : IsNavierStokesStrongSolution ν f u₀ a b u) :
    ∃ w : ℝ → Lp E 6 (volume : Measure E), MemLp w 4 (volume.restrict (Ioo a b)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] w t := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨w, hw, huw⟩ := exists_memLp_top_six_of_memLp_weakFDerivL hd
    h.memLp.aestronglyMeasurable h.memLp_weakFDerivL_top
  exact ⟨w, hw.mono_exponent le_top, .of_forall huw⟩

end IsNavierStokesStrongSolution

end TauCeti
