/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Wigner
public import TauCeti.Analysis.Fourier.LpSpace.PartialFourier
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Tactic.Module

/-!
# From Weyl symbols to kernels

An inverse Fourier transform in momentum followed by the change to midpoint and
displacement gives a unitary map on product L². It takes the Wigner distribution
of two signals to their elementary kernel, with the second signal conjugated.
This fixes the order of the two arguments in the weak Weyl formula.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped FourierTransform InnerProductSpace ComplexConjugate ENNReal

namespace TauCeti.TimeFrequencyAnalysis

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The output and input variables of a kernel expressed as midpoint and displacement. -/
def weylCoords : (E × E) ≃L[ℝ] (E × E) :=
  (((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E).prodSliceCoords).symm.trans
    (ContinuousLinearEquiv.prodComm ℝ E E)

@[simp] theorem weylCoords_apply (x : E × E) :
    weylCoords x = ((2 : ℝ)⁻¹ • (x.1 + x.2), x.1 - x.2) := by
  simp [weylCoords]
  module

@[simp] theorem weylCoords_symm_apply (z : E × E) :
    weylCoords.symm z = (z.1 + (2 : ℝ)⁻¹ • z.2, z.1 - (2 : ℝ)⁻¹ • z.2) := by
  simp [weylCoords]
  module

end Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "K" => Lp ℂ 2 (volume : Measure (E × E))

/-- The inverse substitution `(q,r) ↦ (q + r/2, q - r/2)` preserves product volume. -/
theorem measurePreserving_weylCoords_symm :
    MeasurePreserving (weylCoords (E := E)).symm volume volume := by
  have h₂ := (MeasurePreserving.id (volume : Measure E)).skew_product
    (μc := volume) (μd := volume) (g := fun s r : E ↦ s - r)
    (by fun_prop) (Filter.Eventually.of_forall fun s ↦
      (Measure.measurePreserving_sub_left volume s).map_eq)
  convert h₂.comp (measurePreserving_add_comp_prod volume volume
    (g := fun r : E ↦ (2 : ℝ)⁻¹ • r) (by fun_prop)) using 1
  funext z
  simp
  module

/-- Passing from `(s,t)` to the midpoint and displacement `((s+t)/2, s-t)` preserves volume. -/
theorem measurePreserving_weylCoords :
    MeasurePreserving (weylCoords (E := E)) volume volume :=
  measurePreserving_weylCoords_symm.symm weylCoords.symm.toHomeomorph.toMeasurableEquiv

/-- The unitary change from a square-integrable Weyl symbol to its integral kernel. -/
def weylKernel : K ≃ₗᵢ[ℂ] K :=
  Lp.inverseFourierSnd.trans (Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_weylCoords
    measurePreserving_weylCoords_symm (Filter.Eventually.of_forall weylCoords.apply_symm_apply))

theorem coeFn_weylKernel (a : K) :
    ⇑(weylKernel a) =ᵐ[volume] ⇑(Lp.inverseFourierSnd a) ∘ weylCoords :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ measurePreserving_weylCoords
    measurePreserving_weylCoords_symm (Filter.Eventually.of_forall weylCoords.apply_symm_apply) _

/-- Recover the symbol by writing the kernel in midpoint and displacement coordinates
and taking the forward Fourier transform in the displacement. -/
theorem weylKernel_symm_apply (b : K) :
    weylKernel.symm b = Lp.inverseFourierSnd.symm
      (Lp.compMeasurePreserving weylCoords.symm measurePreserving_weylCoords_symm b) := by
  rw [weylKernel, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]
  exact congrArg Lp.inverseFourierSnd.symm (Lp.compMeasurePreservingₗᵢEquiv_symm_apply ℂ _ _ _ b)

/-- The kernel of a Wigner symbol is the product of the signal with the conjugate window. -/
@[simp] theorem weylKernel_wignerL2 (f g : H) :
    weylKernel (wignerL2 f g) = Lp.prodMul f (star g) := by
  rw [← LinearIsometryEquiv.eq_symm_apply, weylKernel_symm_apply,
    LinearIsometryEquiv.eq_symm_apply]
  refine Lp.inverseFourierSnd_eq (u := fun z ↦
    f (z.1 + (2 : ℝ)⁻¹ • z.2) * conj (g (z.1 - (2 : ℝ)⁻¹ • z.2))) ?_
    (Filter.Eventually.of_forall (integrable_wigner_slice f g)) ?_
  · refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
    have he : ⇑(Lp.prodMul f (star g)) =ᵐ[volume] fun x ↦ f x.1 * conj (g x.2) := by
      filter_upwards [Lp.coeFn_prodMul f (star g),
        Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_star g)] with x hx hg
      simp only [Function.comp_apply] at hg
      simp [hx, hg]
    simpa [Function.comp_def, Measure.volume_eq_prod] using
      measurePreserving_weylCoords_symm.quasiMeasurePreserving.ae_eq_comp he
  · exact (coeFn_wignerL2 f g).trans
      (Filter.Eventually.of_forall fun z ↦ wigner_eq_fourier f g z.1 z.2)

end TauCeti.TimeFrequencyAnalysis
