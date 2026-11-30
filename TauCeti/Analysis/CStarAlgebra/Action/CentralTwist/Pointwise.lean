/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.L1
public import TauCeti.Analysis.CStarAlgebra.Action.Convolution.Pointwise

/-!
# Pointwise formulas for Bochner `L¹` cocycle-twisted convolution and involution

On a locally compact topological group `G` with a regular left Haar measure `μ`,
`TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.L1` defines `CentralCocycle.convolutionL1` and
`CentralCocycle.involutionL1` on Bochner `Lp A 1 μ`. This file records their almost-everywhere
pointwise integral and modular-weight formulas for arbitrary `L¹` classes and integrable
representatives, without assuming σ-compactness of `G` or second countability:

* `TauCeti.CStarAction.CentralCocycle.coeFn_involutionL1`,
  `TauCeti.CStarAction.CentralCocycle.coeFn_involutionL1_of_ae_eq`,
  `TauCeti.CStarAction.CentralCocycle.involutionL1_toL1_ae_eq`: almost-everywhere modular-weighted
  formula for `ω.involutionL1 μ`.
* `TauCeti.CStarAction.CentralCocycle.coeFn_convolutionL1`,
  `TauCeti.CStarAction.CentralCocycle.coeFn_convolutionL1_of_ae_eq`,
  `TauCeti.CStarAction.CentralCocycle.convolutionL1_toL1_ae_eq`: when `G` is also Hausdorff
  (`[T2Space G]`), almost-everywhere integral formula for `ω.convolutionL1 μ`.

## References

* Judith A. Packer and Iain Raeburn, *Twisted crossed products of C*-algebras*, Math. Proc.
  Cambridge Philos. Soc. 106 (1989), 293–311, Section 2.
* Dana P. Williams, *Crossed Products of C*-Algebras*, Chapter 2.
-/

public section

noncomputable section

open MeasureTheory
open scoped MultiplierAlgebra

namespace TauCeti.CStarAction

section RegularHaar

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  {α : CStarAction G A} (ω : CentralCocycle α) {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

namespace CentralCocycle

/-- For a regular Haar measure, the cocycle-twisted `L¹` involution is represented almost
everywhere by
`s ↦ ((Measure.modularCharacter s : ℝ) : ℂ) • (star (ω.value s s⁻¹)).fst (α s (star (f s⁻¹)))`. -/
theorem coeFn_involutionL1 (f : Lp A 1 μ) :
    ω.involutionL1 μ f =ᵐ[μ] fun s =>
      ((Measure.modularCharacter s : ℝ) : ℂ) •
        (star (ω.value s s⁻¹ : 𝓜(ℂ, A))).fst (α s (star (f s⁻¹))) := by
  filter_upwards [ω.coeFn_involutionL1_eq_twistedInvolutionL1 f,
    α.coeFn_twistedInvolutionL1 f] with s h₁ h₂
  rw [h₁, h₂, ← Complex.coe_smul, map_smul]

/-- Representative-independent almost-everywhere formula for `ω.involutionL1 μ f` against a
regular Haar measure. -/
theorem coeFn_involutionL1_of_ae_eq {f₀ : G → A} {f : Lp A 1 μ} (hf₀ : f =ᵐ[μ] f₀) :
    ω.involutionL1 μ f =ᵐ[μ] fun s =>
      ((Measure.modularCharacter s : ℝ) : ℂ) •
        (star (ω.value s s⁻¹ : 𝓜(ℂ, A))).fst (α s (star (f₀ s⁻¹))) := by
  filter_upwards [ω.coeFn_involutionL1 f,
    (Measure.quasiMeasurePreserving_inv_of_regular μ).ae hf₀] with s h₁ h₂
  rw [h₁, h₂]

/-- Almost-everywhere formula for `ω.involutionL1` applied to the `L¹` class of an integrable
function `f₀` against a regular Haar measure. -/
theorem involutionL1_toL1_ae_eq {f₀ : G → A} (hf₀ : Integrable f₀ μ) :
    ω.involutionL1 μ (hf₀.toL1 f₀) =ᵐ[μ] fun s =>
      ((Measure.modularCharacter s : ℝ) : ℂ) •
        (star (ω.value s s⁻¹ : 𝓜(ℂ, A))).fst (α s (star (f₀ s⁻¹))) :=
  ω.coeFn_involutionL1_of_ae_eq hf₀.coeFn_toL1

section PointwiseConvolution

variable [T2Space G]

/-- **Pointwise representation of `CentralCocycle.convolutionL1` on regular Haar groups.**
On a locally compact Hausdorff group with a regular Haar measure `μ` (without σ-compactness or
second countability), for `f, g : Lp A 1 μ`, `ω.convolutionL1 μ f g` agrees `μ`-almost everywhere
with the pointwise cocycle-twisted convolution integral
`s ↦ ∫ r, (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (f r * α r (g (r⁻¹ * s))) ∂μ`. -/
theorem coeFn_convolutionL1 (f g : Lp A 1 μ) :
    ω.convolutionL1 μ f g =ᵐ[μ] fun s =>
      ∫ r, (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (f r * α r (g (r⁻¹ * s))) ∂μ := by
  rw [ω.convolutionL1_eq_convolutionL1With]
  exact α.coeFn_convolutionL1With (fun r t => (ω.value r t : 𝓜(ℂ, A)).snd)
    (fun _ => ω.continuous_snd_apply continuous_fst continuous_snd continuous_const)
    (fun _ _ => DoubleCentralizer.norm_unitary_snd_le_one _) f g

/-- Representative-independent almost-everywhere formula for `ω.convolutionL1 μ f g` against a
regular Haar measure on a locally compact Hausdorff group. -/
theorem coeFn_convolutionL1_of_ae_eq {f₀ g₀ : G → A} {f g : Lp A 1 μ}
    (hf₀ : f =ᵐ[μ] f₀) (hg₀ : g =ᵐ[μ] g₀) :
    ω.convolutionL1 μ f g =ᵐ[μ] fun s =>
      ∫ r, (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (f₀ r * α r (g₀ (r⁻¹ * s))) ∂μ := by
  rw [ω.convolutionL1_eq_convolutionL1With]
  exact α.coeFn_convolutionL1With_of_ae_eq (fun r t => (ω.value r t : 𝓜(ℂ, A)).snd)
    (fun _ => ω.continuous_snd_apply continuous_fst continuous_snd continuous_const)
    (fun _ _ => DoubleCentralizer.norm_unitary_snd_le_one _) hf₀ hg₀

/-- Almost-everywhere formula for `ω.convolutionL1` applied to the `L¹` classes of two integrable
functions `f₀` and `g₀` against a regular Haar measure on a locally compact Hausdorff group. -/
theorem convolutionL1_toL1_ae_eq {f₀ g₀ : G → A} (hf₀ : Integrable f₀ μ)
    (hg₀ : Integrable g₀ μ) :
    ω.convolutionL1 μ (hf₀.toL1 f₀) (hg₀.toL1 g₀) =ᵐ[μ] fun s =>
      ∫ r, (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (f₀ r * α r (g₀ (r⁻¹ * s))) ∂μ := by
  rw [ω.convolutionL1_eq_convolutionL1With]
  exact α.convolutionL1With_toL1_ae_eq (fun r t => (ω.value r t : 𝓜(ℂ, A)).snd)
    (fun _ => ω.continuous_snd_apply continuous_fst continuous_snd continuous_const)
    (fun _ _ => DoubleCentralizer.norm_unitary_snd_le_one _) hf₀ hg₀

end PointwiseConvolution

end CentralCocycle

end RegularHaar

end TauCeti.CStarAction
