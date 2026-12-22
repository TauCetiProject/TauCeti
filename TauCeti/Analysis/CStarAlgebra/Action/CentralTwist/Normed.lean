/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Algebra
public import TauCeti.Analysis.CStarAlgebra.Action.Convolution.Normed

/-!
# The L¹ norm on the convolution algebra of a central cocycle

Equip the convolution ⋆-algebra `ω.ConvolutionAlgebra μ` of a central multiplier cocycle with the
seminorm `∫ s, ‖f s‖ ∂μ`. The cocycle does not enter the norm, so it is pulled back from the
untwisted convolution algebra along the identity of `C_c(G, A)`,
`ConvolutionAlgebra.untwistLinearEquiv`, which becomes a linear isometric equivalence.

Because the cocycle takes unitary values, the `L¹` estimate of `ω.convolution μ` makes the
algebra a nonunital seminormed ring for a left-invariant measure, and the cocycle-twisted
involution is an `L¹` isometry. If every nonempty open set has positive measure, as for Haar
measure, the seminorm is a norm. For the trivial cocycle the ⋆-isomorphism
`ConvolutionAlgebra.oneStarAlgEquiv` with the untwisted algebra is isometric.

The completion `UniformSpace.Completion (ω.ConvolutionAlgebra μ)` is the twisted `L¹` Banach
⋆-algebra `L¹(G, A, α, ω)`; the instances of `TauCeti.Analysis.Normed.Ring.Completion`,
`TauCeti.Topology.Algebra.UniformRing` and `TauCeti.Analysis.CStarAlgebra.Completion` make it a
complete nonunital normed ring and ⋆-ring with isometric star.

## Main statements

* `TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.norm_eq_integral_norm`:
  `‖f‖ = ∫ s, ‖f s‖ ∂μ`.
* `TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.untwistLinearIsometryEquiv`: the identity
  of `C_c(G, A)` is an isometry onto the untwisted convolution algebra.
* `TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.norm_star`: `‖f^{*_ω}‖₁ = ‖f‖₁`.

## References

* Judith A. Packer and Iain Raeburn, *Twisted crossed products of C*-algebras*, Math. Proc.
  Cambridge Philos. Soc. 106 (1989), 293–311, Section 2.
-/

public section

noncomputable section

open MeasureTheory
open scoped CompactlySupported

namespace TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra

variable {G A : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [MeasurableSpace G] [OpensMeasurableSpace G] {α : CStarAction G A} {ω : CentralCocycle α}
  {μ : Measure G} [IsFiniteMeasureOnCompacts μ]

/-- The convolution algebra of a central cocycle carries the `L¹` seminorm of the untwisted
convolution algebra, even for measures without full support. -/
instance : SeminormedAddCommGroup (ω.ConvolutionAlgebra μ) :=
  .induced _ _ (untwistLinearEquiv ω μ)

/-- The `L¹` seminorm is compatible with the complex scalar action. -/
instance : NormedSpace ℂ (ω.ConvolutionAlgebra μ) :=
  .induced ℂ _ _ (untwistLinearEquiv ω μ)

@[simp]
theorem norm_untwistLinearEquiv (f : ω.ConvolutionAlgebra μ) :
    ‖untwistLinearEquiv ω μ f‖ = ‖f‖ :=
  (rfl)

variable (ω μ) in
/-- The identity of `C_c(G, A)`, as a linear isometric equivalence from the convolution algebra
of `ω` onto the untwisted convolution algebra. -/
def untwistLinearIsometryEquiv : ω.ConvolutionAlgebra μ ≃ₗᵢ[ℂ] α.ConvolutionAlgebra μ where
  __ := untwistLinearEquiv ω μ
  norm_map' := norm_untwistLinearEquiv

@[simp]
theorem coe_untwistLinearIsometryEquiv :
    ⇑(untwistLinearIsometryEquiv ω μ) = untwistLinearEquiv ω μ :=
  (rfl)

/-- The norm of an element of the convolution algebra is the integral norm of its underlying
function. -/
theorem norm_eq_integral_norm (f : ω.ConvolutionAlgebra μ) : ‖f‖ = ∫ s, ‖f.ofConv s‖ ∂μ := by
  rw [← norm_untwistLinearEquiv, CStarAction.ConvolutionAlgebra.norm_eq_integral_norm,
    ofConv_untwistLinearEquiv]

@[simp]
theorem norm_toConv (f : C_c(G, A)) :
    ‖(toConv f : ω.ConvolutionAlgebra μ)‖ = ∫ s, ‖f s‖ ∂μ :=
  norm_eq_integral_norm _

section Multiplication

variable [IsTopologicalGroup G] [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- Cocycle-twisted convolution is submultiplicative for the `L¹` seminorm. -/
instance : NonUnitalSeminormedRing (ω.ConvolutionAlgebra μ) where
  __ : SeminormedAddCommGroup (ω.ConvolutionAlgebra μ) := inferInstance
  __ : NonUnitalRing (ω.ConvolutionAlgebra μ) := inferInstance
  norm_mul_le f g := by
    simpa only [norm_eq_integral_norm, ofConv_mul] using
      ω.integral_norm_convolution_le μ f.ofConv g.ofConv

end Multiplication

section FullSupport

variable [μ.IsOpenPosMeasure]

/-- For a full-support measure the `L¹` seminorm separates elements of the convolution algebra.
-/
instance : NormedAddCommGroup (ω.ConvolutionAlgebra μ) :=
  .induced _ _ (untwistLinearEquiv ω μ) (untwistLinearEquiv ω μ).injective

variable [IsTopologicalGroup G] [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- For Haar measure the convolution algebra of a central cocycle is a nonunital normed ring. -/
instance : NonUnitalNormedRing (ω.ConvolutionAlgebra μ) where
  __ : NonUnitalSeminormedRing (ω.ConvolutionAlgebra μ) := inferInstance
  __ : NormedAddCommGroup (ω.ConvolutionAlgebra μ) := inferInstance

end FullSupport

section Star

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] [μ.IsMulLeftInvariant]

/-- For a left-invariant measure the cocycle-twisted involution is an isometry for the `L¹`
seminorm: the cocycle is unitary, and the modular weight is the density of the inverted measure.
-/
theorem norm_star (f : ω.ConvolutionAlgebra μ) : ‖star f‖ = ‖f‖ := by
  simpa only [norm_eq_integral_norm, ofConv_star] using ω.integral_norm_involution μ f.ofConv

/-- For a left-invariant measure the convolution algebra of a central cocycle is a seminormed
⋆-algebra. -/
instance : NormedStarGroup (ω.ConvolutionAlgebra μ) :=
  ⟨fun f => (norm_star f).le⟩

end Star

/-- For the trivial cocycle the ⋆-isomorphism with the untwisted convolution algebra is an
isometry. -/
theorem norm_oneStarAlgEquiv [IsTopologicalGroup G] [LocallyCompactSpace G]
    (f : (1 : CentralCocycle α).ConvolutionAlgebra μ) :
    ‖oneStarAlgEquiv α μ f‖ = ‖f‖ := by
  rw [oneStarAlgEquiv_apply, norm_untwistLinearEquiv]

end TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra
