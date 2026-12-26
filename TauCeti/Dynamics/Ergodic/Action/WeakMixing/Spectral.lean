/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Semigroups.Group.SpectralMeasure.Atoms
public import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Diagonal
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Weak mixing of real flows and spectral measures

Let `ℝ` act jointly measurably on `X`, preserving a probability measure `μ`. For `f ∈ L²(μ; ℂ)` the
spectral measure of `f` is the finite measure `σ_f` on `ℝ` with
`⟪f, f ∘ ((-t) +ᵥ ·)⟫ = ∫ exp (2πitξ) dσ_f(ξ)` for every `t`. This file proves that the flow is
weakly mixing exactly when `σ_f` vanishes on singletons for every `f` with `∫ f dμ = 0`
(`TauCeti.weakMixingVAdd_real_iff_exists_spectralMeasure_nullSingletonClass`).

The mass of `σ_f` at `ξ` is the squared norm of the projection of `f` onto the eigenspace of the
Koopman group `U_t f = f ∘ (t +ᵥ ·)` (`TauCeti.koopmanGroup`) at angular frequency `-2πξ`, whose
elements satisfy `f (t +ᵥ x) = exp (-2πiξt) f x`. So `σ_f` vanishes on singletons exactly when `f`
is orthogonal to every eigenfunction, and the flow is weakly mixing exactly when this holds for
every `f` of integral `0`
(`MeasureTheory.Measure.isWeaklyMixing_iff_forall_mem_orthogonal_eigenspace_koopmanGroup`), for the
following reason. For a weakly mixing flow the eigenfunctions are the constants,
and functions of integral `0` are orthogonal to them. Conversely, let every function of integral `0`
be orthogonal to every eigenfunction. An eigenfunction of nonzero frequency is orthogonal to the
constants, so it is orthogonal to itself, and an invariant function minus its integral is as well;
hence all eigenfunctions are constant.

## References

* M. Hochman, *Notes on ergodic theory*, 2012, Corollary 6.6.4 (for actions of `ℤ`).
-/

public section

open Filter MeasureTheory Topology TauCeti.Semigroups
open scoped InnerProductSpace

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X}
  [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]

/-- **The spectral criterion for weak mixing of real flows.** A jointly measurable action of `ℝ`
preserving a probability measure is weakly mixing exactly when every `f` in complex `L²(μ)` of
integral `0` has a spectral measure vanishing on singletons: a finite measure `σ` on `ℝ` with
`∫ exp (2πitξ) dσ(ξ) = ⟪f, f ∘ ((-t) +ᵥ ·)⟫` for every `t`, where `f ∘ ((-t) +ᵥ ·)` is `U_{-t} f`
for the Koopman group `U` (`TauCeti.koopmanGroup`). -/
theorem weakMixingVAdd_real_iff_exists_spectralMeasure_nullSingletonClass :
    WeakMixingVAdd ℝ X μ ↔ ∀ f : Lp ℂ 2 μ, ∫ x, f x ∂μ = 0 →
      ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧
        (∀ t : ℝ, ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * t * ξ) ∂σ =
          ⟪f, Lp.compMeasurePreservingₗᵢ ℂ (fun x : X ↦ (-t) +ᵥ x)
            (measurePreserving_vadd (-t) μ) f⟫_ℂ) ∧
        NullSingletonClass σ := by
  refine weakMixingVAdd_real_iff_isWeaklyMixing.trans
    (Measure.isWeaklyMixing_iff_forall_mem_orthogonal_eigenspace_koopmanGroup.trans
      (forall₂_congr fun f _ ↦ ?_))
  refine ((koopmanGroup_isUnitary μ ℂ).exists_nullSingletonClass_iff_forall_mem_orthogonal
    f).symm.trans ?_
  have happly (t : ℝ) : koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top (-t) f =
      Lp.compMeasurePreservingₗᵢ ℂ (fun x : X ↦ (-t) +ᵥ x) (measurePreserving_vadd (-t) μ) f := by
    rw [koopmanGroup_apply, Lp.compMeasurePreservingₗᵢ_apply]
  exact exists_congr fun σ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun t ↦
    Eq.congr_right (congrArg (fun g : Lp ℂ 2 μ ↦ ⟪f, g⟫_ℂ) (happly t))

end TauCeti
