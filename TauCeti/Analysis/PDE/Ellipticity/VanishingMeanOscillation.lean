/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.PDE.Ellipticity.Retraction

/-!
# Extending an elliptic coefficient of vanishing mean oscillation to the whole space

The `W^{2,p}` estimates for coefficients `A` of small or vanishing mean oscillation are proved for
`A` elliptic and bounded everywhere, while the coefficients of a boundary value problem on `Ω` are
only elliptic and bounded almost everywhere on `Ω`. This file replaces such a coefficient by one
that is elliptic and bounded everywhere and agrees with it almost everywhere on `Ω`, so that the
equation on `Ω` does not change. The new coefficient is `P ∘ A`, for a Lipschitz retraction `P` onto
the endomorphisms elliptic with constant `λ` and bounded by `max Λ λ`
(`TauCeti.PDE.exists_forall_lipschitzWith_retraction_elliptic`), and composition with a Lipschitz
map multiplies the VMO modulus by at most a constant (`LipschitzWith.vmoModulus_comp_le`).

No regularity of `Ω` is needed, and nothing is assumed about the size or the ellipticity of `A`
outside `Ω`. Redefining `A` as a constant outside `Ω` would also give an elliptic coefficient, but
it would in general destroy vanishing mean oscillation, by creating a jump across `∂Ω`.

## Main declarations

* `TauCeti.PDE.exists_forall_elliptic_ae_eq_and_vmoModulus_le`: a coefficient bounded by `Λ` and
  elliptic with constant `λ` almost everywhere on a set agrees almost everywhere there with one
  that is elliptic with constant `λ` and bounded by `max Λ λ` everywhere, with VMO modulus at most a
  constant, depending only on the domain and the space of values and not on the measure, the
  coefficient, the set or the bounds, times the original one.
* `TauCeti.PDE.exists_forall_elliptic_ae_eq_and_vmoModulus_le_ofReal`: the same extension for a
  coefficient of small mean oscillation at one radius: if the VMO modulus of the original
  coefficient is at most `δ / L` there, then that of the new one is at most `δ`.
* `TauCeti.PDE.exists_memVMO_forall_elliptic_and_ae_eq`: the corresponding statement for
  coefficients of vanishing mean oscillation.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti

namespace PDE

/-- **Elliptic extension with control of the VMO modulus.** There is a constant `L > 0`, depending
only on `X` and on the finite-dimensional real inner product space `V`, and not on `μ`, `A`, `s`,
`λ` or `Λ`, with the following property. Let `A` be a measurable field of endomorphisms of `V` with
`‖A x‖ ≤ Λ` and `λ ‖ξ‖² ≤ ⟪A x ξ, ξ⟫` for all `ξ`, `0 ≤ λ`, at almost every point `x` of a set `s`.
Then `A` agrees almost everywhere on `s` with a measurable field `A'` which is elliptic with
constant `λ` and bounded by `max Λ λ` at every point, and whose VMO modulus is at most `L` times
that of `A` at every radius. -/
theorem exists_forall_elliptic_ae_eq_and_vmoModulus_le (X V : Type*) [PseudoMetricSpace X]
    [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ L : ℝ≥0, 0 < L ∧ ∀ {μ : Measure X} {A : X → V →L[ℝ] V}, AEStronglyMeasurable A μ →
      ∀ {s : Set X} {Λ lam : ℝ}, 0 ≤ lam → (∀ᵐ x ∂μ.restrict s, ‖A x‖ ≤ Λ) →
      (∀ᵐ x ∂μ.restrict s, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ) →
      ∃ A' : X → V →L[ℝ] V, AEStronglyMeasurable A' μ ∧ (∀ x, ‖A' x‖ ≤ max Λ lam) ∧
        (∀ x ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A' x ξ, ξ⟫_ℝ) ∧ A' =ᵐ[μ.restrict s] A ∧
        ∀ r, vmoModulus A' μ r ≤ L * vmoModulus A μ r := by
  obtain ⟨L, hL⟩ := exists_forall_lipschitzWith_retraction_elliptic V
  -- `L` is a Lipschitz constant, depending on `V` alone, of retractions onto the elliptic
  -- endomorphisms for all `λ` and `Λ`; the extension constant is `2 L + 1`.
  refine ⟨2 * L + 1, by positivity, fun {μ A} hA {s Λ lam} hlam hAΛ hell => ?_⟩
  obtain ⟨P, hP, hPΛ, hPell, hPeq⟩ := hL hlam (le_max_right Λ lam)
  refine ⟨P ∘ A, hP.continuous.comp_aestronglyMeasurable hA, fun x => hPΛ _, fun x => hPell _, ?_,
    fun r => (hP.vmoModulus_comp_le hA r).trans (mul_le_mul_left ?_ _)⟩
  · filter_upwards [hAΛ, hell] with x hx hxell using hPeq _ (hx.trans (le_max_left _ _)) hxell
  · exact_mod_cast le_self_add

/-- **Elliptic extension of a coefficient of small mean oscillation at one radius.** There is a
constant `L > 0`, depending only on `X` and on the finite-dimensional real inner product space `V`,
with the following property. Let `A` be a measurable field of endomorphisms of `V` with
`‖A x‖ ≤ Λ` and `λ ‖ξ‖² ≤ ⟪A x ξ, ξ⟫` for all `ξ`, `0 ≤ λ`, at almost every point `x` of a set `s`,
whose VMO modulus at a radius `r` is at most `δ / L`. Then `A` agrees almost everywhere on `s` with
a measurable field which is elliptic with constant `λ` and bounded by `max Λ λ` at every point, and
whose VMO modulus at `r` is at most `δ`. This is the form in which
`exists_forall_elliptic_ae_eq_and_vmoModulus_le` reduces an estimate with a threshold on the VMO
modulus to coefficients elliptic and bounded everywhere. -/
theorem exists_forall_elliptic_ae_eq_and_vmoModulus_le_ofReal (X V : Type*) [PseudoMetricSpace X]
    [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ L : ℝ≥0, 0 < L ∧ ∀ {μ : Measure X} {A : X → V →L[ℝ] V}, AEStronglyMeasurable A μ →
      ∀ {s : Set X} {Λ : ℝ≥0} {lam : ℝ}, 0 ≤ lam → (∀ᵐ x ∂μ.restrict s, ‖A x‖ ≤ Λ) →
      (∀ᵐ x ∂μ.restrict s, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ) →
      ∀ {r δ : ℝ}, vmoModulus A μ r ≤ ENNReal.ofReal (δ / L) →
      ∃ A' : X → V →L[ℝ] V, AEStronglyMeasurable A' μ ∧
        (∀ x, ‖A' x‖ ≤ (max Λ lam.toNNReal : ℝ≥0)) ∧
        (∀ x ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A' x ξ, ξ⟫_ℝ) ∧ A' =ᵐ[μ.restrict s] A ∧
        vmoModulus A' μ r ≤ ENNReal.ofReal δ := by
  obtain ⟨L, hL, hext⟩ := exists_forall_elliptic_ae_eq_and_vmoModulus_le X V
  refine ⟨L, hL, fun {μ A} hA {s Λ lam} hlam hAΛ hell {r δ} hr => ?_⟩
  obtain ⟨A', hA', hA'Λ, hA'ell, heq, hη⟩ := hext hA hlam hAΛ hell
  refine ⟨A', hA', fun x => by simpa [hlam] using hA'Λ x, hA'ell, heq,
    (hη r).trans ((mul_le_mul_right hr _).trans_eq ?_)⟩
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg,
    mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hL.ne')]

/-- **Elliptic extension of a coefficient of vanishing mean oscillation.** Let `A` be a field of
endomorphisms of a finite-dimensional real inner product space, of vanishing mean oscillation, with
`‖A x‖ ≤ Λ` and `λ ‖ξ‖² ≤ ⟪A x ξ, ξ⟫` for all `ξ`, `0 ≤ λ`, at almost every point `x` of a set `s`.
Then `A` agrees almost everywhere on `s` with a field of vanishing mean oscillation which is
elliptic with constant `λ` and bounded by `max Λ λ` at every point. -/
theorem exists_memVMO_forall_elliptic_and_ae_eq {X V : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {μ : Measure X} [IsLocallyFiniteMeasure μ] {A : X → V →L[ℝ] V}
    (hA : MemVMO A μ) {s : Set X} {Λ lam : ℝ} (hlam : 0 ≤ lam)
    (hAΛ : ∀ᵐ x ∂μ.restrict s, ‖A x‖ ≤ Λ)
    (hell : ∀ᵐ x ∂μ.restrict s, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ) :
    ∃ A' : X → V →L[ℝ] V, MemVMO A' μ ∧ (∀ x, ‖A' x‖ ≤ max Λ lam) ∧
      (∀ x ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A' x ξ, ξ⟫_ℝ) ∧ A' =ᵐ[μ.restrict s] A := by
  obtain ⟨L, hL⟩ := exists_forall_lipschitzWith_retraction_elliptic V
  obtain ⟨P, hP, hPΛ, hPell, hPeq⟩ := hL hlam (le_max_right Λ lam)
  refine ⟨P ∘ A, hA.comp_lipschitz hP, fun x => hPΛ _, fun x => hPell _, ?_⟩
  filter_upwards [hAΛ, hell] with x hx hxell using hPeq _ (hx.trans (le_max_left _ _)) hxell

end PDE

end TauCeti
