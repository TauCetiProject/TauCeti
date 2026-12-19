/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Area
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Asymptotic
import TauCeti.Topology.Instances.Real.Periodic
import TauCeti.Topology.Path.Extend.Basic

/-!
# The energy of a plumbed four-punctured sphere at cap classes of its asymptotic orbits

Plumb the output end of a pair of pants `S'` into the input end `q ≠ ∞` of a pair of pants `S`
along a neck of length `L > 4`, through the plumbing map
`ψ = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`. The result is the four-punctured
sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}`, the domain of the broken compositions `(x₁ x₂) x₃` (for `q = 0`)
and `x₁ (x₂ x₃)` (for `q = 1`) of the pair-of-pants product, and of the members `τ ≤ 0` and `τ ≥ 1`
of the associativity family between them. The counts of these compositions are indexed by cap
classes of the four asymptotic orbits, through the class of a solution `u` relative to cap classes
`κ₁`, `κ₂`, `κ₃` of the inputs and `κ` of the output: the difference between `κ` and the cap class
`(κ₁, κ₂, κ₃)_u` glued from the inputs along the seamed four-holed sphere of `u`
(`TauCeti.Floer.SphericalCapClass.glue₃`, along `TauCeti.Floer.plumbedSphereHomLeft` or
`TauCeti.Floer.plumbedSphereHomRight`). This file writes the energy identity of `Σ_L` in these
terms, as `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass` does for one pair of
pants:

`∫_{Σ_L} E = A(γ₁, κ₁) + A(γ₂, κ₂) + A(γ₃, κ₃) - A(γ, κ) + a((κ₁, κ₂, κ₃)_u -ᵥ κ) - ∫_{Σ_L} R_K(u)`,

for the plumbed perturbation `K = TauCeti.Floer.plumbedPerturbation Ha Hb q L` on a closed
symplectic manifold, where `A` is the capped action `TauCeti.Floer.SphericalCapClass.action` for
the Hamiltonian of each end and `a` the area `TauCeti.Floer.PeriodGroup.area` of the period group.
The right-hand side does not change when one of the cap classes is recapped.

* **The energy identity.** The energy identity of the plumbed sphere
  (`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation`) reads
  its Hamiltonian terms at the loops of `u` along its four outer ends, as periodic functions of the
  time, which are the asymptotic loops read at the fractional part of the time
  (`Path.tendsto_apply_extend_fract`). With the area of the glued cap class
  (`TauCeti.Floer.SphericalCapClass.area_glue₃_plumbedSphereHomLeft_eq_add_setIntegral`) this
  gives the identity above
  (`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_zero_eq_`
  `action_add_action_add_action_sub_action` and its `_one_` form).
* **The action bound.** For a Floer solution with almost complex structures tamed by `ω`, the energy
  is nonnegative and the integrated curvature is bounded by the bounds `Ba`, `Bb` of the
  Hamiltonians, whatever the neck length, so the combination of capped actions and the area of the
  class of `u` is at least `-(∑ p, Ba p + ∑ p, Bb p)`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.neg_sum_add_sum_le_action_add_action_add_action_sub_`
  `action_of_plumbedPerturbation_zero` and its `_one` form). This is the lower bound on the area of
  the classes of the broken compositions between given capped orbits behind the support of their
  counts.

The energy identity of the plumbed sphere is stated for an analytic atlas on the target
(`IsManifold I (⊤ : WithTop ℕ∞) M`), and the results of this file inherit this hypothesis.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  classes and energies of pairs of pants relative to caps of their asymptotic orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product and the energy estimates
  over the four-punctured spheres between its two compositions.
-/

public section

open Set Real Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Topology


namespace TauCeti.Floer

/-! ### The loops along the outer ends -/

/-- **The loops of the sphere plumbed at the input `0` along its outer ends.** If the loops of `u`
along the inputs of the inserted pair of pants and along the input `1` and the output of the
receiving one converge to `γ₁`, `γ₂`, `γ₃` and `γ`, then along each of these ends, at every time
`t`, the points of `u` converge to the loop at the fractional part of `t`. -/
private theorem tendsto_plumbedSphere_zero_loops {M : Type*} [TopologicalSpace M] {L : ℝ}
    {u : ℝ × ℝ → M} {y₁ y₂ y₃ y : M} {γ₁ : Path y₁ y₁} {γ₂ : Path y₂ y₂} {γ₃ : Path y₃ y₃}
    {γ : Path y y}
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : unitInterval, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    (∀ p, p ≠ inf → ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (zero.plumbingMap L (p.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop
      (𝓝 (Puncture.rec (motive := fun _ ↦ M) (γ₁.extend (Int.fract t))
          (γ₂.extend (Int.fract t)) y p))) ∧
    (∀ p, p ≠ zero → ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop
      (𝓝 (Puncture.rec (motive := fun _ ↦ M) y (γ₃.extend (Int.fract t))
          (γ.extend (Int.fract t)) p))) := by
  refine ⟨fun p hp t ↦ ?_, fun p hp t ↦ ?_⟩
  · cases p
    · simpa only [Function.comp_apply, TauCeti.Complex.realChart_apply, endChart_mk, id,
        ContinuousLinearEquiv.symm_apply_apply] using
        γ₁.tendsto_apply_extend_fract
          (fun s t ↦ by simp only [Function.comp_apply, endChart_add_one]) hγ₁ tendsto_id t
    · simpa only [Function.comp_apply, TauCeti.Complex.realChart_apply, endChart_mk, id,
        ContinuousLinearEquiv.symm_apply_apply] using
        γ₂.tendsto_apply_extend_fract
          (fun s t ↦ by simp only [Function.comp_apply, endChart_add_one]) hγ₂ tendsto_id t
    · exact absurd rfl hp
  · cases p
    · exact absurd rfl hp
    · simpa only [Function.comp_apply, endChart_mk, endSign_one, endSign_inf, one_mul, neg_one_mul,
        id] using
        γ₃.tendsto_apply_extend_fract
          (fun s t ↦ by simp only [Function.comp_apply, endChart_add_one]) hγ₃ tendsto_id t
    · simpa only [Function.comp_apply, endChart_mk, endSign_one, endSign_inf, one_mul, neg_one_mul,
        id] using
        γ.tendsto_apply_extend_fract
          (fun s t ↦ by simp only [Function.comp_apply, endChart_add_one]) hγ
          tendsto_neg_atTop_atBot t

/-- **The loops of the sphere plumbed at the input `1` along its outer ends.** If the loops of `u`
along the input `0` of the receiving pair of pants, the inputs of the inserted one and the output
of the receiving one converge to `γ₁`, `γ₂`, `γ₃` and `γ`, then along each of these ends, at every
time `t`, the points of `u` converge to the loop at the fractional part of `t`. -/
private theorem tendsto_plumbedSphere_one_loops {M : Type*} [TopologicalSpace M] {L : ℝ}
    {u : ℝ × ℝ → M} {y₁ y₂ y₃ y : M} {γ₁ : Path y₁ y₁} {γ₂ : Path y₂ y₂} {γ₃ : Path y₃ y₃}
    {γ : Path y y}
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : unitInterval, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    (∀ p, p ≠ inf → ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (one.plumbingMap L (p.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop
      (𝓝 (Puncture.rec (motive := fun _ ↦ M) (γ₂.extend (Int.fract t))
          (γ₃.extend (Int.fract t)) y p))) ∧
    (∀ p, p ≠ one → ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop
      (𝓝 (Puncture.rec (motive := fun _ ↦ M) (γ₁.extend (Int.fract t)) y
          (γ.extend (Int.fract t)) p))) := by
  refine ⟨fun p hp t ↦ ?_, fun p hp t ↦ ?_⟩
  · cases p
    · simpa only [Function.comp_apply, TauCeti.Complex.realChart_apply, endChart_mk, id,
        ContinuousLinearEquiv.symm_apply_apply] using
        γ₂.tendsto_apply_extend_fract
          (fun s t ↦ by simp only [Function.comp_apply, endChart_add_one]) hγ₂ tendsto_id t
    · simpa only [Function.comp_apply, TauCeti.Complex.realChart_apply, endChart_mk, id,
        ContinuousLinearEquiv.symm_apply_apply] using
        γ₃.tendsto_apply_extend_fract
          (fun s t ↦ by simp only [Function.comp_apply, endChart_add_one]) hγ₃ tendsto_id t
    · exact absurd rfl hp
  · cases p
    · simpa only [Function.comp_apply, endChart_mk, endSign_zero, endSign_inf, one_mul,
        neg_one_mul, id] using
        γ₁.tendsto_apply_extend_fract
          (fun s t ↦ by simp only [Function.comp_apply, endChart_add_one]) hγ₁ tendsto_id t
    · exact absurd rfl hp
    · simpa only [Function.comp_apply, endChart_mk, endSign_one, endSign_inf, one_mul, neg_one_mul,
        id] using
        γ.tendsto_apply_extend_fract
          (fun s t ↦ by simp only [Function.comp_apply, endChart_add_one]) hγ
          tendsto_neg_atTop_atBot t

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer CategoryTheory AlgebraicTopology HomotopyGroup

-- `ω` names the two-form here, so the `ContDiff` scope, whose notation includes `ω`, is not
-- opened, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {L : ℝ} {u : ℝ × ℝ → M} {V₁ V₂ V₃ V Vn : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] [FiniteDimensional ℝ V₃]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Vn] [NormedSpace ℝ Vn] [FiniteDimensional ℝ Vn]
  {y₁ y₂ y₃ y : M} {γ₁ : Path y₁ y₁} {γ₂ : Path y₂ y₂} {γ₃ : Path y₃ y₃} {γ : Path y y}

/-- **The energy identity of the sphere plumbed at the input `0`, at cap classes of its asymptotic
orbits.** Plumb the output end of a pair of pants with Hamiltonians `Ha` into the input `0` of one
with Hamiltonians `Hb`, `Hb 0 = Ha ∞`, along a neck of length `L > 4`, for period-one `C¹`
Hamiltonians on a closed manifold with a closed nondegenerate two-form `ω`, and let `a` be the
integral of `ω` on spherical classes. Let `u` be a smooth map of the plumbed sphere `Σ_L` whose
energy density and symplectic area density are integrable over `Σ_L`, under the hypotheses of
`TauCeti.Floer.SphericalCapClass.area_glue₃_plumbedSphereHomLeft_eq_add_setIntegral`: its loops
along the inputs of the inserted pair of pants and along the other input and the output of the
receiving one converge in `C¹` to `γ₁`, `γ₂`, `γ₃` and `γ`. Then for cap classes `κ₁`, `κ₂`, `κ₃`,
`κ` of these loops

`∫ E = A_{Ha 0}(γ₁, κ₁) + A_{Ha 1}(γ₂, κ₂) + A_{Hb 1}(γ₃, κ₃) - A_{Hb ∞}(γ, κ)
  + a((κ₁, κ₂, κ₃)_u -ᵥ κ) - ∫ R_K(u)`,

where `A` is the capped action `TauCeti.Floer.SphericalCapClass.action`, `(κ₁, κ₂, κ₃)_u` the cap
class of `γ` glued from `κ₁`, `κ₂`, `κ₃` along the seamed four-holed sphere of `u`
(`TauCeti.Floer.plumbedSphereHomLeft`), and `a((κ₁, κ₂, κ₃)_u -ᵥ κ)` the area
`TauCeti.Floer.PeriodGroup.area` of the class of `u` relative to the four cap classes. This is the
energy identity of the composition `(x₁ x₂) x₃` of the pair-of-pants product, at the cap classes
indexing its counts. -/
theorem
    integral_floerEnergyDensity_plumbedPerturbation_zero_eq_action_add_action_add_action_sub_action
    (hω : ω.IsNondegenerate) {Ha Hb : Puncture → ℝ → M → ℝ}
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha p)))
    (hHbs : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb p)))
    (hab : Hb zero = Ha inf) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation Ha Hb zero L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb zero L (Complex.equivRealProdCLM.symm z) x Complex.I)
      u) {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : unitInterval, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t,
      u (realChart (zero.plumbingMap L) (endChart zero (s, t))) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₁ (u (realChart (zero.plumbingMap L) (endChart zero (s, t)))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ (u ∘ realChart (zero.plumbingMap L)) ∘ endChart zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    {Φ₂ : PartialDiffeomorph I 𝓘(ℝ, V₂) M V₂ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₂ : ℝ → V₂}
    (hξ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₂) (hξp₂ : Periodic ξ₂ 1)
    (hξΦ₂ : ∀ t, ξ₂ t ∈ Φ₂.target)
    (hsrc₂ : ∀ᶠ s in atTop, ∀ t,
      u (realChart (zero.plumbingMap L) (endChart one (s, t))) ∈ Φ₂.source)
    (hconv₂ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₂ (u (realChart (zero.plumbingMap L) (endChart one (s, t)))) - ξ₂ t‖ +
      ‖fderiv ℝ (Φ₂ ∘ (u ∘ realChart (zero.plumbingMap L)) ∘ endChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₂ t)‖ ≤ ε)
    {Φ₃ : PartialDiffeomorph I 𝓘(ℝ, V₃) M V₃ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₃ : ℝ → V₃}
    (hξ₃ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₃) (hξp₃ : Periodic ξ₃ 1)
    (hξΦ₃ : ∀ t, ξ₃ t ∈ Φ₃.target)
    (hsrc₃ : ∀ᶠ s in atTop, ∀ t, u (endChart one (s, t)) ∈ Φ₃.source)
    (hconv₃ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₃ (u (endChart one (s, t))) - ξ₃ t‖ +
      ‖fderiv ℝ (Φ₃ ∘ u ∘ endChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₃ t)‖ ≤ ε)
    {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    {Φn : PartialDiffeomorph I 𝓘(ℝ, Vn) M Vn ((⊤ : ℕ∞) : WithTop ℕ∞)}
    (hneck : ∀ t, u (endChart zero (L / 2, t)) ∈ Φn.source)
    (ha : ∀ x b, a (hurewiczIntHom M x 1 b) = sphereIntegralHom x hσ hdσ b)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hc₃ : ∃ v, IsSmoothBasedCap I γ₃ v) (h : ∃ v, IsSmoothBasedCap I γ v)
    (hn : ∃ v, IsSmoothBasedCap I (plumbedNeckLoop hu.continuousOn (q := zero) (by decide)
      (by linarith)) v)
    (hI₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := zero) (by decide) hL) (q := .zero)
        (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := zero) (by decide) hL) (q := .one)
        (by decide))) v)
    (hI₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := zero) (by decide) hL) (q := .zero)
        (by decide)) v)
    (hI₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := zero) (by decide) hL) (q := .one)
        (by decide)) v)
    (hR₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := zero) (by decide) (by linarith))
        (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := zero) (by decide) (by linarith))
        (q := .one) (by decide))) v)
    (hR₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := zero) (by decide) (by linarith))
        (q := .zero) (by decide)) v)
    (hR₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := zero) (by decide) (by linarith))
        (q := .one) (by decide)) v)
    (κ₁ : SphericalCapClass a c γ₁) (κ₂ : SphericalCapClass a c γ₂)
    (κ₃ : SphericalCapClass a c γ₃) (κ : SphericalCapClass a c γ) :
    ∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1},
        ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb zero L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb zero L (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z =
      SphericalCapClass.action hσ hdσ (ha y₁) (Ha zero) hc₁ κ₁ +
        SphericalCapClass.action hσ hdσ (ha y₂) (Ha one) hc₂ κ₂ +
        SphericalCapClass.action hσ hdσ (ha y₃) (Hb one) hc₃ κ₃ -
        SphericalCapClass.action hσ hdσ (ha y) (Hb inf) h κ +
        PeriodGroup.area _ _ (SphericalCapClass.glue₃
          (plumbedSphereHomLeft hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ)
          (SphericalCapClass.transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL
            (by decide) hγ₁).trans (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) κ₁)
          (SphericalCapClass.transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL
            (by decide) hγ₂).trans (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) κ₂)
          (SphericalCapClass.transport (plumbedReceivingSeam hu.continuousOn (by decide) hL
            (by decide) (by decide) hγ₃ hγ) κ₃) -ᵥ κ) -
        ∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1},
          ω.hamiltonianCurvature
            (fun z x ↦ plumbedPerturbation Ha Hb zero L (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb zero L (Complex.equivRealProdCLM.symm z) x
              Complex.I) z (u z) := by
  have hu₁ := hu.of_le (m := 1) (by simp)
  -- Continuous periodic Hamiltonians on a compact manifold are bounded.
  choose Ba hBa using fun p ↦ (hHa p).exists_bound_of_continuous_uncurry one_ne_zero
    (hHas p).continuous
  choose Bb hBb using fun p ↦ (hHb p).exists_bound_of_continuous_uncurry one_ne_zero
    (hHbs p).continuous
  simp only [Real.norm_eq_abs] at hBa hBb
  -- The asymptotic loops of `u`, as periodic functions of the time.
  obtain ⟨hxa, hxb⟩ := tendsto_plumbedSphere_zero_loops hγ₁ hγ₂ hγ₃ hγ
  have hA' : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1} := by
    simpa only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using hA
  have key := hω.integral_floerEnergyDensity_plumbedPerturbation (q := zero) (by decide) hHa hHb
    hHas hHbs hab hL hBa hBb hu₁ hxa hxb hE hA'
  have harea := SphericalCapClass.area_glue₃_plumbedSphereHomLeft_eq_add_setIntegral hL hu hA hγ₁
    hγ₂ hγ₃ hγ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ₂ hξp₂ hξΦ₂ hsrc₂ hconv₂ hξ₃ hξp₃ hξΦ₃ hsrc₃ hconv₃ hξ
    hξp hξΦ hsrc hconv hneck ha hc₁ hc₂ hc₃ h hn hI₀₁ hI₀ hI₁ hR₀₁ hR₀ hR₁ κ₁ κ₂ κ₃
  simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] at key
  rw [key, Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub
    (Finset.mem_univ _), Puncture.sum_univ, Puncture.sum_univ, ← SphericalCapClass.area_sub_area
    (ha y) h, SphericalCapClass.action_eq_neg_area_add, SphericalCapClass.action_eq_neg_area_add,
    SphericalCapClass.action_eq_neg_area_add, SphericalCapClass.action_eq_neg_area_add, harea]
  -- The loops read at the fractional part of the time have the Hamiltonian terms of the loops.
  have hfract {x : M} (δ : Path x x) (Ham : ℝ → M → ℝ) :
      ∫ t in (0 : ℝ)..1, Ham t (δ.extend (Int.fract t)) = ∫ t in (0 : ℝ)..1, Ham t (δ.extend t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [δ.extend_fract (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)]
  simp only [endSign_zero, endSign_one, endSign_inf, hfract]
  ring

/-- **The energy identity of the sphere plumbed at the input `1`, at cap classes of its asymptotic
orbits.** This is
`integral_floerEnergyDensity_plumbedPerturbation_zero_eq_action_add_action_add_action_sub_action`
for the composition `x₁ (x₂ x₃)`: the output end of a pair of pants with Hamiltonians `Ha` is
plumbed into the input `1` of one with Hamiltonians `Hb`, `Hb 1 = Ha ∞`, under the hypotheses of
`TauCeti.Floer.SphericalCapClass.area_glue₃_plumbedSphereHomRight_eq_add_setIntegral`, so that the
loop `γ₁` of the input `0` of the receiving pair of pants has the Hamiltonian `Hb 0`, and the loops
`γ₂`, `γ₃` of the inputs of the inserted one have `Ha 0`, `Ha 1`. For cap classes `κ₁`, `κ₂`,
`κ₃`, `κ` of `γ₁`, `γ₂`, `γ₃`, `γ`,

`∫ E = A_{Hb 0}(γ₁, κ₁) + A_{Ha 0}(γ₂, κ₂) + A_{Ha 1}(γ₃, κ₃) - A_{Hb ∞}(γ, κ)
  + a((κ₁, κ₂, κ₃)_u -ᵥ κ) - ∫ R_K(u)`,

with the cap classes glued along the seamed four-holed sphere `TauCeti.Floer.plumbedSphereHomRight`
of `u`. -/
theorem
    integral_floerEnergyDensity_plumbedPerturbation_one_eq_action_add_action_add_action_sub_action
    (hω : ω.IsNondegenerate) {Ha Hb : Puncture → ℝ → M → ℝ}
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha p)))
    (hHbs : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb p)))
    (hab : Hb one = Ha inf) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation Ha Hb one L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb one L (Complex.equivRealProdCLM.symm z) x Complex.I)
      u) {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : unitInterval, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart zero (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart zero (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    {Φ₂ : PartialDiffeomorph I 𝓘(ℝ, V₂) M V₂ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₂ : ℝ → V₂}
    (hξ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₂) (hξp₂ : Periodic ξ₂ 1)
    (hξΦ₂ : ∀ t, ξ₂ t ∈ Φ₂.target)
    (hsrc₂ : ∀ᶠ s in atTop, ∀ t,
      u (realChart (one.plumbingMap L) (endChart zero (s, t))) ∈ Φ₂.source)
    (hconv₂ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₂ (u (realChart (one.plumbingMap L) (endChart zero (s, t)))) - ξ₂ t‖ +
      ‖fderiv ℝ (Φ₂ ∘ (u ∘ realChart (one.plumbingMap L)) ∘ endChart zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₂ t)‖ ≤ ε)
    {Φ₃ : PartialDiffeomorph I 𝓘(ℝ, V₃) M V₃ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₃ : ℝ → V₃}
    (hξ₃ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₃) (hξp₃ : Periodic ξ₃ 1)
    (hξΦ₃ : ∀ t, ξ₃ t ∈ Φ₃.target)
    (hsrc₃ : ∀ᶠ s in atTop, ∀ t,
      u (realChart (one.plumbingMap L) (endChart one (s, t))) ∈ Φ₃.source)
    (hconv₃ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₃ (u (realChart (one.plumbingMap L) (endChart one (s, t)))) - ξ₃ t‖ +
      ‖fderiv ℝ (Φ₃ ∘ (u ∘ realChart (one.plumbingMap L)) ∘ endChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₃ t)‖ ≤ ε)
    {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    {Φn : PartialDiffeomorph I 𝓘(ℝ, Vn) M Vn ((⊤ : ℕ∞) : WithTop ℕ∞)}
    (hneck : ∀ t, u (endChart one (L / 2, t)) ∈ Φn.source)
    (ha : ∀ x b, a (hurewiczIntHom M x 1 b) = sphereIntegralHom x hσ hdσ b)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hc₃ : ∃ v, IsSmoothBasedCap I γ₃ v) (h : ∃ v, IsSmoothBasedCap I γ v)
    (hn : ∃ v, IsSmoothBasedCap I (plumbedNeckLoop hu.continuousOn (q := one) (by decide)
      (by linarith)) v)
    (hI₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := one) (by decide) hL) (q := .zero)
        (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := one) (by decide) hL) (q := .one)
        (by decide))) v)
    (hI₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := one) (by decide) hL) (q := .zero)
        (by decide)) v)
    (hI₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := one) (by decide) hL) (q := .one)
        (by decide)) v)
    (hR₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := one) (by decide) (by linarith))
        (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := one) (by decide) (by linarith))
        (q := .one) (by decide))) v)
    (hR₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := one) (by decide) (by linarith))
        (q := .zero) (by decide)) v)
    (hR₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := one) (by decide) (by linarith))
        (q := .one) (by decide)) v)
    (κ₁ : SphericalCapClass a c γ₁) (κ₂ : SphericalCapClass a c γ₂)
    (κ₃ : SphericalCapClass a c γ₃) (κ : SphericalCapClass a c γ) :
    ∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1},
        ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb one L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb one L (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z =
      SphericalCapClass.action hσ hdσ (ha y₁) (Hb zero) hc₁ κ₁ +
        SphericalCapClass.action hσ hdσ (ha y₂) (Ha zero) hc₂ κ₂ +
        SphericalCapClass.action hσ hdσ (ha y₃) (Ha one) hc₃ κ₃ -
        SphericalCapClass.action hσ hdσ (ha y) (Hb inf) h κ +
        PeriodGroup.area _ _ (SphericalCapClass.glue₃
          (plumbedSphereHomRight hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ)
          (SphericalCapClass.transport (plumbedReceivingSeam hu.continuousOn (by decide) hL
            (by decide) (by decide) hγ₁ hγ) κ₁)
          (SphericalCapClass.transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL
            (by decide) hγ₂).trans (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) κ₂)
          (SphericalCapClass.transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL
            (by decide) hγ₃).trans (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) κ₃) -ᵥ κ) -
        ∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1},
          ω.hamiltonianCurvature
            (fun z x ↦ plumbedPerturbation Ha Hb one L (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb one L (Complex.equivRealProdCLM.symm z) x
              Complex.I) z (u z) := by
  have hu₁ := hu.of_le (m := 1) (by simp)
  -- Continuous periodic Hamiltonians on a compact manifold are bounded.
  choose Ba hBa using fun p ↦ (hHa p).exists_bound_of_continuous_uncurry one_ne_zero
    (hHas p).continuous
  choose Bb hBb using fun p ↦ (hHb p).exists_bound_of_continuous_uncurry one_ne_zero
    (hHbs p).continuous
  simp only [Real.norm_eq_abs] at hBa hBb
  -- The asymptotic loops of `u`, as periodic functions of the time.
  obtain ⟨hxa, hxb⟩ := tendsto_plumbedSphere_one_loops hγ₁ hγ₂ hγ₃ hγ
  have hA' : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1} := by
    simpa only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using hA
  have key := hω.integral_floerEnergyDensity_plumbedPerturbation (q := one) (by decide) hHa hHb
    hHas hHbs hab hL hBa hBb hu₁ hxa hxb hE hA'
  have harea := SphericalCapClass.area_glue₃_plumbedSphereHomRight_eq_add_setIntegral hL hu hA
    hγ₁ hγ₂ hγ₃ hγ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ₂ hξp₂ hξΦ₂ hsrc₂ hconv₂ hξ₃ hξp₃ hξΦ₃ hsrc₃ hconv₃
    hξ hξp hξΦ hsrc hconv hneck ha hc₁ hc₂ hc₃ h hn hI₀₁ hI₀ hI₁ hR₀₁ hR₀ hR₁ κ₁ κ₂ κ₃
  simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] at key
  rw [key, Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub
    (Finset.mem_univ _), Puncture.sum_univ, Puncture.sum_univ, ← SphericalCapClass.area_sub_area
    (ha y) h, SphericalCapClass.action_eq_neg_area_add, SphericalCapClass.action_eq_neg_area_add,
    SphericalCapClass.action_eq_neg_area_add, SphericalCapClass.action_eq_neg_area_add, harea]
  -- The loops read at the fractional part of the time have the Hamiltonian terms of the loops.
  have hfract {x : M} (δ : Path x x) (Ham : ℝ → M → ℝ) :
      ∫ t in (0 : ℝ)..1, Ham t (δ.extend (Int.fract t)) = ∫ t in (0 : ℝ)..1, Ham t (δ.extend t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [δ.extend_fract (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)]
  simp only [endSign_zero, endSign_one, endSign_inf, hfract]
  ring

/-- **The action bound on the sphere plumbed at the input `0`, at cap classes.** Let `u` solve the
Floer equation `(du - X_K)^{0,1} = 0` on the plumbed sphere for almost complex structures `J z` on
the tangent spaces `T_{u(z)} M` tamed by `ω`, under the hypotheses of
`integral_floerEnergyDensity_plumbedPerturbation_zero_eq_action_add_action_add_action_sub_action`
other than the integrability of the energy density, which follows. If `|Ha p| ≤ Ba p` and
`|Hb p| ≤ Bb p`, then

`-(∑ p, Ba p + ∑ p, Bb p) ≤ A_{Ha 0}(γ₁, κ₁) + A_{Ha 1}(γ₂, κ₂) + A_{Hb 1}(γ₃, κ₃) - A_{Hb ∞}(γ, κ)
  + a((κ₁, κ₂, κ₃)_u -ᵥ κ)`,

whatever the neck length `L > 4`: the energy is nonnegative and the integrated curvature is at
most the constant. This is the lower bound on the area of the classes of Floer solutions between
given capped orbits behind the support of the counts of the composition `(x₁ x₂) x₃`. -/
theorem
    neg_sum_add_sum_le_action_add_action_add_action_sub_action_of_plumbedPerturbation_zero
    (hω : ω.IsNondegenerate) {Ha Hb : Puncture → ℝ → M → ℝ}
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha p)))
    (hHbs : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb p)))
    (hab : Hb zero = Ha inf) (hL : 4 < L) {Ba Bb : Puncture → ℝ}
    (hBa : ∀ p t x, |Ha p t x| ≤ Ba p) (hBb : ∀ p t x, |Hb p t x| ≤ Bb p)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : unitInterval, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t,
      u (realChart (zero.plumbingMap L) (endChart zero (s, t))) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₁ (u (realChart (zero.plumbingMap L) (endChart zero (s, t)))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ (u ∘ realChart (zero.plumbingMap L)) ∘ endChart zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    {Φ₂ : PartialDiffeomorph I 𝓘(ℝ, V₂) M V₂ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₂ : ℝ → V₂}
    (hξ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₂) (hξp₂ : Periodic ξ₂ 1)
    (hξΦ₂ : ∀ t, ξ₂ t ∈ Φ₂.target)
    (hsrc₂ : ∀ᶠ s in atTop, ∀ t,
      u (realChart (zero.plumbingMap L) (endChart one (s, t))) ∈ Φ₂.source)
    (hconv₂ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₂ (u (realChart (zero.plumbingMap L) (endChart one (s, t)))) - ξ₂ t‖ +
      ‖fderiv ℝ (Φ₂ ∘ (u ∘ realChart (zero.plumbingMap L)) ∘ endChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₂ t)‖ ≤ ε)
    {Φ₃ : PartialDiffeomorph I 𝓘(ℝ, V₃) M V₃ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₃ : ℝ → V₃}
    (hξ₃ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₃) (hξp₃ : Periodic ξ₃ 1)
    (hξΦ₃ : ∀ t, ξ₃ t ∈ Φ₃.target)
    (hsrc₃ : ∀ᶠ s in atTop, ∀ t, u (endChart one (s, t)) ∈ Φ₃.source)
    (hconv₃ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₃ (u (endChart one (s, t))) - ξ₃ t‖ +
      ‖fderiv ℝ (Φ₃ ∘ u ∘ endChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₃ t)‖ ≤ ε)
    {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    {Φn : PartialDiffeomorph I 𝓘(ℝ, Vn) M Vn ((⊤ : ℕ∞) : WithTop ℕ∞)}
    (hneck : ∀ t, u (endChart zero (L / 2, t)) ∈ Φn.source)
    (ha : ∀ x b, a (hurewiczIntHom M x 1 b) = sphereIntegralHom x hσ hdσ b)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hc₃ : ∃ v, IsSmoothBasedCap I γ₃ v) (h : ∃ v, IsSmoothBasedCap I γ v)
    (hn : ∃ v, IsSmoothBasedCap I (plumbedNeckLoop hu.continuousOn (q := zero) (by decide)
      (by linarith)) v)
    (hI₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := zero) (by decide) hL) (q := .zero)
        (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := zero) (by decide) hL) (q := .one)
        (by decide))) v)
    (hI₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := zero) (by decide) hL) (q := .zero)
        (by decide)) v)
    (hI₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := zero) (by decide) hL) (q := .one)
        (by decide)) v)
    (hR₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := zero) (by decide) (by linarith))
        (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := zero) (by decide) (by linarith))
        (q := .one) (by decide))) v)
    (hR₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := zero) (by decide) (by linarith))
        (q := .zero) (by decide)) v)
    (hR₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := zero) (by decide) (by linarith))
        (q := .one) (by decide)) v)
    (κ₁ : SphericalCapClass a c γ₁) (κ₂ : SphericalCapClass a c γ₂)
    (κ₃ : SphericalCapClass a c γ₃) (κ : SphericalCapClass a c γ)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1},
      (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb zero L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb zero L (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    -(∑ p, Ba p + ∑ p, Bb p) ≤
      SphericalCapClass.action hσ hdσ (ha y₁) (Ha zero) hc₁ κ₁ +
        SphericalCapClass.action hσ hdσ (ha y₂) (Ha one) hc₂ κ₂ +
        SphericalCapClass.action hσ hdσ (ha y₃) (Hb one) hc₃ κ₃ -
        SphericalCapClass.action hσ hdσ (ha y) (Hb inf) h κ +
        PeriodGroup.area _ _ (SphericalCapClass.glue₃
          (plumbedSphereHomLeft hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ)
          (SphericalCapClass.transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL
            (by decide) hγ₁).trans (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) κ₁)
          (SphericalCapClass.transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL
            (by decide) hγ₂).trans (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) κ₂)
          (SphericalCapClass.transport (plumbedReceivingSeam hu.continuousOn (by decide) hL
            (by decide) (by decide) hγ₃ hγ) κ₃) -ᵥ κ) := by
  have he (z) (hz) := floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  have hA' : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1} := by
    simpa only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using hA
  -- The energy density is nonnegative, so it is integrable, and its integral is nonnegative.
  have hE := hω.integrableOn_floerEnergyDensity_plumbedPerturbation (q := zero) (by decide) hHa hHb
    hHas hHbs hab hL hBa hBb (hu.of_le (m := 1) (by simp)) he hA'
  have hpos := setIntegral_nonneg (μ := volume) (isOpen_plumbedSphere zero L).measurableSet he
  have key :=
    integral_floerEnergyDensity_plumbedPerturbation_zero_eq_action_add_action_add_action_sub_action
      hω hHa hHb hHas hHbs hab hL hu hA hE hγ₁ hγ₂ hγ₃ hγ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ₂ hξp₂ hξΦ₂
      hsrc₂ hconv₂ hξ₃ hξp₃ hξΦ₃ hsrc₃ hconv₃ hξ hξp hξΦ hsrc hconv hneck ha hc₁ hc₂ hc₃ h hn hI₀₁
      hI₀ hI₁ hR₀₁ hR₀ hR₁ κ₁ κ₂ κ₃ κ
  have hR := (abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le (q := zero)
    (by decide) hHa hHb hHas hHbs hab hL hBa hBb u
    {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})).1
  linarith

/-- **The action bound on the sphere plumbed at the input `1`, at cap classes.** This is
`neg_sum_add_sum_le_action_add_action_add_action_sub_action_of_plumbedPerturbation_zero`
for the composition `x₁ (x₂ x₃)`: for a Floer solution `u` with tame almost complex structures,
under the hypotheses of
`integral_floerEnergyDensity_plumbedPerturbation_one_eq_action_add_action_add_action_sub_action`
other than the integrability of the energy density,

`-(∑ p, Ba p + ∑ p, Bb p) ≤ A_{Hb 0}(γ₁, κ₁) + A_{Ha 0}(γ₂, κ₂) + A_{Ha 1}(γ₃, κ₃) - A_{Hb ∞}(γ, κ)
  + a((κ₁, κ₂, κ₃)_u -ᵥ κ)`,

whatever the neck length `L > 4`. -/
theorem
    neg_sum_add_sum_le_action_add_action_add_action_sub_action_of_plumbedPerturbation_one
    (hω : ω.IsNondegenerate) {Ha Hb : Puncture → ℝ → M → ℝ}
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha p)))
    (hHbs : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb p)))
    (hab : Hb one = Ha inf) (hL : 4 < L) {Ba Bb : Puncture → ℝ}
    (hBa : ∀ p t x, |Ha p t x| ≤ Ba p) (hBb : ∀ p t x, |Hb p t x| ≤ Bb p)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : unitInterval, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart zero (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart zero (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    {Φ₂ : PartialDiffeomorph I 𝓘(ℝ, V₂) M V₂ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₂ : ℝ → V₂}
    (hξ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₂) (hξp₂ : Periodic ξ₂ 1)
    (hξΦ₂ : ∀ t, ξ₂ t ∈ Φ₂.target)
    (hsrc₂ : ∀ᶠ s in atTop, ∀ t,
      u (realChart (one.plumbingMap L) (endChart zero (s, t))) ∈ Φ₂.source)
    (hconv₂ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₂ (u (realChart (one.plumbingMap L) (endChart zero (s, t)))) - ξ₂ t‖ +
      ‖fderiv ℝ (Φ₂ ∘ (u ∘ realChart (one.plumbingMap L)) ∘ endChart zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₂ t)‖ ≤ ε)
    {Φ₃ : PartialDiffeomorph I 𝓘(ℝ, V₃) M V₃ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₃ : ℝ → V₃}
    (hξ₃ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₃) (hξp₃ : Periodic ξ₃ 1)
    (hξΦ₃ : ∀ t, ξ₃ t ∈ Φ₃.target)
    (hsrc₃ : ∀ᶠ s in atTop, ∀ t,
      u (realChart (one.plumbingMap L) (endChart one (s, t))) ∈ Φ₃.source)
    (hconv₃ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₃ (u (realChart (one.plumbingMap L) (endChart one (s, t)))) - ξ₃ t‖ +
      ‖fderiv ℝ (Φ₃ ∘ (u ∘ realChart (one.plumbingMap L)) ∘ endChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₃ t)‖ ≤ ε)
    {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    {Φn : PartialDiffeomorph I 𝓘(ℝ, Vn) M Vn ((⊤ : ℕ∞) : WithTop ℕ∞)}
    (hneck : ∀ t, u (endChart one (L / 2, t)) ∈ Φn.source)
    (ha : ∀ x b, a (hurewiczIntHom M x 1 b) = sphereIntegralHom x hσ hdσ b)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hc₃ : ∃ v, IsSmoothBasedCap I γ₃ v) (h : ∃ v, IsSmoothBasedCap I γ v)
    (hn : ∃ v, IsSmoothBasedCap I (plumbedNeckLoop hu.continuousOn (q := one) (by decide)
      (by linarith)) v)
    (hI₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := one) (by decide) hL) (q := .zero)
        (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := one) (by decide) hL) (q := .one)
        (by decide))) v)
    (hI₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := one) (by decide) hL) (q := .zero)
        (by decide)) v)
    (hI₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := one) (by decide) hL) (q := .one)
        (by decide)) v)
    (hR₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := one) (by decide) (by linarith))
        (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := one) (by decide) (by linarith))
        (q := .one) (by decide))) v)
    (hR₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := one) (by decide) (by linarith))
        (q := .zero) (by decide)) v)
    (hR₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := one) (by decide) (by linarith))
        (q := .one) (by decide)) v)
    (κ₁ : SphericalCapClass a c γ₁) (κ₂ : SphericalCapClass a c γ₂)
    (κ₃ : SphericalCapClass a c γ₃) (κ : SphericalCapClass a c γ)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1},
      (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb one L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb one L (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    -(∑ p, Ba p + ∑ p, Bb p) ≤
      SphericalCapClass.action hσ hdσ (ha y₁) (Hb zero) hc₁ κ₁ +
        SphericalCapClass.action hσ hdσ (ha y₂) (Ha zero) hc₂ κ₂ +
        SphericalCapClass.action hσ hdσ (ha y₃) (Ha one) hc₃ κ₃ -
        SphericalCapClass.action hσ hdσ (ha y) (Hb inf) h κ +
        PeriodGroup.area _ _ (SphericalCapClass.glue₃
          (plumbedSphereHomRight hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ)
          (SphericalCapClass.transport (plumbedReceivingSeam hu.continuousOn (by decide) hL
            (by decide) (by decide) hγ₁ hγ) κ₁)
          (SphericalCapClass.transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL
            (by decide) hγ₂).trans (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) κ₂)
          (SphericalCapClass.transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL
            (by decide) hγ₃).trans (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) κ₃) -ᵥ
          κ) := by
  have he (z) (hz) := floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  have hA' : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1} := by
    simpa only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using hA
  -- The energy density is nonnegative, so it is integrable, and its integral is nonnegative.
  have hE := hω.integrableOn_floerEnergyDensity_plumbedPerturbation (q := one) (by decide) hHa hHb
    hHas hHbs hab hL hBa hBb (hu.of_le (m := 1) (by simp)) he hA'
  have hpos := setIntegral_nonneg (μ := volume) (isOpen_plumbedSphere one L).measurableSet he
  have key :=
    integral_floerEnergyDensity_plumbedPerturbation_one_eq_action_add_action_add_action_sub_action
      hω hHa hHb hHas hHbs hab hL hu hA hE hγ₁ hγ₂ hγ₃ hγ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ₂ hξp₂ hξΦ₂
      hsrc₂ hconv₂ hξ₃ hξp₃ hξΦ₃ hsrc₃ hconv₃ hξ hξp hξΦ hsrc hconv hneck ha hc₁ hc₂ hc₃ h hn hI₀₁
      hI₀ hI₁ hR₀₁ hR₀ hR₁ κ₁ κ₂ κ₃ κ
  have hR := (abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le (q := one)
    (by decide) hHa hHb hHas hHbs hab hL hBa hBb u
    {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})).1
  linarith

end TauCeti.SmoothTwoForm.IsNondegenerate
