/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capping.CompactCore
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.LeftCapping.CapClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.CompactCore

/-!
# The energy of the core-perturbed input-exchange family capped at `0` at cap classes

The left unit homotopy of the pair-of-pants product counts the members of the input-exchange
family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c` for `0 ≤ c ≤ 1`, on
`S = ℂ ∖ {0, 1}`. Making their moduli spaces regular calls for perturbing `K_c` on the core of `S`
by Hamiltonian one-forms `δ = δ_s ds + δ_t dt`, and their counts are indexed by cap classes of the
asymptotic orbits. This file proves the energy identity, the energy cutoff and the action bound of
the perturbed data `K_c + δ` at cap classes `κ₀`, `κ₁`, `κ` of the loops
`γ₀`, `γ₁`, `γ` of a map `u` along the input ends `0`, `1` and the output end recentred at `c`, as
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.LeftCapping.CapClass` does for `K_c` itself.

Let `δ` vanish off a compact set `D` contained in an open set `U` of the disc `|w| < 3` on which
the signed longitudinal coordinate of every end is at most `1`. On `U` every member `K_c` vanishes,
so the curvature of `K_c + δ` splits and its integral is bounded by `B_0 + (B_0 + B_1 + B_∞)` plus
that of `δ` when `|H_q| ≤ B_q`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.CompactCore`). The diffeomorphism
`Φ_c` (`TauCeti.Floer.exchangeMap`) is the identity near the disc `|w| < 3`, and off it no point is
sent into `D`, since `Φ_c` fixes the points of `D` and is injective. So the pullback of `K_c + δ`
along `Φ_c` is `K_0 + δ`, the core-perturbed capping datum at `0`
(`TauCeti.Floer.perturbationPullback_exchangeMap_cappedExchangePerturbation_add`).

On a compact manifold `M` with a closed nondegenerate two-form `ω`, for maps whose loops along the
three ends converge in `C¹` through charts:

* **The energy identity.** `E(u) = A_0(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a(A) -
  ∫_S R_{K_c + δ}(u)` for the class `A = (κ₀ ⊔_u κ₁) -ᵥ κ` of `u ∘ Φ_c`
  (`integral_floerEnergyDensity_cappedExchangePerturbation_add_eq_action_add_action_sub_action`,
  in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). It is the energy identity of the
  core-perturbed capping datum at `0` for `u ∘ Φ_c`, transported along `Φ_c`.

For a Floer solution `u` of `K_c + δ` with almost complex structures tamed by `ω`, `|H_q| ≤ B_q`
and `∫ |R_δ(u)| ≤ C`:

* its energy density is integrable over `S`
  (`integrableOn_floerEnergyDensity_cappedExchangePerturbation_add_of_isComplexLinearMap`);
* **the energy cutoff.** `E(u) ≤ A_0(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a(A) +
  (B_0 + (B_0 + B_1 + B_∞) + C)`
  (`integral_floerEnergyDensity_cappedExchangePerturbation_add_le_action_add_action_sub_action_`
  `add`);
* **the action bound.** `-(B_0 + (B_0 + B_1 + B_∞) + C) ≤ A_0(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) -
  A_{H_∞}(γ, κ) + a(A)`
  (`neg_add_sum_add_le_action_add_action_sub_action_of_cappedExchangePerturbation_add`).

The constant `B_0 + (B_0 + B_1 + B_∞)` depends neither on `c ∈ [0, 1]` nor on the neck length
`L > 4`. For a jointly `C¹` family of perturbations `δ_p` with a common compact support, over a
compact set of parameters, one constant `C ≥ 0` bounds `∫ |R_{δ_p}(u)|` for every parameter and
every map into the compact target
(`SmoothTwoForm.IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact`),
so both bounds hold uniformly over the family of perturbations, the members and the neck lengths:
they are the support and compactness bounds that the counts of the perturbed left unit homotopy
need.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product and the classes of capped orbits.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 8.1, on Hamiltonian perturbations, their curvature
  and the energy identity.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology Manifold

namespace TauCeti.Floer

variable {M : Type*} {H : Puncture → ℝ → M → ℝ} {L c : ℝ}

/-- **The perturbed capped family is a pullback of its perturbed start.** For `L ≥ 2` and
`0 ≤ c ≤ 1`, let `δ = δ_s ds + δ_t dt` vanish off a set `D` of the disc `|w| < 3`. Then the
pullback along the diffeomorphism `Φ_c` (`TauCeti.Floer.exchangeMap`) of the member `c` of the
input-exchange family capped at `0` plus `δ` is its member `0`, the capping datum at `0`, plus
`δ`: `Φ_c` is the identity near the disc `|w| < 3`, and off it sends no point into `D`. -/
theorem perturbationPullback_exchangeMap_cappedExchangePerturbation_add (hL : 2 ≤ L)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {δs δt : ℝ × ℝ → M → ℝ} {D : Set (ℝ × ℝ)}
    (hD : ∀ z ∈ D, ‖Complex.equivRealProdCLM.symm z‖ < 3) (hs : ∀ z ∉ D, δs z = 0)
    (ht : ∀ z ∉ D, δt z = 0) (v y : ℝ × ℝ) (x : M) :
    perturbationPullback (exchangeMap c)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1 +
          δs z x)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I + δt z x) v y x =
      cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm y) x
        (Complex.equivRealProdCLM.symm v) + (v.1 * δs y x + v.2 * δt y x) := by
  have hc : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hK := perturbationPullback_exchangeMap_cappedExchangePerturbation (H := H) hL hc₀ hc₁ v y x
  -- The perturbation is untouched by `Φ_c`.
  have hδ : (fderiv ℝ (exchangeMap c) y v).1 * δs (exchangeMap c y) x +
      (fderiv ℝ (exchangeMap c) y v).2 * δt (exchangeMap c y) x =
        v.1 * δs y x + v.2 * δt y x := by
    rcases lt_or_ge ‖Complex.equivRealProdCLM.symm y‖ 3 with h₃ | h₃
    · -- Near the disc `|w| < 3`, `Φ_c` is the identity.
      rw [(exchangeMap_eventuallyEq_id h₃).fderiv_eq, exchangeMap_of_norm_le h₃.le]
      simp
    · -- Off it, neither `y` nor `Φ_c y` lies in `D`: a point of `D` is fixed by `Φ_c`.
      have hy : y ∉ D := fun hy ↦ (hD y hy).not_ge h₃
      have hΦy : exchangeMap c y ∉ D := fun hΦy ↦ hy <| by
        rwa [injective_exchangeMap hc (exchangeMap_of_norm_le (c := c) (hD _ hΦy).le)] at hΦy
      simp [hs _ hy, ht _ hy, hs _ hΦy, ht _ hΦy]
  simp only [perturbationPullback_apply] at hK ⊢
  linear_combination hK + hδ

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer CategoryTheory AlgebraicTopology HomotopyGroup

-- `ω` names the two-form here, so the `ContDiff` scope, whose notation includes `ω`, is not
-- opened, and smoothness `∞` is written out.
variable {E G V V₀ V₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M]
  [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {L c : ℝ}
  {δs δt : ℝ × ℝ → M → ℝ} {D U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M}
  {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ⊤ M] [CompactSpace M] [T2Space M] in
/-- The core-perturbed member `K_c + δ` of the capped family and the core-perturbed capping datum
`K_0 + δ` at `0`, as one-forms `K₁` and `K₀` on `ℂ`, have components `K_c + δ_s`, `K_c + δ_t` and
`K_0 + δ_s`, `K_0 + δ_t`; both are `C¹` on `S × M`, the pullback of `K₁` along `Φ_c` is `K₀`, and
`K₀` is `(update H 0 0)_r(t) dt` beyond the height `L` of each end `r`. -/
private theorem cappedExchangePerturbation_add_aux (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hL : 4 < L) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) (hDU : D ⊆ U)
    (hU₃ : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3)
    (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) {K₁ K₀ : ℂ → M → ℂ →L[ℝ] ℝ}
    (hK₁ : K₁ = fun w x ↦ cappedExchangePerturbation H L c w x +
      (δs (Complex.equivRealProdCLM w) x • Complex.reCLM +
        δt (Complex.equivRealProdCLM w) x • Complex.imCLM))
    (hK₀ : K₀ = fun w x ↦ plumbedPerturbation (Pi.single inf (H zero)) H zero L w x +
      (δs (Complex.equivRealProdCLM w) x • Complex.reCLM +
        δt (Complex.equivRealProdCLM w) x • Complex.imCLM)) :
    ((fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1) =
      fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1 +
        δs z x) ∧
    ((fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) =
      fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
        Complex.I + δt z x) ∧
    ((fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x 1) =
      fun z x ↦ plumbedPerturbation (Pi.single inf (H zero)) H zero L
        (Complex.equivRealProdCLM.symm z) x 1 + δs z x) ∧
    ((fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x Complex.I) =
      fun z x ↦ plumbedPerturbation (Pi.single inf (H zero)) H zero L
        (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) ∧
    (∀ z ∈ thricePuncturedSphereReal, ∀ x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K₁ p.1 p.2) (Complex.equivRealProdCLM.symm z, x)) ∧
    (∀ v y x, perturbationPullback (exchangeMap c)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) v y x =
        K₀ (Complex.equivRealProdCLM.symm y) x (Complex.equivRealProdCLM.symm v)) ∧
    (∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K₀ p.1 p.2) ((w : ℂ), x)) ∧
    (∀ r w x, L ≤ r.endSign * (r.endCoord w).re →
      K₀ w x = update H zero 0 r (r.endCoord w).im x • r.endAngularForm w) := by
  have hK₁s : (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1) =
      fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1 +
        δs z x := by
    funext z x
    simp [hK₁]
  have hK₁t : (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) =
      fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
        Complex.I + δt z x := by
    funext z x
    simp [hK₁]
  refine ⟨hK₁s, hK₁t, by funext z x; simp [hK₀], by funext z x; simp [hK₀], ?_,
    fun v y x ↦ ?_, ?_, fun r w x hw ↦ ?_⟩
  · subst hK₁
    exact contMDiffAt_cappedExchangePerturbation_add hH hHs hL c hδs hδt
  · rw [hK₁s, hK₁t, perturbationPullback_exchangeMap_cappedExchangePerturbation_add
      (by linarith) hc₀ hc₁ (fun z hz ↦ hU₃ z (hDU hz)) hs ht, cappedExchangePerturbation_zero
      (by linarith), hK₀]
    simp [mul_comm]
  · subst hK₀
    exact contMDiffAt_plumbedPerturbation_single_inf_add (by decide) hH hHs hL hδs hδt
  · subst hK₀
    exact plumbedPerturbation_single_inf_add_eq_smul_endAngularForm (by decide) (by linarith)
      (fun z hz ↦ hcore z (hDU hz) r) hs ht hw x

/-- **The energy identity of the core-perturbed input-exchange family capped at `0` at cap
classes.** Let `ω` be a closed nondegenerate two-form on a compact manifold `M`, and `a` a
homomorphism on `H₂(M; ℤ)` which is the integral of `ω` on spherical classes based at the base
points of the loops `γ₀`, `γ₁` and `γ` below. Let `K_c` be the member `c ∈ [0, 1]` of the
input-exchange family capped at `0` along a neck of length `L > 4`, for `C¹` period-one
Hamiltonians `H_q`, and add a `C¹` perturbation `δ` whose components vanish off a compact set `D`
contained in an open set `U` of the disc `|w| < 3` on which the signed longitudinal coordinate of
every end is at most `1`. Let `u` be a smooth map of `S` whose energy density for `K_c + δ` and
symplectic area density are integrable over `S`, and whose loops along the input ends `0`, `1`
and along the output end recentred at `c` converge, in `C¹` through charts, to loops `γ₀`, `γ₁`
and `γ`. Then for cap classes `κ₀`, `κ₁`, `κ` of these loops

`∫_S E = A_0(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) - ∫_S R_{K_c + δ}(u)`,

where `κ₀ ⊔_u κ₁` is the cap class of `γ` glued from `κ₀` and `κ₁` along the seamed pair of pants
of `u ∘ Φ_c`, as in
`integral_floerEnergyDensity_cappedExchangePerturbation_eq_action_add_action_sub_action`. -/
theorem integral_floerEnergyDensity_cappedExchangePerturbation_add_eq_action_add_action_sub_action
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hL : 4 < L) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt))
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hU₃ : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3)
    (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I +
        δt z x) u) thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart .one (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart .one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t) + (c, 0)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t) + (c, 0))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2) + (c, 0)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀' : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁' : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide)) v)
    (hc' : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1 +
          δs z x)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I + δt z x) u z =
      SphericalCapClass.action hσ hdσ ha₀ 0 hc₀' κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁' κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) hc' κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t)))
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₁)
          -ᵥ κ) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1 +
            δs z x)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt z x) z (u z) := by
  have hc : |c| ≤ 1 := (abs_of_nonneg hc₀).trans_le hc₁
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by simp)
  -- The perturbed member `K_c + δ` and the perturbed capping datum `K_0 + δ` as one-forms on `ℂ`.
  set K₁ : ℂ → M → ℂ →L[ℝ] ℝ := fun w x ↦ cappedExchangePerturbation H L c w x +
    (δs (Complex.equivRealProdCLM w) x • Complex.reCLM +
      δt (Complex.equivRealProdCLM w) x • Complex.imCLM) with hK₁def
  set K₀ : ℂ → M → ℂ →L[ℝ] ℝ := fun w x ↦
    plumbedPerturbation (Pi.single inf (H zero)) H zero L w x +
    (δs (Complex.equivRealProdCLM w) x • Complex.reCLM +
      δt (Complex.equivRealProdCLM w) x • Complex.imCLM) with hK₀def
  obtain ⟨hK₁s, hK₁t, hK₀s, hK₀t, hK, hp, -, -⟩ := cappedExchangePerturbation_add_aux hH hHs hL
    hc₀ hc₁ hδs hδt hDU hU₃ hcore hs ht hK₁def hK₀def
  rw [← hK₁s, ← hK₁t] at hE ⊢
  -- Transport everything along `Φ_c`, which maps `S` onto itself, to the map `u ∘ Φ_c` and the
  -- perturbed capping datum `K_0 + δ` at `0`.
  have hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u ∘ exchangeMap c)
      thricePuncturedSphereReal :=
    hu.comp (contDiff_exchangeMap c).contMDiff.contMDiffOn
      fun w hw ↦ (exchangeMap_mem_thricePuncturedSphereReal_iff hc w).2 hw
  have hS := isOpen_thricePuncturedSphereReal.measurableSet
  have himage := image_exchangeMap_thricePuncturedSphereReal hc
  rw [← himage] at hE
  have hEv := integrableOn_of_integrableOn_image_exchangeMap hc hS hE
    fun w hw ↦ ω.floerEnergyDensity_comp_exchangeMap hK hp hc hu₁ hw
  have hAv := (ω.integrableOn_area_image_exchangeMap_iff hc hu₁ hS subset_rfl).1
    (by simpa only [eval₂_mfderiv_stdComplexLine ω, himage] using hA)
  simp only [eval₂_mfderiv_stdComplexLine ω] at hAv
  rw [hK₀s, hK₀t] at hEv
  -- The energy identity of the perturbed capping datum at `0` for `u ∘ Φ_c`.
  have key :=
    integral_floerEnergyDensity_plumbedPerturbation_single_inf_add_eq_action_add_action_sub_action
      hω (q := zero) (by decide) hH hHs hL hδs hδt hD hU hDU hcore hs ht hv hEv hAv
      (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
      (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
      (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))
      hξ₀ hξp₀ hξΦ₀ (eventually_forall_comp_exchangeMap_endChart_mem (by decide) hsrc₀)
      (fun ε hε ↦ eventually_forall_comp_exchangeMap_endChart_le (by decide) Φ₀ (hconv₀ ε hε))
      hξ₁ hξp₁ hξΦ₁ (eventually_forall_comp_exchangeMap_endChart_mem (by decide) hsrc₁)
      (fun ε hε ↦ eventually_forall_comp_exchangeMap_endChart_le (by decide) Φ₁ (hconv₁ ε hε))
      hξ hξp hξΦ (eventually_forall_comp_exchangeMap_endChart_inf_mem hsrc)
      (fun ε hε ↦ eventually_forall_comp_exchangeMap_endChart_inf_le Φ (hconv ε hε))
      ha₀ ha₁ ha hc₀' hc₁' h₀₁ h₀ h₁ hc' κ₀ κ₁ κ
  rw [update_self, update_of_ne (by decide : one ≠ zero)] at key
  have hEeq := ω.integral_floerEnergyDensity_image_exchangeMap hK hp hc hu₁ hS subset_rfl
  have hReq := ω.integral_hamiltonianCurvature_image_exchangeMap hK hp hc u hS subset_rfl
  rw [himage, hK₀s, hK₀t] at hEeq hReq
  rw [hEeq, hReq]
  exact key

omit [I.Boundaryless] [T2Space M] in
/-- **The energy density of a Floer solution of a core-perturbed member of the capped family is
integrable.** Under the hypotheses of
`integral_floerEnergyDensity_cappedExchangePerturbation_add_eq_action_add_action_sub_action` on
the Hamiltonians, the perturbation and the area density, let `u` be `C¹` on `S`, let its loops
along the input ends `0`, `1` and along the output end recentred at `c` converge, jointly in the
height and the angle, to loops `γ₀`, `γ₁` and `γ`, and let `u` solve the Floer equation
`(du - X_{K_c + δ})^{0,1} = 0` on `S` for almost complex structures `J z` on the tangent spaces
`T_{u(z)} M` tamed by `ω`. Then the energy density of `u` for `K_c + δ` is integrable over `S`. -/
theorem integrableOn_floerEnergyDensity_cappedExchangePerturbation_add_of_isComplexLinearMap
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hL : 4 < L) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt))
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hU₃ : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3)
    (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1 +
            δs z x)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt z x) u z).toLinearMap) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I +
        δt z x) u) thricePuncturedSphereReal := by
  have hc : |c| ≤ 1 := (abs_of_nonneg hc₀).trans_le hc₁
  set K₁ : ℂ → M → ℂ →L[ℝ] ℝ := fun w x ↦ cappedExchangePerturbation H L c w x +
    (δs (Complex.equivRealProdCLM w) x • Complex.reCLM +
      δt (Complex.equivRealProdCLM w) x • Complex.imCLM) with hK₁def
  set K₀ : ℂ → M → ℂ →L[ℝ] ℝ := fun w x ↦
    plumbedPerturbation (Pi.single inf (H zero)) H zero L w x +
    (δs (Complex.equivRealProdCLM w) x • Complex.reCLM +
      δt (Complex.equivRealProdCLM w) x • Complex.imCLM) with hK₀def
  obtain ⟨hK₁s, hK₁t, hK₀s, hK₀t, hK, hp, hK₀, hKH⟩ := cappedExchangePerturbation_add_aux hH hHs
    hL hc₀ hc₁ hδs hδt hDU hU₃ hcore hs ht hK₁def hK₀def
  rw [← hK₁s, ← hK₁t] at hfloer ⊢
  have hS := isOpen_thricePuncturedSphereReal.measurableSet
  have himage := image_exchangeMap_thricePuncturedSphereReal hc
  have hΦS (w : ℝ × ℝ) (hw : w ∈ thricePuncturedSphereReal) :
      exchangeMap c w ∈ thricePuncturedSphereReal :=
    (exchangeMap_mem_thricePuncturedSphereReal_iff hc w).2 hw
  have hEc (w : ℝ × ℝ) (hw : w ∈ thricePuncturedSphereReal) :=
    ω.floerEnergyDensity_comp_exchangeMap hK hp hc hu hw
  -- Pass to `u ∘ Φ_c` and the perturbed capping datum `K_0 + δ`, which is `C¹` on `S × M` and
  -- cylindrical beyond the height `L` of each end, with the zero Hamiltonian on the capped end.
  rw [← himage, integrableOn_image_exchangeMap_iff hc hS hEc]
  have he (w : ℝ × ℝ) (hw : w ∈ thricePuncturedSphereReal) :
      0 ≤ ω.floerEnergyDensity (fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x Complex.I) (u ∘ exchangeMap c) w := by
    -- The energy density of `u ∘ Φ_c` is that of `u` at `Φ_c` times the nonnegative Jacobian.
    rw [hEc w hw]
    exact mul_nonneg (det_fderiv_exchangeMap_nonneg hc w)
      (floerEnergyDensity_nonneg hω (hJ _ (hΦS w hw)) (hfloer _ (hΦS w hw)))
  have hAv := (ω.integrableOn_area_image_exchangeMap_iff hc hu hS subset_rfl).1
    (by simpa only [eval₂_mfderiv_stdComplexLine ω, himage] using hA)
  have hR := hω.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf_add (q := zero)
    (by decide) hH hHs hL hδs hδt hD hU hDU hcore hs ht
    (continuousOn_comp_exchangeMap hc hu.continuousOn)
  rw [← hK₀s, ← hK₀t] at hR
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal] at hAv hR
  -- The Hamiltonian terms of `u ∘ Φ_c` along the circles of the three ends converge.
  have hh := tendsto_intervalIntegral_endChart_puncture_rec (H := update H zero 0)
    (continuousOn_comp_exchangeMap hc hu.continuousOn)
    (forall_update_zero (P := fun f ↦ Continuous (uncurry f)) continuous_const
      (fun q ↦ (hHs q).continuous) zero)
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))
  exact (hω.integrable_floerEnergyDensity_of_eq_smul_endAngularForm hK₀ hKH
    (forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH zero)
    (contMDiffOn_comp_exchangeMap hc hu) he hAv hR hh).integrableOn

/-- **The energy cutoff of the core-perturbed input-exchange family capped at `0` at cap
classes.** Under the hypotheses of
`integral_floerEnergyDensity_cappedExchangePerturbation_add_eq_action_add_action_sub_action`,
without integrability of the energy density, let `u` solve the Floer equation
`(du - X_{K_c + δ})^{0,1} = 0` on `S` for almost complex structures `J z` on the tangent spaces
`T_{u(z)} M` tamed by `ω`, let `|H_q| ≤ B_q`, and let the integral of `|R_δ(u)|` be at most
`C ≥ 0`. Then, for the topological energy
`T = A_0(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ)`, the energy of `u` is at
most `T + (B_0 + (B_0 + B_1 + B_∞) + C)`, whatever `c ∈ [0, 1]` and the neck length `L > 4`:
bounding the actions and the area of the class of `u` bounds its energy. -/
theorem
    integral_floerEnergyDensity_cappedExchangePerturbation_add_le_action_add_action_sub_action_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt))
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hU₃ : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3)
    (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ ≤ ENNReal.ofReal C)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart .one (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart .one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t) + (c, 0)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t) + (c, 0))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2) + (c, 0)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀' : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁' : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide)) v)
    (hc' : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1 +
            δs z x)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt z x) u z).toLinearMap) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1 +
          δs z x)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I + δt z x) u z ≤
      SphericalCapClass.action hσ hdσ ha₀ 0 hc₀' κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁' κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) hc' κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t)))
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₁)
          -ᵥ κ) + (B zero + ∑ q, B q + C) := by
  have hE := integrableOn_floerEnergyDensity_cappedExchangePerturbation_add_of_isComplexLinearMap
    hω hH hHs hL hc₀ hc₁ hδs hδt hD hU hDU hU₃ hcore hs ht (hu.of_le (by simp)) hA hγ₀ hγ₁ hγ hJ
    hfloer
  have hid :=
    integral_floerEnergyDensity_cappedExchangePerturbation_add_eq_action_add_action_sub_action
      hω hH hHs hL hc₀ hc₁ hδs hδt hD hU hDU hU₃ hcore hs ht hu hE hA hγ₀ hγ₁
      hγ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv ha₀ ha₁ ha
      hc₀' hc₁' h₀₁ h₀ h₁ hc' κ₀ κ₁ κ
  have hR := (abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_cappedExchangePerturbation_add_le
    hH hHs hB hL hc₀ hc₁ hD.isClosed hU hDU hU₃ hcore hs ht hC₀ hC thricePuncturedSphereReal)).1
  linarith

/-- **The action bound of the core-perturbed input-exchange family capped at `0` at cap
classes.** Under the hypotheses of
`integral_floerEnergyDensity_cappedExchangePerturbation_add_le_action_add_action_sub_action_add`,
the topological energy `A_0(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ)` is at
least `-(B_0 + (B_0 + B_1 + B_∞) + C)`, whatever `c ∈ [0, 1]` and the neck length `L > 4`. This
is the lower bound on the area of the classes of the members of the perturbed family between given
capped orbits behind the support of the coefficients of the perturbed left unit homotopy. -/
theorem neg_add_sum_add_le_action_add_action_sub_action_of_cappedExchangePerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt))
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hU₃ : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3)
    (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ ≤ ENNReal.ofReal C)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart .one (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart .one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t) + (c, 0)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t) + (c, 0))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2) + (c, 0)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀' : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁' : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide)) v)
    (hc' : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1 +
            δs z x)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt z x) u z).toLinearMap) :
    -(B zero + ∑ q, B q + C) ≤
      SphericalCapClass.action hσ hdσ ha₀ 0 hc₀' κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁' κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) hc' κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t)))
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₁)
          -ᵥ κ) := by
  have hE := integrableOn_floerEnergyDensity_cappedExchangePerturbation_add_of_isComplexLinearMap
    hω hH hHs hL hc₀ hc₁ hδs hδt hD hU hDU hU₃ hcore hs ht (hu.of_le (by simp)) hA hγ₀ hγ₁ hγ hJ
    hfloer
  have hid :=
    integral_floerEnergyDensity_cappedExchangePerturbation_add_eq_action_add_action_sub_action
      hω hH hHs hL hc₀ hc₁ hδs hδt hD hU hDU hU₃ hcore hs ht hu hE hA hγ₀ hγ₁
      hγ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv ha₀ ha₁ ha
      hc₀' hc₁' h₀₁ h₀ h₁ hc' κ₀ κ₁ κ
  have hR := (abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_cappedExchangePerturbation_add_le
    hH hHs hB hL hc₀ hc₁ hD.isClosed hU hDU hU₃ hcore hs ht hC₀ hC thricePuncturedSphereReal)).1
  have hpos := setIntegral_nonneg (μ := volume) isOpen_thricePuncturedSphereReal.measurableSet
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  linarith

end TauCeti.SmoothTwoForm.IsNondegenerate
