/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Asymptotic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.GluedDisc

/-!
# The energy of a plumbed four-punctured sphere at its capped asymptotic orbits

Plumb the output end at `∞` of a pair of pants `S'`, with Hamiltonians `Ha`, into the input end
`q ≠ ∞` of a pair of pants `S`, with Hamiltonians `Hb`, `Hb q = Ha ∞`, along a neck of length
`L > 4`, through the plumbing map `ψ`, with the plumbed perturbation `K`
(`TauCeti.Floer.plumbedPerturbation`). For a map `u` of the four-punctured sphere
`Σ_L = ℂ ∖ {0, 1, ψ(1)}` into a manifold `M` with a nondegenerate two-form `ω`, the energy identity
`∫ E = ∫ u^*ω - (Hamiltonian terms at the asymptotic loops) + ∫ R_K(u)`
(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation`) keeps the area
`∫ u^*ω` as a separate term, which on a target that is not symplectically aspherical depends on the
homotopy class of `u`. This file writes it through capped actions of the four asymptotic orbits, as
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedOrbit` does for one pair of pants.

Cap the inputs of the inserted pair of pants by discs `D₀`, `D₁` and the other input `r` of the
receiving one by a disc `D`, and the output by the cap glued from them along `u`
(`TauCeti.Floer.plumbedGluedDisc`), whose area is computed in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.GluedDisc`. Then

`∫ E = A(x_∞, output cap ⋆ u|_∞) - A(x'₀, D₀ ⋆ u|₀) - A(x'₁, D₁ ⋆ u|₁) - A(x_r, D ⋆ u|_r)
  + ∫ R_K(u)`

for the asymptotic capped actions `A` (`TauCeti.Floer.asymptoticCappedAction`), each capped by its
cap followed by `u` along its end
(`IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_eq_asymptoticCappedAction` in
`TauCeti.SmoothTwoForm`). The output cap is the cap glued from the input caps along `u`, so
relative to these caps the class of `u` vanishes. With the curvature bound of the plumbed
perturbation, uniform in `L`, the energy is at most this combination of capped actions plus
`∑ Ba + ∑ Bb`
(`IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_le_asymptoticCappedAction_add`),
and for a Floer solution with tame almost complex structures the combination is at least
`-(∑ Ba + ∑ Bb)`
(`IsNondegenerate.neg_sum_add_sum_le_asymptoticCappedAction_of_plumbedPerturbation`, both in
`TauCeti.SmoothTwoForm`): the action of the output, capped by the cap glued from the caps of the
inputs, is at least the sum of the capped actions of the three inputs minus a constant independent
of the neck length. These are the energy cutoff and the action bound behind the support of the
counts of the broken compositions of the pair-of-pants product.

## Main results

* `TauCeti.Floer.setIntegral_sub_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc`: the
  symplectic area minus the Hamiltonian terms at the loops of the four ends is the combination of
  the capped actions, with no Floer equation involved.

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_eq_asymptoticCappedAction`: the
  energy identity at the capped asymptotic orbits.
* `IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_le_asymptoticCappedAction_add`
  and `IsNondegenerate.neg_sum_add_sum_le_asymptoticCappedAction_of_plumbedPerturbation`: the
  energy cutoff and the action bound, uniform in the neck length.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the energy of the pair of pants.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the energy estimates for compositions of pair-of-pants products.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  energy identity of perturbed pseudoholomorphic curves.
-/

public section

open Set Real Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart contDiff_realChart equivRealProdCLM_symm_realChart)
open scoped Topology

namespace TauCeti.Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] {q : Puncture} {L : ℝ}

/-- **The topological energy of a plumbed sphere through the caps of its ends.** The symplectic
area of a map `u` of the plumbed four-punctured sphere, minus the Hamiltonian terms at any loops
`xa`, `xb` of its four outer ends, with the sign `+` on the inputs and `-` on the output, is the
asymptotic capped action of the output at these loops minus those of the three inputs, for the caps
of `TauCeti.Floer.setIntegral_plumbedSphere_eq_rectangleIntegral_plumbedGluedDisc`: the inputs
capped by `D₀`, `D₁` and `D` followed by `u` along their ends, the output by the cap glued from them
along `u` (`TauCeti.Floer.plumbedGluedDisc`) followed by `u` along the output end. -/
theorem setIntegral_sub_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc
    [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M) (hq : q ≠ inf)
    {r : Puncture} (hrq : r ≠ q) (hr : r ≠ inf) (hL : 4 < L) {Ha Hb : Puncture → ℝ → M → ℝ}
    {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (q.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (q.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart r (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap q L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap q L D₀ D₁ u (s, 0)) (xa xb : Puncture → ℝ → M) :
    (∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}, (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
        ((∑ p ∈ Finset.univ.erase inf, ∫ t in (0 : ℝ)..1, Ha p t (xa p t)) +
          ∑ p ∈ Finset.univ.erase q, p.endSign * ∫ t in (0 : ℝ)..1, Hb p t (xb p t)) =
      asymptoticCappedAction ω.val (Hb inf) u inf (plumbedGluedDisc q L D₀ D₁ D u)
          (xb inf) -
        asymptoticCappedAction ω.val (Ha zero) (u ∘ realChart (q.plumbingMap L)) zero D₀
          (xa zero) -
        asymptoticCappedAction ω.val (Ha one) (u ∘ realChart (q.plumbingMap L)) one D₁
          (xa one) -
        asymptoticCappedAction ω.val (Hb r) u r D (xb r) := by
  have hA' : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := by
    simpa only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using hA
  simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag]
  rw [setIntegral_plumbedSphere_eq_rectangleIntegral_plumbedGluedDisc ω hq hrq hr hL hu hA' hD₀
    hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁, Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Puncture.sum_univ, Puncture.sum_univ]
  simp only [asymptoticCappedAction_def, endSign_zero, endSign_one, endSign_inf,
    endSign_eq_one hr]
  rcases eq_zero_and_eq_one_or_eq_one_and_eq_zero hq hrq hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [endSign_zero, endSign_one] <;> ring

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {Ha Hb : Puncture → ℝ → M → ℝ}
  {q : Puncture} {L : ℝ}

/-- **The energy identity on a plumbed four-punctured sphere at its capped asymptotic orbits.**
Plumb the output end of a pair of pants with bounded period-one `C¹` Hamiltonians `Ha` into the
input end `q ≠ ∞` of one with bounded period-one `C¹` Hamiltonians `Hb`, with `Hb q = Ha ∞`, along
a neck of length `L > 4`, through the plumbing map `ψ`, for Hamiltonians on a finite-dimensional
manifold with a nondegenerate two-form `ω`. Let `u` be a map of the plumbed sphere, under the
hypotheses of `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation`,
with asymptotic loops `xa` along the inputs of the inserted pair of pants and `xb` along the
remaining input `r` and the output of the receiving one. Cap the inputs of the inserted pair of
pants by `C¹` maps `D₀`, `D₁` sharing their seam, and the input `r` by a `C¹` map `D` sharing its
seam with the cap of the receiving input carried through the neck. Then the energy of `u` is the
asymptotic capped action of the output, capped by the cap glued from the input caps along `u`
(`TauCeti.Floer.plumbedGluedDisc`) followed by `u` along the output end, minus those of the three
inputs, each capped by its cap followed by `u` along its end, plus the integrated curvature. -/
theorem IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_eq_asymptoticCappedAction
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q) (hr : r ≠ inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha p)))
    (hHbs : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb p)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {Ba Bb : Puncture → ℝ}
    (hBa : ∀ p t x, |Ha p t x| ≤ Ba p) (hBb : ∀ p t x, |Hb p t x| ≤ Bb p) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {xa xb : Puncture → ℝ → M}
    (hxa : ∀ p, p ≠ inf → ∀ t, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (q.plumbingMap L (p.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (xa p t)))
    (hxb : ∀ p, p ≠ q → ∀ t, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (xb p t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (q.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (q.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart r (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap q L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap q L D₀ D₁ u (s, 0)) :
    ∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      asymptoticCappedAction ω.val (Hb inf) u inf (plumbedGluedDisc q L D₀ D₁ D u)
          (xb inf) -
        asymptoticCappedAction ω.val (Ha zero) (u ∘ realChart (q.plumbingMap L)) zero D₀
          (xa zero) -
        asymptoticCappedAction ω.val (Ha one) (u ∘ realChart (q.plumbingMap L)) one D₁
          (xa one) -
        asymptoticCappedAction ω.val (Hb r) u r D (xb r) +
        ∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}, ω.hamiltonianCurvature
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) := by
  rw [hω.integral_floerEnergyDensity_plumbedPerturbation hq hHa hHb hHas hHbs hab hL hBa hBb hu hxa
    hxb hE hA, setIntegral_sub_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc ω hq hrq hr
      hL hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ xa xb]

/-- **The energy cutoff on a plumbed four-punctured sphere.** Under the hypotheses of
`IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_eq_asymptoticCappedAction`, the
energy of `u` is at most the asymptotic capped action of the output minus those of the three
inputs, plus `∑ p, Ba p + ∑ p, Bb p`, whatever the neck length `L > 4`. So a bound on the capped
actions bounds the energy. -/
theorem
    IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_le_asymptoticCappedAction_add
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q) (hr : r ≠ inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha p)))
    (hHbs : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb p)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {Ba Bb : Puncture → ℝ}
    (hBa : ∀ p t x, |Ha p t x| ≤ Ba p) (hBb : ∀ p t x, |Hb p t x| ≤ Bb p) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {xa xb : Puncture → ℝ → M}
    (hxa : ∀ p, p ≠ inf → ∀ t, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (q.plumbingMap L (p.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (xa p t)))
    (hxb : ∀ p, p ≠ q → ∀ t, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (xb p t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (q.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (q.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart r (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap q L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap q L D₀ D₁ u (s, 0)) :
    ∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z ≤
      asymptoticCappedAction ω.val (Hb inf) u inf (plumbedGluedDisc q L D₀ D₁ D u)
          (xb inf) -
        asymptoticCappedAction ω.val (Ha zero) (u ∘ realChart (q.plumbingMap L)) zero D₀
          (xa zero) -
        asymptoticCappedAction ω.val (Ha one) (u ∘ realChart (q.plumbingMap L)) one D₁
          (xa one) -
        asymptoticCappedAction ω.val (Hb r) u r D (xb r) + (∑ p, Ba p + ∑ p, Bb p) := by
  have h := (abs_le.1 (hω.abs_integral_floerEnergyDensity_plumbedPerturbation_sub_le hq hHa hHb
    hHas hHbs hab hL hBa hBb hu hxa hxb hE hA)).2
  have heq := setIntegral_sub_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc ω hq hrq hr
    hL hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ xa xb (Ha := Ha) (Hb := Hb)
  linarith

/-- **The capped asymptotic actions of a Floer solution on a plumbed sphere are bounded below.**
Under the hypotheses of
`IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_eq_asymptoticCappedAction`, other
than the integrability of the energy density, let `u` solve the Floer equation
`(du - X_K)^{0,1} = 0` for almost complex structures `J z` on the tangent spaces `T_{u(z)} M` tamed
by the two-form. Then the asymptotic capped action of the output, capped by the cap glued from the
input caps along `u`, minus those of the three inputs is at least `-(∑ p, Ba p + ∑ p, Bb p)`,
whatever the neck length `L > 4`: the action of the output, so capped, is at least the sum of the
capped actions of the inputs minus that constant. -/
theorem IsNondegenerate.neg_sum_add_sum_le_asymptoticCappedAction_of_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q) (hr : r ≠ inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha p)))
    (hHbs : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb p)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {Ba Bb : Puncture → ℝ}
    (hBa : ∀ p t x, |Ha p t x| ≤ Ba p) (hBb : ∀ p t x, |Hb p t x| ≤ Bb p) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {xa xb : Puncture → ℝ → M}
    (hxa : ∀ p, p ≠ inf → ∀ t, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (q.plumbingMap L (p.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (xa p t)))
    (hxb : ∀ p, p ≠ q → ∀ t, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (xb p t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (q.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (q.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart r (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap q L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap q L D₀ D₁ u (s, 0))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1},
      (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    -(∑ p, Ba p + ∑ p, Bb p) ≤
      asymptoticCappedAction ω.val (Hb inf) u inf (plumbedGluedDisc q L D₀ D₁ D u)
          (xb inf) -
        asymptoticCappedAction ω.val (Ha zero) (u ∘ realChart (q.plumbingMap L)) zero D₀
          (xa zero) -
        asymptoticCappedAction ω.val (Ha one) (u ∘ realChart (q.plumbingMap L)) one D₁
          (xa one) -
        asymptoticCappedAction ω.val (Hb r) u r D (xb r) := by
  have h := hω.neg_sum_add_sum_le_integral_sub_sum_add_sum_of_plumbedPerturbation hq hHa hHb hHas
    hHbs hab hL hBa hBb hu hxa hxb hA hJ hfloer
  rwa [setIntegral_sub_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc ω hq hrq hr hL hu hA
    hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ xa xb] at h

end TauCeti.SmoothTwoForm
