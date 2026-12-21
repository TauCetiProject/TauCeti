/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.CappedOrbit

/-!
# The energy of the plumbed members of the associativity family at their capped orbits

The associativity of the pair-of-pants product on homology compares `(x₁ x₂) x₃` with
`x₁ (x₂ x₃)` through the family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`,
`τ ∈ ℝ`, of Floer data on spheres with three moving input ends. Its energy identity
(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation`) keeps the
symplectic area `∫ u^*ω` as a separate term, which on a target that is not symplectically
aspherical depends on the homotopy class of `u`. The chain homotopy that the family produces needs
supported coefficients, and on a closed symplectic manifold this support is an action bound for
capped orbits. This file writes the energy of the members `τ ≤ 0` and `τ ≥ 1` through capped
actions of the four asymptotic orbits, as
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.CappedOrbit` does for one plumbed
four-punctured sphere.

For `τ ≤ 0` the member `K_τ` is the plumbed datum of `(x₁ x₂) x₃` with the neck Hamiltonian
scaled by `β(-τ)` (`TauCeti.Floer.associativityPerturbation_of_nonpos`), on the sphere
`ℂ ∖ {0, ψ(1), 1}` for the plumbing map `ψ` of the input `0`, and for `τ ≥ 1` that of
`x₁ (x₂ x₃)` with the neck Hamiltonian scaled by `β(τ - 1)`
(`TauCeti.Floer.associativityPerturbation_of_one_le`), on the sphere `ℂ ∖ {0, 1, ψ(1)}` for the
plumbing map `ψ` of the input `1`. On the sphere of `(x₁ x₂) x₃`, cap the inputs `x₁`, `x₂` of the
inserted pair of pants by discs `D₀`, `D₁` read through `ψ`, the input `x₃` by a disc `D`, and the
output by the cap glued from them along `u` (`TauCeti.Floer.plumbedGluedDisc`). Then:

* **The area through the caps.** The symplectic area of `u` plus the Hamiltonian terms at any
  loops of the four ends is the asymptotic capped actions of the three inputs minus that of the
  output
  (`TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos`).
  This is topology, from
  `TauCeti.Floer.setIntegral_add_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc`, and
  involves no Floer equation.
* **The energy identity at the capped asymptotic orbits.**

  `∫ E = A(x₁, D₀ ⋆ u) + A(x₂, D₁ ⋆ u) + A(x₃, D ⋆ u) - A(x_out, output cap ⋆ u) - ∫ R_{K_τ}(u)`

  where `A` is the asymptotic capped action (`TauCeti.Floer.asymptoticCappedAction`) and each
  cap is followed by `u` along its end. The output cap is glued from the input caps along `u`, so
  relative to these caps the class of `u` vanishes.
* **The energy cutoff and the action bound.** For `τ ≤ 0` the member does not depend on the
  intermediate Hamiltonian `G'` of `x₁ (x₂ x₃)`
  (`TauCeti.Floer.associativityPerturbation_congr_right_of_le_one`), so the curvature bound of the
  family (`SmoothTwoForm.abs_setIntegral_hamiltonianCurvature_associativityPerturbation_le`), taken
  with `G' = 0`, bounds its integrated curvature by `∑ i, B i + Bout + 2 BG`. Hence the energy is at
  most the combination of capped actions plus that constant, and for a Floer solution with tame
  almost complex structures the combination is at least its negative: the action of the output,
  capped by the cap glued from the caps of the inputs, is at most the sum of the capped actions of
  the inputs plus the constant. Both hold uniformly in `τ ≤ 0` and in the neck length `L > 4`.

The members `τ ≥ 1` are treated in the same way, with the inputs of the plumbed sphere of
`x₁ (x₂ x₃)` relabelled: `x₁` is the remaining input `0` of the receiving pair of pants, and `x₂`,
`x₃` are the inputs `0` and `1` of the inserted one. They do not depend on the intermediate
Hamiltonian `G` of `(x₁ x₂) x₃`, and the constant is `∑ i, B i + Bout + 2 BG'`.

The members `0 < τ < 1`, spheres with three moving input ends that are not plumbed, have their cap
of the output glued from the caps of the inputs in
`TauCeti.Floer.SphericalCapClass.associativityGlue`. Their energy identity, energy cutoff and
action bound, read on the plumbed sphere of `(x₁ x₂) x₃` through the flow
`TauCeti.Floer.associativityFlow` moving the input discs, are stated for every member in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity.Flow`.

## Main results

In the namespace `TauCeti.Floer`:

* `setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos` and its
  `_of_one_le` form: the area plus the Hamiltonian terms through the caps.

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_nonpos`
  and its `_of_one_le` form: the energy identity at the capped asymptotic orbits.
* `integral_floerEnergyDensity_associativityPerturbation_le_asymptoticCappedAction_add_of_nonpos`
  and its `_of_one_le` form: the energy cutoff.
* `neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_of_nonpos` and its
  `_of_one_le` form: the action bound.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product and the energy estimates
  over its families.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the energy of the pair of pants.
-/

public section

open Set Real Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Topology

namespace TauCeti.Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] {L : ℝ}

/-- **The area of a member `τ ≤ 0` of the associativity family through the caps of its ends.**
For `τ ≤ 0` and `L > 4` the configuration of input ends of the associativity family is that of
the plumbed sphere of `(x₁ x₂) x₃`, the output end of a pair of pants plumbed into the input `0`
of another through the plumbing map `ψ`. Let `u` be a `C¹` map of the plane minus the centers of
the input ends with integrable area density. Cap the inputs `x₁`, `x₂` by `C¹` maps `D₀`, `D₁`
sharing their seam, which end at the loops of `u ∘ ψ` along the inputs `0` and `1` of the inserted
pair of pants at height `0`, and the input `x₃` by a `C¹` map `D` sharing its seam with the cap of
the receiving input carried through the neck. Then the symplectic area of `u`, plus the Hamiltonian
terms at any loops `x i` of the inputs and `xout` of the output, is the asymptotic capped actions
of the inputs minus that of the output, capped by the cap glued from `D₀`, `D₁` and `D` along `u`.
-/
theorem setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos
    [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M) (hL : 4 < L) {τ : ℝ} (hτ : τ ≤ 0)
    (H : Fin 3 → ℝ → M → ℝ) (Hout : ℝ → M → ℝ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (zero.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (zero.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart one (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap zero L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap zero L D₀ D₁ u (s, 0)) (x : Fin 3 → ℝ → M)
    (xout : ℝ → M) :
    (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) =
      asymptoticCappedAction ω.val (H 0) (u ∘ realChart (zero.plumbingMap L)) zero D₀ (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (zero.plumbingMap L)) one D₁ (x 1) +
        asymptoticCappedAction ω.val (H 2) u one D (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc zero L D₀ D₁ D u) xout := by
  -- The plane minus the centers of the configuration is the plumbed sphere of `(x₁ x₂) x₃`.
  have hS : {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} =
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1} := by
    rw [associativityCenter_eq_plumbedCenters_of_nonpos hτ, plumbedCenters_def]
    exact setOf_forall_ne_endCenter_plumbingMap_endCenter (by decide) (by decide) (by decide) L
  rw [hS] at hu hA ⊢
  have key := setIntegral_add_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc ω
    (q := zero) (r := one) (by decide) (by decide) (by decide) hL
    (Ha := fun p ↦ if p = zero then H 0 else H 1) (Hb := fun p ↦ if p = inf then Hout else H 2)
    hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁
    (fun p ↦ if p = zero then x 0 else x 1) (fun p ↦ if p = inf then xout else x 2)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Puncture.sum_univ, Puncture.sum_univ] at key
  simp only [reduceCtorEq, ↓reduceIte, endSign_zero, endSign_one, endSign_inf] at key
  rw [Fin.sum_univ_three]
  linarith

/-- **The area of a member `τ ≥ 1` of the associativity family through the caps of its ends.**
For `τ ≥ 1` and `L > 4` the configuration of input ends of the associativity family, listed from
the input `x₂`, is that of the plumbed sphere of `x₁ (x₂ x₃)`, the output end of a pair of pants
plumbed into the input `1` of another through the plumbing map `ψ`. Let `u` be a `C¹` map of the
plane minus the centers of the input ends with integrable area density. Cap the inputs `x₂`, `x₃`
by `C¹` maps `D₀`, `D₁` sharing their seam, which end at the loops of `u ∘ ψ` along the inputs `0`
and `1` of the inserted pair of pants at height `0`, and the input `x₁` by a `C¹` map `D` sharing
its seam with the cap of the receiving input carried through the neck. Then the symplectic area of
`u`, plus the Hamiltonian terms at any loops `x i` of the inputs and `xout` of the output, is the
asymptotic capped actions of the inputs minus that of the output, capped by the cap glued from
`D₀`, `D₁` and `D` along `u`. -/
theorem setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le
    [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M) (hL : 4 < L) {τ : ℝ} (hτ : 1 ≤ τ)
    (H : Fin 3 → ℝ → M → ℝ) (Hout : ℝ → M → ℝ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (one.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (one.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart zero (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap one L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap one L D₀ D₁ u (s, 0)) (x : Fin 3 → ℝ → M)
    (xout : ℝ → M) :
    (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) =
      asymptoticCappedAction ω.val (H 0) u zero D (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (one.plumbingMap L)) zero D₀ (x 1) +
        asymptoticCappedAction ω.val (H 2) (u ∘ realChart (one.plumbingMap L)) one D₁ (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc one L D₀ D₁ D u) xout := by
  -- The plane minus the centers of the configuration, listed from `x₂`, is the plumbed sphere of
  -- `x₁ (x₂ x₃)`.
  have hS : {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} =
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1} := by
    have hrot : {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} =
        {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ ∘ finRotate 3) j} := by
      ext z
      exact (finRotate 3).forall_congr_right.symm
    rw [hrot, associativityCenter_comp_finRotate_of_one_le hτ, plumbedCenters_def]
    exact setOf_forall_ne_endCenter_plumbingMap_endCenter (by decide) (by decide) (by decide) L
  rw [hS] at hu hA ⊢
  have key := setIntegral_add_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc ω
    (q := one) (r := zero) (by decide) (by decide) (by decide) hL
    (Ha := fun p ↦ if p = zero then H 1 else H 2) (Hb := fun p ↦ if p = inf then Hout else H 0)
    hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁
    (fun p ↦ if p = zero then x 1 else x 2) (fun p ↦ if p = inf then xout else x 0)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Puncture.sum_univ, Puncture.sum_univ] at key
  simp only [reduceCtorEq, ↓reduceIte, endSign_zero, endSign_one, endSign_inf] at key
  rw [Fin.sum_univ_three]
  linarith

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace E']
  {I : ModelWithCorners ℝ E E'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ}
  {Hout G G' : ℝ → M → ℝ} {L : ℝ}

/-- **The energy identity of a member `τ ≤ 0` of the associativity family at its capped
asymptotic orbits.** Let `K_τ`, `τ ≤ 0`, be a member of the associativity family of bounded
period-one `C¹` Hamiltonians on a finite-dimensional manifold with a nondegenerate two-form, with
neck length `L > 4`, and let `u` be a map under the hypotheses of
`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation`, with
asymptotic loops `x i` of the inputs and `xout` of the output. Cap the inputs `x₁`, `x₂` and `x₃` as
in `TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos`. Then
the energy of `u` is the asymptotic capped actions of the inputs, each capped by its cap followed
by `u` along its end, minus that of the output, capped by the cap glued from them along `u`
followed by `u` along the output end, minus the integrated curvature. The member does not depend on
the intermediate Hamiltonian `G'` of `x₁ (x₂ x₃)`, on which nothing is assumed. -/
theorem integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_nonpos
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hL : 4 < L) {τ : ℝ} (hτ : τ ≤ 0)
    {B : Fin 3 → ℝ} {Bout BG : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {x : Fin 3 → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
          zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (zero.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (zero.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart one (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap zero L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap zero L D₀ D₁ u (s, 0)) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z =
      asymptoticCappedAction ω.val (H 0) (u ∘ realChart (zero.plumbingMap L)) zero D₀ (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (zero.plumbingMap L)) one D₁ (x 1) +
        asymptoticCappedAction ω.val (H 2) u one D (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc zero L D₀ D₁ D u) xout -
        ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.hamiltonianCurvature
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z) := by
  rw [associativityPerturbation_congr_right_of_le_one (hτ.trans zero_le_one) G' 0] at hE ⊢
  rw [hω.integral_floerEnergyDensity_associativityPerturbation hH hHs hHout hHouts
      hG hGs (fun _ ↦ rfl) contMDiff_const hL τ hB hBout hBG (BG' := 0)
      (fun _ _ ↦ by simp) hu hx hxout hE hA,
    setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos ω hL hτ H Hout hu hA
      hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ x xout]

/-- **The energy cutoff of a member `τ ≤ 0` of the associativity family.** Under the hypotheses
of `integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_nonpos`,
the energy of `u` is at most the asymptotic capped actions of the three inputs minus that of the
output, plus `∑ i, B i + Bout + 2 BG`, whatever `τ ≤ 0` and the neck length `L > 4`. -/
theorem
    integral_floerEnergyDensity_associativityPerturbation_le_asymptoticCappedAction_add_of_nonpos
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hL : 4 < L) {τ : ℝ} (hτ : τ ≤ 0)
    {B : Fin 3 → ℝ} {Bout BG : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {x : Fin 3 → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
          zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (zero.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (zero.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart one (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap zero L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap zero L D₀ D₁ u (s, 0)) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z ≤
      asymptoticCappedAction ω.val (H 0) (u ∘ realChart (zero.plumbingMap L)) zero D₀ (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (zero.plumbingMap L)) one D₁ (x 1) +
        asymptoticCappedAction ω.val (H 2) u one D (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc zero L D₀ D₁ D u) xout +
        (∑ i, B i + Bout + 2 * BG) := by
  rw [associativityPerturbation_congr_right_of_le_one (hτ.trans zero_le_one) G' 0] at hE ⊢
  have h := (abs_le.1 (hω.abs_integral_floerEnergyDensity_associativityPerturbation_sub_le hH hHs
    hHout hHouts hG hGs (fun _ ↦ rfl) contMDiff_const hL τ hB hBout hBG (BG' := 0)
      (fun _ _ ↦ by simp) hu hx hxout hE hA)).2
  have heq := setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos ω hL hτ H
    Hout hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ x xout
  linarith

/-- **The capped asymptotic actions of a Floer solution along the members `τ ≤ 0` of the
associativity family are bounded below.** Under the hypotheses of
`integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_nonpos`, other
than the integrability of the energy density, let `u` solve the Floer equation
`(du - X_{K_τ})^{0,1} = 0` for almost complex structures `J z` on the tangent spaces `T_{u(z)} M`
tamed by the two-form. Then the asymptotic capped actions of the three inputs minus that of the
output, capped by the cap glued from the input caps along `u`, is at least
`-(∑ i, B i + Bout + 2 BG)`, whatever `τ ≤ 0` and the neck length `L > 4`. -/
theorem neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_of_nonpos
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hL : 4 < L) {τ : ℝ} (hτ : τ ≤ 0)
    {B : Fin 3 → ℝ} {Bout BG : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {x : Fin 3 → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
          zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (zero.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (zero.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart one (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap zero L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap zero L D₀ D₁ u (s, 0))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    -(∑ i, B i + Bout + 2 * BG) ≤
      asymptoticCappedAction ω.val (H 0) (u ∘ realChart (zero.plumbingMap L)) zero D₀ (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (zero.plumbingMap L)) one D₁ (x 1) +
        asymptoticCappedAction ω.val (H 2) u one D (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc zero L D₀ D₁ D u) xout := by
  rw [associativityPerturbation_congr_right_of_le_one (hτ.trans zero_le_one) G' 0] at hfloer
  have h := hω.neg_sum_add_le_integral_add_of_associativityPerturbation hH hHs hHout hHouts
    hG hGs (fun _ ↦ rfl) contMDiff_const hL τ hB hBout hBG (BG' := 0)
      (fun _ _ ↦ by simp) hu hx hxout hA hJ hfloer
  have heq := setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos ω hL hτ H
    Hout hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ x xout
  linarith

/-- **The energy identity of a member `τ ≥ 1` of the associativity family at its capped
asymptotic orbits.** Let `K_τ`, `τ ≥ 1`, be a member of the associativity family of bounded
period-one `C¹` Hamiltonians on a finite-dimensional manifold with a nondegenerate two-form, with
neck length `L > 4`, and let `u` be a map under the hypotheses of
`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation`, with
asymptotic loops `x i` of the inputs and `xout` of the output. Cap the inputs `x₁`, `x₂` and `x₃` as
in `TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le`. Then
the energy of `u` is the asymptotic capped actions of the inputs, each capped by its cap followed
by `u` along its end, minus that of the output, capped by the cap glued from them along `u`
followed by `u` along the output end, minus the integrated curvature. The member does not depend on
the intermediate Hamiltonian `G` of `(x₁ x₂) x₃`, on which nothing is assumed. -/
theorem integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_one_le
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hL : 4 < L) {τ : ℝ} (hτ : 1 ≤ τ)
    {B : Fin 3 → ℝ} {Bout BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG' : ∀ t x, |G' t x| ≤ BG') {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {x : Fin 3 → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
          zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (one.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (one.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart zero (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap one L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap one L D₀ D₁ u (s, 0)) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z =
      asymptoticCappedAction ω.val (H 0) u zero D (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (one.plumbingMap L)) zero D₀ (x 1) +
        asymptoticCappedAction ω.val (H 2) (u ∘ realChart (one.plumbingMap L)) one D₁ (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc one L D₀ D₁ D u) xout -
        ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.hamiltonianCurvature
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z) := by
  rw [associativityPerturbation_congr_left_of_nonneg (zero_le_one.trans hτ) G 0] at hE ⊢
  rw [hω.integral_floerEnergyDensity_associativityPerturbation hH hHs hHout hHouts
      (fun _ ↦ rfl) contMDiff_const hG' hG's hL τ hB hBout (BG := 0) (fun _ _ ↦ by simp)
      hBG' hu hx hxout hE hA,
    setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le ω hL hτ H Hout hu hA
      hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ x xout]

/-- **The energy cutoff of a member `τ ≥ 1` of the associativity family.** Under the hypotheses
of `integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_one_le`,
the energy of `u` is at most the asymptotic capped actions of the three inputs minus that of the
output, plus `∑ i, B i + Bout + 2 BG'`, whatever `τ ≥ 1` and the neck length `L > 4`. -/
theorem
    integral_floerEnergyDensity_associativityPerturbation_le_asymptoticCappedAction_add_of_one_le
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hL : 4 < L) {τ : ℝ} (hτ : 1 ≤ τ)
    {B : Fin 3 → ℝ} {Bout BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG' : ∀ t x, |G' t x| ≤ BG') {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {x : Fin 3 → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
          zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (one.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (one.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart zero (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap one L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap one L D₀ D₁ u (s, 0)) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z ≤
      asymptoticCappedAction ω.val (H 0) u zero D (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (one.plumbingMap L)) zero D₀ (x 1) +
        asymptoticCappedAction ω.val (H 2) (u ∘ realChart (one.plumbingMap L)) one D₁ (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc one L D₀ D₁ D u) xout +
        (∑ i, B i + Bout + 2 * BG') := by
  rw [associativityPerturbation_congr_left_of_nonneg (zero_le_one.trans hτ) G 0] at hE ⊢
  have h := (abs_le.1 (hω.abs_integral_floerEnergyDensity_associativityPerturbation_sub_le hH hHs
    hHout hHouts (fun _ ↦ rfl) contMDiff_const hG' hG's hL τ hB hBout (BG := 0) (fun _ _ ↦ by simp)
      hBG' hu hx hxout hE hA)).2
  have heq := setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le ω hL hτ H
    Hout hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ x xout
  linarith

/-- **The capped asymptotic actions of a Floer solution along the members `τ ≥ 1` of the
associativity family are bounded below.** Under the hypotheses of
`integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_one_le`, other
than the integrability of the energy density, let `u` solve the Floer equation
`(du - X_{K_τ})^{0,1} = 0` for almost complex structures `J z` on the tangent spaces `T_{u(z)} M`
tamed by the two-form. Then the asymptotic capped actions of the three inputs minus that of the
output, capped by the cap glued from the input caps along `u`, is at least
`-(∑ i, B i + Bout + 2 BG')`, whatever `τ ≥ 1` and the neck length `L > 4`. -/
theorem neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_of_one_le
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hL : 4 < L) {τ : ℝ} (hτ : 1 ≤ τ)
    {B : Fin 3 → ℝ} {Bout BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG' : ∀ t x, |G' t x| ≤ BG') {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {x : Fin 3 → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
          zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (one.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (one.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart zero (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap one L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap one L D₀ D₁ u (s, 0))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    -(∑ i, B i + Bout + 2 * BG') ≤
      asymptoticCappedAction ω.val (H 0) u zero D (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (one.plumbingMap L)) zero D₀ (x 1) +
        asymptoticCappedAction ω.val (H 2) (u ∘ realChart (one.plumbingMap L)) one D₁ (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc one L D₀ D₁ D u) xout := by
  rw [associativityPerturbation_congr_left_of_nonneg (zero_le_one.trans hτ) G 0] at hfloer
  have h := hω.neg_sum_add_le_integral_add_of_associativityPerturbation hH hHs hHout hHouts
    (fun _ ↦ rfl) contMDiff_const hG' hG's hL τ hB hBout (BG := 0) (fun _ _ ↦ by simp)
      hBG' hu hx hxout hA hJ hfloer
  have heq := setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le ω hL hτ H
    Hout hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ x xout
  linarith

end TauCeti.SmoothTwoForm.IsNondegenerate
