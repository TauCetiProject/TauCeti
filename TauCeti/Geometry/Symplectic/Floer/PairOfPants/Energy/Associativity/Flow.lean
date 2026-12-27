/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Flow
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity.CappedOrbit
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Topology.Separation.Basic

/-!
# The energy of every member of the associativity family at its capped orbits

The associativity of the pair-of-pants product on homology compares `(x₁ x₂) x₃` with
`x₁ (x₂ x₃)` through the family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`,
`τ ∈ ℝ`, of Floer data on spheres with three moving input ends. Its energy identity
(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation`) keeps the
symplectic area `∫ u^*ω` as a separate term. The chain homotopy that the family produces needs
supported coefficients, uniformly over the members, and on a closed symplectic manifold this
support is an action bound for capped orbits.
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity.CappedOrbit` writes the
energy of the plumbed members `τ ≤ 0` and `τ ≥ 1` through capped actions; this file does it for
every member, in particular for the members `0 < τ < 1`, which are not plumbed.

The member `τ` is read on the sphere of the member `0`, the plumbed sphere of `(x₁ x₂) x₃`, through
the flow `Φ_τ = TauCeti.Floer.associativityFlow L τ` moving the input discs from the member `0` to
the member `τ`. Its class relative to caps of its asymptotic orbits is defined in the same way
(`TauCeti.Floer.SphericalCapClass.associativityGlue`), as the class of `u ∘ Φ_τ` on the plumbed
sphere.

* **The flow preserves the symplectic area.** `Φ_τ` is a `C¹` diffeomorphism of the plane with
  positive Jacobian determinant (`TauCeti.Floer.det_fderiv_realChart_associativityFlow_pos`)
  carrying the sphere of the member `0` onto that of the member `τ`
  (`TauCeti.Floer.image_realChart_associativityFlow`). By the change of variables formula, for a
  `C¹` map `u` of the sphere of the member `τ` the map `u ∘ Φ_τ` is `C¹` on the sphere of the
  member `0` (`TauCeti.Floer.contMDiffOn_comp_realChart_associativityFlow`), its area density is
  integrable when that of `u` is
  (`TauCeti.Floer.integrableOn_eval₂_mfderiv_comp_realChart_associativityFlow`), and the two
  symplectic areas agree
  (`TauCeti.Floer.setIntegral_eval₂_mfderiv_eq_setIntegral_comp_realChart_associativityFlow`).
* **The area through the caps.** Cap the inputs `x₁`, `x₂` and `x₃` of `u ∘ Φ_τ` on the plumbed
  sphere as for the member `0`. Then the symplectic area of `u`, plus the Hamiltonian terms at any
  loops of the four ends, is the asymptotic capped actions of the inputs minus that of the output,
  capped by the cap glued from them along `u ∘ Φ_τ`
  (`TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity`). This involves
  no Floer equation.
* **The energy identity, the energy cutoff and the action bound.** With the energy identity of the
  family, the energy of `u` is this combination of capped actions minus the integrated curvature,
  which is bounded by `∑ i, B i + Bout + 2 (BG + BG')` uniformly in `τ` and in the neck length
  `L > 4`. Hence, for a Floer solution with tame almost complex structures, the action of the
  output, capped by the cap glued from the caps of the inputs, is at most the sum of the capped
  actions of the inputs plus that constant, at every member
  (`neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`).

For `τ ≤ 0` the flow is the identity (`TauCeti.Floer.associativityFlow_of_nonpos`), and these are
the statements of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity.CappedOrbit`
with the constant of the whole family, which also bounds the intermediate Hamiltonian `G'`.

## Main results

In the namespace `TauCeti.Floer`:

* `setIntegral_eval₂_mfderiv_eq_setIntegral_comp_realChart_associativityFlow`: the flow preserves
  the symplectic area.
* `setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity`: the area of every member
  through the caps of its ends.

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction`: the energy
  identity of every member at its capped asymptotic orbits.
* `integral_floerEnergyDensity_associativityPerturbation_le_asymptoticCappedAction_add`: the
  energy cutoff.
* `neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation`: the action bound.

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

/-! ### Reading a member on the sphere of the member `0` -/

section Transfer

variable {u : ℝ × ℝ → M} (hL : 0 ≤ L) (τ : ℝ)
  (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
include hL

/-- The flow carries the sphere of the member `0` into the sphere of the member `τ`. -/
private theorem realChart_associativityFlow_mem {w : ℝ × ℝ}
    (hw : w ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i}) :
    realChart (associativityFlow L τ) w ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} :=
  image_realChart_associativityFlow hL τ ▸ mem_image_of_mem _ hw

/-- **A `C^n` map of the sphere of the member `τ`, read through the flow, is `C^n` on the sphere of
the member `0`.** -/
theorem contMDiffOn_comp_realChart_associativityFlow {n : ℕ∞}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (u ∘ realChart (associativityFlow L τ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i} :=
  hu.comp (contDiff_realChart_associativityFlow hL τ).contMDiff.contMDiffOn
    fun _ hw ↦ realChart_associativityFlow_mem hL τ hw

include hu

/-- A map `C¹` on the open sphere of the member `τ` is differentiable at the image under the flow
of every point of the sphere of the member `0`. -/
private theorem mdifferentiableAt_realChart_associativityFlow {w : ℝ × ℝ}
    (hw : w ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i}) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (associativityFlow L τ) w) :=
  (hu.contMDiffAt ((isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous).mem_nhds
    (realChart_associativityFlow_mem hL τ hw))).mdifferentiableAt one_ne_zero

/-- **The area density of a map of the sphere of the member `τ`, read through the flow, is
integrable on the sphere of the member `0`** when that of the map is integrable on the sphere of
the member `τ`. -/
theorem integrableOn_eval₂_mfderiv_comp_realChart_associativityFlow [IsManifold I (⊤ : ℕ∞) M]
    (ω : SmoothTwoForm I M)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) :
    IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u ∘ realChart (associativityFlow L τ)) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (associativityFlow L τ)) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (associativityFlow L τ)) z
          stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i} := by
  have hφ := (contDiff_realChart_associativityFlow hL τ).differentiable one_ne_zero
  rw [← image_realChart_associativityFlow hL τ] at hA
  refine (integrableOn_image_iff_of_eq_abs_det_smul
    (isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous).measurableSet
    (realChart_associativityFlow_injective hL τ).injOn (fun w _ ↦ hφ w) fun w hw ↦ ?_).1 hA
  rw [abs_of_pos (det_fderiv_realChart_associativityFlow_pos hL τ w), smul_eq_mul,
    ω.eval₂_mfderiv_comp_stdComplexLine (hφ w)
      (mdifferentiableAt_realChart_associativityFlow hL τ hu hw)]

/-- **The flow along the associativity path preserves the symplectic area.** The symplectic area of
a `C¹` map `u` of the sphere of the member `τ` is the symplectic area of `u ∘ Φ_τ` on the sphere of
the member `0`, for the flow `Φ_τ = TauCeti.Floer.associativityFlow L τ`: the flow is injective
with positive Jacobian determinant, and the area density is a two-form. -/
theorem setIntegral_eval₂_mfderiv_eq_setIntegral_comp_realChart_associativityFlow
    [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) =
      ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i},
        (SmoothBundleForm.eval₂ ω ((u ∘ realChart (associativityFlow L τ)) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (associativityFlow L τ)) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (associativityFlow L τ)) z
            stdComplexLineImag) : ℝ) := by
  have hφ := (contDiff_realChart_associativityFlow hL τ).differentiable one_ne_zero
  rw [← image_realChart_associativityFlow hL τ]
  exact ω.integral_eval₂_mfderiv_stdComplexLine_image
    (isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous).measurableSet
    (realChart_associativityFlow_injective hL τ).injOn (fun w _ ↦ hφ w)
    (fun w _ ↦ (det_fderiv_realChart_associativityFlow_pos hL τ w).le)
    (fun w hw ↦ mdifferentiableAt_realChart_associativityFlow hL τ hu hw)

end Transfer

/-! ### The area of every member through the caps -/

/-- **The area of a member of the associativity family through the caps of its ends.** Let `u` be a
`C¹` map of the plane minus the centers of the input ends of the member `τ`, with integrable area
density, for a neck length `L > 4`, and read it on the plumbed sphere of `(x₁ x₂) x₃`, the sphere of
the member `0`, as `v = u ∘ Φ_τ` through the flow `Φ_τ = TauCeti.Floer.associativityFlow L τ`.
Cap the inputs `x₁`, `x₂` by `C¹` maps `D₀`, `D₁` sharing their seam, which end at the loops of
`v ∘ ψ` along the inputs `0` and `1` of the inserted pair of pants at height `0`, and the input `x₃`
by a `C¹` map `D` sharing its seam with the cap of the receiving input carried through the neck, as
in `TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos`. Then
the symplectic area of `u`, plus the Hamiltonian terms at any loops `x i` of the inputs and `xout`
of the output, is the asymptotic capped actions of the inputs of `v` minus that of its output,
capped by the cap glued from `D₀`, `D₁` and `D` along `v`. -/
theorem setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity
    [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M) (hL : 4 < L) (τ : ℝ)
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
    (h₀ : ∀ t, D₀ (1, t) = (u ∘ realChart (associativityFlow L τ))
      (realChart (zero.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = (u ∘ realChart (associativityFlow L τ))
      (realChart (zero.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = (u ∘ realChart (associativityFlow L τ)) (endChart one (0, t)))
    (hs₀ : ∀ s, D (s, 0) =
      plumbedNeckCap zero L D₀ D₁ (u ∘ realChart (associativityFlow L τ)) (s, 1))
    (hs₁ : ∀ s, D (s, 1) =
      plumbedNeckCap zero L D₀ D₁ (u ∘ realChart (associativityFlow L τ)) (s, 0))
    (x : Fin 3 → ℝ → M) (xout : ℝ → M) :
    (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) =
      asymptoticCappedAction ω.val (H 0)
          (u ∘ realChart (associativityFlow L τ) ∘ realChart (zero.plumbingMap L)) zero D₀ (x 0) +
        asymptoticCappedAction ω.val (H 1)
          (u ∘ realChart (associativityFlow L τ) ∘ realChart (zero.plumbingMap L)) one D₁ (x 1) +
        asymptoticCappedAction ω.val (H 2) (u ∘ realChart (associativityFlow L τ)) one D (x 2) -
        asymptoticCappedAction ω.val Hout (u ∘ realChart (associativityFlow L τ)) inf
          (plumbedGluedDisc zero L D₀ D₁ D (u ∘ realChart (associativityFlow L τ))) xout := by
  have hL₀ : 0 ≤ L := by linarith
  rw [setIntegral_eval₂_mfderiv_eq_setIntegral_comp_realChart_associativityFlow hL₀ τ hu ω]
  exact setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos ω hL le_rfl H
    Hout (contMDiffOn_comp_realChart_associativityFlow hL₀ τ hu)
    (integrableOn_eval₂_mfderiv_comp_realChart_associativityFlow hL₀ τ hu ω hA) hD₀ hD₁ hD h₀₁ h₁₀
    h₀ h₁ hDr hs₀ hs₁ x xout

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace E']
  {I : ModelWithCorners ℝ E E'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ}
  {Hout G G' : ℝ → M → ℝ} {L : ℝ}

/-- **The energy identity of a member of the associativity family at its capped asymptotic
orbits.** Let `K_τ` be the member `τ` of the associativity family of bounded period-one `C¹`
Hamiltonians on a finite-dimensional manifold with a nondegenerate two-form, with neck length
`L > 4`, and let `u` be a map under the hypotheses of
`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation`, with
asymptotic loops `x i` of the inputs and `xout` of the output. Read `u` on the plumbed sphere of
`(x₁ x₂) x₃` as `v = u ∘ Φ_τ`, through the flow `Φ_τ = TauCeti.Floer.associativityFlow L τ`, and
cap the inputs of `v` as in
`TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity`. Then the energy
of `u` is the asymptotic capped actions of the inputs of `v`, each capped by its cap followed by `v`
along its end, minus that of the output, capped by the cap glued from them along `v` followed by
`v` along the output end, minus the integrated curvature. -/
theorem integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hL : 4 < L) (τ : ℝ)
    {B : Fin 3 → ℝ} {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG)
    (hBG' : ∀ t x, |G' t x| ≤ BG') {u : ℝ × ℝ → M}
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
    (h₀ : ∀ t, D₀ (1, t) = (u ∘ realChart (associativityFlow L τ))
      (realChart (zero.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = (u ∘ realChart (associativityFlow L τ))
      (realChart (zero.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = (u ∘ realChart (associativityFlow L τ)) (endChart one (0, t)))
    (hs₀ : ∀ s, D (s, 0) =
      plumbedNeckCap zero L D₀ D₁ (u ∘ realChart (associativityFlow L τ)) (s, 1))
    (hs₁ : ∀ s, D (s, 1) =
      plumbedNeckCap zero L D₀ D₁ (u ∘ realChart (associativityFlow L τ)) (s, 0)) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z =
      asymptoticCappedAction ω.val (H 0)
          (u ∘ realChart (associativityFlow L τ) ∘ realChart (zero.plumbingMap L)) zero D₀ (x 0) +
        asymptoticCappedAction ω.val (H 1)
          (u ∘ realChart (associativityFlow L τ) ∘ realChart (zero.plumbingMap L)) one D₁ (x 1) +
        asymptoticCappedAction ω.val (H 2) (u ∘ realChart (associativityFlow L τ)) one D (x 2) -
        asymptoticCappedAction ω.val Hout (u ∘ realChart (associativityFlow L τ)) inf
          (plumbedGluedDisc zero L D₀ D₁ D (u ∘ realChart (associativityFlow L τ))) xout -
        ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.hamiltonianCurvature
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z) := by
  rw [hω.integral_floerEnergyDensity_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL τ hB hBout hBG hBG' hu hx hxout hE hA,
    setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity ω hL τ H Hout hu hA
    hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ x xout]

/-- **The energy cutoff of a member of the associativity family.** Under the hypotheses of
`integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction`, the energy of
`u` is at most the asymptotic capped actions of the three inputs of `v = u ∘ Φ_τ` minus that of its
output, plus `∑ i, B i + Bout + 2 (BG + BG')`, whatever the member `τ` and the neck length
`L > 4`. -/
theorem integral_floerEnergyDensity_associativityPerturbation_le_asymptoticCappedAction_add
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hL : 4 < L) (τ : ℝ)
    {B : Fin 3 → ℝ} {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG)
    (hBG' : ∀ t x, |G' t x| ≤ BG') {u : ℝ × ℝ → M}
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
    (h₀ : ∀ t, D₀ (1, t) = (u ∘ realChart (associativityFlow L τ))
      (realChart (zero.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = (u ∘ realChart (associativityFlow L τ))
      (realChart (zero.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = (u ∘ realChart (associativityFlow L τ)) (endChart one (0, t)))
    (hs₀ : ∀ s, D (s, 0) =
      plumbedNeckCap zero L D₀ D₁ (u ∘ realChart (associativityFlow L τ)) (s, 1))
    (hs₁ : ∀ s, D (s, 1) =
      plumbedNeckCap zero L D₀ D₁ (u ∘ realChart (associativityFlow L τ)) (s, 0)) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z ≤
      asymptoticCappedAction ω.val (H 0)
          (u ∘ realChart (associativityFlow L τ) ∘ realChart (zero.plumbingMap L)) zero D₀ (x 0) +
        asymptoticCappedAction ω.val (H 1)
          (u ∘ realChart (associativityFlow L τ) ∘ realChart (zero.plumbingMap L)) one D₁ (x 1) +
        asymptoticCappedAction ω.val (H 2) (u ∘ realChart (associativityFlow L τ)) one D (x 2) -
        asymptoticCappedAction ω.val Hout (u ∘ realChart (associativityFlow L τ)) inf
          (plumbedGluedDisc zero L D₀ D₁ D (u ∘ realChart (associativityFlow L τ))) xout +
        (∑ i, B i + Bout + 2 * (BG + BG')) := by
  have h := (abs_le.1 (hω.abs_integral_floerEnergyDensity_associativityPerturbation_sub_le hH hHs
    hHout hHouts hG hGs hG' hG's hL τ hB hBout hBG hBG' hu hx hxout hE hA)).2
  have heq := setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity ω hL τ H Hout hu hA
    hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ x xout
  linarith

/-- **The capped asymptotic actions of a Floer solution along the associativity family are bounded
below.** Under the hypotheses of
`integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction`, other than the
integrability of the energy density, let `u` solve the Floer equation `(du - X_{K_τ})^{0,1} = 0`
for almost complex structures `J z` on the tangent spaces `T_{u(z)} M` tamed by the two-form. Then
the asymptotic capped actions of the three inputs of `v = u ∘ Φ_τ` minus that of its output, capped
by the cap glued from the input caps along `v`, is at least `-(∑ i, B i + Bout + 2 (BG + BG'))`,
whatever the member `τ` and the neck length `L > 4`. -/
theorem neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hL : 4 < L) (τ : ℝ)
    {B : Fin 3 → ℝ} {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG)
    (hBG' : ∀ t x, |G' t x| ≤ BG') {u : ℝ × ℝ → M}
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
    (h₀ : ∀ t, D₀ (1, t) = (u ∘ realChart (associativityFlow L τ))
      (realChart (zero.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = (u ∘ realChart (associativityFlow L τ))
      (realChart (zero.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = (u ∘ realChart (associativityFlow L τ)) (endChart one (0, t)))
    (hs₀ : ∀ s, D (s, 0) =
      plumbedNeckCap zero L D₀ D₁ (u ∘ realChart (associativityFlow L τ)) (s, 1))
    (hs₁ : ∀ s, D (s, 1) =
      plumbedNeckCap zero L D₀ D₁ (u ∘ realChart (associativityFlow L τ)) (s, 0))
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
    -(∑ i, B i + Bout + 2 * (BG + BG')) ≤
      asymptoticCappedAction ω.val (H 0)
          (u ∘ realChart (associativityFlow L τ) ∘ realChart (zero.plumbingMap L)) zero D₀ (x 0) +
        asymptoticCappedAction ω.val (H 1)
          (u ∘ realChart (associativityFlow L τ) ∘ realChart (zero.plumbingMap L)) one D₁ (x 1) +
        asymptoticCappedAction ω.val (H 2) (u ∘ realChart (associativityFlow L τ)) one D (x 2) -
        asymptoticCappedAction ω.val Hout (u ∘ realChart (associativityFlow L τ)) inf
          (plumbedGluedDisc zero L D₀ D₁ D (u ∘ realChart (associativityFlow L τ))) xout := by
  have h := hω.neg_sum_add_le_integral_add_of_associativityPerturbation hH hHs hHout hHouts hG hGs
    hG' hG's hL τ hB hBout hBG hBG' hu hx hxout hA hJ hfloer
  have heq := setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity ω hL τ H Hout hu hA
    hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ x xout
  linarith

end TauCeti.SmoothTwoForm.IsNondegenerate
