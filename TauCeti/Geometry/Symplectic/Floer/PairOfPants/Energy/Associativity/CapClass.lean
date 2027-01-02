/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Action
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Associativity.Area
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.MovingEnds.Cylindrical
import TauCeti.Topology.Instances.Real.Periodic

/-!
# The energy of the associativity family at cap classes of its asymptotic orbits

The two products `(x₁ x₂) x₃` and `x₁ (x₂ x₃)` are compared through the family
`K_{L,τ} = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` of Floer data on spheres with
three moving input ends, for a neck length `L > 4` and `τ ∈ ℝ`. A map `u` of the sphere of a member
whose loops along the ends converge to contractible loops `γ₁`, `γ₂`, `γ₃` at the inputs and `γ` at
the output has a class relative to cap classes `κ₁`, `κ₂`, `κ₃`, `κ` of these loops: the difference
`A = (κ₁ ⊔ κ₂ ⊔ κ₃) -ᵥ κ` between `κ` and the cap class glued from `κ₁`, `κ₂` and `κ₃` along `u`
(`TauCeti.Floer.SphericalCapClass.associativityGlue`). This file proves the energy identity

`E(u) = A_{H₁}(γ₁, κ₁) + A_{H₂}(γ₂, κ₂) + A_{H₃}(γ₃, κ₃) - A_{Hout}(γ, κ) + ω(A) - ∫ R_{K_{L,τ}}(u)`

on a closed manifold with a closed nondegenerate two-form `ω`, for every perturbation on the sphere
of `(L, τ)` with cylindrical ends in the place of `K_{L,τ}`, and the bound it gives for the
difference between the energy and the actions and area, which is uniform in `L` and `τ`. The bound
is at once an energy cutoff, since bounding the actions and the area of the class bounds the energy,
and, for solutions of the Floer equation, whose energy is nonnegative, a lower bound for the area of
the classes they represent between given capped orbits.

The members include the plumbed spheres of both products, for `τ ≤ 0` and `1 ≤ τ`, and the spheres
with moving input ends between them. The identity is the limit of the energy identities over the
truncations of the sphere (`integral_floerEnergyDensity_of_cylindricalEndLift_of_tendsto`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), where the areas of `u` tend to the area of the
glued cap class minus those of the caps of the inputs
(`tendsto_setIntegral_puncturedSphereTruncation_area_associativityGlue`, in the namespace
`TauCeti.Floer.SphericalCapClass`). So only the energy density of `u` is assumed to be integrable,
not its area density. It is the cap-class form of the identities of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity.Flow`, which cap the output by a
disc glued from discs that cap the inputs. For one plumbed sphere of either product, with its glued
cap class written through the plumbing, it is the identity of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.CapClass`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `integral_floerEnergyDensity_eq_action_add_action_add_action_sub_action`: the energy identity at
  cap classes, for perturbations with cylindrical ends.
* The energy identity at cap classes for the associativity family:
  `integral_floerEnergyDensity_associativityPerturbation_eq_action_add_action_add_action_sub_action`
* `abs_integral_floerEnergyDensity_associativityPerturbation_sub_action_le`: the energy differs from
  the actions and the area of the class by at most `∑ i, B i + Bout + 2 (BG + BG')`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product and the energy estimates
  over its families.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  classes and energies of pairs of pants relative to caps of their asymptotic orbits.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture CategoryTheory AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Topology _root_.Manifold

namespace TauCeti

open Floer

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {L τ : ℝ} {u : ℝ × ℝ → M} {y₁ y₂ y₃ y : M} {γ₁ : Path y₁ y₁} {γ₂ : Path y₂ y₂}
  {γ₃ : Path y₃ y₃} {γ : Path y y} {g₁ g₂ g₃ g : ℝ → M}

namespace SmoothTwoForm.IsNondegenerate

variable {ω : SmoothTwoForm I M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ}

/-- **The energy identity at cap classes of the asymptotic orbits.** Let `ω` be a closed
nondegenerate two-form on a closed manifold `M`, and let `K` be a `C¹` perturbation on the sphere of
the member `(L, τ)`, `L > 4`, of the associativity family of domains, which beyond some height `T₀`
is `H_i(t) dt` on the input end `i` and `Hout(t) dt` on the output end, for `C¹` Hamiltonians of
period one. Let `u` be a smooth map of the sphere into `M` with integrable energy density for `K`,
whose loops along the input ends converge to `γ₁`, `γ₂`, `γ₃` and along the output end to `γ`, in
`C¹` to smooth loops. Let `a` be a homomorphism on `H₂(M; ℤ)` which is the integral of `ω` on
spherical classes. Then for all cap classes `κ₁`, `κ₂`, `κ₃`, `κ` of the four loops, the energy of
`u` is the sum of the capped actions of the inputs, minus that of the output, plus the area of the
class `(κ₁ ⊔ κ₂ ⊔ κ₃) -ᵥ κ` of `u`, glued along `u`, minus the integrated curvature.

The area density of `u` is not assumed to be integrable: the areas over the truncations of the
sphere converge because the loops along the ends do. -/
theorem integral_floerEnergyDensity_eq_action_add_action_add_action_sub_action
    (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ),
      ∀ (x : M) (v : ℂ), ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
        (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKin : ∀ i z x v, T₀ ≤ z.re → K (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) x
      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
        (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKout : ∀ z x v, z.re ≤ -T₀ →
      K (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))
    (hE : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : unitInterval, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hg₁ : HasLoopLimit I (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 0 * zero.cylindricalEndLift w)) g₁)
    (hg₂ : HasLoopLimit I (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 1 * zero.cylindricalEndLift w)) g₂)
    (hg₃ : HasLoopLimit I (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 2 * zero.cylindricalEndLift w)) g₃)
    (hg : HasLoopLimit I (fun z ↦ u (endChart inf (-z.1, z.2))) g)
    (ha : ∀ x b, a (hurewiczIntHom M x 1 b) = sphereIntegralHom x hσ hdσ b)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hc₃ : ∃ v, IsSmoothBasedCap I γ₃ v) (hc : ∃ v, IsSmoothBasedCap I γ v)
    (κ₁ : SphericalCapClass a ch γ₁) (κ₂ : SphericalCapClass a ch γ₂)
    (κ₃ : SphericalCapClass a ch γ₃) (κ : SphericalCapClass a ch γ) :
    ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ),
        ω.floerEnergyDensity
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      SphericalCapClass.action hσ hdσ (ha y₁) (H 0) hc₁ κ₁ +
        SphericalCapClass.action hσ hdσ (ha y₂) (H 1) hc₂ κ₂ +
        SphericalCapClass.action hσ hdσ (ha y₃) (H 2) hc₃ κ₃ -
        SphericalCapClass.action hσ hdσ (ha y) Hout hc κ +
        PeriodGroup.area _ _ (SphericalCapClass.associativityGlue hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ
          κ₁ κ₂ κ₃ -ᵥ κ) -
        ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ),
          ω.hamiltonianCurvature
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  obtain ⟨hs, hsep, hout⟩ := associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
    (L := L) (by linarith) τ
  -- The Hamiltonians are bounded, being periodic in time on a compact manifold.
  choose B hB using fun i ↦ (hH i).exists_bound_of_continuous_uncurry one_ne_zero (hHs i).continuous
  obtain ⟨Bout, hBout⟩ := hHout.exists_bound_of_continuous_uncurry one_ne_zero hHouts.continuous
  -- The loops at height `R` of the ends converge pointwise as `R → ∞`.
  have hR (t : ℝ) : Tendsto (fun R : ℝ ↦ (R, t)) atTop (atTop ×ˢ 𝓝 t) :=
    tendsto_id.prodMk tendsto_const_nhds
  rw [hω.integral_floerEnergyDensity_of_cylindricalEndLift_of_tendsto hK hKin hKout hH hHs hHout
      hHouts hs hsep hout hB hBout (hu.of_le (by simp)) hE (x := ![g₁, g₂, g₃]) (xout := g)
      (fun i t ↦ by
        fin_cases i
        exacts [((hg₁.tendsto t).comp (hR t)).congr fun R ↦ by simp [Complex.realChart_mk],
          ((hg₂.tendsto t).comp (hR t)).congr fun R ↦ by simp [Complex.realChart_mk],
          ((hg₃.tendsto t).comp (hR t)).congr fun R ↦ by simp [Complex.realChart_mk]])
      (fun t ↦ ((hg.tendsto t).comp (hR t)).congr fun R ↦ by simp [endChart_mk])
      (SphericalCapClass.tendsto_setIntegral_puncturedSphereTruncation_area_associativityGlue hL hu
        hγ₁ hγ₂ hγ₃ hγ hg₁ hg₂ hg₃ hg ha hc₁ hc₂ hc₃ hc κ₁ κ₂ κ₃), hg.intervalIntegral_eq_extend
      fun t ↦ (hγ t).comp (tendsto_neg_atTop_atBot.prodMap tendsto_id),
    ← SphericalCapClass.area_sub_area (ha y) hc]
  simp only [Fin.sum_univ_three, Matrix.cons_val, hg₁.intervalIntegral_eq_extend hγ₁,
    hg₂.intervalIntegral_eq_extend hγ₂, hg₃.intervalIntegral_eq_extend hγ₃,
    SphericalCapClass.action_eq_neg_area_add]
  ring

/-- **The energy identity of the associativity family at cap classes of its asymptotic orbits.** The
identity `integral_floerEnergyDensity_eq_action_add_action_add_action_sub_action` for the member
`K_{L,τ}`, `L > 4`, of the associativity family of `C¹` Hamiltonians `H i`, `Hout`, `G` and `G'` of
period one, which is cylindrical beyond the height `2` of the ends. -/
theorem
    integral_floerEnergyDensity_associativityPerturbation_eq_action_add_action_add_action_sub_action
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))
    (hE : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u)
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : unitInterval, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hg₁ : HasLoopLimit I (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 0 * zero.cylindricalEndLift w)) g₁)
    (hg₂ : HasLoopLimit I (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 1 * zero.cylindricalEndLift w)) g₂)
    (hg₃ : HasLoopLimit I (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 2 * zero.cylindricalEndLift w)) g₃)
    (hg : HasLoopLimit I (fun z ↦ u (endChart inf (-z.1, z.2))) g)
    (ha : ∀ x b, a (hurewiczIntHom M x 1 b) = sphereIntegralHom x hσ hdσ b)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hc₃ : ∃ v, IsSmoothBasedCap I γ₃ v) (hc : ∃ v, IsSmoothBasedCap I γ v)
    (κ₁ : SphericalCapClass a ch γ₁) (κ₂ : SphericalCapClass a ch γ₂)
    (κ₃ : SphericalCapClass a ch γ₃) (κ : SphericalCapClass a ch γ) :
    ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ),
        ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z =
      SphericalCapClass.action hσ hdσ (ha y₁) (H 0) hc₁ κ₁ +
        SphericalCapClass.action hσ hdσ (ha y₂) (H 1) hc₂ κ₂ +
        SphericalCapClass.action hσ hdσ (ha y₃) (H 2) hc₃ κ₃ -
        SphericalCapClass.action hσ hdσ (ha y) Hout hc κ +
        PeriodGroup.area _ _ (SphericalCapClass.associativityGlue hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ
          κ₁ κ₂ κ₃ -ᵥ κ) -
        ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ),
          ω.hamiltonianCurvature
            (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              x Complex.I) z (u z) := by
  have hL₂ : 2 < L := by linarith
  exact hω.integral_floerEnergyDensity_eq_action_add_action_add_action_sub_action
    (fun z hz x v ↦ contMDiffAt_uncurry_associativityPerturbation_apply_domain (n := 1) hH hHs
      hHout hHouts hG hGs hG' hG's hL hz x v)
    (fun i z x v hz ↦ associativityPerturbation_cylindricalEndLift_of_two_le hL₂ τ (hH i) hz x v)
    (fun z x v hz ↦ associativityPerturbation_cylindricalEndLift_inf_of_le_neg_two hL₂ τ hHout hz
      x v) hH hHs hHout hHouts hL hu hE hγ₁ hγ₂ hγ₃ hγ hg₁ hg₂ hg₃ hg ha hc₁ hc₂ hc₃ hc κ₁ κ₂ κ₃ κ

/-- **The energy cutoff of the associativity family at cap classes.** Under the hypotheses of
`integral_floerEnergyDensity_associativityPerturbation_eq_action_add_action_add_action_sub_action`,
for Hamiltonians with `|H i| ≤ B i`, `|Hout| ≤ Bout`, `|G| ≤ BG` and `|G'| ≤ BG'`, the energy of
`u` differs from the combination of capped actions and the area of the class of `u` by at most
`∑ i, B i + Bout + 2 (BG + BG')`, uniformly in `τ` and the neck length `L > 4`. -/
theorem abs_integral_floerEnergyDensity_associativityPerturbation_sub_action_le
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hL : 4 < L)
    {B : Fin 3 → ℝ} {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG)
    (hBG' : ∀ t x, |G' t x| ≤ BG')
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))
    (hE : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u)
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : unitInterval, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hg₁ : HasLoopLimit I (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 0 * zero.cylindricalEndLift w)) g₁)
    (hg₂ : HasLoopLimit I (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 1 * zero.cylindricalEndLift w)) g₂)
    (hg₃ : HasLoopLimit I (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 2 * zero.cylindricalEndLift w)) g₃)
    (hg : HasLoopLimit I (fun z ↦ u (endChart inf (-z.1, z.2))) g)
    (ha : ∀ x b, a (hurewiczIntHom M x 1 b) = sphereIntegralHom x hσ hdσ b)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hc₃ : ∃ v, IsSmoothBasedCap I γ₃ v) (hc : ∃ v, IsSmoothBasedCap I γ v)
    (κ₁ : SphericalCapClass a ch γ₁) (κ₂ : SphericalCapClass a ch γ₂)
    (κ₃ : SphericalCapClass a ch γ₃) (κ : SphericalCapClass a ch γ) :
    |(∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ),
        ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z) -
      (SphericalCapClass.action hσ hdσ (ha y₁) (H 0) hc₁ κ₁ +
        SphericalCapClass.action hσ hdσ (ha y₂) (H 1) hc₂ κ₂ +
        SphericalCapClass.action hσ hdσ (ha y₃) (H 2) hc₃ κ₃ -
        SphericalCapClass.action hσ hdσ (ha y) Hout hc κ +
        PeriodGroup.area _ _ (SphericalCapClass.associativityGlue hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ
          κ₁ κ₂ κ₃ -ᵥ κ))| ≤ ∑ i, B i + Bout + 2 * (BG + BG') := by
  rw [
    integral_floerEnergyDensity_associativityPerturbation_eq_action_add_action_add_action_sub_action
      hω hH hHs hHout hHouts hG hGs hG' hG's hL hu hE hγ₁ hγ₂ hγ₃ hγ hg₁ hg₂ hg₃ hg ha hc₁ hc₂
      hc₃ hc κ₁ κ₂ κ₃ κ, sub_sub_cancel_left, abs_neg]
  exact ω.abs_setIntegral_hamiltonianCurvature_associativityPerturbation_le hH hHs hHout hHouts hG
    hGs hG' hG's hL τ hB hBout hBG hBG' u _

end SmoothTwoForm.IsNondegenerate

end TauCeti
