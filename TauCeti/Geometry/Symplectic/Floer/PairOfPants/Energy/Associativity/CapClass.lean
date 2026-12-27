/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Action
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Associativity.Area
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity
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

on a closed manifold with a closed nondegenerate two-form `ω`, and the bound it gives for the
difference between the energy and the actions and area, which is uniform in `L` and `τ`. The bound
is at once an energy cutoff, since bounding the actions and the area of the class bounds the energy,
and, for solutions of the Floer equation, whose energy is nonnegative, a lower bound for the area of
the classes they represent between given capped orbits.

The members include the plumbed spheres of both products, for `τ ≤ 0` and `1 ≤ τ`, and the spheres
with moving input ends between them. The identity is the energy identity of the family
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation`),
where the area of `u` is the area of the glued cap class minus those of the caps of the inputs
(`TauCeti.Floer.SphericalCapClass.setIntegral_eq_area_associativityGlue_sub`). It is the cap-class
form of the identities of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity.Flow`, which cap the output by a
disc glued from discs that cap the inputs. For one plumbed sphere of either product, with its glued
cap class written through the plumbing, it is the identity of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.CapClass`.

## Main results

* `TauCeti.Floer.SphericalCapClass.setIntegral_eq_area_associativityGlue_sub`: the integral of an
  integrable pullback of a closed two-form is the area of the glued cap class minus those of the
  inputs.

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `integral_floerEnergyDensity_associativityPerturbation_eq_sum_action_sub_action`: the energy
  identity at cap classes.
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

/-- **The area of a member of the associativity family through cap classes.** Let `u` be a smooth
map of the sphere of the member `τ` of the associativity family of neck length `L > 4` into a closed
manifold, whose loops along the input ends converge to `γ₁`, `γ₂`, `γ₃` and along the output end to
`γ`, in `C¹` to smooth loops, and let `σ` be a closed `C¹` two-form such that `u^* σ` is integrable.
Then the integral of `u^* σ` over the sphere is the area of the cap class of `γ` glued from cap
classes `κ₁`, `κ₂`, `κ₃` of the inputs along `u`, minus the areas of `κ₁`, `κ₂` and `κ₃`. -/
theorem Floer.SphericalCapClass.setIntegral_eq_area_associativityGlue_sub {σ : RoughForm I M ℝ 2}
    {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0} (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))
    (hA : IntegrableOn (fun z ↦ σ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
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
    (κ₃ : SphericalCapClass a ch γ₃) :
    ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ),
        σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      area hσ hdσ (ha y) hc (associativityGlue hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ κ₁ κ₂ κ₃) -
        area hσ hdσ (ha y₁) hc₁ κ₁ - area hσ hdσ (ha y₂) hc₂ κ₂ - area hσ hdσ (ha y₃) hc₃ κ₃ :=
  tendsto_nhds_unique
    (tendsto_setIntegral_puncturedSphereTruncation
      (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
        (show 0 ≤ L by linarith) τ).1 hA)
    (tendsto_setIntegral_puncturedSphereTruncation_area_associativityGlue hL hu hγ₁ hγ₂ hγ₃ hγ hg₁
      hg₂ hg₃ hg ha hc₁ hc₂ hc₃ hc κ₁ κ₂ κ₃)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] in
/-- The Hamiltonian term at the limit loop of an end is the one at the path to which its loops
converge. -/
private theorem intervalIntegral_hasLoopLimit_eq [IsManifold I 1 M] {v : ℝ × ℝ → M}
    (hg : HasLoopLimit I v g) (hγ : ∀ t : unitInterval, Tendsto v (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (K : ℝ → M → ℝ) : ∫ t in (0 : ℝ)..1, K t (g t) = ∫ t in (0 : ℝ)..1, K t (γ.extend t) := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [γ.extend_apply ht, tendsto_nhds_unique (hg.tendsto t) (hγ ⟨t, ht⟩)]

namespace SmoothTwoForm.IsNondegenerate

variable {ω : SmoothTwoForm I M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ}

/-- **The energy identity of the associativity family at cap classes of its asymptotic orbits.** Let
`ω` be a closed nondegenerate two-form on a closed manifold `M`, and `K_{L,τ}`, `L > 4`, a member of
the associativity family of `C¹` Hamiltonians `H i`, `Hout`, `G` and `G'` of period one. Let `u` be
a smooth map of its sphere into `M` with integrable energy density for `K_{L,τ}` and integrable area
density, whose loops along the input ends converge to `γ₁`, `γ₂`, `γ₃` and along the output end to
`γ`, in `C¹` to smooth loops. Let `a` be a homomorphism on `H₂(M; ℤ)` which is the integral of `ω`
on spherical classes. Then for all cap classes `κ₁`, `κ₂`, `κ₃`, `κ` of the four loops, the energy
of `u` is the sum of the capped actions of the inputs, minus that of the output, plus the area of
the class `(κ₁ ⊔ κ₂ ⊔ κ₃) -ᵥ κ` of `u`, glued along `u`, minus the integrated curvature. -/
theorem integral_floerEnergyDensity_associativityPerturbation_eq_sum_action_sub_action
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
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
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
  -- The Hamiltonians are bounded, being periodic in time on a compact manifold.
  choose B hB using fun i ↦ (hH i).exists_bound_of_continuous_uncurry one_ne_zero (hHs i).continuous
  obtain ⟨Bout, hBout⟩ := hHout.exists_bound_of_continuous_uncurry one_ne_zero hHouts.continuous
  obtain ⟨BG, hBG⟩ := hG.exists_bound_of_continuous_uncurry one_ne_zero hGs.continuous
  obtain ⟨BG', hBG'⟩ := hG'.exists_bound_of_continuous_uncurry one_ne_zero hG's.continuous
  -- The loops at height `R` of the ends converge pointwise as `R → ∞`.
  have hR (t : ℝ) : Tendsto (fun R : ℝ ↦ (R, t)) atTop (atTop ×ˢ 𝓝 t) :=
    tendsto_id.prodMk tendsto_const_nhds
  have hid := hω.integral_floerEnergyDensity_associativityPerturbation hH hHs hHout hHouts hG hGs
    hG' hG's hL τ hB hBout hBG hBG' (hu.of_le (by simp)) (x := ![g₁, g₂, g₃]) (xout := g)
    (fun i t ↦ by
      fin_cases i
      exacts [((hg₁.tendsto t).comp (hR t)).congr fun R ↦ by simp [Complex.realChart_mk],
        ((hg₂.tendsto t).comp (hR t)).congr fun R ↦ by simp [Complex.realChart_mk],
        ((hg₃.tendsto t).comp (hR t)).congr fun R ↦ by simp [Complex.realChart_mk]])
    (fun t ↦ ((hg.tendsto t).comp (hR t)).congr fun R ↦ by simp [endChart_mk]) hE
    (by simpa only [eval₂_mfderiv_stdComplexLine] using hA)
  simp only [eval₂_mfderiv_stdComplexLine, Fin.sum_univ_three, Matrix.cons_val] at hid
  rw [hid, SphericalCapClass.setIntegral_eq_area_associativityGlue_sub hL hu hA hγ₁ hγ₂ hγ₃ hγ hg₁
      hg₂ hg₃ hg ha hc₁ hc₂ hc₃ hc κ₁ κ₂ κ₃, intervalIntegral_hasLoopLimit_eq hg₁ hγ₁,
    intervalIntegral_hasLoopLimit_eq hg₂ hγ₂, intervalIntegral_hasLoopLimit_eq hg₃ hγ₃,
    intervalIntegral_hasLoopLimit_eq hg fun t ↦ (hγ t).comp (tendsto_neg_atTop_atBot.prodMap
      tendsto_id), ← SphericalCapClass.area_sub_area (ha y) hc]
  simp only [SphericalCapClass.action_eq_neg_area_add]
  ring

/-- **The energy cutoff of the associativity family at cap classes.** Under the hypotheses of
`integral_floerEnergyDensity_associativityPerturbation_eq_sum_action_sub_action`, for Hamiltonians
with `|H i| ≤ B i`, `|Hout| ≤ Bout`, `|G| ≤ BG` and `|G'| ≤ BG'`, the energy of `u` differs
from the combination of capped actions and the area of the class of `u` by at most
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
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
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
  rw [hω.integral_floerEnergyDensity_associativityPerturbation_eq_sum_action_sub_action hH hHs
      hHout hHouts hG hGs hG' hG's hL hu hE hA hγ₁ hγ₂ hγ₃ hγ hg₁ hg₂ hg₃ hg ha hc₁ hc₂ hc₃ hc
      κ₁ κ₂ κ₃ κ, sub_sub_cancel_left, abs_neg]
  exact ω.abs_setIntegral_hamiltonianCurvature_associativityPerturbation_le hH hHs hHout hHouts hG
    hGs hG' hG's hL τ hB hBout hBG hBG' u _

end SmoothTwoForm.IsNondegenerate

end TauCeti
