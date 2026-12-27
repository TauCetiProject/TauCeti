/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.MovingEnds.FormIntegral

/-!
# Closed two-forms over Floer solutions of the associativity family

The two products `(x₁ x₂) x₃` and `x₁ (x₂ x₃)` are compared through the family
`K_{L,τ} = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` of Floer data on spheres with
three moving input ends, where `L > 4` is the length of the neck along which two pairs of pants are
plumbed and `τ ∈ ℝ` moves the input ends. This file shows that the energy of a solution `u` of the
Floer equation of a member of the family controls the integral of every closed two-form `φ` along
`u`, uniformly over a compact set `A` of parameters `(L, τ)`: for every `E` there is a constant `C`
with `‖∫_{Σ_R} u^* φ‖ ≤ C` for all `(L, τ) ∈ A`, all `C³` solutions of energy at most `E` and all
truncations `Σ_R` of the sphere of the member
(`IsNondegenerate.exists_forall_norm_setIntegral_associativityPerturbation_le_of_floer`, in the
namespace `TauCeti.SmoothTwoForm`). For a fixed neck length the family is constant for `τ ≤ -1` and
for `τ ≥ 2`, so the compact set `{L} × [-1, 2]` contains all of its members.

The family is one of spheres with moving input ends, cylindrical beyond the height `2` of the ends,
with the Hamiltonians `H_i` at the inputs and `Hout` at the output, so this is an instance of
`IsNondegenerate.exists_forall_norm_setIntegral_puncturedSphereTruncation_le_of_floer`. The
one-periodic orbits of `H_i` and `Hout` are assumed isolated. Nothing is assumed of the orbits of
the Hamiltonians `G` and `G'` of the necks: over a compact set of parameters the necks have bounded
length and belong to the core.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_associativityPerturbation_neckLength`:
  the Hamiltonian vector fields of the family are smooth jointly in the neck length, the parameter
  `τ` and the points of the domain and the target.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_associativityPerturbation_le_of_floer`:
  the integral of a closed two-form over the truncations of a solution is bounded in terms of the
  energy, uniformly over compact sets of members.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Sections 8.1 and 12.4.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524.
-/

public section

open Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold Real

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)

variable {E HM M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {ω : SmoothTwoForm I M} {φ : RoughForm I M V 2}
  {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ}

/-- For `C^(n+1)` Hamiltonians, each component `((L, τ), z) ↦ K_{L,τ}(z)(w)` of the associativity
family has, in every chart of `M`, a Hamiltonian vector field which is `C^n` jointly in the neck
length `L > 4`, the parameter `τ`, the point `z` of the plane minus the input punctures and the
target point. -/
theorem
    IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_associativityPerturbation_neckLength
    (hω : ω.IsNondegenerate) {n : ℕ∞} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry Hout))
    (hG : Periodic G 1) (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry G'))
    (w : ℂ) (α : M) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α (uncurry fun (p : ℝ × ℝ) (z : ℝ × ℝ) x ↦
        associativityPerturbation H Hout G G' p.1 p.2 (Complex.equivRealProdCLM.symm z) x w))
      ({q : (ℝ × ℝ) × (ℝ × ℝ) | 4 < q.1.1 ∧ q.2 ∈
        movingEndsDomain (associativityCenter (Real.exp (-(2 * π * q.1.1)) / 4) q.1.2)} ×ˢ
          (extChartAt I α).target) := by
  refine hω.contDiffOn_hamiltonianVectorFieldInChartAt (fun q hq x ↦ ?_) α
  -- The coordinates `(((L, τ), z), x) ↦ ((L, τ), (z, x))` of the family are smooth.
  have hψ : ContMDiffAt (𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)).prod I) (𝓘(ℝ, ℝ × ℝ).prod (𝓘(ℝ, ℂ).prod I)) (n + 1)
      (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × M ↦ (p.1.1, (Complex.equivRealProdCLM.symm p.1.2, p.2)))
      (q, x) :=
    (contDiff_fst.contMDiff.contMDiffAt.comp _ contMDiffAt_fst).prodMk
      ((Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt.comp _
        (contDiff_snd.contMDiff.contMDiffAt.comp _ contMDiffAt_fst)).prodMk contMDiffAt_snd)
  exact ((contMDiffAt_associativityPerturbation (n := n + 1) hH hHs hHout hHouts hG hGs hG' hG's
    hq.1 hq.2 x).comp (q, x) hψ).clm_apply contMDiffAt_const

/-- **Closed two-forms over Floer solutions of the associativity family of bounded energy.** Let `ω`
be a nondegenerate two-form on a closed manifold `M`, let `H i` and `Hout` be `C³` Hamiltonians of
period one with isolated one-periodic orbits, and let `G` and `G'` be `C¹` Hamiltonians of period
one, with associativity family `K_{L,τ}`. Let `A` be a compact set of parameters `(L, τ)` with
`L > 4`, and let `J_{L,τ}(z, x)`, for `(L, τ) ∈ A`, be almost complex structures on the sphere of
the member, tamed by `ω` and continuous in `(L, τ, z, x)` in the charts of `M`, which beyond a
height `T₀` of the ends are structures `J_i(t)` on the input end `i` and `Jout(t)` on the output
end, `C²` in the charts of `M` and independent of `(L, τ)`. Then for every closed `C¹` two-form `φ`
on `M` and every `E₀` there is a constant `C` such that `‖∫_{Σ_R} u^* φ‖ ≤ C` for all `(L, τ) ∈ A`,
every `C³` solution `u` of the Floer equation `(du - X_{K_{L,τ}})^{0,1} = 0` for `J_{L,τ}` of energy
at most `E₀`, and every truncation `Σ_R` of the sphere. -/
theorem IsNondegenerate.exists_forall_norm_setIntegral_associativityPerturbation_le_of_floer
    [I.Boundaryless] [CompactSpace M] [T2Space M] (hω : ω.IsNondegenerate)
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry G')) {A : Set (ℝ × ℝ)} (hA : IsCompact A)
    (hAL : ∀ p ∈ A, 4 < p.1)
    {J : ℝ × ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ α, ContinuousOn (almostComplexInChartAt I α (uncurry J))
      ({q : (ℝ × ℝ) × (ℝ × ℝ) | q.1 ∈ A ∧ q.2 ∈
        movingEndsDomain (associativityCenter (Real.exp (-(2 * π * q.1.1)) / 4) q.1.2)} ×ˢ
          (extChartAt I α).target))
    (hJt : ∀ p ∈ A,
      ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * p.1)) / 4) p.2),
        ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    (hJin : ∀ i α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jin i z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJout : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jout z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJine : ∀ p ∈ A, ∀ i s t x, T₀ ≤ s →
      J p (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * p.1)) / 4) p.2 i +
        associativityScale (Real.exp (-(2 * π * p.1)) / 4) p.2 i * zero.cylindricalEndLift z)
          (s, t)) x = Jin i t x)
    (hJoute : ∀ p ∈ A, ∀ s t x, T₀ ≤ s → J p (endChart inf (-s, t)) x = Jout t x)
    (hiso : ∀ i, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
        y' 0 = p → y' = y)
    (hisoout : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ L τ : ℝ, (L, τ) ∈ A → ∀ ⦃u : ℝ × ℝ → M⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u
        (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) →
      (∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L, τ) z (u z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) →
      ∫⁻ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ),
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ →
      ∀ R, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
          (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) R,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  -- The configuration of the input ends is continuous in `(L, τ)`.
  have hfac : Continuous fun p : ℝ × ℝ ↦ (Real.exp (-(2 * π * p.1)) / 4, p.2) := by fun_prop
  have hc : Continuous fun p : ℝ × ℝ ↦
      associativityCenter (Real.exp (-(2 * π * p.1)) / 4) p.2 :=
    (contDiff_uncurry_associativityCenter (n := 0)).continuous.comp hfac
  have ha : Continuous fun p : ℝ × ℝ ↦
      associativityScale (Real.exp (-(2 * π * p.1)) / 4) p.2 :=
    (contDiff_uncurry_associativityScale (n := 0)).continuous.comp hfac
  have hconf (p : ℝ × ℝ) (hp : p ∈ A) :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := p.1)
      (by linarith [hAL p hp]) p.2
  -- So are the Hamiltonian vector fields of the family.
  have hX (w : ℂ) (α : M) :=
    ((hω.contDiffOn_hamiltonianVectorFieldInChartAt_associativityPerturbation_neckLength (n := 0) hH
      (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
      (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) w α).continuousOn).mono
        (prod_mono_left (s₁ := {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1 ∈ A ∧ q.2 ∈
          movingEndsDomain (associativityCenter (Real.exp (-(2 * π * q.1.1)) / 4) q.1.2)})
            fun q hq ↦ ⟨hAL _ hq.1, hq.2⟩)
  obtain ⟨C, hC⟩ :=
    hω.exists_forall_norm_setIntegral_puncturedSphereTruncation_le_of_floer (T₀ := max T₀ 2)
      (K := fun p ↦ associativityPerturbation H Hout G G' p.1 p.2)
      (c := fun p ↦ associativityCenter (Real.exp (-(2 * π * p.1)) / 4) p.2)
      (a := fun p ↦ associativityScale (Real.exp (-(2 * π * p.1)) / 4) p.2) hφ hdφ hA
      hc.continuousOn ha.continuousOn
      (fun p hp ↦ (hconf p hp).1) (fun p hp ↦ (hconf p hp).2.1) (fun p hp ↦ (hconf p hp).2.2)
      (hX 1) (hX Complex.I) hJc hJt
      (fun p hp i z x v hz ↦ associativityPerturbation_cylindricalEndLift_of_two_le
        (by linarith [hAL p hp]) p.2 (hH i) ((le_max_right _ _).trans hz) x v)
      (fun p hp z x v hz ↦ associativityPerturbation_cylindricalEndLift_inf_of_le_neg_two
        (by linarith [hAL p hp]) p.2 hHout (by linarith [le_max_right T₀ 2]) x v)
      hH hHs hHout hHouts hJin hJout
      (fun p hp i s t x hs ↦ hJine p hp i s t x ((le_max_left _ _).trans hs))
      (fun p hp s t x hs ↦ hJoute p hp s t x ((le_max_left _ _).trans hs)) hiso hisoout E₀
  exact ⟨C, fun L τ hp ↦ hC (L, τ) hp⟩

end TauCeti.SmoothTwoForm
