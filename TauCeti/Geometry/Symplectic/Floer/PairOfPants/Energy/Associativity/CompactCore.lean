/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Curvature.Energy
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import TauCeti.Topology.Separation.Basic

/-!
# The energy identity along the associativity family with core perturbations

The associativity of the pair-of-pants product compares `(x₁ x₂) x₃` with `x₁ (x₂ x₃)` through the
family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `τ ∈ ℝ`, of Floer data on
spheres with three moving input ends. Its moduli spaces are made regular by varying the datum on
the core of the sphere, where it vanishes: the surjective universal operator of
`exists_surjective_floerConformalSobolevOperator_coprod_associativityPerturbation`, in the
namespace `TauCeti.SymplecticForm`, is the linearization of the Floer operator of
`K_τ + ∑ aᵢ δKᵢ`. The perturbed problems need the energy
identity and the energy bounds of the family, uniformly over the perturbations used. This file
proves them for a manifold target.

Let `δ = δ_s ds + δ_t dt` be a jointly `C¹` Hamiltonian one-form supported in a compact set `D`
inside an open set `U` on which `K_τ` vanishes, with `D` avoiding the centers of the input ends,
and let `u` be `C¹` on the sphere minus its punctures, with finite energy for `K_τ + δ` and finite
symplectic area, whose loops along the four ends converge to loops `x i` and `xout`. Then

`∫ E_{K_τ + δ}(u) = ∫ u^*ω - (∑ i, ∫₀¹ H_i(t, x_i(t)) dt - ∫₀¹ Hout(t, xout(t)) dt)`
`  + ∫ R_{K_τ}(u) + ∫ R_δ(u)`

(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation_add`): the
energy identity of the family
(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation`), with the
curvature of `δ` added and no mixed terms, since the perturbation is supported where `K_τ`
vanishes (`SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_add_of_eq_zero_on`).

For a compact family `δ_p`, `p ∈ A`, of such perturbations and a compact target window `Q`, the
integrated curvature of `δ_p` along a map sending `D` into `Q` is bounded by a constant `C`
independent of `p` and of the map
(`SmoothTwoForm.IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact`); on
a closed manifold `Q` can be the whole manifold. So
the energy differs from its topological part by at most `∑ i, B i + Bout + 2 (BG + BG') + C`,
uniformly in `p`, in `τ` and in the neck length `L > 4`, and for a solution of finite energy of
the perturbed Floer equation with tame almost complex structures the topological part is at least
the negative of that constant (both in the namespace `TauCeti.SmoothTwoForm`:
`IsNondegenerate.exists_abs_integral_floerEnergyDensity_associativityPerturbation_add_sub_le` and
`IsNondegenerate.exists_neg_sum_add_le_integral_sub_of_associativityPerturbation_add`).
These are the energy bounds of the perturbed associativity problems behind the compactness of their
moduli spaces, the counterparts for the associativity family of those of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CompactCore` for the pair of pants.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation_add`: the energy identity
  for a member of the family with a core perturbation.
* `IsNondegenerate.exists_abs_integral_floerEnergyDensity_associativityPerturbation_add_sub_le`:
  the energy bound, uniform over a compact family of core perturbations, the members of the family
  and the neck length.
* `IsNondegenerate.exists_neg_sum_add_le_integral_sub_of_associativityPerturbation_add`: the
  uniform lower bound on the topological energy of solutions of the perturbed problems.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product and the energy estimates
  over its families.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on
  Hamiltonian perturbations, their curvature and the energy identity.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E E' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E'] {I : ModelWithCorners ℝ E E'} [TopologicalSpace M] [ChartedSpace E' M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ}

/-- **The energy identity along the associativity family with a core perturbation, for a manifold
target.** Let `K_τ` be the member at `τ` of the associativity family
`associativityPerturbation H Hout G G' L τ`, under the hypotheses of
`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation`, and let
`δ = δ_s ds + δ_t dt` be a jointly `C¹` Hamiltonian one-form supported in a compact set `D` which
avoids the centers of the input ends at `τ`, inside an open set `U` on which `K_τ` vanishes. Let
`u` be `C¹` on the sphere minus its punctures, with Floer energy density for `K_τ + δ` and
symplectic area density integrable there, whose loops along the input ends converge pointwise to
loops `x i` and along the output end to a loop `xout`. Then

`∫ E_{K_τ + δ}(u) = ∫ u^*ω - (∑ i, ∫₀¹ H_i(t, x_i(t)) dt - ∫₀¹ Hout(t, xout(t)) dt)`
`  + ∫ R_{K_τ}(u) + ∫ R_δ(u)`,

the integrals of `E_{K_τ + δ}(u)`, `u^*ω` and `R_{K_τ}(u)` over the sphere minus its punctures and
that of `R_δ(u)` over the plane. -/
theorem IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) {L : ℝ} (hL : 4 < L) (τ : ℝ)
    {B : Fin 3 → ℝ} {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG)
    (hBG' : ∀ t x, |G' t x| ≤ BG') {δs δt : ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) {D U : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U,
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) = 0)
    (hDc : ∀ z ∈ D, ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) {u : ℝ × ℝ → M}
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
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1 +
          δs z x)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I + δt z x) u)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1 +
          δs z x)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I + δt z x) u z =
      (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
        ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) +
        (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.hamiltonianCurvature
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z)) +
        ∫ z, ω.hamiltonianCurvature δs δt z (u z) := by
  set S := {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
  -- The perturbation lives in the open set `U ∩ S`, on which `K_τ` vanishes and `u` is `C¹`.
  have hS : IsOpen S := isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous
  have hKs : ∀ z ∈ U ∩ S, (fun x ↦ associativityPerturbation H Hout G G' L τ
      (Complex.equivRealProdCLM.symm z) x 1) = 0 := fun z hz ↦ by
    funext x
    simp [hcore z hz.1]
  have hKt : ∀ z ∈ U ∩ S, (fun x ↦ associativityPerturbation H Hout G G' L τ
      (Complex.equivRealProdCLM.symm z) x Complex.I) = 0 := fun z hz ↦ by
    funext x
    simp [hcore z hz.1]
  have hDUS : D ⊆ U ∩ S := fun z hz ↦ ⟨hDU hz, hDc z hz⟩
  have huU : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (U ∩ S) := hu.mono inter_subset_right
  -- The energy density for `K_τ` is integrable, and the identity for `K_τ` applies.
  have hEK := (hω.integrableOn_floerEnergyDensity_add_iff_of_eq_zero_on hδs hδt hD (hU.inter hS)
    hDUS hKs hKt hs ht huU S).1 hE
  rw [hω.setIntegral_floerEnergyDensity_add_of_eq_zero_on hδs hδt hD (hU.inter hS) hDUS hKs hKt hs
    ht huU (fun z hz ↦ hDc z hz) hEK,
    hω.integral_floerEnergyDensity_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's hL
      τ hB hBout hBG hBG' hu hx hxout hEK hA]

variable {E'' G'' N : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace G'']
  {IN : ModelWithCorners ℝ E'' G''} [TopologicalSpace N] [ChartedSpace G'' N] [IsManifold IN 1 N]

/-- **The energy bound along the associativity family, uniform over a compact family of core
perturbations.** Let `M` be a finite-dimensional manifold with a nondegenerate two-form, let the
Hamiltonians be bounded, period-one and `C¹`, `|H i| ≤ B i`, `|Hout| ≤ Bout`, `|G| ≤ BG`,
`|G'| ≤ BG'`, and let `δ_p = δ_s(p) ds + δ_t(p) dt` be a jointly `C¹` family of Hamiltonian
one-forms, for parameters `p` in a compact set `A`, supported in a common compact set `D` inside an
open set `U`, and let `Q ⊆ M` be compact. Then there is a constant `C ≥ 0` with the following
property. For every `p ∈ A`, neck length `L > 4` and `τ` such that the member `K_τ` of the
associativity family vanishes on `U` and `D` avoids the centers of its input ends, and every map
`u` sending `D` into `Q` as in
`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation_add`, the
Floer energy of `u` for `K_τ + δ_p` differs from the symplectic area minus the Hamiltonian terms at
the asymptotic loops by at most `∑ i, B i + Bout + 2 (BG + BG') + C`. -/
theorem IsNondegenerate.exists_abs_integral_floerEnergyDensity_associativityPerturbation_add_sub_le
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G'))
    {B : Fin 3 → ℝ} {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG)
    (hBG' : ∀ t x, |G' t x| ≤ BG') {δs δt : N → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set N} {D U : Set (ℝ × ℝ)} {Q : Set M} (hA : IsCompact A) (hD : IsCompact D)
    (hU : IsOpen U) (hDU : D ⊆ U) (hQ : IsCompact Q) (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0)
    (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ L : ℝ, 4 < L → ∀ τ : ℝ,
      (∀ z ∈ U,
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) = 0) →
      (∀ z ∈ D, ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) →
      ∀ u : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      (∀ z ∈ D, u z ∈ Q) →
      ∀ (x : Fin 3 → ℝ → M) (xout : ℝ → M),
      (∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t))) →
      (∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t))) →
      IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1 + δs p z x)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt p z x) u)
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      |(∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1 + δs p z x)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt p z x) u z) -
        ((∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
            (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
          ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)))| ≤
        ∑ i, B i + Bout + 2 * (BG + BG') + C := by
  -- The curvature allowance of the family, on the compact target window `Q`.
  obtain ⟨C, hC, hbound⟩ := hω.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact hδs hδt
    hA hD hQ hs ht
  refine ⟨C, hC, fun p hp L hL τ hcore hDc u hu huQ x xout hx hxout hE hA ↦ ?_⟩
  have hι : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 1
      (fun r : (ℝ × ℝ) × M ↦ ((p, r.1), r.2)) :=
    (contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd
  -- The integrated curvature of `δ_p` along `u` is at most `C` in absolute value.
  have hRδ : |∫ z, ω.hamiltonianCurvature (δs p) (δt p) z (u z)| ≤ C := by
    rw [← ENNReal.ofReal_le_ofReal_iff hC, ← Real.eNorm_eq_ofReal_abs]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (hbound p hp u huQ)
  have hRK := ω.abs_setIntegral_hamiltonianCurvature_associativityPerturbation_le hH hHs hHout
    hHouts hG hGs hG' hG's hL τ hB hBout hBG hBG' u {z : ℝ × ℝ | ∀ i,
      Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
  have hδsp : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry (δs p)) := hδs.comp hι
  have hδtp : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry (δt p)) := hδt.comp hι
  rw [hω.integral_floerEnergyDensity_associativityPerturbation_add hH hHs hHout hHouts hG hGs hG'
    hG's hL τ hB hBout hBG hBG' hδsp hδtp hD hU hDU hcore hDc (hs p hp) (ht p hp) hu hx hxout hE hA]
  refine (abs_le.2 ⟨?_, ?_⟩) <;> linarith [abs_le.1 hRK, abs_le.1 hRδ]

/-- **The topological energy of a solution of a perturbed associativity problem is bounded below,
uniformly over a compact family of core perturbations.** Under the hypotheses of
`IsNondegenerate.exists_abs_integral_floerEnergyDensity_associativityPerturbation_add_sub_le` there
is a constant `C ≥ 0` with the following property. Let `u` be a solution of finite energy
of the Floer equation `(du - X_{K_τ + δ_p})^{0,1} = 0` on the sphere minus its punctures, for
almost complex structures `J z` on the tangent spaces `T_{u(z)} M` tamed by the two-form, as in
that theorem. Since its energy is nonnegative, its symplectic area minus the Hamiltonian terms at
the asymptotic loops is at least `-(∑ i, B i + Bout + 2 (BG + BG') + C)`, whatever `p ∈ A`, `τ`
and the neck length `L > 4`. -/
theorem IsNondegenerate.exists_neg_sum_add_le_integral_sub_of_associativityPerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G'))
    {B : Fin 3 → ℝ} {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG)
    (hBG' : ∀ t x, |G' t x| ≤ BG') {δs δt : N → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set N} {D U : Set (ℝ × ℝ)} {Q : Set M} (hA : IsCompact A) (hD : IsCompact D)
    (hU : IsOpen U) (hDU : D ⊆ U) (hQ : IsCompact Q) (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0)
    (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ L : ℝ, 4 < L → ∀ τ : ℝ,
      (∀ z ∈ U,
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) = 0) →
      (∀ z ∈ D, ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) →
      ∀ u : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      (∀ z ∈ D, u z ∈ Q) →
      ∀ (x : Fin 3 → ℝ → M) (xout : ℝ → M),
      (∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t))) →
      (∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t))) →
      IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1 + δs p z x)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt p z x) u)
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      ∀ J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)),
      (∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        (hω.symplecticFormAt (u z)).Tames (J z)) →
      (∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              x 1 + δs p z x)
            (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              x Complex.I + δt p z x) u z).toLinearMap) →
      -(∑ i, B i + Bout + 2 * (BG + BG') + C) ≤
        (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
            (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
          ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) := by
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_abs_integral_floerEnergyDensity_associativityPerturbation_add_sub_le hH hHs hHout
      hHouts hG hGs hG' hG's hB hBout hBG hBG' hδs hδt hA hD hU hDU hQ hs ht
  refine ⟨C, hC, fun p hp L hL τ hcore hDc u hu huQ x xout hx hxout hE hA J hJ hfloer ↦ ?_⟩
  -- The energy of a solution for tame structures is nonnegative.
  have hE₀ := setIntegral_nonneg (μ := volume)
    (isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous).measurableSet fun z hz ↦
    floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  linarith [(abs_le.1 (hbound p hp L hL τ hcore hDc u hu huQ x xout hx hxout hE hA)).2]

end TauCeti.SmoothTwoForm
