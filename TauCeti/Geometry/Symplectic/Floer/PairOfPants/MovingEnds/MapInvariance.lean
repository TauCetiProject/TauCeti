/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Fredholm.SemiFredholm
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto

/-!
# The index on spheres with moving input ends does not depend on the map over the core

The associativity of the pair-of-pants product is proved through a family of spheres with finitely
many moving input ends, with centers `c i` and nonzero scales `a i`, and an output end at `∞`,
carrying Floer data `(J, K_s, K_t)` that beyond `s = 2` in the chart
`ψ_i = realChart (z ↦ c i + a i φ₀(z))` of every input end and in the positive end chart `φ'_∞` of
the output end are cylindrical structures and the datum
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout`. Along a map `u` that solves their Floer
equation there and converges to nondegenerate orbits, the realization
`D_u : W^{1,2}_0 → L²` of the linearized Floer operator on the sphere minus the centers, for the
weight `TauCeti.Floer.movingEndsWeight c`, has finite-dimensional kernel and closed range
(`TauCeti.SymplecticForm.finiteDimensional_ker_floerConformalSobolevOperator_of_movingEnds`,
`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_of_movingEnds`).

This file proves that the Fredholm property and the index of `D_u` only depend on `u` near the
ends. Let `u'` be a second map, `C¹` off the centers, which agrees with `u` near every point beyond
`s = 2` of every end; over the core it is arbitrary, and it need not solve the Floer equation there.
If the data are `C¹` (with `C²` Hamiltonians), and `J` is compatible with `ω`, at the points of the
segments between `u` and `u'`, then `D_{u'}` is Fredholm exactly when `D_u` is
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_movingEnds_map`), and then
with the same index
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_movingEnds_map`). The data stay
fixed; together with the invariance under the data over the core, this lets the index of the
associativity family be computed for any convenient map over the core.

The proof follows the route of the invariance under the map of a PSS plane
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pssPlane_map`). The maps
`u_ν = u + c(ν) (u' - u)` of the segment from `u` to `u'`, reparametrized by `c = projIcc 0 1` so
that every member takes its values on the segments, agree with `u` near the ends, where they
inherit the Floer equation, the convergence of the loops and the decay of the slice defects of `u`.
So each `D_{u_ν}` has finite-dimensional kernel and closed range, with an essentially bounded
coefficient field. The coefficient fields do not depend on `ν` off the compact truncation `Σ_2`
(`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`), whose complement is covered by the
bands beyond `s = 2` of the ends (`TauCeti.Floer.subset_preimage_puncturedSphereTruncation_union`),
and on `Σ_2` they are jointly continuous in `(ν, z)`
(`TauCeti.SymplecticForm.continuousAt_floerConformalJetCoeff_add_smul_sub`). Hence the operators
`D_{u_ν}` depend continuously on `ν` in the operator norm, and along a continuous family of
operators with finite-dimensional kernel and closed range the Fredholm property and the index are
constant (`ContinuousOn.isFredholm_of_isPreconnected`, `Continuous.index_eq_of_preconnectedSpace`).

The target is a symplectic vector space.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm index of `∂s + J ∂t + S(s, t)`, which depends
  only on the asymptotic operators.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product and the associativity of
  the product through families of four-punctured spheres.
-/

public section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold Topology
open TauCeti.Complex (realChart contDiff_realChart)

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

/-- If a map `v` agrees with `u` near the image under a continuous chart `φ` of every point
`(s, t)` with `s > 2`, then the slice defects of `v ∘ φ` tend uniformly to zero as `s → ∞` when
those of `u ∘ φ` do: beyond `s = 2` they are equal. -/
private theorem tendstoUniformlyOn_sliceDefect_of_eventuallyEq {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {X : ℝ → V → V}
    {φ : ℝ × ℝ → ℝ × ℝ} (hφ : Continuous φ) {u v : ℝ × ℝ → V}
    (hvu : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → v =ᶠ[𝓝 (φ ζ)] u)
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect X (u ∘ φ) (s, t)) 0 atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect X (v ∘ φ) (s, t)) 0 atTop (Icc 0 1) :=
  hδ.congr ((eventually_gt_atTop 2).mono fun s hs t _ ↦ by
    have h : v ∘ φ =ᶠ[𝓝 (s, t)] u ∘ φ := (hvu (s, t) hs).comp_tendsto hφ.continuousAt
    dsimp only
    rw [sliceDefect_def, sliceDefect_def, h.fderiv_eq, h.eq_of_nhds])

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ} {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ}

/-- A map `v` that agrees with `u` near every point beyond `s = 2` of the ends of a sphere with
moving input ends inherits there the Floer equation, the convergence of the loops and the decay of
the slice defects of `u`. So for data that are regular along `v` and compatible with `ω` along `v`,
the realization of the linearized Floer operator along `v` has finite-dimensional kernel and closed
range, and its coefficient field on conformal jets is essentially bounded. -/
private theorem finiteDimensional_ker_and_isClosed_range_and_memLp_of_eventuallyEq
    (ω : SymplecticForm V) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {L : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (L i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : ι → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Lout : ℝ≥0}
    (hXout : LipschitzWith Lout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t))) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {u v : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, v z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, v z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, v z))
    (hv : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 v z)
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J z (v z)))
    (hvu : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      v =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] u)
    (hvuout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → v =ᶠ[𝓝 (positiveEndChart inf ζ)] u)
    (hF : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (x i)
      atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) (s, t))
      0 atTop (Icc 0 1)) :
    FiniteDimensional ℝ (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt v).ker ∧
    IsClosed ((ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt v).range :
      Set (Lp V 2 (volume.restrict {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))) ∧
    MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt v) ∞
      (volume.restrict {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) := by
  -- Near the ends `v` is `u`, so it solves the same Floer equation there.
  have hvF (i : ι) (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          (v (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv Ks Kt v
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V) := by
    rw [ω.perturbedFDeriv_congr_of_eventuallyEq Ks Kt (hvu i ζ hζ), (hvu i ζ hζ).eq_of_nhds]
    exact hF i ζ hζ
  have hvFout (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (positiveEndChart inf ζ) (v (positiveEndChart inf ζ)))
        (ω.perturbedFDeriv Ks Kt v (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V) := by
    rw [ω.perturbedFDeriv_congr_of_eventuallyEq Ks Kt (hvuout ζ hζ), (hvuout ζ hζ).eq_of_nhds]
    exact hFout ζ hζ
  -- Beyond `s = 2` the loops of `v` are those of `u`.
  have hvx (i : ι) : TendstoUniformlyOn
      (fun s t ↦ v (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (x i)
      atTop (Icc 0 1) :=
    (hux i).congr ((eventually_gt_atTop 2).mono fun s hs t _ ↦ ((hvu i (s, t) hs).eq_of_nhds).symm)
  have hvxout : TendstoUniformlyOn (fun s t ↦ v (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1) :=
    huxout.congr ((eventually_gt_atTop 2).mono fun s hs t _ ↦ ((hvuout (s, t) hs).eq_of_nhds).symm)
  -- Beyond `s = 2` the slice defects of `v` are those of `u`.
  have hvδ := fun i ↦ tendstoUniformlyOn_sliceDefect_of_eventuallyEq
    (contDiff_realChart (n := 1) (by fun_prop)).continuous (hvu i) (hδ i)
  have hvδout := tendstoUniformlyOn_sliceDefect_of_eventuallyEq
    (contDiff_positiveEndChart inf 1).continuous hvuout hδout
  refine ⟨ω.finiteDimensional_ker_floerConformalSobolevOperator_of_movingEnds hH hHs hHout hHouts
      ha hsep hout hX hx hnd hJe hJex hXout hxout hndout hJout hJoutx hJeq hJoutq hK hKout hJ hKs
      hKt hv hc hvF hvFout hvx hvδ hvxout hvδout,
    ω.isClosed_range_floerConformalSobolevOperator_of_movingEnds hH hHs hHout hHouts ha hsep hout
      hX hx hnd hJe hJex hXout hxout hndout hJout hJoutx hJeq hJoutq hK hKout hJ hKs hKt hv hc hvF
      hvFout hvx hvδ hvxout hvδout,
    ω.memLp_floerConformalJetCoeff_of_movingEnds hH hHs hHout hHouts ha hsep hout
      (fun i ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx i t).continuousAt).continuousOn) hJe
      (continuous_iff_continuousAt.2 fun t ↦ (hxout t).continuousAt).continuousOn hJout hJeq
      hJoutq hK hKout hJ hKs hKt hv hvF hvFout hvx hvδ hvxout hvδout⟩

/-- Along the segment of maps `u + c(ν) (u' - u)` from `u` to a map `u'` that agrees with `u` near
every point beyond `s = 2` of the ends of a sphere with moving input ends, reparametrized by
`c = projIcc 0 1`, the realizations of the linearized Floer operators depend continuously on `ν`
in the operator norm, when the data are `C¹` (with `C²` Hamiltonians) at the points of the segments
between `u` and `u'` and the coefficient fields on conformal jets are essentially bounded. -/
private theorem continuous_floerConformalSobolevOperator_movingEnds_projIcc
    (ω : SymplecticForm V) (ha : ∀ i, a i ≠ 0) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u u' : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 1
        (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hu' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u' z)
    (hu'u : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      u' =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] u)
    (hu'uout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → u' =ᶠ[𝓝 (positiveEndChart inf ζ)] u)
    (hM : ∀ ν : ℝ, MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
      (u + (projIcc 0 1 zero_le_one ν : ℝ) • (u' - u))) ∞
      (volume.restrict {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})) :
    Continuous fun ν : ℝ ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
      (u + (projIcc 0 1 zero_le_one ν : ℝ) • (u' - u)) := by
  set U := {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
  set K := Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a 2
  have hρ := isWeight_movingEndsWeight c
  have hKU : K ⊆ U := preimage_puncturedSphereTruncation_subset ha 2
  set cν : ℝ → ℝ := fun ν ↦ (projIcc 0 1 zero_le_one ν : ℝ)
  set M : ℝ → ℝ × ℝ → V × V × V →L[ℝ] V := fun ν ↦
    ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (u + cν ν • (u' - u))
  -- Every member of the family takes its values on the segments between `u` and `u'`.
  have hseg (ν : ℝ) (z : ℝ × ℝ) : u z + cν ν • (u' z - u z) ∈ segment ℝ (u z) (u' z) :=
    (convex_segment _ _).add_smul_sub_mem (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (projIcc 0 1 zero_le_one ν).prop
  -- On the truncation the coefficient fields are jointly continuous in the parameter and the
  -- domain point.
  have hjoint (ν : ℝ) (z : ℝ × ℝ) (hz : z ∈ K) : ContinuousAt (uncurry M) (ν, z) := by
    have hzU := hKU hz
    exact ContinuousAt.comp (f := fun x : ℝ × (ℝ × ℝ) ↦ (cν x.1, x.2)) (x := (ν, z))
      (ω.continuousAt_floerConformalJetCoeff_add_smul_sub (u := u) (u' := u') (lam := cν ν)
        (z := z) (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (hJ z hzU _ (hseg ν z)) (hKs z hzU _ (hseg ν z)) (hKt z hzU _ (hseg ν z)) (hu z hzU)
        (hu' z hzU) (hρ.continuousOn.continuousAt (hρ.isOpen.mem_nhds hzU)) (hρ.pos z hzU))
      (((continuous_subtypeVal.comp continuous_projIcc).continuousAt.comp
        continuousAt_fst).prodMk continuousAt_snd)
  -- Off the truncation every point lies beyond `s = 2` on an end, where the members agree with
  -- `u` nearby, so the coefficient fields do not depend on the parameter.
  have hoff (ν ν' : ℝ) (z : ℝ × ℝ) (hzU : z ∈ U) (hzK : z ∉ K) : M ν' z = M ν z := by
    have hE : u' =ᶠ[𝓝 z] u := by
      rcases subset_preimage_puncturedSphereTruncation_union ha 2 hzU with h | h | h
      · exact absurd h hzK
      · obtain ⟨i, ζ, ⟨hζ, -⟩, rfl⟩ := mem_iUnion.1 h
        exact hu'u i ζ hζ
      · obtain ⟨ζ, ⟨hζ, -⟩, rfl⟩ := h
        exact hu'uout ζ hζ
    have hvE (ν : ℝ) : u + cν ν • (u' - u) =ᶠ[𝓝 z] u := hE.mono fun w hw ↦ by simp [hw]
    exact (ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _ (hvE ν')).trans
      (ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _ (hvE ν)).symm
  rw [← continuousOn_univ]
  simp only [floerConformalSobolevOperator_def]
  exact (continuousOn_jetOperator (fun ν _ ↦ hM ν) fun ν _ ↦
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_eLpNorm_top_sub_of_continuousAt_of_eq
      (μ := volume) (M := M) hρ.isOpen.measurableSet
      (isCompact_preimage_puncturedSphereTruncation c a 2)
      (.of_forall fun ν' ↦ (hM ν').aestronglyMeasurable) (fun z hz ↦ hjoint ν z hz)
      (.of_forall fun ν' z hz hzK ↦ hoff ν ν' z hz hzK))).clm_comp continuousOn_const

/-- The Fredholm property passes between the operators along `u` and along `u'`, and when it holds
they have the same index: along the segment of maps from `u` to `u'` the operators form a continuous
family with finite-dimensional kernels and closed ranges. -/
private theorem isFredholm_iff_and_index_eq_of_movingEnds_map
    (ω : SymplecticForm V) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {L : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (L i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : ι → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Lout : ℝ≥0}
    (hXout : LipschitzWith Lout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t))) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {u u' : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 1
        (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hu' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u' z)
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ω.Compatible (J z y))
    (hu'u : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      u' =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] u)
    (hu'uout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → u' =ᶠ[𝓝 (positiveEndChart inf ζ)] u)
    (hF : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (x i)
      atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) (s, t))
      0 atTop (Icc 0 1)) :
    ((ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u').IsFredholm ↔
      (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).IsFredholm) ∧
    ((ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).IsFredholm →
      (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u').index =
      (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).index) := by
  set cν : ℝ → ℝ := fun ν ↦ (projIcc 0 1 zero_le_one ν : ℝ)
  -- Every member `u + c(ν) (u' - u)` of the segment takes its values on the segments between `u`
  -- and `u'` and agrees with `u` near the ends.
  have hseg (ν : ℝ) (z : ℝ × ℝ) : (u + cν ν • (u' - u)) z ∈ segment ℝ (u z) (u' z) :=
    (convex_segment _ _).add_smul_sub_mem (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (projIcc 0 1 zero_le_one ν).prop
  have hfam (ν : ℝ) :=
    finiteDimensional_ker_and_isClosed_range_and_memLp_of_eventuallyEq ω hH hHs hHout hHouts ha
      hsep hout hX hx hnd hJe hJex hXout hxout hndout hJout hJoutx hJeq hJoutq hK hKout
      (u := u) (v := u + cν ν • (u' - u))
      (fun z hz ↦ hJ z hz _ (hseg ν z)) (fun z hz ↦ hKs z hz _ (hseg ν z))
      (fun z hz ↦ hKt z hz _ (hseg ν z))
      (fun z hz ↦ (hu z hz).add (((hu' z hz).sub (hu z hz)).const_smul _))
      (fun z hz ↦ hc z hz _ (hseg ν z))
      (fun i ζ hζ ↦ (hu'u i ζ hζ).mono fun w hw ↦ by simp [hw])
      (fun ζ hζ ↦ (hu'uout ζ hζ).mono fun w hw ↦ by simp [hw]) hF hFout hux hδ huxout hδout
  have hT := continuous_floerConformalSobolevOperator_movingEnds_projIcc ω ha hJ hKs hKt hu hu'
    hu'u hu'uout fun ν ↦ (hfam ν).2.2
  -- The family runs from `u` at `ν = 0` to `u'` at `ν = 1`.
  have h0 : u + cν 0 • (u' - u) = u := by simp [cν]
  have h1 : u + cν 1 • (u' - u) = u' := by simp [cν]
  have hFred (ν₀ ν : ℝ)
      (h : (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (u + cν ν₀ • (u' - u))).IsFredholm) :
      (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (u + cν ν • (u' - u))).IsFredholm :=
    hT.continuousOn.isFredholm_of_isPreconnected (fun ν _ ↦ (hfam ν).1) (fun ν _ ↦ (hfam ν).2.1)
      isPreconnected_univ (mem_univ ν₀) h (mem_univ ν)
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · have := hFred 1 0 (by rwa [h1])
    rwa [h0] at this
  · have := hFred 0 1 (by rwa [h0])
    rwa [h1] at this
  · have := hT.index_eq_of_preconnectedSpace (fun ν ↦ hFred 0 ν (by rwa [h0])) 1 0
    simpa only [projIcc_left, projIcc_right, zero_smul, add_zero, one_smul, add_sub_cancel]
      using this

/-- **The Fredholm property on a sphere with moving input ends does not depend on the map over the
core.** Let the discs `‖w - c i‖ < ‖a i‖ / 2` of the input ends be pairwise disjoint and lie in the
disc `‖w‖ ≤ 2 exp (2π)`, with nonzero scales, and let `(J, K_s, K_t)` be Floer data on the sphere
minus the centers that beyond `s = 2` in the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of
every input end and in the positive end chart `φ'_∞` of the output end are `C¹` families of almost
complex structures, compatible along nondegenerate orbits of the end Hamiltonians, and the datum
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout` of jointly `C²` period-one Hamiltonians.
Let `u` be a map, `C¹` off the centers, that solves the Floer equation of these data beyond `s = 2`
on each end, with loops converging uniformly to the orbits and slice defects tending uniformly to
zero. Let `u'` be another map, `C¹` off the centers, that agrees with `u` near every point beyond
`s = 2` of every end, and let the data be `C¹` (with `C²` Hamiltonians), and `J` compatible with
`ω`, at the points of the segments between `u` and `u'` off the centers. Then the realization
`D_{u'} : W^{1,2}_0 → L²` of the linearized Floer operator along `u'`, for the weight
`movingEndsWeight c`, is Fredholm if and only if that along `u` is. The map `u'` need not solve the
Floer equation over the core. -/
theorem isFredholm_floerConformalSobolevOperator_iff_of_movingEnds_map
    (ω : SymplecticForm V) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {L : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (L i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : ι → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Lout : ℝ≥0}
    (hXout : LipschitzWith Lout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t))) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {u u' : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 1
        (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hu' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u' z)
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ω.Compatible (J z y))
    (hu'u : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      u' =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] u)
    (hu'uout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → u' =ᶠ[𝓝 (positiveEndChart inf ζ)] u)
    (hF : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (x i)
      atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) (s, t))
      0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u').IsFredholm ↔
      (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).IsFredholm :=
  (isFredholm_iff_and_index_eq_of_movingEnds_map ω hH hHs hHout hHouts ha hsep hout hX hx hnd hJe
    hJex hXout hxout hndout hJout hJoutx hJeq hJoutq hK hKout hJ hKs hKt hu hu' hc hu'u hu'uout hF
    hFout hux hδ huxout hδout).1

/-- **The index on a sphere with moving input ends does not depend on the map over the core.**
Under the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_movingEnds_map`, if the
realization `D_u : W^{1,2}_0 → L²` of the linearized Floer operator along `u` is Fredholm, then the
realization along `u'`, which is then Fredholm too, has the same index. -/
theorem index_floerConformalSobolevOperator_eq_of_movingEnds_map
    (ω : SymplecticForm V) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {L : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (L i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : ι → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Lout : ℝ≥0}
    (hXout : LipschitzWith Lout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t))) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {u u' : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 1
        (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hu' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u' z)
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ω.Compatible (J z y))
    (hu'u : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      u' =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] u)
    (hu'uout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → u' =ᶠ[𝓝 (positiveEndChart inf ζ)] u)
    (hF : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (x i)
      atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) (s, t))
      0 atTop (Icc 0 1))
    (hFred : (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).IsFredholm) :
    (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u').index =
      (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).index :=
  (isFredholm_iff_and_index_eq_of_movingEnds_map ω hH hHs hHout hHouts ha hsep hout hX hx hnd hJe
    hJex hXout hxout hndout hJout hJoutx hJeq hJoutq hK hKout hJ hKs hKt hu hu' hc hu'u hu'uout hF
    hFout hux hδ huxout hδout).2 hFred

end TauCeti.SymplecticForm
