/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Sobolev
import TauCeti.Analysis.Convex.Segment
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Fredholm.SemiFredholm

/-!
# The index along the capped exchange family does not depend on the map over the core

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c` for
`0 ≤ c ≤ 1`, on the capped surface `ℂ ∖ {1}`, whose input end at `1` carries `H_1` and whose
output end, recentred at `c`, carries `H_∞`; the capped puncture `0` is an interior point. Along a
map `u` that solves the Floer equation of `(J, K_c)` far out on the two ends and converges there to
nondegenerate orbits, the realization
`D_u : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` of the linearized Floer operator, for the weight
`TauCeti.Floer.cappedCylindricalWeight`, has finite-dimensional kernel and closed range
(`finiteDimensional_ker_floerConformalSobolevOperator_cappedExchangePerturbation` and
`isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation`, in the namespace
`TauCeti.SymplecticForm`).

This file proves that the Fredholm property and the index of `D_u` only depend on `u` near the two
ends. Let `u'` be a second map which agrees with `u` near every point off a compact subset `K` of
`ℂ ∖ {1}`; over `K`, which may contain the capped puncture `0`, it is an arbitrary `C¹` map, and it
need not solve the Floer equation there. If `J` is `C¹`, and compatible with `ω`,
at the points of the segments between `u` and `u'`, then `D_{u'}` is Fredholm exactly when `D_u` is
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_cappedExchange_map`), and
then with the same index
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_cappedExchange_map`). The data
stay fixed. Together with the invariance under the data over a compact set
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_cappedExchange_data`), this lets
the index along the capped family be computed for any convenient data and map over the core.

The proof follows the route of the invariance under the map on spheres with moving input ends
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_movingEnds_map`). The maps
`u_ν = u + c(ν) (u' - u)` of the segment from `u` to `u'`, reparametrized by `c = projIcc 0 1` so
that every member takes its values on the segments, agree with `u` off `K`. A compact subset of
`ℂ ∖ {1}` lies below some height of the input end and of the recentred output end
(`TauCeti.Floer.exists_forall_notMem_of_isCompact_capped`), so beyond that height every member
inherits the Floer equation, the convergence of the loops and the decay of the slice defects of
`u`, and each `D_{u_ν}` has finite-dimensional kernel and closed range, with an essentially bounded
coefficient field. The coefficient fields do not depend on `ν` off `K` and are jointly continuous
in `(ν, z)` over `K`, so the operators `D_{u_ν}` depend continuously on `ν` in the operator norm
(`TauCeti.SymplecticForm.continuous_floerConformalSobolevOperator_add_projIcc_smul_sub`), and along
a continuous family of operators with finite-dimensional kernel and closed range the Fredholm
property and the index are constant (`Continuous.isFredholm_iff_of_preconnectedSpace`,
`Continuous.index_eq_of_preconnectedSpace`).

The target is a symplectic vector space.

## Main results

* `TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_cappedExchange_map`: the
  Fredholm property of the operator along the capped family does not depend on the map over a
  compact subset of `ℂ ∖ {1}`.
* `TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_cappedExchange_map`: nor does
  its index.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm index of `∂s + J ∂t + S(s, t)`, which depends
  only on the asymptotic operators.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold Topology

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

/-- A map `v` that agrees with `u` near every point off a compact subset `K` of the capped surface
`ℂ ∖ {1}` agrees with `u` near every point beyond some height of the input end at `1` and
of the output end recentred at `c`, given in the coordinates of these ends or in their charts. -/
private theorem exists_pos_forall_eventuallyEq_capped {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1}) (c : ℝ) {α : Type*} {u v : ℝ × ℝ → α}
    (hvu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → z ∉ K → v =ᶠ[𝓝 z] u) :
    ∃ R,
      (∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord one z).1 → v =ᶠ[𝓝 z] u) ∧
      (∀ z : ℝ × ℝ, R ≤ (positiveEndCoord inf z).1 → v =ᶠ[𝓝 (z + (c, 0))] u) ∧
      (∀ ζ : ℝ × ℝ, R < ζ.1 → v =ᶠ[𝓝 (positiveEndChart one ζ)] u) ∧
      ∀ ζ : ℝ × ℝ, R < ζ.1 → v =ᶠ[𝓝 (positiveEndChart inf ζ + (c, 0))] u := by
  obtain ⟨R, hR0, hR1, hRinf⟩ := exists_forall_notMem_of_isCompact_capped hK hKU c
  have hone (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hzR : R ≤ (positiveEndCoord one z).1) : v =ᶠ[𝓝 z] u :=
    hvu z (mem_thricePuncturedSphereReal_iff.1 hz).2 (hR1 z hz hzR)
  have hinf (z : ℝ × ℝ) (hzR : R ≤ (positiveEndCoord inf z).1) : v =ᶠ[𝓝 (z + (c, 0))] u :=
    hvu _ (hRinf z hzR).1 (hRinf z hzR).2
  refine ⟨R, hone, hinf, fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · exact hone _ (positiveEndChart_mem_thricePuncturedSphereReal (hR0.trans hζ))
      (by rw [fst_positiveEndCoord_positiveEndChart]; exact hζ.le)
  · exact hinf _ (by rw [fst_positiveEndCoord_positiveEndChart]; exact hζ.le)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A map `v` that agrees with `u` near every point off a compact subset `K` of the capped surface
`ℂ ∖ {1}` inherits, far out on the input end at `1` and on the recentred output end, the Floer
equation, the convergence of the loops and the decay of the slice defects of `u`. So for data that
are `C¹` and compatible with `ω` along `v`, the realization of the linearized Floer operator of the
capped family along `v` has finite-dimensional kernel and closed range, and its coefficient field
on conformal jets is essentially bounded. -/
private theorem finiteDimensional_ker_and_isClosed_range_and_memLp_of_eventuallyEq_capped
    (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    {u v : ℝ × ℝ → V}
    (hvu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → z ∉ K → v =ᶠ[𝓝 z] u)
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, v z))
    (hv : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 v z)
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (v z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1)) :
    FiniteDimensional ℝ (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      v).ker ∧
    IsClosed ((ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      v).range : Set (Lp V 2 (volume.restrict {z | Complex.equivRealProdCLM.symm z ≠ 1}))) ∧
    MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      v) ∞ (volume.restrict {z | Complex.equivRealProdCLM.symm z ≠ 1}) := by
  -- Beyond the height `R`, the two ends avoid `K`, so there `v` agrees with `u` nearby.
  obtain ⟨R, hone, hinf, hchart, hchart_inf⟩ :=
    exists_pos_forall_eventuallyEq_capped hK hKU c hvu
  -- Beyond the height `max R₁ R`, `v` solves the Floer equation of `u`.
  have hvF (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hzR : max R₁ R ≤ (positiveEndCoord one z).1) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        v z : ℝ × ℝ →ₗ[ℝ] V) := by
    have h := hone z hz ((le_max_right _ _).trans hzR)
    rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _ h, h.eq_of_nhds]
    exact hF z hz ((le_max_left _ _).trans hzR)
  have hvF_inf (z : ℝ × ℝ) (hzR : max R₁ R ≤ (positiveEndCoord inf z).1) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (v (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          v (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V) := by
    have h := hinf z ((le_max_right _ _).trans hzR)
    rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _ h, h.eq_of_nhds]
    exact hF_inf z ((le_max_left _ _).trans hzR)
  -- The structures are the end structures beyond the larger height too.
  have hJeq₂ (ζ : ℝ × ℝ) (hζ : max R₁ R ≤ ζ.1) : J (positiveEndChart one ζ) = Je one ζ.2 :=
    hJeq ζ ((le_max_left _ _).trans hζ)
  have hJeq₂_inf (ζ : ℝ × ℝ) (hζ : max R₁ R ≤ ζ.1) :
      J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2 :=
    hJeq_inf ζ ((le_max_left _ _).trans hζ)
  -- Beyond the height `R`, the loops and the slice defects of `v` are those of `u`.
  have hvx : TendstoUniformlyOn (fun s t ↦ v (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1) :=
    hux.congr ((eventually_gt_atTop R).mono fun s hs t _ ↦ ((hchart (s, t) hs).eq_of_nhds).symm)
  have hvx_inf : TendstoUniformlyOn (fun s t ↦ v (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1) :=
    hux_inf.congr ((eventually_gt_atTop R).mono fun s hs t _ ↦
      ((hchart_inf (s, t) hs).eq_of_nhds).symm)
  have hvδ := tendstoUniformlyOn_sliceDefect_comp_of_eventuallyEq
    (contDiff_positiveEndChart one 1).continuous hchart hδ
  have hvδ_inf := tendstoUniformlyOn_sliceDefect_comp_of_eventuallyEq
    (φ := fun ζ ↦ positiveEndChart inf ζ + (c, 0))
    ((contDiff_positiveEndChart inf 1).add contDiff_const).continuous hchart_inf hδ_inf
  exact ⟨ω.finiteDimensional_ker_floerConformalSobolevOperator_cappedExchangePerturbation hH hHs
      hL hc₀ hc₁ hX hx hnd hJe hJex hJeq₂ hJeq₂_inf hJ hv hc hvF hvF_inf hvx hvx_inf hvδ hvδ_inf,
    ω.isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation hH hHs hL hc₀ hc₁
      hX hx hnd hJe hJex hJeq₂ hJeq₂_inf hJ hv hc hvF hvF_inf hvx hvx_inf hvδ hvδ_inf,
    ω.memLp_floerConformalJetCoeff_cappedExchangePerturbation hH hHs hL hc₀ hc₁
      (fun q hq ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q hq t).continuousAt).continuousOn)
      hJe hJeq₂ hJeq₂_inf hJ hv hvF hvF_inf hvx hvx_inf hvδ hvδ_inf⟩

/-- The Fredholm property passes between the operators of the capped family along `u` and along
`u'`, and when it holds they have the same index: along the segment of maps from `u` to `u'` the
operators form a continuous family with finite-dimensional kernels and closed ranges. -/
private theorem isFredholm_iff_and_index_eq_of_cappedExchange_map (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    {u u' : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ∀ y ∈ segment ℝ (u z) (u' z),
      ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    (hu' : ∀ z ∈ K, ContDiffAt ℝ 1 u' z)
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ∀ y ∈ segment ℝ (u z) (u' z),
      ω.Compatible (J z y))
    (hu'u : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → z ∉ K → u' =ᶠ[𝓝 z] u)
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1)) :
    ((ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u').IsFredholm ↔
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).IsFredholm) ∧
    ((ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).IsFredholm →
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u').index =
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).index) := by
  -- Every member `u + c(ν) (u' - u)` of the segment takes its values on the segments between `u`
  -- and `u'` and agrees with `u` off `K`.
  have hseg (ν : ℝ) (z : ℝ × ℝ) := add_projIcc_smul_sub_mem_segment (u z) (u' z) ν
  -- Off `K`, `u'` is `u` nearby, so it is `C¹` on the whole of `ℂ ∖ {1}`.
  have hu'U (z : ℝ × ℝ) (hz : Complex.equivRealProdCLM.symm z ≠ 1) : ContDiffAt ℝ 1 u' z := by
    by_cases hzK : z ∈ K
    exacts [hu' z hzK, (hu z hz).congr_of_eventuallyEq (hu'u z hz hzK)]
  have hfam (ν : ℝ) :=
    finiteDimensional_ker_and_isClosed_range_and_memLp_of_eventuallyEq_capped ω hH hHs hL hc₀ hc₁
      hX hx hnd hJe hJex hJeq hJeq_inf hK hKU
      (u := u) (v := u + (projIcc 0 1 zero_le_one ν : ℝ) • (u' - u))
      (fun z hz hzK ↦ (hu'u z hz hzK).mono fun w hw ↦ by simp [hw])
      (fun z hz ↦ hJ z hz _ (hseg ν z))
      (fun z hz ↦ (hu z hz).add (((hu'U z hz).sub (hu z hz)).const_smul _))
      (fun z hz ↦ hc z hz _ (hseg ν z)) hF hF_inf hux hux_inf hδ hδ_inf
  -- The perturbation is `C²` over `K`, whatever the target point.
  have hK₀ (w : ℂ) (z : ℝ × ℝ) (hz : z ∈ K) (y : V) : ContDiffAt ℝ 2
      (uncurry fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x w)
      (z, y) :=
    contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c (hKU hz) y w
  -- The operators form a continuous family from `u` at `ν = 0` to `u'` at `ν = 1`, with
  -- finite-dimensional kernels and closed ranges.
  have hρ := isWeight_cappedCylindricalWeight
  have hT := ω.continuous_floerConformalSobolevOperator_add_projIcc_smul_sub
    hρ.isOpen.measurableSet hK (fun z hz ↦ hJ z (hKU hz)) (fun z hz y _ ↦ hK₀ 1 z hz y)
    (fun z hz y _ ↦ hK₀ Complex.I z hz y) (fun z hz ↦ hu z (hKU hz)) hu'
    (fun z hz ↦ hρ.continuousOn.continuousAt (hρ.isOpen.mem_nhds (hKU hz)))
    (fun z hz ↦ hρ.pos z (hKU hz)) hu'u fun ν ↦ (hfam ν).2.2
  have hFred := hT.isFredholm_iff_of_preconnectedSpace (fun ν ↦ (hfam ν).1) fun ν ↦ (hfam ν).2.1
  have h0 : u + (projIcc 0 1 zero_le_one (0 : ℝ) : ℝ) • (u' - u) = u := by simp
  have h1 : u + (projIcc 0 1 zero_le_one (1 : ℝ) : ℝ) • (u' - u) = u' := by simp
  refine ⟨by simpa only [h0, h1] using hFred 1 0, fun h ↦ ?_⟩
  have := hT.index_eq_of_preconnectedSpace (fun ν ↦ (hFred ν 0).2 (by rwa [h0])) 1 0
  rwa [h0, h1] at this

/-- **The Fredholm property along the capped exchange family does not depend on the map over the
core.** Let `(J, K_c)` satisfy the hypotheses of the semi-Fredholm theorems of the member
`c ∈ [0, 1]` of the input-exchange family capped at `0` on `ℂ ∖ {1}`
(`finiteDimensional_ker_floerConformalSobolevOperator_cappedExchangePerturbation`) along a map
`u`: beyond a height `R₁` of the input end at `1` and of the output end recentred at `c`, `J` is a
`C¹` family `J_q(t)` compatible along nondegenerate limit orbits `x_q`, and `u` solves the Floer
equation there and converges to the `x_q`. Let `u'` be another map that agrees with `u` near every
point off a compact subset `K` of `ℂ ∖ {1}` and is `C¹` on `K`, and let `J` be `C¹`, and compatible
with `ω`, at the points of the segments between `u` and `u'`. Then the realization
`D_{u'} : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` of the linearized Floer operator along `u'`, for
the cylindrical weight of the capped surface, is Fredholm if and only if that along `u` is. The map
`u'` need not solve the Floer equation over `K`. -/
theorem isFredholm_floerConformalSobolevOperator_iff_of_cappedExchange_map (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    {u u' : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ∀ y ∈ segment ℝ (u z) (u' z),
      ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    (hu' : ∀ z ∈ K, ContDiffAt ℝ 1 u' z)
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ∀ y ∈ segment ℝ (u z) (u' z),
      ω.Compatible (J z y))
    (hu'u : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → z ∉ K → u' =ᶠ[𝓝 z] u)
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u').IsFredholm ↔
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).IsFredholm :=
  (isFredholm_iff_and_index_eq_of_cappedExchange_map ω hH hHs hL hc₀ hc₁ hX hx hnd hJe hJex hJeq
    hJeq_inf hK hKU hJ hu hu' hc hu'u hF hF_inf hux hux_inf hδ hδ_inf).1

/-- **The index along the capped exchange family does not depend on the map over the core.**
Under the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_cappedExchange_map`, if the
realization `D_u : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` of the linearized Floer operator along
`u` is Fredholm, then the realization along `u'`, which is then Fredholm too, has the same
index. -/
theorem index_floerConformalSobolevOperator_eq_of_cappedExchange_map (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    {u u' : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ∀ y ∈ segment ℝ (u z) (u' z),
      ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    (hu' : ∀ z ∈ K, ContDiffAt ℝ 1 u' z)
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ∀ y ∈ segment ℝ (u z) (u' z),
      ω.Compatible (J z y))
    (hu'u : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → z ∉ K → u' =ᶠ[𝓝 z] u)
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    (hFred : (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).IsFredholm) :
    (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u').index =
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).index :=
  (isFredholm_iff_and_index_eq_of_cappedExchange_map ω hH hHs hL hc₀ hc₁ hX hx hnd hJe hJex hJeq
    hJeq_inf hK hKU hJ hu hu' hc hu'u hF hF_inf hux hux_inf hδ hδ_inf).2 hFred

end TauCeti.SymplecticForm
