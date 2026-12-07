/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Cokernel
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Sobolev
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing

/-!
# The linearized operator along the capped input-exchange family pre-glued at its output end is onto

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c`,
`0 ≤ c ≤ 1`, on the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), in the real
coordinates `ℝ × ℝ ≃ ℂ`. Its ends are the input end at `1` and the output end of the pair of pants
recentred at `c`, read in the chart `ζ ↦ φ'_∞(ζ) + (c, 0)`. Let `u` solve the Floer equation of
`K_c`, converging along the input end to an orbit `x_1` and along the recentred output end to an
orbit `x_∞`, and let `v` be a Floer cylinder breaking off there, running from `x_∞` at `s = -∞` to
an orbit `y` at `s = +∞`. Gluing the broken configuration starts from the map
`w_R = preglueAffineEnd c 1 ∞ x_∞ u v R` pre-glued at the recentred output end
(`TauCeti.Floer.preglueAffineEnd`): it is `u` up to the height `R - 1` of the recentred end, and the
translate `v(s - 2R, t)` beyond `R + 1`. Its output end is therefore the far end of `v`.

This file proves that the realization `D_{w_R} : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` of the
linearized Floer operator of `K_c` along `w_R`, for the cylindrical weight of the capped surface, is
onto for every large gluing parameter `R`, when `u` and `v` are regular in the sense of injectivity
estimates for their formal adjoints and the orbits at the ends of `w_R` are nondegenerate
(`eventually_surjective_floerConformalSobolevOperator_cappedExchangePerturbation_preglueAffineEnd`
in the namespace `TauCeti.SymplecticForm`). This is the counterpart for the capped family of the
surjectivity along the input-exchange family pre-glued at its output end,
`eventually_surjective_floerConformalSobolevOperator_exchangePerturbation_preglueAffineEnd` in the
namespace `TauCeti.SymplecticForm`.

* **The ends of the pre-glued map.** Near the points beyond the height `0` of the input end at
  `1`, `w_R` is `u` for `R > 2`; beyond the height `R + 1` of the recentred output end it is the
  translate of `v`. So its loops and slice defects on the input end are those of `u`, and on the
  recentred output end those of `v` at `s - 2R`, and it solves the Floer equation of `K_c` far out
  on both ends
  (`isComplexLinearMap_perturbedFDeriv_cappedExchangePerturbation_preglueAffineEnd` in the
  namespace `TauCeti.SymplecticForm`).
* **The cokernel vanishes.** The injectivity estimate of the formal adjoint along `w_R`, uniform in
  `R`, kills the cokernel of `D_{w_R}` for long necks whenever its coefficient field is essentially
  bounded, by the vanishing of the cokernel along the pre-glued capped family in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Cokernel`.
* **The range is closed.** With the ends above, the coefficient field of `D_{w_R}` is essentially
  bounded (`memLp_floerConformalJetCoeff_cappedExchangePerturbation_preglueAffineEnd`) and the
  range of `D_{w_R}` is closed
  (`isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation_preglueAffineEnd`),
  both in the namespace `TauCeti.SymplecticForm`, by the Fredholm theory of the capped family
  (`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_cappedExchangePerturbation`,
  `TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation`).

The target is a symplectic vector space. A bound on a right inverse of `D_{w_R}` uniform in `R`,
which the Newton iteration of the gluing theorem needs, is not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants and on capping its
  inputs.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the linearized operator along a pre-glued curve.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology ENNReal NNReal Manifold

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace SymplecticForm

open Floer

variable [FiniteDimensional ℝ V]

/-- **The coefficient field along the capped input-exchange family pre-glued at its output end is
essentially bounded.** Let `H_q` be jointly `C²` period-one Hamiltonians, `L > 4` and
`0 ≤ c ≤ 1`, and let `J` be `C¹` on the capped surface `ℂ ∖ {1}` times `V`, equal beyond the height
`R₁` of the input end at `1` to the structures `J_e,1(t)` and beyond the height `R₁` of the output
end recentred at `c` to `J_e,∞(t)`, for `C¹` families `J_e`. Let `u` be `C¹` on `ℂ ∖ {1}`, solve
the Floer equation of the capped datum `TauCeti.Floer.cappedExchangePerturbation H L c` beyond `R₁`
on the input end, and have loops there converging uniformly to a loop `x_1` with slice defects
tending uniformly to zero. Let `v` be a `C¹` Floer cylinder for `J_e,∞(t)` and `H'_∞(t) dt`, of
period one in `t` like the `C¹` loop `x_∞`, whose loops converge uniformly to `y` as `s → ∞` with
slice defects tending to zero, all loops continuous on `[0, 1]`. Then for `R > 2` the coefficient
field of the linearized Floer operator on conformal jets along
`w_R = preglueAffineEnd c 1 ∞ x_∞ u v R` is essentially bounded on `ℂ ∖ {1}`. -/
theorem memLp_floerConformalJetCoeff_cappedExchangePerturbation_preglueAffineEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {x : Puncture → ℝ → V} (hxc : ContinuousOn (x one) (Icc 0 1)) (hx : ContDiff ℝ 1 (x inf))
    (hxp : Periodic (x inf) 1) {y : ℝ → V} (hy : ContinuousOn y (Icc 0 1))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je inf p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) v (s, t)) 0 atTop
        (Icc 0 1))
    {R : ℝ} (hR : 2 < R) :
    MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueAffineEnd c 1 inf (x inf) u v R)) ∞
        (volume.restrict {z | Complex.equivRealProdCLM.symm z ≠ 1}) := by
  have hHd (q : Puncture) (t : ℝ) : Differentiable ℝ (H q t) :=
    ((hHs q).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  obtain ⟨hFw, hFw_inf⟩ :=
    ω.isComplexLinearMap_perturbedFDeriv_cappedExchangePerturbation_preglueAffineEnd hH hHd
      (by linarith) hc₀ hc₁ hJeq_inf hx hxp hu hF hv hvp hvF hR
  have hw := contDiffOn_preglueAffineEnd_inf (n := 1) (c := c) one_ne_zero hx hxp hv hvp
    (by linarith) isOpen_cappedDomain hu
  have hR₁ {r : ℝ} (hr : max R₁ (R + 2) ≤ r) : R₁ ≤ r := (le_max_left _ _).trans hr
  -- The limit loops of `w_R` are those of `u` on the input end and `y` on the output end.
  refine ω.memLp_floerConformalJetCoeff_cappedExchangePerturbation hH hHs hL hc₀ hc₁
    (x := update x inf y) (fun q hq ↦ ?_) hJe (R₁ := max R₁ (R + 2))
    (fun ζ hζ ↦ hJeq ζ (hR₁ hζ)) (fun ζ hζ ↦ hJeq_inf ζ (hR₁ hζ))
    (fun z hz ↦ hJ z (mem_cappedDomain.2 hz) _)
    (fun z hz ↦ hw.contDiffAt (isOpen_cappedDomain.mem_nhds (mem_cappedDomain.2 hz))) hFw hFw_inf
    ?_ ?_ (tendstoUniformlyOn_sliceDefect_preglueAffineEnd_positiveEndChart_of_ne_inf hc₀ hc₁
      (by decide) _ hδ hR)
    (tendstoUniformlyOn_sliceDefect_preglueAffineEnd_positiveEndChart_inf_add hxp hvp _ hδv
      (by linarith))
  · match q with
    | zero => exact absurd rfl hq
    | one => rwa [update_of_ne (by decide : Puncture.one ≠ inf)]
    | inf => rwa [update_self]
  · rw [update_of_ne (by decide : Puncture.one ≠ inf)]
    exact tendstoUniformlyOn_preglueAffineEnd_positiveEndChart_of_ne_inf hc₀ hc₁ (by decide) hux hR
  · rw [update_self]
    exact tendstoUniformlyOn_preglueAffineEnd_positiveEndChart_inf_add hxp hvp hvy (by linarith)

omit [FiniteDimensional ℝ V] in
/-- The end structures of the capped surface are values of `J` there, so they are compatible
with `ω` when `J` is. -/
private theorem compatible_capped_endStructure (ω : SymplecticForm V) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJc : ∀ z ∈ cappedDomain, ∀ y, ω.Compatible (J z y))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (q : Puncture) (hq : q ≠ zero) (t : ℝ) (y : V) : ω.Compatible (Je q t y) := by
  match q with
  | zero => exact absurd rfl hq
  | one =>
    have h := hJc _ (thricePuncturedSphereReal_subset_cappedDomain
      (positiveEndChart_mem_thricePuncturedSphereReal (q := one) (z := (max R₁ 1, t))
        (zero_lt_one.trans_le (le_max_right R₁ 1)))) y
    rwa [hJeq (max R₁ 1, t) (le_max_left _ _)] at h
  | inf =>
    have h := hJc _ (mem_cappedDomain.2 (equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one
      (ζ := (max R₁ 1, t)) hc₀ hc₁ (zero_lt_one.trans_le (le_max_right R₁ 1)))) y
    rwa [hJeq_inf (max R₁ 1, t) (le_max_left _ _)] at h

/-- **The linearized operator along the capped input-exchange family pre-glued at its output end
has closed range.** Under the hypotheses of
`memLp_floerConformalJetCoeff_cappedExchangePerturbation_preglueAffineEnd`, let `J` be compatible
with `ω` on the capped surface, let the loop `x_1` of the input end be a nondegenerate orbit of the
end Hamiltonian `H'_1`, and let `x_∞` and `y` be orbits of `H'_∞`, with `y` nondegenerate, the end
Hamiltonians having globally Lipschitz suspended vector fields. Then for `R > 2` the realization
`D_{w_R} : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` of the linearized Floer operator of the capped
datum along `w_R = preglueAffineEnd c 1 ∞ x_∞ u v R` has closed range. -/
theorem isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation_preglueAffineEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : Periodic (x inf) 1)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H one) (hX one (by decide)) 0 1)
      (x one 0))
    {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (y t)) t)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H inf) (hX inf (by decide)) 0 1)
      (y 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJc : ∀ z ∈ cappedDomain, ∀ y, ω.Compatible (J z y))
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je inf p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) v (s, t)) 0 atTop
        (Icc 0 1))
    {R : ℝ} (hR : 2 < R) :
    IsClosed ((ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueAffineEnd c 1 inf (x inf) u v R)).range :
        Set (Lp V 2 (volume.restrict {z | Complex.equivRealProdCLM.symm z ≠ 1}))) := by
  have hHd (q : Puncture) (t : ℝ) : Differentiable ℝ (H q t) :=
    ((hHs q).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hx₁ : ContDiff ℝ 1 (x inf) := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 0)
    (contDiff_uncurry_positiveEndHamiltonian ((hHs inf).of_le (by norm_num)))
    (hx inf (by decide))
  obtain ⟨hFw, hFw_inf⟩ :=
    ω.isComplexLinearMap_perturbedFDeriv_cappedExchangePerturbation_preglueAffineEnd hH hHd
      (by linarith) hc₀ hc₁ hJeq_inf hx₁ hxp hu hF hv hvp hvF hR
  have hw := contDiffOn_preglueAffineEnd_inf (n := 1) (c := c) one_ne_zero hx₁ hxp hv hvp
    (by linarith) isOpen_cappedDomain hu
  have hR₁ {r : ℝ} (hr : max R₁ (R + 2) ≤ r) : R₁ ≤ r := (le_max_left _ _).trans hr
  -- The orbits at the ends of `w_R` are those of `u` on the input end and `y` on the output end.
  have hx' : ∀ q, q ≠ zero → ∀ t, HasDerivAt (update x inf y q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (update x inf y q t)) t := by
    intro q hq
    rcases eq_or_ne q inf with rfl | hqi
    · simpa only [update_self] using hy
    · simpa only [update_of_ne hqi] using hx q hq
  have hnd' : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1)
      (update x inf y q 0) := by
    intro q hq
    match q with
    | zero => exact absurd rfl hq
    | one => rwa [update_of_ne (by decide : Puncture.one ≠ inf)]
    | inf => rwa [update_self]
  refine ω.isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation hH hHs hL hc₀
    hc₁ hX hx' hnd' hJe
    (fun q hq t ↦ ω.compatible_capped_endStructure hc₀ hc₁ hJc hJeq hJeq_inf q hq t _)
    (R₁ := max R₁ (R + 2))
    (fun ζ hζ ↦ hJeq ζ (hR₁ hζ)) (fun ζ hζ ↦ hJeq_inf ζ (hR₁ hζ))
    (fun z hz ↦ hJ z (mem_cappedDomain.2 hz) _)
    (fun z hz ↦ hw.contDiffAt (isOpen_cappedDomain.mem_nhds (mem_cappedDomain.2 hz)))
    (fun z hz ↦ hJc z (mem_cappedDomain.2 hz) _) hFw hFw_inf ?_ ?_
    (tendstoUniformlyOn_sliceDefect_preglueAffineEnd_positiveEndChart_of_ne_inf hc₀ hc₁
      (by decide) _ hδ hR)
    (tendstoUniformlyOn_sliceDefect_preglueAffineEnd_positiveEndChart_inf_add hxp hvp _ hδv
      (by linarith))
  · rw [update_of_ne (by decide : Puncture.one ≠ inf)]
    exact tendstoUniformlyOn_preglueAffineEnd_positiveEndChart_of_ne_inf hc₀ hc₁ (by decide) hux hR
  · rw [update_self]
    exact tendstoUniformlyOn_preglueAffineEnd_positiveEndChart_inf_add hxp hvp hvy (by linarith)

section Surjective

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The linearized operator along the capped input-exchange family pre-glued at its output end
is onto for long necks.** Let `H_q` be jointly `C⁴` period-one Hamiltonians, whose end Hamiltonians
`H'_q` have globally Lipschitz suspended vector fields, and let `L > 4` and `0 ≤ c ≤ 1`. Let `J` be
`C³` and compatible with `ω` on the capped surface `ℂ ∖ {1}` times `F`, equal beyond the height
`R₁` of the input end at `1` to the structures `J_e,1(t)`, and beyond the height `2` of the output
end recentred at `c` to `J_e,∞(t)`, for `C²` families `J_e`. Let `u` be `C³` on `ℂ ∖ {1}` and solve
the Floer equation of the capped input-exchange datum `TauCeti.Floer.cappedExchangePerturbation H L
c` beyond `R₁` on the input end and beyond `2` on the recentred output end, with loops converging on
the input end to a nondegenerate orbit `x_1` and slice defects tending to zero, and converging in
`C¹` at the exponential rate `κ` to an orbit `x_∞` along the recentred output end. Let `v` be a `C³`
Floer cylinder for `J_e,∞(t)` and `H'_∞(t) dt`, of period one in `t`, converging in `C¹` at the rate
`κ` to `x_∞` as `s → -∞`, and with loops converging to a nondegenerate orbit `y` as `s → ∞` with
slice defects tending to zero. Suppose that the formal adjoints `D^*_u` and `D^*_v` satisfy the
injectivity estimates under which the cokernel along the pre-glued capped family vanishes, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Cokernel`. Then for every
large gluing parameter `R` the realization `D_{w_R} : W^{1,2}_0(ℂ ∖ {1}, F) → L²(ℂ ∖ {1}, F)` of
the linearized Floer operator of the capped datum along the map
`w_R = preglueAffineEnd c 1 ∞ x_∞ u v R` pre-glued at the recentred output end is onto. -/
theorem
eventually_surjective_floerConformalSobolevOperator_cappedExchangePerturbation_preglueAffineEnd
    (ω : SymplecticForm F) {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → F}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : Periodic (x inf) 1)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H one) (hX one (by decide)) 0 1)
      (x one 0))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (y t)) t)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H inf) (hX inf (by decide)) 0 1)
      (y 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Je : Puncture → ℝ → F → AlmostComplexStructure F} {R₁ : ℝ}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJc : ∀ z ∈ cappedDomain, ∀ y, ω.Compatible (J z y))
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 2 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u v : ℝ × ℝ → F} (hu : ContDiffOn ℝ 3 u cappedDomain)
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] F))
    (hF_inf : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] F))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je inf p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) v (s, t)) 0 atTop
        (Icc 0 1))
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x inf t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x inf t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x inf t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x inf t))‖ ≤
          C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → F →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ cappedDomain →
      (∑ e, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (cappedEndChart c e)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in cappedCore c T, sobolevDensity η z ≤
      C₀ * ∫ z, (cappedCylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → F →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je inf p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H inf p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, Surjective (ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueAffineEnd c 1 inf (x inf) u v R)) := by
  have hx₃ : ContDiff ℝ 3 (x inf) := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2)
    (contDiff_uncurry_positiveEndHamiltonian ((hHs inf).of_le (by norm_num)))
    (hx inf (by decide))
  have hxc : Continuous (x one) :=
    continuous_iff_continuousAt.2 fun t ↦ (hx one (by decide) t).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt
  have hR₁ {r : ℝ} (hr : max R₁ 3 ≤ r) : R₁ ≤ r := (le_max_left _ _).trans hr
  have h2 {r : ℝ} (hr : max R₁ 3 ≤ r) : 2 < r := by linarith [le_max_right R₁ 3]
  -- The cokernel of `D_{w_R}` vanishes for long necks wherever its coefficient field is bounded.
  -- The name of the cokernel theorem fills a whole line.
  have hcok := (
eventually_orthogonal_range_floerConformalSobolevOperator_preglueAffineEnd_eq_bot_of_cappedExchange
      ω hH hHs hL hc₀ hc₁ hJ (hJe inf (by decide)) hJeq_inf (hx inf (by decide)) hxp hu hF_inf hv
      hvp hvF hκ hux' hdux' hvx hdvx hT hC₀ hCv hest hestv)
  filter_upwards [hcok, eventually_gt_atTop 2] with R hR hR2
  -- The coefficient field of `D_{w_R}` is essentially bounded, so its cokernel vanishes.
  have hM := ω.memLp_floerConformalJetCoeff_cappedExchangePerturbation_preglueAffineEnd hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hL hc₀ hc₁ (x := x) hxc.continuousOn
    (hx₃.of_le (by norm_num)) hxp hyc.continuousOn (fun z hz y ↦ (hJ z hz y).of_le (by norm_num))
    (fun q hq ↦ (hJe q hq).of_le one_le_two) (R₁ := max R₁ 3) (fun ζ hζ ↦ hJeq ζ (hR₁ hζ))
    (fun ζ hζ ↦ hJeq_inf ζ (h2 hζ)) (hu.of_le (by norm_num))
    (fun z hz hzR ↦ hF z hz (hR₁ hzR)) hux hδ (hv.of_le (by norm_num)) hvp hvF hvy hδv hR2
  have hperp := hR hM
  -- Its range is closed, so it is onto.
  have hcl :=
    ω.isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation_preglueAffineEnd hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hL hc₀ hc₁ hX hx hxp hnd hy hndy
      (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJc (fun q hq ↦ (hJe q hq).of_le one_le_two)
      (R₁ := max R₁ 3) (fun ζ hζ ↦ hJeq ζ (hR₁ hζ)) (fun ζ hζ ↦ hJeq_inf ζ (h2 hζ))
      (hu.of_le (by norm_num)) (fun z hz hzR ↦ hF z hz (hR₁ hzR)) hux hδ (hv.of_le (by norm_num))
      hvp hvF hvy hδv hR2
  have := hcl.completeSpace_coe
  exact LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1 hperp)

end Surjective

end SymplecticForm

end TauCeti
