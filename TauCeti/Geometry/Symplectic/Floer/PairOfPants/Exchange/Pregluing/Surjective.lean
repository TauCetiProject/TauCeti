/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Cokernel
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output

/-!
# The linearized operator along the input-exchange family pre-glued at its output end is onto

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. Far out on the output end, `K_c` is `H_∞(t) dt` in the end chart
`ζ ↦ φ'_∞(ζ) + (c, 0)` recentred at `c`. Let `u` solve the Floer equation of `K_c`, converging
along the recentred output end to an orbit `x_∞`, and let `v` be a Floer cylinder breaking off
there, running from `x_∞` at `s = -∞` to an orbit `y` at `s = +∞`. Gluing the broken configuration
starts from the map `w_R = preglueAffineEnd c 1 ∞ x_∞ u v R` pre-glued at the recentred output end
(`TauCeti.Floer.preglueAffineEnd`): it is `u` up to the height `R - 1` of the recentred end, and
the translate `v(s - 2R, t)` beyond `R + 1`. Its output end is therefore the far end of `v`.

This file proves that the realization `D_{w_R} : W^{1,2}_0(S, V) → L²(S, V)` of the linearized
Floer operator of `K_c` along `w_R`, for the cylindrical weight, is onto for every large gluing
parameter `R`, when `u` and `v` are regular in the sense of injectivity estimates for their
formal adjoints and the orbits at the ends of `w_R` are nondegenerate
(`eventually_surjective_floerConformalSobolevOperator_exchangePerturbation_preglueAffineEnd` in
the namespace `TauCeti.SymplecticForm`).
This is the counterpart for the input-exchange family of the surjectivity along the pre-glued pair
of pants, `TauCeti.SymplecticForm.eventually_surjective_floerConformalSobolevOperator_preglueEnd`.

* **The ends of the pre-glued map.** Near the points beyond the height `0` of an input end,
  `w_R` is `u` for `R > 2` (`TauCeti.Floer.preglueAffineEnd_eventuallyEq_of_ne_inf`); beyond the
  height `R + 1` of the recentred output end it is the translate of `v`
  (`TauCeti.Floer.preglueAffineEnd_positiveEndChart_inf_add_of_add_one_le`). So its loops and
  slice defects on the input ends are those of `u`, and on the recentred output end those of `v`
  at `s - 2R` (`TauCeti.Floer.tendstoUniformlyOn_preglueAffineEnd_positiveEndChart_inf_add` and its
  companions), and it solves the Floer equation of `K_c` far out on every end
  (`isComplexLinearMap_perturbedFDeriv_exchangePerturbation_preglueAffineEnd` in the namespace
  `TauCeti.SymplecticForm`; its recentred output end case is
  `isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_positiveEndChart_inf_add` in the same
  namespace).
* **The cokernel vanishes.** The injectivity estimate of the formal adjoint along `w_R`, uniform in
  `R`
  (`eventually_sum_setIntegral_le_floerLinearizationAdjoint_exchangePerturbation_preglueAffineEnd`
  in the namespace `TauCeti.SymplecticForm`), controls in particular the `L²` norm on a truncation,
  which kills the cokernel
  (`orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot` in the same namespace).
* **The range is closed.** With the ends above, the coefficient field of `D_{w_R}` is essentially
  bounded (`memLp_floerConformalJetCoeff_exchangePerturbation_preglueAffineEnd`) and the range of
  `D_{w_R}` is closed
  (`isClosed_range_floerConformalSobolevOperator_exchangePerturbation_preglueAffineEnd`), both in
  the namespace `TauCeti.SymplecticForm`, by the Fredholm theory of the input-exchange family
  (`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_exchangePerturbation`).

The target is a symplectic vector space. A bound on a right inverse of `D_{w_R}` uniform in `R`,
which the Newton iteration of the gluing theorem needs, is not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants and the family
  behind the commutativity of the product.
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

/-- **The coefficient field along the input-exchange family pre-glued at its output end is
essentially bounded.** Let `H_q` be jointly `C²` period-one Hamiltonians, `0 ≤ c ≤ 1`, and let `J`
be `C¹` on `S × V`, equal beyond the height `R₁` of each input end `q` to the structures
`J_e,q(t)` and beyond the height `R₁` of the output end recentred at `c` to `J_e,∞(t)`, for `C¹`
families `J_e`. Let `u` be `C¹` on `S`, solve the Floer equation of the input-exchange datum
`TauCeti.Floer.exchangePerturbation H c` beyond `R₁` on the input ends, and have loops there
converging uniformly to loops `x_q` with slice defects tending uniformly to zero. Let `v` be a
`C¹` Floer cylinder for `J_e,∞(t)` and `H'_∞(t) dt`, of period one in `t` like the `C¹` loop
`x_∞`, whose loops converge uniformly to `y` as `s → ∞` with slice defects tending to zero, all
loops continuous on `[0, 1]`. Then for `R > 2` the coefficient field of the linearized Floer
operator on conformal jets along `w_R = preglueAffineEnd c 1 ∞ x_∞ u v R` is essentially bounded
on `S`. -/
theorem memLp_floerConformalJetCoeff_exchangePerturbation_preglueAffineEnd (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {x : Puncture → ℝ → V} (hxc : ∀ q, q ≠ inf → ContinuousOn (x q) (Icc 0 1))
    (hx : ContDiff ℝ 1 (x inf)) (hxp : Periodic (x inf) 1) {y : ℝ → V}
    (hy : ContinuousOn y (Icc 0 1)) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, q ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop (Icc 0 1))
    (hδ : ∀ q, q ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je inf p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) v (s, t)) 0 atTop
        (Icc 0 1))
    {R : ℝ} (hR : 2 < R) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueAffineEnd c 1 inf (x inf) u v R)) ∞
        (volume.restrict thricePuncturedSphereReal) := by
  have hHd (q : Puncture) (t : ℝ) : Differentiable ℝ (H q t) :=
    ((hHs q).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  obtain ⟨hFw, hFw_inf⟩ :=
    ω.isComplexLinearMap_perturbedFDeriv_exchangePerturbation_preglueAffineEnd hH hHd hc₀ hc₁
      hJeq_inf hx hxp hu hF hv hvp hvF hR
  have hR₁ {r : ℝ} (hr : max R₁ (R + 2) ≤ r) : R₁ ≤ r := (le_max_left _ _).trans hr
  have h1 {r : ℝ} (hr : max R₁ (R + 2) ≤ r) : 1 < r := by linarith [le_max_right R₁ (R + 2)]
  -- The limit loops of `w_R` are those of `u` on the input ends and `y` on the output end.
  refine ω.memLp_floerConformalJetCoeff_of_recentered hH hHs (abs_le.2 ⟨by linarith, hc₁⟩)
    (x := update x inf y) (fun q ↦ ?_) hJe (R₁ := max R₁ (R + 2))
    (fun q hq ζ hζ ↦ hJeq q hq ζ (hR₁ hζ)) (fun ζ hζ ↦ hJeq_inf ζ (hR₁ hζ))
    (fun _ hq _ _ hz ↦ exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ hq
      (zero_lt_one.trans (h1 hz)))
    (fun _ hz ↦ exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord hc₀ hc₁
      (h1 hz)) (fun z hz ↦ hJ z hz _)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz _ Complex.I)
    (fun z hz ↦ (contDiffOn_preglueAffineEnd_inf (n := 1) one_ne_zero hx hxp hv hvp
      (by linarith) isOpen_thricePuncturedSphereReal hu).contDiffAt
        (isOpen_thricePuncturedSphereReal.mem_nhds hz)) hFw hFw_inf (fun q hq ↦ ?_) ?_
    (fun q hq ↦ tendstoUniformlyOn_sliceDefect_preglueAffineEnd_positiveEndChart_of_ne_inf hc₀ hc₁
      hq _ (hδ q hq) hR)
    (tendstoUniformlyOn_sliceDefect_preglueAffineEnd_positiveEndChart_inf_add hxp hvp _ hδv
      (by linarith))
  · rcases eq_or_ne q inf with rfl | hq
    · rwa [update_self]
    · rw [update_of_ne hq]
      exact hxc q hq
  · rw [update_of_ne hq]
    exact tendstoUniformlyOn_preglueAffineEnd_positiveEndChart_of_ne_inf hc₀ hc₁ hq (hux q hq) hR
  · rw [update_self]
    exact tendstoUniformlyOn_preglueAffineEnd_positiveEndChart_inf_add hxp hvp hvy (by linarith)

/-- **The linearized operator along the input-exchange family pre-glued at its output end has
closed range.** Under the hypotheses of
`memLp_floerConformalJetCoeff_exchangePerturbation_preglueAffineEnd`, let `J` be compatible with
`ω` on `S`, let the loops `x_q` of the input ends be nondegenerate orbits of the end Hamiltonians
`H'_q`, with globally Lipschitz suspended vector fields, and let `x_∞` and `y` be orbits of
`H'_∞`, with `y` nondegenerate. Then for `R > 2` the realization
`D_{w_R} : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operator of the input-exchange datum
along `w_R = preglueAffineEnd c 1 ∞ x_∞ u v R` has closed range. -/
theorem isClosed_range_floerConformalSobolevOperator_exchangePerturbation_preglueAffineEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : Periodic (x inf) 1)
    (hnd : ∀ q, q ≠ inf → IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (y t)) t)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H inf) (hX inf) 0 1) (y 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ω.Compatible (J z y))
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, q ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop (Icc 0 1))
    (hδ : ∀ q, q ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je inf p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) v (s, t)) 0 atTop
        (Icc 0 1))
    {R : ℝ} (hR : 2 < R) :
    IsClosed ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueAffineEnd c 1 inf (x inf) u v R)).range :
        Set (Lp V 2 (volume.restrict thricePuncturedSphereReal))) := by
  have hHd (q : Puncture) (t : ℝ) : Differentiable ℝ (H q t) :=
    ((hHs q).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hx₁ : ContDiff ℝ 1 (x inf) := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 0)
    (contDiff_uncurry_positiveEndHamiltonian ((hHs inf).of_le (by norm_num))) (hx inf)
  obtain ⟨hFw, hFw_inf⟩ :=
    ω.isComplexLinearMap_perturbedFDeriv_exchangePerturbation_preglueAffineEnd hH hHd hc₀ hc₁
      hJeq_inf hx₁ hxp hu hF hv hvp hvF hR
  have hR₁ {r : ℝ} (hr : max R₁ (R + 2) ≤ r) : R₁ ≤ r := (le_max_left _ _).trans hr
  -- The end structures are values of `J` on `S`, hence compatible.
  have hJec (q : Puncture) (t : ℝ) (y : V) : ω.Compatible (Je q t y) := by
    rcases eq_or_ne q inf with rfl | hq
    · have h := hJc _ (positiveEndChart_inf_add_mem_thricePuncturedSphereReal (ζ := (max R₁ 1, t))
        (abs_le.2 ⟨by linarith, hc₁⟩) (le_max_right R₁ 1)) y
      rwa [hJeq_inf (max R₁ 1, t) (le_max_left _ _)] at h
    · have h := hJc _ (positiveEndChart_mem_thricePuncturedSphereReal (q := q)
        (z := (max R₁ 1, t)) (zero_lt_one.trans_le (le_max_right R₁ 1))) y
      rwa [hJeq q hq (max R₁ 1, t) (le_max_left _ _)] at h
  -- The orbits at the ends of `w_R` are those of `u` on the input ends and `y` on the output end.
  have hx' : ∀ q t, HasDerivAt (update x inf y q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (update x inf y q t)) t :=
    (forall_update_iff x fun q xq ↦ ∀ t, HasDerivAt xq
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xq t)) t).2
      ⟨hy, fun q _ ↦ hx q⟩
  have hnd' : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1)
      (update x inf y q 0) :=
    (forall_update_iff x fun q xq ↦ IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (xq 0)).2
      ⟨hndy, hnd⟩
  refine ω.isClosed_range_floerConformalSobolevOperator_exchangePerturbation hH hHs hc₀ hc₁ hX hx'
    hnd' hJe (fun q t ↦ hJec q t _) (R₁ := max R₁ (R + 2)) (fun q hq ζ hζ ↦ hJeq q hq ζ (hR₁ hζ))
    (fun ζ hζ ↦ hJeq_inf ζ (hR₁ hζ)) (fun z hz ↦ hJ z hz _)
    (fun z hz ↦ (contDiffOn_preglueAffineEnd_inf (n := 1) one_ne_zero hx₁ hxp hv hvp
      (by linarith) isOpen_thricePuncturedSphereReal hu).contDiffAt
        (isOpen_thricePuncturedSphereReal.mem_nhds hz)) (fun z hz ↦ hJc z hz _) hFw hFw_inf
    (fun q hq ↦ ?_) ?_
    (fun q hq ↦ tendstoUniformlyOn_sliceDefect_preglueAffineEnd_positiveEndChart_of_ne_inf hc₀ hc₁
      hq _ (hδ q hq) hR)
    (tendstoUniformlyOn_sliceDefect_preglueAffineEnd_positiveEndChart_inf_add hxp hvp _ hδv
      (by linarith))
  · rw [update_of_ne hq]
    exact tendstoUniformlyOn_preglueAffineEnd_positiveEndChart_of_ne_inf hc₀ hc₁ hq (hux q hq) hR
  · rw [update_self]
    exact tendstoUniformlyOn_preglueAffineEnd_positiveEndChart_inf_add hxp hvp hvy (by linarith)

section Surjective

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The linearized operator along the input-exchange family pre-glued at its output end is onto
for long necks.** Let `H_q` be jointly `C⁴` period-one Hamiltonians on the ends of
`S = ℂ ∖ {0, 1}`, whose end Hamiltonians `H'_q` have globally Lipschitz suspended vector fields,
and let `0 ≤ c ≤ 1`. Let `J` be `C³` and compatible with `ω` on `S × F`, equal beyond the height
`R₁` of each input end `q` to the structures `J_e,q(t)`, and beyond the height `2` of the output
end recentred at `c` to `J_e,∞(t)`, for `C²` families `J_e`. Let `u` be `C³` on `S` and solve the
Floer equation of the input-exchange datum `TauCeti.Floer.exchangePerturbation H c` beyond `R₁` on
the input ends and beyond `2` on the recentred output end, with loops converging on the input ends
to nondegenerate orbits `x_q` and slice defects tending to zero, and converging in `C¹` at the
exponential rate `κ` to an orbit `x_∞` along the recentred output end. Let `v` be a `C³` Floer
cylinder for `J_e,∞(t)` and `H'_∞(t) dt`, of period one in `t`, converging in `C¹` at the rate `κ`
to `x_∞` as `s → -∞`, and with loops converging to a nondegenerate orbit `y` as `s → ∞` with slice
defects tending to zero. Suppose that the formal adjoints `D^*_u` and `D^*_v` satisfy the
injectivity estimates of
`eventually_sum_setIntegral_le_floerLinearizationAdjoint_exchangePerturbation_preglueAffineEnd`.
Then for every large gluing parameter `R` the realization `D_{w_R} : W^{1,2}_0(S, F) → L²(S, F)` of
the linearized Floer operator of the input-exchange datum along the map
`w_R = preglueAffineEnd c 1 ∞ x_∞ u v R` pre-glued at the recentred output end is onto. -/
theorem eventually_surjective_floerConformalSobolevOperator_exchangePerturbation_preglueAffineEnd
    (ω : SymplecticForm F) {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → F}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : Periodic (x inf) 1)
    (hnd : ∀ q, q ≠ inf → IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (y t)) t)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H inf) (hX inf) 0 1) (y 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Je : Puncture → ℝ → F → AlmostComplexStructure F} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ω.Compatible (J z y))
    (hJe : ∀ q, ContDiff ℝ 2 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u v : ℝ × ℝ → F} (hu : ContDiffOn ℝ 3 u thricePuncturedSphereReal)
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] F))
    (hF_inf : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, q ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop (Icc 0 1))
    (hδ : ∀ q, q ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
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
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          ((update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) p)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      C₀ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → F →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je inf p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H inf p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueAffineEnd c 1 inf (x inf) u v R)) := by
  have hS := isOpen_thricePuncturedSphereReal
  have hx₃ : ContDiff ℝ 3 (x inf) := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2)
    (contDiff_uncurry_positiveEndHamiltonian ((hHs inf).of_le (by norm_num))) (hx inf)
  have hxc (q : Puncture) : Continuous (x q) :=
    continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt
  have hR₁ {r : ℝ} (hr : max R₁ 3 ≤ r) : R₁ ≤ r := (le_max_left _ _).trans hr
  have h2 {r : ℝ} (hr : max R₁ 3 ≤ r) : 2 < r := by linarith [le_max_right R₁ 3]
  -- The injectivity estimate of the formal adjoint along `w_R`, uniform in `R`.
  have hunif :=
    eventually_sum_setIntegral_le_floerLinearizationAdjoint_exchangePerturbation_preglueAffineEnd ω
      hH (fun q ↦ (hHs q).of_le (by norm_num)) hc₀ hc₁
      (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) (hJe inf) hJeq_inf (hx inf) hxp
      (hu.of_le (by norm_num)) (fun ζ hζ ↦ (hu.contDiffAt (hS.mem_nhds
        (positiveEndChart_inf_add_mem_thricePuncturedSphereReal (abs_le.2 ⟨by linarith, hc₁⟩)
          (by linarith)))).of_le (by norm_num)) hF_inf (hv.of_le (by norm_num)) hvp hvF hκ hux'
      hdux' hvx hdvx hT hC₀ hCv hest hestv
  filter_upwards [hunif, eventually_gt_atTop 2] with R hR hR2
  have hw := contDiffOn_preglueAffineEnd_inf (n := 3) (c := c) one_ne_zero hx₃ hxp hv hvp
    (by linarith) hS hu
  -- The coefficient field of `D_{w_R}` is essentially bounded, so the estimate kills its cokernel.
  have hM := ω.memLp_floerConformalJetCoeff_exchangePerturbation_preglueAffineEnd hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hc₀ hc₁ (x := x) (fun q _ ↦ (hxc q).continuousOn)
    (hx₃.of_le (by norm_num)) hxp hyc.continuousOn (fun z hz y ↦ (hJ z hz y).of_le (by norm_num))
    (fun q ↦ (hJe q).of_le one_le_two) (R₁ := max R₁ 3) (fun q hq ζ hζ ↦ hJeq q hq ζ (hR₁ hζ))
    (fun ζ hζ ↦ hJeq_inf ζ (h2 hζ)) (hu.of_le (by norm_num))
    (fun q hq z hz hzR ↦ hF q hq z hz (hR₁ hzR)) hux hδ (hv.of_le (by norm_num)) hvp hvF hvy hδv
    hR2
  have hperp := ω.orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot
    (fun z hz ↦ hJ z hz _) (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz _ Complex.I)
    (fun z hz ↦ hw.contDiffAt (hS.mem_nhds hz)) hM hT hR
  -- Its range is closed, so it is onto.
  have hcl := ω.isClosed_range_floerConformalSobolevOperator_exchangePerturbation_preglueAffineEnd
    hH (fun q ↦ (hHs q).of_le (by norm_num)) hc₀ hc₁ hX hx hxp hnd hy hndy
    (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJc (fun q ↦ (hJe q).of_le one_le_two)
    (R₁ := max R₁ 3) (fun q hq ζ hζ ↦ hJeq q hq ζ (hR₁ hζ)) (fun ζ hζ ↦ hJeq_inf ζ (h2 hζ))
    (hu.of_le (by norm_num)) (fun q hq z hz hzR ↦ hF q hq z hz (hR₁ hzR)) hux hδ
    (hv.of_le (by norm_num)) hvp hvF hvy hδv hR2
  have := hcl.completeSpace_coe
  exact LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1 hperp)

end Surjective

end SymplecticForm

end TauCeti
