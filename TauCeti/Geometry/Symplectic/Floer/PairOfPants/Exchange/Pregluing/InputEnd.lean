/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Cokernel
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output

/-!
# The input-exchange family pre-glued at an input end

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. The one-dimensional moduli spaces of the family break off Floer cylinders
at all three ends. At the output end, recentred at `c`, the linearized operator along the pre-glued
map is onto for long necks
(`eventually_surjective_floerConformalSobolevOperator_exchangePerturbation_preglueAffineEnd` in the
namespace `TauCeti.SymplecticForm`). This file treats the two input ends.

Let `q ≠ ∞` be an input end. Far out on it, beyond the height `0`, every member of the family is
the pair-of-pants datum, in the positive end chart `φ'_q` of the pair of pants
(`TauCeti.Floer.exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord`). Let `u` solve
the Floer equation of `K_c`, converging along the end `q` to an orbit `x`, and let `v` be a Floer
cylinder breaking off there.
Gluing the broken configuration starts from the map `w_R = preglueEnd q x u v R` pre-glued at the
end `q` (`TauCeti.Floer.preglueEnd`), which is `u` up to the height `R - 1` of the end and the
translate `v(s - 2R, t)` beyond `R + 1`.

The energy of a covector field `η` is measured as in the semi-Fredholm estimate of the adjoint
along the input-exchange family: on each input end `p` the `W^{1,2}` energy beyond a height `T` of
`η` read in the positive end chart `φ'_p` (`TauCeti.Floer.covectorPullback`), on the output end
that of `η` read in the shifted recentred chart `ψ(ζ) = φ'_∞(ζ + 1) + (c, 0)`, and on the
truncation `S_T` the `W^{1,2}` energy of `η`. These charts reach out along their ends
(`TauCeti.Floer.contDiff_and_le_fst_positiveEndCoord_update`), and the chart of the
glued end `q` is `φ'_q`, so the estimate and the vanishing of the cokernel along the pre-glued
pair of pants apply with this energy
(`eventually_sum_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates`
and `eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot` in the namespace
`TauCeti.SymplecticForm`).

* **The adjoint estimate.** If `u` and `v` are regular in the sense of injectivity estimates for
  their formal adjoints, with constants `C₀` and `Cv`, then for every large gluing parameter `R`
  the formal adjoint along `w_R` satisfies the injectivity estimate with the constant
  `8 (C₀ + 320 π² Cv)`, which does not depend on `R`
  (`eventually_sum_setIntegral_le_floerLinearizationAdjoint_exchangePerturbation_preglueEnd` in the
  namespace `TauCeti.SymplecticForm`).
* **The cokernel vanishes.** Consequently, for every large `R` at which the coefficient field of
  the realization `D_{w_R} : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operator of `K_c`
  along `w_R` is essentially bounded, the orthogonal complement of its range is zero, by
`eventually_orthogonal_range_floerConformalSobolevOperator_exchangePerturbation_preglueEnd_eq_bot`
  in the same namespace: the range of `D_{w_R}` is dense, and `D_{w_R}` is onto whenever its
  range is closed.
* **The ends of the pre-glued map.** On the other input end `w_R` is `u` beyond the height `0`
  (`TauCeti.Floer.preglueEnd_eventuallyEq_of_ne`), and on the output end recentred at `c` it is
  `u` beyond the height `1` (`TauCeti.Floer.preglueEnd_eventuallyEq_add_of_ne_inf`), so its loops
  and slice defects there are those of `u`
  (`TauCeti.Floer.tendstoUniformlyOn_preglueEnd_positiveEndChart_inf_add` and its companion for
  slice defects). Beyond the height `R + 1` of the end `q` it is the translate of `v`. So it solves
  the Floer equation of `K_c` far out on every end
  (`isComplexLinearMap_perturbedFDeriv_exchangePerturbation_preglueEnd` in the namespace
  `TauCeti.SymplecticForm`), and its end orbits are those of `u` on the other two ends and the
  orbit `y` at the far end of `v` on the end `q`.
* **The range is closed.** Hence the coefficient field of `D_{w_R}` is essentially bounded
  (`memLp_floerConformalJetCoeff_exchangePerturbation_preglueEnd`), and when these end orbits are
  nondegenerate the range of `D_{w_R}` is closed
  (`isClosed_range_floerConformalSobolevOperator_exchangePerturbation_preglueEnd`), both in the
  namespace `TauCeti.SymplecticForm`, by the Fredholm theory of the input-exchange family
  (`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_exchangePerturbation`).
* **The operator is onto.** With the vanishing cokernel, `D_{w_R}` is onto for every large `R`
  (`eventually_surjective_floerConformalSobolevOperator_exchangePerturbation_preglueEnd` in the
  namespace `TauCeti.SymplecticForm`). This is the input-end counterpart of the surjectivity at the
  recentred output end,
  `eventually_surjective_floerConformalSobolevOperator_exchangePerturbation_preglueAffineEnd`.

Beyond the height `0` of the end `q` the members of the family are the pair-of-pants datum, and the
linear and nonlinear gluing theorems at an end of the pair of pants hold for any Floer data on `S`
that are the pair-of-pants data far out on that end. So they apply to the members of the family,
in the namespace `TauCeti.SymplecticForm`:

* **Uniformly bounded right inverses.** If `D_u` and the linearized operator `D_v` of the end datum
  along `v` have bounded right inverses on `W^{1,2}`, then for every large `R` so does `D_{w_R}`,
  with a bound independent of `R`
  (`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_exchange`),
  and the same holds on `W^{1,p}` for `2 ≤ p < ∞`
  (`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_exchange`).
* **The index is additive.** If `D_u` and `D_v` are Fredholm, then for every large `R` so is
  `D_{w_R}`, and `ind D_{w_R} = ind D_u + ind D_v`
  (`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_exchange`); for
  right-invertible `D_u` and `D_v` with finite-dimensional kernels,
  `dim ker D_{w_R} = dim ker D_u + dim ker D_v`, by
`eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueEnd_of_exchange`.
* **Gluing from regular pieces.** If `u` and `v` are regular, their linearized operators on
  `W^{1,p}`, `2 < p < ∞`, having bounded right inverses, then for every large `R` a classical
  solution of the Floer equation of `K_c` lies within `C' e^{-κ R}` of `w_R` at every point
  (`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_exchange_of_regular`). These are
  the glued configurations at the boundary of the one-dimensional moduli spaces of the family where
  a Floer cylinder breaks off an input end.

The target is a symplectic vector space.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and the
  family behind the commutativity of the product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold Topology

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c R : ℝ} {q : Puncture}
  {u v : ℝ × ℝ → V}

/-- **On the recentred output end the map pre-glued at an input end is `u`.** For an input end
`q ≠ ∞`, `|c| ≤ 1` and `R > 1`, near every point `z + (c, 0)` with `z` beyond the height `1` of the
output end, the map `preglueEnd q x u v R` is `u`: such a point lies beyond the height `0` of the
output end, away from the end `q`. -/
theorem preglueEnd_eventuallyEq_add_of_ne_inf {x : ℝ → V} (hq : q ≠ inf) (hc : |c| ≤ 1)
    {z : ℝ × ℝ} (hz : 1 < (positiveEndCoord inf z).1) (hR : 1 < R) :
    preglueEnd q x u v R =ᶠ[𝓝 (z + (c, 0))] u := by
  obtain ⟨hS, hpos⟩ := mem_thricePuncturedSphereReal_and_pos_of_one_lt hc (z := z + (c, 0))
    (by rwa [add_sub_cancel_right])
  exact preglueEnd_eventuallyEq_of_ne hq.symm hS hpos hR

/-- **The output-end loops of the map pre-glued at an input end.** If the loops of `u` read in the
output end chart recentred at `c`, `ζ ↦ φ'_∞(ζ) + (c, 0)`, converge uniformly to `x'`, then so do
those of `preglueEnd q x u v R`, for an input end `q ≠ ∞`, `|c| ≤ 1` and `R > 1`. -/
theorem tendstoUniformlyOn_preglueEnd_positiveEndChart_inf_add {x : ℝ → V} (hq : q ≠ inf)
    (hc : |c| ≤ 1) {x' : ℝ → V}
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) x' atTop
      (Icc 0 1)) (hR : 1 < R) :
    TendstoUniformlyOn (fun s t ↦ preglueEnd q x u v R (positiveEndChart inf (s, t) + (c, 0))) x'
      atTop (Icc 0 1) := by
  refine hux.congr ?_
  filter_upwards [eventually_gt_atTop 1] with s hs t _
  exact ((preglueEnd_eventuallyEq_add_of_ne_inf (x := x) (v := v) hq hc
    (by rwa [fst_positiveEndCoord_positiveEndChart]) hR).eq_of_nhds).symm

/-- **The output-end slice defects of the map pre-glued at an input end.** If the slice defects of
`u` read in the output end chart recentred at `c` tend uniformly to zero, then so do those of
`preglueEnd q x u v R`, for an input end `q ≠ ∞`, `|c| ≤ 1` and `R > 1`. -/
theorem tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart_inf_add {x : ℝ → V}
    (hq : q ≠ inf) (hc : |c| ≤ 1) (X : ℝ → V → V)
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect X
      (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1)) (hR : 1 < R) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect X
      (fun ζ ↦ preglueEnd q x u v R (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop
      (Icc 0 1) :=
  tendstoUniformlyOn_sliceDefect_comp_of_eventuallyEq (a := 1)
    (φ := fun ζ ↦ positiveEndChart inf ζ + (c, 0))
    ((contDiff_positiveEndChart inf 0).continuous.add continuous_const)
    (fun _ hζ ↦ preglueEnd_eventuallyEq_add_of_ne_inf hq hc
      (by rwa [fst_positiveEndCoord_positiveEndChart]) hR) hδ

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {c : ℝ} {q : Puncture}

section Adjoint

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Beyond the height `max R₁ 1` of an input end `q`, where the input-exchange datum is the
pair-of-pants datum, a solution of the Floer equation of the input-exchange datum beyond `R₁` solves
that of the pair-of-pants datum. -/
private theorem isComplexLinearMap_perturbedFDeriv_pairOfPantsPerturbation (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hq : q ≠ inf)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ} {u : ℝ × ℝ → V}
    (hF : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (ζ : ℝ × ℝ) (hζ : max R₁ 1 ≤ ζ.1) : IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨hKs, hKt⟩ := exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord (H := H)
    hc₀ hc₁ hq (z := positiveEndChart q ζ) (by
      rw [fst_positiveEndCoord_positiveEndChart]
      exact zero_lt_one.trans_le ((le_max_right _ _).trans hζ))
  rw [← ω.perturbedFDeriv_congr
    (Ks := fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
    (Kt := fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
    u hKs hKt]
  exact hF ζ ((le_max_left _ _).trans hζ)

/-- **The estimate of the formal adjoint along the input-exchange family pre-glued at an input
end.** For `0 ≤ c ≤ 1`, an input end `q ≠ ∞` and one-periodic jointly `C²` Hamiltonians `H`, let
`J(z, y)` be structures, `C¹` on `S × V`, which beyond the height `R₁` of the end `q` are a `C²`
family of structures `J_q(t)`. Let `x` be a one-periodic orbit of the positive end Hamiltonian
`H'_q`. Let `u` be a map that is `C¹` on `S`, `C²` and a solution of the Floer equation of the
input-exchange datum `TauCeti.Floer.exchangePerturbation H c` beyond `R₁` on the end `q`, and let
`v` be a `C²` Floer cylinder for `J_q(t)` and `H'_q(t) dt`, of period one in `t`. Suppose that
`u ∘ φ'_q` converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as
`s → -∞`, and that

* `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²`
  covector field `η` with compact support in `S`, where `E_u(η)` is the energy of `η` read beyond
  the height `T ≥ 0` in the positive end charts `φ'_p` of the input ends and in the shifted
  recentred chart `ψ(ζ) = φ'_∞(ζ + 1) + (c, 0)` of the output end, as the `(0, 1)`-forms
  `η (φ ·) ∘ (a' + b' J)`, plus the energy of `η` on the truncation `S_T`, and `ρ` is the
  cylindrical weight;
* `D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²` covector
  fields of period one in `t` vanishing outside a strip.

Then for every large gluing parameter `R`, the formal adjoint `D^*_{w_R}` of the linearized Floer
operator of the input-exchange datum along the map `w_R = preglueEnd q x u v R` pre-glued at the
end `q` satisfies the injectivity estimate

`E_{w_R}(η) ≤ 8 (C₀ + 320 π² Cv) ∫ ρ⁻¹ ‖D^*_{w_R} η‖²`

for every `C²` covector field `η` with compact support in `S`. The constant does not depend
on `R`. -/
theorem eventually_sum_setIntegral_le_floerLinearizationAdjoint_exchangePerturbation_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hq : q ≠ inf)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu₂ : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart q ζ))
    (hF : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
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
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H q p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          ((update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) p)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R) η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      8 * (C₀ + 320 * Real.pi ^ 2 * Cv) * ∫ z, (cylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd q x u v R) η z‖ ^ 2 := by
  -- Beyond the height `max R₁ 1` of the end `q`, the family is the pair-of-pants datum.
  have hR₁ (ζ : ℝ × ℝ) (hζ : max R₁ 1 ≤ ζ.1) : R₁ ≤ ζ.1 := (le_max_left _ _).trans hζ
  have hK (z : ℝ × ℝ) (hz : max R₁ 1 ≤ (positiveEndCoord q z).1) :=
    exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord (H := H) hc₀ hc₁ hq
      (zero_lt_one.trans_le ((le_max_right _ _).trans hz))
  -- The energy is read in the positive end chart of the glued end `q`.
  exact
    eventually_sum_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates
      ω hH hHs q (fun p ↦ (contDiff_and_le_fst_positiveEndCoord_update hc₀ hc₁ p).1)
      (fun p ↦ (contDiff_and_le_fst_positiveEndCoord_update hc₀ hc₁ p).2) (update_of_ne hq _ _)
      (R₁ := max R₁ 1) hJ hJe (fun ζ hζ ↦ hJeq ζ (hR₁ ζ hζ))
      (fun z hz y ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz y 1)
      (fun z hz y ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz y Complex.I)
      (fun z _ hz ↦ hK z hz) hx hxp hu (fun ζ hζ ↦ hu₂ ζ (hR₁ ζ hζ))
      (isComplexLinearMap_perturbedFDeriv_pairOfPantsPerturbation ω hc₀ hc₁ hq hF) hv hvp hvF hκ
      hux hdux hvx hdvx hT hC₀ hCv hest hestv

end Adjoint

section ClosedRange

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The map pre-glued at an input end of the input-exchange family solves the Floer equation far
out on every end.** Let `H` be period-one Hamiltonians differentiable in the target point,
`0 ≤ c ≤ 1`, and `q ≠ ∞` an input end on which the structure is `J_q(t)` beyond the height `R₁`.
Let `u` be `C¹` on `S` and solve the Floer equation of the input-exchange datum
`TauCeti.Floer.exchangePerturbation H c` beyond the height `R₁` on the input ends and on the output
end recentred at `c`, and let `v` be a `C¹` Floer cylinder for `J_q(t)` and `H'_q(t) dt`, of period
one in `t` like the `C¹` loop `x`. Then for `R > 1` the map `w_R = preglueEnd q x u v R` solves it
beyond the height `max (R₁ + 2) (R + 2)` on the input ends, where it is the translate of `v` on the
end `q` and `u` on the other one, and on the recentred output end, where it is `u`. -/
theorem isComplexLinearMap_perturbedFDeriv_exchangePerturbation_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHd : ∀ q t, Differentiable ℝ (H q t)) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hq : q ≠ inf)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ p, p ≠ inf → p ≠ q → ∀ z ∈ thricePuncturedSphereReal,
      R₁ ≤ (positiveEndCoord p z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {R : ℝ} (hR : 1 < R) :
    (∀ p, p ≠ inf → ∀ z ∈ thricePuncturedSphereReal,
      max (R₁ + 2) (R + 2) ≤ (positiveEndCoord p z).1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J z (preglueEnd q x u v R z)) (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueEnd q x u v R) z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∀ z : ℝ × ℝ, max (R₁ + 2) (R + 2) ≤ (positiveEndCoord inf z).1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J (z + (c, 0)) (preglueEnd q x u v R (z + (c, 0)))) (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueEnd q x u v R) (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V) := by
  have hc : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hM₁ := le_max_left (R₁ + 2) (R + 2)
  have hM₂ := le_max_right (R₁ + 2) (R + 2)
  -- Beyond the height `max (R₁ + 2) (R + 2)` of every end other than `q`, `u` solves the Floer
  -- equation: on the output end, such a point is the recentred image of a point beyond `R₁`.
  have hF' : ∀ p ≠ q, ∀ z ∈ thricePuncturedSphereReal,
      max (R₁ + 2) (R + 2) ≤ (positiveEndCoord p z).1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z : ℝ × ℝ →ₗ[ℝ] V) := by
    intro p hpq z hz hzR
    rcases eq_or_ne p inf with rfl | hp
    · have hT : max R₁ 0 + 1 < (positiveEndCoord inf z).1 := by
        rcases le_total R₁ 0 with h | h
        · rw [max_eq_right h]
          linarith
        · rw [max_eq_left h]
          linarith
      have hz' : z - (c, 0) - (-c, 0) = z := by ext <;> simp
      have h := lt_fst_positiveEndCoord_inf_of_add_one_lt (c := -c) (by rwa [abs_neg])
        (le_max_right R₁ 0) (z := z - (c, 0)) (by rwa [hz'])
      have hFz := hF_inf (z - (c, 0)) ((le_max_left _ _).trans h.le)
      rwa [sub_add_cancel] at hFz
    · exact hF p hp hpq z hz (by linarith)
  refine ⟨fun p hp z hz hzR ↦ ?_, fun z hzR ↦ ?_⟩
  · rcases eq_or_ne p q with rfl | hpq
    · -- On the glued end, beyond the height `R + 2`, `w_R` is the translate of `v`.
      exact ω.isComplexLinearMap_perturbedFDeriv_preglueEnd hH hHd (R₁ := max (R₁ + 2) (R + 2))
        (fun ζ hζ ↦ hJeq ζ (by linarith))
        (fun _ _ hz' ↦ exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ hp
          (by linarith)) hx hxp hu hF' hv hvp hvF hR p hz (max_le hzR (hM₂.trans hzR))
    · -- On the other input end, `w_R` agrees with `u` near `z`.
      have heq := preglueEnd_eventuallyEq_of_ne (x := x) (u := u) (v := v) hpq hz (by linarith) hR
      rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _ heq, heq.eq_of_nhds]
      exact hF p hp hpq z hz (by linarith)
  · -- On the recentred output end, `w_R` agrees with `u` near `z + (c, 0)`.
    have heq := preglueEnd_eventuallyEq_add_of_ne_inf (x := x) (u := u) (v := v) hq hc
      (z := z) (by linarith) hR
    rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _ heq, heq.eq_of_nhds]
    exact hF_inf z (by linarith)

/-- **The coefficient field along the input-exchange family pre-glued at an input end is
essentially bounded.** Let `H_q` be jointly `C²` period-one Hamiltonians, `0 ≤ c ≤ 1` and `q ≠ ∞`
an input end, and let `J` be `C¹` on `S × V`, equal beyond the height `R₁` of each input end `p` to
the structures `J_e,p(t)` and beyond the height `R₁` of the output end recentred at `c` to
`J_e,∞(t)`, for `C¹` families `J_e`. Let `u` be `C¹` on `S` and solve the Floer equation of the
input-exchange datum `TauCeti.Floer.exchangePerturbation H c` beyond `R₁` on the input ends and on
the recentred output end, with loops converging uniformly on the other input end and on the
recentred output end to loops `x_p` and slice defects tending uniformly to zero there. Let `v` be a
`C¹` Floer cylinder for `J_e,q(t)` and `H'_q(t) dt`, of period one in `t` like the `C¹` loop `x_q`,
whose loops converge uniformly to `y` as `s → ∞` with slice defects tending to zero, all loops
continuous on `[0, 1]`. Then for `R > 1` the coefficient field of the linearized Floer operator on
conformal jets along `w_R = preglueEnd q x_q u v R` is essentially bounded on `S`. -/
theorem memLp_floerConformalJetCoeff_exchangePerturbation_preglueEnd (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hq : q ≠ inf)
    {x : Puncture → ℝ → V} (hxc : ∀ p ≠ q, ContinuousOn (x p) (Icc 0 1))
    (hx : ContDiff ℝ 1 (x q)) (hxp : Periodic (x q) 1) {y : ℝ → V}
    (hy : ContinuousOn y (Icc 0 1)) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ∀ p, ContDiff ℝ 1 fun p' : ℝ × V ↦ (Je p p'.1 p'.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ p, p ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart p ζ) = Je p ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ p, p ≠ inf → p ≠ q → ∀ z ∈ thricePuncturedSphereReal,
      R₁ ≤ (positiveEndCoord p z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ p, p ≠ inf → p ≠ q →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart p (s, t))) (x p) atTop (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : ∀ p, p ≠ inf → p ≠ q → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H p t)) (u ∘ positiveEndChart p)
        (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) v (s, t)) 0 atTop
        (Icc 0 1))
    {R : ℝ} (hR : 1 < R) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueEnd q (x q) u v R)) ∞ (volume.restrict thricePuncturedSphereReal) := by
  have hHd (p : Puncture) (t : ℝ) : Differentiable ℝ (H p t) :=
    ((hHs p).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hc : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  obtain ⟨hFw, hFw_inf⟩ := ω.isComplexLinearMap_perturbedFDeriv_exchangePerturbation_preglueEnd hH
    hHd hc₀ hc₁ hq (hJeq q hq) hx hxp hu hF hF_inf hv hvp hvF hR
  have hR₁ {r : ℝ} (hr : max (R₁ + 2) (R + 2) ≤ r) : R₁ ≤ r := by
    linarith [le_max_left (R₁ + 2) (R + 2)]
  have h1 {r : ℝ} (hr : max (R₁ + 2) (R + 2) ≤ r) : 1 < r := by
    linarith [le_max_right (R₁ + 2) (R + 2)]
  -- The limit loops of `w_R` are those of `u` on the ends other than `q`, and `y` on `q`.
  refine ω.memLp_floerConformalJetCoeff_of_recentered hH hHs hc (x := update x q y) (fun p ↦ ?_)
    hJe (R₁ := max (R₁ + 2) (R + 2)) (fun p hp ζ hζ ↦ hJeq p hp ζ (hR₁ hζ))
    (fun ζ hζ ↦ hJeq_inf ζ (hR₁ hζ))
    (fun _ hp _ _ hz ↦ exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ hp
      (zero_lt_one.trans (h1 hz)))
    (fun _ hz ↦ exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord hc₀ hc₁
      (h1 hz)) (fun z hz ↦ hJ z hz _)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz _ Complex.I)
    (fun z hz ↦ (contDiffOn_preglueEnd (n := 1) hx hxp hu hv hvp hR.le).contDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz)) hFw hFw_inf
    (fun p hp ↦ tendstoUniformlyOn_preglueEnd_positiveEndChart hxp hvp (hux p hp) hvy hR)
    (by
      rw [update_of_ne hq.symm]
      exact tendstoUniformlyOn_preglueEnd_positiveEndChart_inf_add hq hc hux_inf hR)
    (fun p hp ↦ tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart hxp hvp
      (fun p t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H p t)) (hδ p hp) hδv hR)
    (tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart_inf_add hq hc _ hδ_inf hR)
  rcases eq_or_ne p q with rfl | hpq
  · rwa [update_self]
  · rw [update_of_ne hpq]
    exact hxc p hpq

/-- **The linearized operator along the input-exchange family pre-glued at an input end has closed
range.** Under the hypotheses of `memLp_floerConformalJetCoeff_exchangePerturbation_preglueEnd`, let
`J` be compatible with `ω` on `S`, let the loops `x_p` of the other input end and of the recentred
output end be nondegenerate orbits of the end Hamiltonians `H'_p`, with globally Lipschitz
suspended vector fields, and let `x_q` and `y` be orbits of `H'_q`, with `y` nondegenerate. Then
for `R > 1` the realization `D_{w_R} : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operator
of the input-exchange datum along `w_R = preglueEnd q x_q u v R` has closed range. -/
theorem isClosed_range_floerConformalSobolevOperator_exchangePerturbation_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hq : q ≠ inf)
    {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ p t, HasDerivAt (x p)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H p t) (x p t)) t)
    (hxp : Periodic (x q) 1)
    (hnd : ∀ p ≠ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H p) (hX p) 0 1) (x p 0))
    {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (y 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ω.Compatible (J z y))
    (hJe : ∀ p, ContDiff ℝ 1 fun p' : ℝ × V ↦ (Je p p'.1 p'.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ p, p ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart p ζ) = Je p ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ p, p ≠ inf → p ≠ q → ∀ z ∈ thricePuncturedSphereReal,
      R₁ ≤ (positiveEndCoord p z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ p, p ≠ inf → p ≠ q →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart p (s, t))) (x p) atTop (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : ∀ p, p ≠ inf → p ≠ q → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H p t)) (u ∘ positiveEndChart p)
        (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) v (s, t)) 0 atTop
        (Icc 0 1))
    {R : ℝ} (hR : 1 < R) :
    IsClosed ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueEnd q (x q) u v R)).range :
        Set (Lp V 2 (volume.restrict thricePuncturedSphereReal))) := by
  have hHd (p : Puncture) (t : ℝ) : Differentiable ℝ (H p t) :=
    ((hHs p).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hc : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hx₁ : ContDiff ℝ 1 (x q) := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 0)
    (contDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num))) (hx q)
  obtain ⟨hFw, hFw_inf⟩ := ω.isComplexLinearMap_perturbedFDeriv_exchangePerturbation_preglueEnd hH
    hHd hc₀ hc₁ hq (hJeq q hq) hx₁ hxp hu hF hF_inf hv hvp hvF hR
  have hR₁ {r : ℝ} (hr : max (R₁ + 2) (R + 2) ≤ r) : R₁ ≤ r := by
    linarith [le_max_left (R₁ + 2) (R + 2)]
  -- The orbits at the ends of `w_R` are those of `u` on the ends other than `q`, and `y` on `q`.
  have hx' : ∀ p t, HasDerivAt (update x q y p)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H p t) (update x q y p t)) t :=
    (forall_update_iff x fun p xp ↦ ∀ t, HasDerivAt xp
      (ω.hamiltonianVectorField (positiveEndHamiltonian H p t) (xp t)) t).2
      ⟨hy, fun p _ ↦ hx p⟩
  have hnd' : ∀ p, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H p) (hX p) 0 1)
      (update x q y p 0) :=
    (forall_update_iff x fun p xp ↦ IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H p) (hX p) 0 1) (xp 0)).2
      ⟨hndy, hnd⟩
  refine ω.isClosed_range_floerConformalSobolevOperator_exchangePerturbation hH hHs hc₀ hc₁ hX hx'
    hnd' hJe (fun p t ↦ ω.compatible_of_eq_on_recentered_ends hc hJc hJeq hJeq_inf p t _)
    (R₁ := max (R₁ + 2) (R + 2))
    (fun p hp ζ hζ ↦ hJeq p hp ζ (hR₁ hζ)) (fun ζ hζ ↦ hJeq_inf ζ (hR₁ hζ))
    (fun z hz ↦ hJ z hz _)
    (fun z hz ↦ (contDiffOn_preglueEnd (n := 1) hx₁ hxp hu hv hvp hR.le).contDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz)) (fun z hz ↦ hJc z hz _) hFw hFw_inf
    (fun p hp ↦ tendstoUniformlyOn_preglueEnd_positiveEndChart hxp hvp (hux p hp) hvy hR)
    (by
      rw [update_of_ne hq.symm]
      exact tendstoUniformlyOn_preglueEnd_positiveEndChart_inf_add hq hc hux_inf hR)
    (fun p hp ↦ tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart hxp hvp
      (fun p t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H p t)) (hδ p hp) hδv hR)
    (tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart_inf_add hq hc _ hδ_inf hR)

end ClosedRange

section Cokernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The cokernel along the input-exchange family pre-glued at an input end vanishes for long
necks.** Let `H_q` be jointly `C⁴` period-one Hamiltonians, `c ∈ [0, 1]` and `q ≠ ∞` an input end.
Let `J` be a family of almost complex structures on `S = ℂ ∖ {0, 1}`, `C³` on `S × V`, which beyond
the height `R₁` of the end `q` is a `C²` family of structures `J_q(t)`. Let `x` be a one-periodic
orbit of the positive end Hamiltonian `H'_q`. Let `u` be a map that is `C³` on `S` and a solution of
the Floer equation of `K_c = exchangePerturbation H c` beyond `R₁` on the end `q`, and let `v` be a
`C³` Floer cylinder for `J_q(t)` and `H'_q(t) dt`, of period one in `t`. Suppose that `u ∘ φ'_q`
converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and
that `D^*_u` and `D^*_v` satisfy the injectivity estimates of
`eventually_sum_setIntegral_le_floerLinearizationAdjoint_exchangePerturbation_preglueEnd`.

Then for every large gluing parameter `R` at which the coefficient field of the linearized Floer
operator of `(J, K_c)` along `w_R = preglueEnd q x u v R` on conformal jets is essentially bounded
on `S`, the orthogonal complement of the range of the realization
`D_{w_R} : W^{1,2}_0(S, V) → L²(S, V)` is zero. -/
theorem
  eventually_orthogonal_range_floerConformalSobolevOperator_exchangePerturbation_preglueEnd_eq_bot
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hq : q ≠ inf)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 3 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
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
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H q p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, MemLp (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd q x u v R)) ∞ (volume.restrict thricePuncturedSphereReal) →
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd q x u v R)).rangeᗮ = ⊥ := by
  -- Beyond the height `max R₁ 1` of the end `q`, the family is the pair-of-pants datum, and the
  -- energy is read in the positive end chart of the glued end `q`.
  have hR₁ (ζ : ℝ × ℝ) (hζ : max R₁ 1 ≤ ζ.1) : R₁ ≤ ζ.1 := (le_max_left _ _).trans hζ
  exact eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot ω hH
    (fun p ↦ (hHs p).of_le (by norm_num)) q
    (fun p ↦ (contDiff_and_le_fst_positiveEndCoord_update hc₀ hc₁ p).1)
    (fun p ↦ (contDiff_and_le_fst_positiveEndCoord_update hc₀ hc₁ p).2) (update_of_ne hq _ _)
    (R₁ := max R₁ 1) hJ hJe (fun ζ hζ ↦ hJeq ζ (hR₁ ζ hζ))
    (fun z hz y ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz y Complex.I)
    (fun _ _ hz ↦ exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ hq
      (zero_lt_one.trans_le ((le_max_right _ _).trans hz))) hx hxp hu
    (isComplexLinearMap_perturbedFDeriv_pairOfPantsPerturbation ω hc₀ hc₁ hq hF) hv hvp hvF hκ hux
    hdux hvx hdvx hT hC₀ hCv hest hestv

/-- **The linearized operator along the input-exchange family pre-glued at an input end is onto
for long necks.** Let `H_q` be jointly `C⁴` period-one Hamiltonians on the ends of
`S = ℂ ∖ {0, 1}`, whose end Hamiltonians `H'_p` have globally Lipschitz suspended vector fields,
let `0 ≤ c ≤ 1` and let `q ≠ ∞` be an input end. Let `J` be `C³` and compatible with `ω` on
`S × V`, equal beyond the height `R₁` of each input end `p` to the structures `J_e,p(t)`, and
beyond the height `R₁` of the output end recentred at `c` to `J_e,∞(t)`, for `C²` families `J_e`.
Let `u` be `C³` on `S` and solve the Floer equation of the input-exchange datum
`TauCeti.Floer.exchangePerturbation H c` beyond `R₁` on the input ends and on the recentred output
end, with loops converging on the other input end and on the recentred output end to nondegenerate
orbits `x_p` and slice defects tending to zero there, and converging in `C¹` at the exponential
rate `κ` to an orbit `x_q` along the end `q`. Let `v` be a `C³` Floer cylinder for `J_e,q(t)` and
`H'_q(t) dt`, of period one in `t`, converging in `C¹` at the rate `κ` to `x_q` as `s → -∞`, and
with loops converging to a nondegenerate orbit `y` as `s → ∞` with slice defects tending to zero.
Suppose that the formal adjoints `D^*_u` and `D^*_v` satisfy the injectivity estimates of
`eventually_sum_setIntegral_le_floerLinearizationAdjoint_exchangePerturbation_preglueEnd`. Then
for every large gluing parameter `R` the realization `D_{w_R} : W^{1,2}_0(S, V) → L²(S, V)` of the
linearized Floer operator of the input-exchange datum along the map `w_R = preglueEnd q x_q u v R`
pre-glued at the end `q` is onto. -/
theorem eventually_surjective_floerConformalSobolevOperator_exchangePerturbation_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hq : q ≠ inf)
    {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ p t, HasDerivAt (x p)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H p t) (x p t)) t)
    (hxp : Periodic (x q) 1)
    (hnd : ∀ p ≠ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H p) (hX p) 0 1) (x p 0))
    {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (y 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ω.Compatible (J z y))
    (hJe : ∀ p, ContDiff ℝ 2 fun p' : ℝ × V ↦ (Je p p'.1 p'.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ p, p ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart p ζ) = Je p ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 3 u thricePuncturedSphereReal)
    (hF : ∀ p, p ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord p z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ p, p ≠ inf → p ≠ q →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart p (s, t))) (x p) atTop (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : ∀ p, p ≠ inf → p ≠ q → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H p t)) (u ∘ positiveEndChart p)
        (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) v (s, t)) 0 atTop
        (Icc 0 1))
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x q t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x q t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t))‖ ≤
          C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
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
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H q p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueEnd q (x q) u v R)) := by
  have hx₃ : ContDiff ℝ 3 (x q) := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2)
    (contDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num))) (hx q)
  have hxc (p : Puncture) : Continuous (x p) :=
    continuous_iff_continuousAt.2 fun t ↦ (hx p t).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt
  -- Read in its positive end chart, `u` solves the Floer equation beyond the height `max R₁ 1`
  -- of the end `q`.
  have hFq (ζ : ℝ × ℝ) (hζ : max R₁ 1 ≤ ζ.1) : IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V) :=
    hF q hq _ (positiveEndChart_mem_thricePuncturedSphereReal
      (zero_lt_one.trans_le ((le_max_right _ _).trans hζ)))
      (by rw [fst_positiveEndCoord_positiveEndChart]; exact (le_max_left _ _).trans hζ)
  -- The cokernel of `D_{w_R}` vanishes for long necks wherever its coefficient field is bounded.
  have hcok :=
    eventually_orthogonal_range_floerConformalSobolevOperator_exchangePerturbation_preglueEnd_eq_bot
      ω hH hHs hc₀ hc₁ hq hJ (hJe q) (R₁ := max R₁ 1)
      (fun ζ hζ ↦ hJeq q hq ζ ((le_max_left _ _).trans hζ)) (hx q) hxp hu hFq hv hvp hvF hκ hux'
      hdux' hvx hdvx hT hC₀ hCv hest hestv
  filter_upwards [hcok, eventually_gt_atTop 1] with R hR hR1
  -- The coefficient field of `D_{w_R}` is essentially bounded, so its cokernel vanishes.
  have hM := ω.memLp_floerConformalJetCoeff_exchangePerturbation_preglueEnd hH
    (fun p ↦ (hHs p).of_le (by norm_num)) hc₀ hc₁ hq (x := x) (fun p _ ↦ (hxc p).continuousOn)
    (hx₃.of_le (by norm_num)) hxp hyc.continuousOn (fun z hz y ↦ (hJ z hz y).of_le (by norm_num))
    (fun p ↦ (hJe p).of_le one_le_two) hJeq hJeq_inf (hu.of_le (by norm_num))
    (fun p hp _ ↦ hF p hp) hF_inf hux hux_inf hδ hδ_inf (hv.of_le (by norm_num)) hvp hvF hvy hδv
    hR1
  have hperp := hR hM
  -- Its range is closed, so it is onto.
  have hcl := ω.isClosed_range_floerConformalSobolevOperator_exchangePerturbation_preglueEnd hH
    (fun p ↦ (hHs p).of_le (by norm_num)) hc₀ hc₁ hq hX hx hxp hnd hy hndy
    (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJc (fun p ↦ (hJe p).of_le one_le_two) hJeq
    hJeq_inf (hu.of_le (by norm_num)) (fun p hp _ ↦ hF p hp) hF_inf hux hux_inf hδ hδ_inf
    (hv.of_le (by norm_num)) hvp hvF hvy hδv hR1
  have := hcl.completeSpace_coe
  exact LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1 hperp)

end Cokernel

section Gluing

/-! ### Right inverses, index and gluing at an input end

Beyond the height `0` of an input end `q`, every member `0 ≤ c ≤ 1` of the input-exchange family is
the pair-of-pants datum in the positive end chart `φ'_q`
(`TauCeti.Floer.exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord`). The linear and
nonlinear gluing theorems at the end `q` of the pair of pants hold for any Floer data on `S` that
are the pair-of-pants data far out on that end, so they apply to the members of the family. -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Uniformly bounded right inverses along the input-exchange family pre-glued at an input end.**
Let `H_p` be period-one jointly `C²` Hamiltonians on the ends of `S = ℂ ∖ {0, 1}`, let
`0 ≤ c ≤ 1` and let `q ≠ ∞` be an input end. Let `u` be a map of `S`, `C¹` on `S`, which beyond the
height `T₀ ≥ 2` of the end `q` solves the Floer equation of the input-exchange datum
`TauCeti.Floer.exchangePerturbation H c` for structures `J_q(t)`, and let `v` be a `C¹` Floer
cylinder of the end datum `H'_q(t) dt`, of period one in `t`, with essentially bounded coefficients.
Suppose that `U = u ∘ φ'_q` converges to an orbit `x` in `C¹` at the exponential rate `κ > 0` as
`s → ∞`, and `v` as `s → -∞`. If the linearized operators `D_u : W^{1,2}_0(S) → L²(S)` of the
input-exchange datum for the cylindrical weight and `D_v : W^{1,2}(ℝ × S¹) → L²` have bounded right
inverses, then there is a constant `C₁` such that for every large gluing parameter `R` the
linearized operator of the input-exchange datum along `w_R = preglueEnd q x u v R` has a right
inverse of norm at most `C₁`. -/
theorem exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_exchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hq : q ≠ inf)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight,
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ :=
  exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd ω hH q (hHs q)
    hJq hJqp hJ hT₀ hJeq (fun z hz y ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz y Complex.I)
    (fun _ hζ ↦ exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ hq
      (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)) hx hxp hu hF hv hvp hvF
    hvB hκ hux' hdux' hvx' hdvx' hM hQu hQv

/-- **The index along the input-exchange family pre-glued at an input end is additive.** Under the
hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_exchange`,
with the linearized operators `D_u : W^{1,2}_0(S) → L²(S)` of the input-exchange datum and
`D_v : W^{1,2}(ℝ × S¹) → L²` Fredholm instead of right-invertible, for every large gluing
parameter `R` the linearized operator `D_{w_R}` of the input-exchange datum along
`w_R = preglueEnd q x u v R` is Fredholm, and `ind D_{w_R} = ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_exchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hq : q ≠ inf)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    (hDu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd q x u v R)).IsFredholm ∧
        (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd q x u v R)).index =
          (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
              u).index +
            (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).index :=
  eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd ω hH q (hHs q) hJq
    hJqp hJ hT₀ hJeq (fun z hz y ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz y Complex.I)
    (fun _ hζ ↦ exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ hq
      (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)) hx hxp hu hF hv hvp hvF
    hvB hκ hux' hdux' hvx' hdvx' hM hDu hDv

/-- **The kernel along the input-exchange family pre-glued at an input end.** Under the hypotheses
of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_exchange`,
suppose moreover that the kernels of `D_u` and `D_v` are finite-dimensional, as they are along
regular members of the family and regular Floer cylinders between nondegenerate orbits. Then for
every large gluing parameter `R` the kernel of the linearized operator `D_{w_R}` of the
input-exchange datum along `w_R = preglueEnd q x u v R` is finite-dimensional, and
`dim ker D_{w_R} = dim ker D_u + dim ker D_v`. -/
theorem
  eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueEnd_of_exchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hq : q ≠ inf)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd q x u v R)).ker ∧
        Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
            cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd q x u v R)).ker =
          Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
              cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
                u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator 2
              (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
                (fun p ↦ positiveEndHamiltonian H q p.2) v).ker :=
  eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueEnd ω hH q
    (hHs q) hJq hJqp hJ hT₀ hJeq
    (fun z hz y ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz y Complex.I)
    (fun _ hζ ↦ exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ hq
      (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)) hx hxp hu hF hv hvp hvF
    hvB hκ hux' hdux' hvx' hdvx' hM hQu hQv

/-- **Uniformly bounded right inverses on `W^{1,p}` along the input-exchange family pre-glued at
an input end.** Let `2 ≤ p < ∞`. Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_exchange`,
with the linearized operators `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the input-exchange datum for
the cylindrical metric and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` having bounded right inverses, there is a
constant `C₁` such that for every large gluing parameter `R` the linearized operator
`D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the input-exchange datum along
`w_R = preglueEnd q x u v R` has a right inverse of norm at most `C₁`. -/
theorem exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_exchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hq : q ≠ inf)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ :=
  exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd ω hH q (hHs q) hJq
    hJqp hJ hT₀ hJeq (fun z hz y ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz y Complex.I)
    (fun _ hζ ↦ exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ hq
      (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)) hx hxp hu hF hv hvp hvF
    hvB hκ hux' hdux' hvx' hdvx' hM hp hpt hQu hQv

/-- **Gluing a Floer cylinder into an input end of the input-exchange family, from regular
pieces.** Let `ℓ ≥ 1`, let `H_p` be period-one jointly `C^(ℓ+1)` Hamiltonians on the ends of
`S = ℂ ∖ {0, 1}`, let `0 ≤ c ≤ 1` and let `q ≠ ∞` be an input end. Let `J` be `C^ℓ` on `S × V`,
equal beyond the height `R₁ ≥ 2` of the end `q` to a `C¹` period-one family `J_q(t)`, and let the
data satisfy the global bounds of the Newton iteration in the target point. Let `u` be a `C^ℓ`
solution on `S` of the Floer equation of the input-exchange datum
`TauCeti.Floer.exchangePerturbation H c`, with derivative bounded in the cylindrical metric, whose
end `q` converges in `C¹` at the exponential rate `κ > 0` to an orbit `x`, and let `v` be a `C^ℓ`
Floer cylinder of `J_q(t)` and `H'_q(t) dt`, of period one in `t`, with bounded derivative and
essentially bounded coefficients, converging to `x` at the same rate as `s → -∞`. Suppose that `u`
and `v` are regular: for some `2 < p < ∞` the linearized operators
`D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the input-exchange datum for the cylindrical metric and
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses. Then for every large `R` there is a map
`w`, of class `C^ℓ` on `S`, which solves the Floer equation of the input-exchange datum at every
point of `S` and lies within `C' e^{-κ R}` of the pre-glued map `w_R = preglueEnd q x u v R` at
every point of the plane. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_exchange_of_regular
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {H : Puncture → ℝ → V → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ (ℓ + 1) (uncurry (H q))) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (hq : q ≠ inf) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ} (hR₁ : 2 ≤ R₁)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ ℓ u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) z)
        (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      fun y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      fun y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) y)
    {Qu : Lp V p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
            w z = 0) ∧
      ∀ z, ‖w z - preglueEnd q x u v R z‖ ≤ C' * Real.exp (-(κ * R)) := by
  -- The members of the family are `C^(ℓ+1)` on `S × V`, from the smoothness of the Hamiltonians.
  have hHs' (p' : Puncture) : ContDiff ℝ ((ℓ + 1 : ℕ∞) : WithTop ℕ∞) (uncurry (H p')) := by
    exact_mod_cast hHs p'
  have hK (v' : ℂ) : ContDiffOn ℝ (ℓ + 1)
      (uncurry fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y v')
      (thricePuncturedSphereReal ×ˢ univ) := fun w hw ↦ by
    have := (contDiffAt_uncurry_exchangePerturbation hH hHs' c hw.1 w.2 v').contDiffWithinAt
      (s := thricePuncturedSphereReal ×ˢ univ)
    exact_mod_cast this
  exact exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular ω hℓ hH (hHs q) hJe
    hJep hR₁ hJeq
    (fun z _ hz ↦ exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ hq
      (by linarith))
    hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB hvBv hM hp hpt hJℓ (hK 1) (hK Complex.I)
    hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQu hQv

end Gluing

end TauCeti.SymplecticForm
