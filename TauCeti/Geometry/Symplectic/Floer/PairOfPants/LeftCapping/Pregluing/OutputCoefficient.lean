/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.OutputEnd
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Coefficient

/-!
# The coefficient field on the capped surface pre-glued at its recentred output end

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0` on the capped surface `ℂ ∖ {1}`
(`TauCeti.Floer.cappedDomain`), in the real coordinates `ℝ × ℝ ≃ ℂ`, with the cylindrical weight
`ρ_c` of the capped surface (`TauCeti.Floer.cappedCylindricalWeight`). For `0 ≤ c ≤ 1` the output
end of the member `c` is the output end of the pair of pants recentred at `c`, read in the chart
`ζ ↦ φ'_∞(ζ) + (c, 0)`, and far out there the member
`TauCeti.Floer.cappedExchangePerturbation H L c` at `z + (c, 0)` is the pair-of-pants datum at `z`
(`TauCeti.Floer.cappedExchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord`). Let `u` solve
the Floer equation of such data, converging along the recentred output end to an orbit `x`, and let
`v` be a Floer cylinder breaking off there. The broken configuration is pre-glued by
`w_R = preglueAffineEnd c 1 ∞ x u v R` (`TauCeti.Floer.preglueAffineEnd`), which is `u` up to the
height `R - 1` of the recentred output end and the translate of `v` beyond `R + 1`.

This file checks that the coefficient field on conformal jets of `D_{w_R}`, for the weight `ρ_c`,
is *glued* from those of `D_u` and of `D_v`: for every `δ > 0` and every large `R`, it is
essentially bounded independently of `R` on the capped surface, within `δ` of that of `D_u` below
the height `R` of the recentred output end, and, read along the band chart of that end
(`TauCeti.Floer.cappedOutputBandChart c`), within `δ` of the rotated coefficient field of `D_v`
translated by `2R` beyond it
(`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain`, in
the namespace `TauCeti.SymplecticForm`). These are the hypotheses on the glued operator of the
linear gluing theorems at the recentred output end of the capped surface
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedOutputEndGluing`,
`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_cappedOutputEndGluing_eq`),
together with the convergence of both coefficient fields to the end model of `x`, which they also
need.

The statement reduces to the gluing of a Floer cylinder at the recentred output end of the pair of
pants (`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued`, in the
namespace `TauCeti.SymplecticForm`, as are the two lemmas named below).

* **The data.** The capped surface contains the pair of pants `S = ℂ ∖ {0, 1}`, which misses only
  the point `0`, so the data are `C²` on `S` too.
* **The weights.** The weight `ρ_c` is at most the cylindrical weight `ρ` of the pair of pants, so
  an essential bound on the coefficient field of `D_u` for `ρ_c` gives one for `ρ`
  (`memLp_floerConformalJetCoeff_cylindricalWeight_of_cappedCylindricalWeight`).
  The two weights agree off the disc `|w| < 1/2`. The part of the recentred output end beyond the
  height `0` lies outside this disc, so there the coefficient fields and the jet coefficients of the
  transfer of the two weights agree
  (`TauCeti.Floer.transferCoeff_cappedOutputBandChart_eq_translate`).
* **The disc `|w| < 1/2`.** Its points are within `3/2` of the recentred centre `c`, below the
  height `0` of the recentred output end, where `w_R` is `u` near every point for `R > 1`, so there
  the coefficient fields of `D_{w_R}` and of `D_u` are equal. The bounds for `ρ` on `S` therefore
  give the bounds for `ρ_c` on the capped surface
  (`ae_floerConformalJetCoeff_cappedCylindricalWeight_of_cylindricalWeight`).

Fed into the linear gluing theorems, this gives the linear input of the Newton iteration that
glues the broken configuration at the recentred output end: if `D_u` and `D_v` have bounded right
inverses, then for every large `R` the operator `D_{w_R}` has a right inverse bounded independently
of `R`, and if they are Fredholm, then `D_{w_R}` is Fredholm with `ind D_{w_R} = ind D_u + ind D_v`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain`:
  the coefficient field on the capped surface pre-glued at its recentred output end is glued.
* `exists_eventually_exists_rightInverse_floerConformalSobolevOperator_...`, with the suffix
  `..._preglueAffineEnd_of_cappedDomain`, gives uniformly bounded right inverses there.
* `eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueAffineEnd_of_cappedDomain`:
  the additivity of the index there.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Reduction to the pair of pants -/

/-- **The disc `|w| < 1/2` lies below the recentred output end.** For `0 ≤ c ≤ 1` and `R > 1`, at a
point in the disc `|w| < 1/2` the coefficient field on conformal jets along the pre-glued map
`w_R = preglueAffineEnd c 1 ∞ x u v R` is that along `u`, for any weight and data. -/
private theorem floerConformalJetCoeff_preglueAffineEnd_eq_of_norm_lt (ω : SymplecticForm V)
    (ρ : ℝ × ℝ → ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {x : ℝ → V} {u v : ℝ × ℝ → V} {R : ℝ} (hR : 1 < R) {z : ℝ × ℝ}
    (hz : ‖Complex.equivRealProdCLM.symm z‖ < 1 / 2) :
    ω.floerConformalJetCoeff ρ J Ks Kt (preglueAffineEnd c 1 inf x u v R) z =
      ω.floerConformalJetCoeff ρ J Ks Kt u z := by
  -- `|w - c| < 3/2 ≤ 2`, so the height of the recentred output end at `w` is at most `0`.
  have h₂ : ‖Complex.equivRealProdCLM.symm (z - (c, 0))‖ ≤ 2 * Real.exp (2 * Real.pi * 0) := by
    rw [TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero, mul_zero, Real.exp_zero, mul_one]
    have h := norm_sub_le (Complex.equivRealProdCLM.symm z) (c : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hc₀] at h
    linarith
  have h₀ := neg_re_endCoord_inf_le le_rfl h₂
  refine ω.floerConformalJetCoeff_congr_of_eventuallyEq ρ J Ks Kt
    (preglueAffineEnd_eventuallyEq_of_fst_positiveEndCoord_sub_lt hR.le ?_)
  rw [fst_positiveEndCoord, endSign_inf, neg_one_mul]
  linarith

/-- Beyond the height `0` of the output end recentred at `c ∈ [0, 1]`, the coefficient field on the
conformal jets of the cylindrical weight of the capped surface, read along its recentred band chart,
is that of the cylindrical weight of the pair of pants, read along the recentred output end chart of
the pair of pants. -/
private theorem floerConformalJetCoeff_cappedCylindricalWeight_comp_transferCoeff_cappedOutput
    (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (f : ℝ × ℝ → V)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    (ω.floerConformalJetCoeff cappedCylindricalWeight J Ks Kt f
        (positiveEndChart inf ζ + (c, 0))).comp
        ((cappedOutputBandChart c).transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) =
      (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt f
        (((positiveEndBandChart inf).translate (c, 0)).chart ζ)).comp
        (((positiveEndBandChart inf).translate (c, 0)).transferCoeff cylindricalWeight
          (fun _ ↦ 1) ζ) := by
  rw [ConformalBandChart.translate_chart, positiveEndBandChart_chart,
    ω.floerConformalJetCoeff_congr_weight J Ks Kt f
      (cappedCylindricalWeight_positiveEndChart_inf_add hc₀ hc₁ hζ),
    transferCoeff_cappedOutputBandChart_eq_translate hc₀ hc₁ hζ]

/-! ### The glued coefficient field -/

/-- **The linearized operator on the capped surface pre-glued at its recentred output end is
glued.** Let `0 ≤ c ≤ 1`. For one-periodic Hamiltonians `H` with `H_∞` jointly `C²`, let `J` be
structures `C¹` along the capped surface `ℂ ∖ {1}` which are `J_∞(t)` at the points
`φ'_∞(ζ) + (c, 0)` of the output end recentred at `c` beyond the height `T₀ ≥ 2`, for a `C¹` family
`J_∞` of period one. Let `(K_s, K_t)` be data `C²` on the capped surface which at those points are
the pair-of-pants datum at `φ'_∞(ζ)`, such as the capped input-exchange datum
`TauCeti.Floer.cappedExchangePerturbation H L c` for `L ≥ 2`. Let `x` be a one-periodic orbit of
the end Hamiltonian, let `u` be `C¹` on the capped surface and a solution of the Floer equation of
`(J, K_s, K_t)` beyond the height `T₀` of the recentred output end, and let `v` be a `C¹` Floer
cylinder for `J_∞(t)` and the end Hamiltonian, of period one in `t`, with bounded coefficients.
Suppose that `u` read in the recentred chart converges to `x` in `C¹` at the exponential rate
`κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that the coefficient field `M` of `D_u` on the
conformal jets of the cylindrical weight `ρ_c` of the capped surface is essentially bounded there.

Then the rotated coefficient field `N` of `D_v` is essentially bounded, `M` read along the
recentred band chart of the capped surface and `N` converge to the end model of `x` as `s → +∞`
and `s → -∞`, and there is a bound `B` such that, for every `δ > 0` and every large `R`, the
coefficient field of `D_{w_R}` for the pre-glued map
`w_R = TauCeti.Floer.preglueAffineEnd c 1 ∞ x u v R` is essentially bounded by `B` on the capped
surface, within `δ` of `M` below the height `R` of the recentred output end, and, read along the
band chart, within `δ` of the translate `N(s - 2R, t)` beyond it. These are the hypotheses of the
linear gluing theorems at the recentred output end of the capped surface
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedOutputEndGluing`,
`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_cappedOutputEndGluing_eq`). -/
theorem exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict cappedDomain)) :
    MemLp (fun ζ ↦ (endModelRotation inf (fun t ↦ Je t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ)) ∞ StripSobolev.stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (positiveEndChart inf (s, t) + (c, 0))).comp
          ((cappedOutputBandChart c).transferCoeff cappedCylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ endModelCoeff inf (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
          (0, t)) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation inf (fun t ↦ Je t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ))
      (fun t ↦ endModelCoeff inf (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
          (0, t)) atBot (Icc 0 1) ∧
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueAffineEnd c 1 inf x u v R)) ∞ (volume.restrict cappedDomain) ∧
      (∀ᵐ z ∂volume.restrict cappedDomain,
        ‖ω.floerConformalJetCoeff cappedCylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueAffineEnd c 1 inf x u v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict cappedDomain, (positiveEndCoord inf (z - (c, 0))).1 < R →
        ‖ω.floerConformalJetCoeff cappedCylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd c 1 inf x u v R) z -
          ω.floerConformalJetCoeff cappedCylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cappedCylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd c 1 inf x u v R) (positiveEndChart inf ζ + (c, 0))).comp
              ((cappedOutputBandChart c).transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation inf (fun t ↦ Je t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v (ζ.1 - 2 * R, ζ.2))‖ ≤
            δ) := by
  set Jl : ℝ × ℝ → V → V →L[ℝ] V := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap
  have hSU := thricePuncturedSphereReal_subset_cappedDomain
  have hJ' (z : ℝ × ℝ) (hz : z ∈ cappedDomain) (y : V) : ContDiffAt ℝ 1 (uncurry Jl) (z, y) := by
    simpa only [uncurry_def] using hJ z hz y
  -- The gluing of a Floer cylinder at the recentred output end of the pair of pants.
  obtain ⟨hN, hMG, hNG, B, hB⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued ω hH hHs hc₀ hc₁
      hJe hJep (fun z hz y ↦ hJ z (hSU hz) y) hT₀ hJeq (fun z hz y ↦ hKs z (hSU hz) y)
      (fun z hz y ↦ hKt z (hSU hz) y) hK hx hxp (hu.mono hSU) hF hv hvp hvF hvB hκ hux' hdux'
      hvx' hdvx'
      (memLp_floerConformalJetCoeff_cylindricalWeight_of_cappedCylindricalWeight ω
        (fun z hz ↦ hJ' z (hSU hz) _) (fun z hz ↦ hKs z (hSU hz) _)
        (fun z hz ↦ hKt z (hSU hz) _) (hu.mono hSU) hM)
  obtain ⟨BM, hMae⟩ : ∃ BM, ∀ᵐ z ∂volume.restrict cappedDomain,
      ‖ω.floerConformalJetCoeff cappedCylindricalWeight Jl Ks Kt u z‖ ≤ BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  refine ⟨hN, hMG.congr ?_, hNG, max B BM, fun δ hδ ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with s hs t _
    exact (floerConformalJetCoeff_cappedCylindricalWeight_comp_transferCoeff_cappedOutput ω Jl Ks
      Kt u hc₀ hc₁ hs).symm
  filter_upwards [hB δ hδ, eventually_ge_atTop 2] with R hR' hR
  obtain ⟨-, hBR, hclose, hchart⟩ := hR'
  simp only [ConformalBandChart.translate_bandCoord, positiveEndBandChart_bandCoord,
    endBandCoord_apply] at hclose
  obtain ⟨hBc, hclosec⟩ := ae_floerConformalJetCoeff_cappedCylindricalWeight_of_cylindricalWeight
    ω Jl Ks Kt (fun z ↦ (positiveEndCoord inf (z - (c, 0))).1 < R) hδ.le
    (fun _ _ h ↦ floerConformalJetCoeff_preglueAffineEnd_eq_of_norm_lt ω _ Jl Ks Kt hc₀ hc₁
      (by linarith) h) hBR hclose hMae
  -- The coefficient field along `w_R` is continuous on the capped surface.
  have hw₁ : ContDiffOn ℝ 1 (preglueAffineEnd c 1 inf x u v R) cappedDomain :=
    contDiffOn_preglueAffineEnd_inf one_ne_zero
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField
        ((contDiff_uncurry_positiveEndHamiltonian hHs).of_le one_le_two) hx) hxp hv hvp
      (by linarith) isOpen_cappedDomain hu
  have hcont := ω.continuousOn_floerConformalJetCoeff isWeight_cappedCylindricalWeight
    (fun z hz ↦ hJ' z (mem_cappedDomain.2 hz) _) (fun z hz ↦ hKs z (mem_cappedDomain.2 hz) _)
    (fun z hz ↦ hKt z (mem_cappedDomain.2 hz) _)
    (by simpa only [← mem_cappedDomain, ofPred_mem_eq] using hw₁)
  simp only [← mem_cappedDomain, ofPred_mem_eq] at hcont
  refine ⟨memLp_top_of_bound (hcont.aestronglyMeasurable isOpen_cappedDomain.measurableSet) _ hBc,
    hBc, hclosec, ?_⟩
  filter_upwards [hchart] with ζ hζ hζR
  rw [floerConformalJetCoeff_cappedCylindricalWeight_comp_transferCoeff_cappedOutput ω Jl Ks Kt _
    hc₀ hc₁ (by linarith)]
  exact hζ hζR

/-- **Uniformly bounded right inverses on the capped surface pre-glued at its recentred output
end.** Under the hypotheses of
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain`, if
the linearized operators `D_u : W^{1,2}_0(ℂ ∖ {1}) → L²(ℂ ∖ {1})` of the cylindrical weight of the
capped surface and `D_v : W^{1,2}(ℝ × S¹) → L²` have bounded right inverses, then there is a
constant `C₁` such that for every large gluing parameter `R` the linearized operator along the
pre-glued map `w_R = TauCeti.Floer.preglueAffineEnd c 1 ∞ x u v R` has a right inverse of norm at
most `C₁`. -/
theorem
exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd_of_cappedDomain
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict cappedDomain))
    {Qu : Lp V 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2 (volume.restrict cappedDomain) →L[ℝ]
        ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight,
      (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain ω
      hH hHs hc₀ hc₁ hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux'
      hvx' hdvx' hM
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJe hv hvB
  -- The linear gluing estimate, with the right inverse of `D_v` after the inverse rotation.
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ :=
    exists_forall_ge_exists_rightInverse_jetOperator_cappedOutputEndGluing hc₀ hc₁ hM hN hMG hNG
      (Q₁ := Qu) (by rwa [floerConformalSobolevOperator_def] at hQu)
      (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
        (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg inf _ ζ)
        (by rwa [floerSobolevOperator_def] at hQv)) B
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ hM' hM'B hcore hend
  exact ⟨Q, by rwa [floerConformalSobolevOperator_def], hQn⟩

/-- **The index on the capped surface pre-glued at its recentred output end is additive.** Under
the hypotheses of
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain`, if
the linearized operators `D_u : W^{1,2}_0(ℂ ∖ {1}) → L²(ℂ ∖ {1})` of the cylindrical weight of the
capped surface and `D_v : W^{1,2}(ℝ × S¹) → L²` are Fredholm, then for every large gluing
parameter `R` the linearized operator `D_{w_R}` along the pre-glued map
`w_R = TauCeti.Floer.preglueAffineEnd c 1 ∞ x u v R` is Fredholm, and
`ind D_{w_R} = ind D_u + ind D_v`. -/
theorem
    eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueAffineEnd_of_cappedDomain
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict cappedDomain))
    (hDu : (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueAffineEnd c 1 inf x u v R)).IsFredholm ∧
        (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd c 1 inf x u v R)).index =
          (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index +
            (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).index := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain ω
      hH hHs hc₀ hc₁ hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux'
      hvx' hdvx' hM
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJe hv hvB
  rw [floerConformalSobolevOperator_def] at hDu
  rw [floerSobolevOperator_def] at hDv
  -- The rotation `a' + b' J_t(v)` is invertible, so rotating `D_v` keeps it Fredholm of the same
  -- index.
  obtain ⟨hDv', hindv⟩ :=
    isFredholm_and_index_jetOperator_endModelRotation_comp inf hRot hRot' hFv hDv
  -- The index additivity of the linear gluing at the recentred output end of the capped surface.
  obtain ⟨δ, hδ, R₀, hglue⟩ :=
    exists_forall_ge_isFredholm_and_index_jetOperator_cappedOutputEndGluing_eq hc₀ hc₁ hM hN hMG
      hNG hDu hDv' B
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨hF, hind⟩ := hglue R hR _ hM' hM'B hcore hend
  rw [hindv] at hind
  simp only [floerConformalSobolevOperator_def, floerSobolevOperator_def]
  exact ⟨hF, hind⟩

end TauCeti.SymplecticForm
