/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Linearization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine
import TauCeti.Geometry.Symplectic.Floer.Sobolev.BandChart
import TauCeti.MeasureTheory.Function.Holder

/-!
# Linear gluing at the output end of a sphere with moving input ends

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, with an
output end at `∞` charted by the positive end chart `φ'_∞` of the pair of pants, in the real
coordinates `ℝ × ℝ ≃ ℂ`; the associativity family of the pair-of-pants product lives on such
spheres. Its linearized Floer operators are realized on `W^{1,2}_0` of the cylindrical weight
`ρ = TauCeti.Floer.movingEndsWeight c`. Let `u` solve the Floer equation far out on the output end,
where the data are those of the output end of a pair of pants, and converge there to an orbit `x`,
and let `v` be a Floer cylinder breaking off there. Gluing the broken configuration starts from
the map `w_R = preglueEnd ∞ x u v R` pre-glued at the output end (`TauCeti.Floer.preglueEnd`),
which is `u` up to the height `R - 1` of the end and the translate `v(s - 2R, t)` beyond `R + 1`.
The Newton iteration that corrects `w_R` to a solution needs a right inverse of the linearized
operator `D_{w_R}` whose norm does not depend on `R`.

This file proves that if `D_u` and the linearized operator `D_v` of the end datum along `v` have
bounded right inverses, then so does `D_{w_R}` for every large `R`, with a bound independent of `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_movingEnds`,
in the namespace `TauCeti.SymplecticForm`). It applies the linear gluing estimate at an end of a
sphere with moving input ends,
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing`, whose hypotheses
on the coefficient fields are checked here: the coefficient field of `D_{w_R}` is *glued* from
those of `D_u` and of `D_v`
(`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds`).

* **The weight.** Far out on the output end the sphere with moving input ends and the pair of pants
  share the chart `φ'_∞` but not the weight. Read along the chart, the coefficient field does not
  depend on the weight
  (`TauCeti.SymplecticForm.floerConformalJetCoeff_comp_transferCoeff_eq_of_pos`), so the estimates
  in the chart along the pre-glued pair of pants apply unchanged
  (`TauCeti.SymplecticForm.eventually_forall_norm_floerConformalJetCoeff_preglueEnd_comp_sub_le`,
  `TauCeti.SymplecticForm.floerConformalJetCoeff_preglueEnd_comp_eq_of_add_one_lt`).
* **Back on the sphere.** Closeness in the chart becomes closeness on the sphere through the inverse
  of the jet coefficient of the transfer, of norm at most `2` where `r √ρ ≥ 1`
  (`TauCeti.SymplecticForm.memLp_and_ae_floerConformalJetCoeff_preglueEnd_of_chart`). For the
  weight of the sphere with moving input ends `r √ρ ≥ 1` on the part `s ≥ 0` of the output end
  (`TauCeti.Floer.one_le_positiveEndBandChart_scale_mul_sqrt_movingEndsWeight`), since there
  `ρ ≥ (1 + |w|²)⁻¹`, `r = 2π |w|` and `|w| ≥ 2`.

The target is a symplectic vector space. The input ends and the index of `D_{w_R}` are not treated
here.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product, and on gluing Floer cylinders to their ends.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal

namespace TauCeti

namespace Floer

/-- **The conformal scale of the output end against the weight of a sphere with moving input
ends.** On the part `s ≥ 0` of the output end, the conformal scale `r = 2π |w|` of the positive end
chart `φ'_∞` at the point `w = φ'_∞(ζ)` and the cylindrical weight `ρ` of a sphere with moving
input ends satisfy `r √ρ ≥ 1`: there `|w| ≥ 2` and `ρ(w) ≥ (1 + |w|²)⁻¹`. -/
theorem one_le_positiveEndBandChart_scale_mul_sqrt_movingEndsWeight {ι : Type*} [Fintype ι]
    (c : ι → ℂ) {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    1 ≤ (positiveEndBandChart inf).scale ζ *
      √(movingEndsWeight c ((positiveEndBandChart inf).chart ζ)) := by
  rw [positiveEndBandChart_scale, positiveEndBandChart_chart, positiveEndChartScale_apply,
    endCenter_inf, sub_zero]
  set d := ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖
  have hd : 2 ≤ d := by
    have h := norm_equivRealProdCLM_symm_positiveEndChart_inf ζ.1 ζ.2
    rw [Prod.mk.eta] at h
    rw [show d = 2 * Real.exp (2 * Real.pi * ζ.1) from h]
    nlinarith [Real.one_le_exp (by positivity : 0 ≤ 2 * Real.pi * ζ.1)]
  -- The weight is at least the term `(1 + |w|²)⁻¹` of the output end.
  have hρ : (1 + d ^ 2)⁻¹ ≤ movingEndsWeight c (positiveEndChart inf ζ) := by
    rw [movingEndsWeight_apply]
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      inv_nonneg.2 (sq_nonneg ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) - c i‖)
    linarith
  have hsq : 1 ≤ (2 * Real.pi * d) ^ 2 * movingEndsWeight c (positiveEndChart inf ζ) := by
    have hπ : 4 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    have h1 : 1 + d ^ 2 ≤ (2 * Real.pi * d) ^ 2 := by
      rw [mul_pow, mul_pow]
      nlinarith [sq_nonneg d]
    calc (1 : ℝ) = (1 + d ^ 2) * (1 + d ^ 2)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ (2 * Real.pi * d) ^ 2 * movingEndsWeight c (positiveEndChart inf ζ) :=
        mul_le_mul h1 hρ (by positivity) (by positivity)
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi * d), ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.one_le_sqrt.2 hsq

end Floer

namespace SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]

/-- Read in the chart `φ'_∞` of the output end, the coefficient field on conformal jets of any Floer
data for the weight of a sphere with moving input ends is that for the cylindrical weight of the
pair of pants (`floerConformalJetCoeff_comp_transferCoeff_eq_of_pos`). -/
private theorem floerConformalJetCoeff_movingEndsWeight_comp_transferCoeff (ω : SymplecticForm V)
    (c : ι → ℂ) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (f : ℝ × ℝ → V)
    (ζ : ℝ × ℝ) :
    (ω.floerConformalJetCoeff (movingEndsWeight c) J Ks Kt f (positiveEndChart inf ζ)).comp
        ((positiveEndBandChart inf).transferCoeff (movingEndsWeight c) (fun _ ↦ 1) ζ) =
      (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt f (positiveEndChart inf ζ)).comp
        ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) := by
  have h := ω.floerConformalJetCoeff_comp_transferCoeff_eq_of_pos (positiveEndBandChart inf) J Ks
    Kt f (fun _ ↦ 1) (ρ₁ := movingEndsWeight c) (ρ₂ := cylindricalWeight)
    (movingEndsWeight_pos c _) (by
      rw [positiveEndBandChart_chart]
      exact Real.sqrt_pos.1 (sqrt_cylindricalWeight_positiveEndChart_pos inf ζ))
  rwa [positiveEndBandChart_chart] at h

/-- **The linearized operator along a sphere with moving input ends pre-glued at its output end is
glued.** Let `c` be centers in the disc `|w| ≤ 2 exp (2π)`, so that beyond the height `1` the
output end misses them. Let `(J, K_s, K_t)` be data on the sphere minus the centers, `J` of class
`C¹` and `K_s`, `K_t` of class `C²`, which beyond the height `T₀ ≥ 2` of the output end are the
structures `J_∞(t)` and the datum of the output end of a pair of pants with period-one `C²`
Hamiltonians `H_q`. Let `u`, `C¹` on the sphere minus the centers, solve the Floer equation beyond
the height `T₀` of the output end, and let `v` be a `C¹` Floer cylinder of the end datum
`H'_∞(t) dt`, of period one in `t`, with bounded coefficients. Suppose that `U = u ∘ φ'_∞`
converges to an orbit `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as
`s → -∞`, and that the coefficient field of `D_u` for the weight `ρ = movingEndsWeight c` is
essentially bounded.

Then the rotated operator `N` of `D_v` is essentially bounded, the coefficient field of `D_u` read
in the end chart and `N` at `s = -∞` converge to the end model of `x`, and there is a bound `B`
such that, for every `δ > 0` and every large `R`, the coefficient field of `D_{w_R}` along
`w_R = preglueEnd ∞ x u v R` is essentially bounded by `B`, within `δ` of that of `D_u` below the
height `R` of the output end, and, read in the end chart, within `δ` of the translate
`N(s - 2R, t)` beyond it: the hypotheses of the linear gluing estimate at the output end. -/
theorem exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 2 * Real.exp (2 * Real.pi))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})) :
    MemLp (fun ζ ↦ (endModelRotation inf (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ)) ∞ StripSobolev.stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (positiveEndChart inf (s, t))).comp
          ((positiveEndBandChart inf).transferCoeff (movingEndsWeight c) (fun _ ↦ 1) (s, t)))
      (fun t ↦ endModelCoeff inf (fun t ↦ Jq t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
          (0, t)) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation inf (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ))
      (fun t ↦ endModelCoeff inf (fun t ↦ Jq t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
          (0, t)) atBot (Icc 0 1) ∧
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd inf x u v R)) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) ∧
      (∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
        ‖ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd inf x u v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
        (positiveEndCoord inf z).1 < R →
        ‖ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd inf x u v R) z -
          ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd inf x u v R) (positiveEndChart inf ζ)).comp
              ((positiveEndBandChart inf).transferCoeff (movingEndsWeight c) (fun _ ↦ 1) ζ) -
          (endModelRotation inf (fun t ↦ Jq t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v
                (ζ.1 - 2 * R, ζ.2))‖ ≤ δ) := by
  have hΩ := isWeight_movingEndsWeight c
  have hx1 : ContDiff ℝ 1 x := ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField
    ((contDiff_uncurry_positiveEndHamiltonian hHs).of_le one_le_two) hx
  have hHs' : ∀ t, ContDiff ℝ 2 (H inf t) := fun t ↦ hHs.comp (contDiff_const.prodMk contDiff_id)
  -- Beyond the height `1` the output end lies in the sphere minus the centers.
  have huq (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) : ContDiffAt ℝ 1 u (positiveEndChart inf ζ) :=
    hu.contDiffAt (hΩ.isOpen.mem_nhds fun i ↦
      equivRealProdCLM_symm_positiveEndChart_inf_ne hc (by linarith) i)
  -- Read in the end chart, the coefficient fields of the two weights agree.
  have hρ := floerConformalJetCoeff_movingEndsWeight_comp_transferCoeff ω c
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
  obtain ⟨hUx, hdUx, hvx, hdvx⟩ :=
    tendstoUniformly_of_exp_bounds ω hH hxp hvp hκ hux' hdux' hvx' hdvx'
  obtain ⟨hRot, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  obtain ⟨BM, hMae⟩ : ∃ BM, ∀ᵐ z ∂volume.restrict
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      ‖ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  refine ⟨hRot.clm_comp ∞ hFv, ?_,
    tendstoUniformlyOn_endModelRotation_comp_floerJetCoeff ω hH hHs hJq hJqp hx1.continuous hxp
      hvx hdvx, max (BM + 1) (2 * ((1 + Bv) * Bv + 1)), fun δ hδ ↦ ?_⟩
  · simpa only [hρ] using tendstoUniformlyOn_floerConformalJetCoeff_comp_transferCoeff ω hH hHs hJq
      hJeq hK hx huq hF hUx hdUx
  filter_upwards [eventually_forall_norm_floerConformalJetCoeff_preglueEnd_comp_sub_le ω hH hHs
    hJq hJqp hT₀ hJeq hK hx hxp huq hF hv hvp (fun z _ ↦ hvF z) (fun ζ _ ↦ hvB ζ) hUx hdUx hvx
    hdvx hκ hux' hdux' hvx' hdvx' (by positivity : 0 < min δ 1 / 2),
    eventually_ge_atTop (T₀ + 2)] with R hRn hRbig
  have hR1 : 1 ≤ R := by linarith
  refine memLp_and_ae_floerConformalJetCoeff_preglueEnd_of_chart ω hΩ hJ hKs hKt
    (fun ζ hζ ↦ one_le_positiveEndBandChart_scale_mul_sqrt_movingEndsWeight c (by linarith))
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) (contDiffOn_preglueEnd_inf hx1 hxp hv hvp hR1 hΩ.isOpen hu)
    (N := fun ζ ↦ (endModelRotation inf (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
      (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ))
    (norm_endModelRotation_comp_floerJetCoeff_le ω hvB) hMae hδ fun ζ hζ ht ↦ ?_
  rw [hρ, hρ]
  -- On the neck the estimates in the chart apply; beyond it `w_R` is the translate of `v`.
  rcases le_or_gt ζ.1 (R + 1) with hζN | hζN
  · exact hRn ζ hζ hζN ht
  · refine ⟨fun h ↦ absurd h (by linarith), fun _ ↦ ?_⟩
    rw [floerConformalJetCoeff_preglueEnd_comp_eq_of_add_one_lt ω
      (Hv := fun p ↦ positiveEndHamiltonian H inf p.2)
      (fun f ζ hζ hf ↦ norm_floerConformalJetCoeff_comp_sub_le_of_end ω hH hHs' (hT₀.trans hζ)
        (hJeq ζ hζ) (hK ζ hζ).1 (hK ζ hζ).2 hf)
      hx1 hxp huq hv hvp hvF hR1 (by linarith) hζN, sub_self, norm_zero]
    positivity

/-- **Uniformly bounded right inverses along a sphere with moving input ends pre-glued at its
output end.** Let the centers `c i` and nonzero scales `a i` of a sphere with moving input ends be
such that the discs `|w - c i| < |a i| / 2` are pairwise disjoint and lie in the disc
`|w| ≤ 2 exp (2π)`. Let `(J, K_s, K_t)`, `u`, `x` and `v` be as in
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds`: data on the
sphere minus the centers which are those of the output end of a pair of pants beyond the height
`T₀ ≥ 2` of the output end, a map `u` solving the Floer equation there and converging
exponentially to the orbit `x`, and a Floer cylinder `v` of the end datum breaking off there. If
the linearized operators `D_u : W^{1,2}_0 → L²` on the sphere minus the centers, for the weight
`movingEndsWeight c`, and `D_v : W^{1,2}(ℝ × S¹) → L²` have bounded right inverses, then there is
a constant `C₁` such that for every large gluing parameter `R` the linearized operator along
`w_R = preglueEnd ∞ x u v R` has a right inverse of norm at most `C₁`. -/
theorem exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_movingEnds
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)}
    (hQu : (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
        ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c),
      (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨-, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds ω hH hHs
      hJq hJqp (fun i ↦ by linarith [hout i, norm_nonneg (a i)]) hJ hT₀ hJeq hKs hKt hK hx hxp hu
      hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  -- The band chart of the output end is the positive end chart `φ'_∞`, with the same transfer.
  have hT : (movingEndBandChart c a none fun i _ ↦ ha i).transferCoeff (V := V)
      (movingEndsWeight c) (fun _ ↦ 1) =
      (positiveEndBandChart inf).transferCoeff (movingEndsWeight c) (fun _ ↦ 1) := by
    funext ζ
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [ConformalBandChart.transferCoeff_apply, movingEndBandChart_chart,
      movingEndChart_none, movingEndBandChart_scale, movingEndCenter_none,
      positiveEndBandChart_chart, positiveEndBandChart_scale, positiveEndChartScale_apply,
      endCenter_inf]
  -- The linear gluing estimate at the output end, with the right inverse of `D_v` after the
  -- inverse rotation.
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ := exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing
    ha hsep hout none hM (hRot.clm_comp ∞ hFv) (by simpa only [movingEndChart_none, hT] using hMG)
    hNG (Q₁ := Qu) (by rwa [floerConformalSobolevOperator_def] at hQu)
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg inf _ ζ)
      (by rwa [floerSobolevOperator_def] at hQv)) B
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ hM' hM'B (by simpa only [movingEndCoord_none] using hcore)
    (by simpa only [movingEndChart_none, hT] using hend)
  exact ⟨Q, by rwa [floerConformalSobolevOperator_def], hQn⟩

end SymplecticForm

end TauCeti
