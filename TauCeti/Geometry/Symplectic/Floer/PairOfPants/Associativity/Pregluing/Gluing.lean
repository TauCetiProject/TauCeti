/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Error
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Transfer
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# Gluing a Floer cylinder at the output end of the associativity family

The associativity family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` lives on
spheres with three input ends at the moving punctures `c_i = associativityCenter f τ i`, for the
plumbing factor `f = e^{-2πL} / 4`, and an output end at `∞`, read in the positive end chart `φ'_∞`.
Its domain is the plane minus the centers, `U = {z | ∀ i, z ≠ c_i}`, with the cylindrical weight
`ρ = TauCeti.Floer.movingEndsWeight c`. Let `u` solve the Floer equation of `K_τ` on `U`,
converging along the output end to an orbit `x`, and let `v` be a Floer cylinder breaking off there.
Gluing the broken configuration corrects the map `w_R = preglueEnd ∞ x u v R` pre-glued at the
output end (`TauCeti.Floer.preglueEnd`), which is `u` up to the height `R - 1` of the output end and
the translate `v(s - 2R, t)` beyond `R + 1`, to an actual solution of the Floer equation of `K_τ`,
by the Newton iteration along a family of approximate solutions
(`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`) for the metric
`ρ (ds² + dt²)` and `2 < p < ∞`. The weight has bounded geometry and `U` has finite complement
(`TauCeti.Floer.hasBoundedGeometry_movingEndsWeight`,
`TauCeti.finite_compl_setOf_forall_equivRealProdCLM_symm_ne`), so the iteration applies. This file
supplies its inputs at the output end, uniformly in `R`, and the resulting gluing theorems.

* **The output end as a band chart.** The band chart of the output end
  (`TauCeti.Floer.movingEndsOutputBandChart`) has chart `φ'_∞`, which beyond the height `0` lies
  in the region `|w| ≥ 2`. If the centers lie in the disc `|w| ≤ 3 / 2`, as those of the
  associativity path do (`TauCeti.Floer.norm_associativityCenter_le`), the chart lands in `U`
  there, and the conformal factor `r √ρ` of the metric read in it lies between `π` and
  `2π √(16 |ι| + 1)` (`TauCeti.Floer.movingEndsOutputBandChart_chart_mem`,
  `TauCeti.Floer.pi_le_movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight`,
  `TauCeti.Floer.movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight_le`). Far out on the
  output end the associativity datum is `Hout(t) dt`
  (`TauCeti.Floer.associativityPerturbation_zero_add_one_mul_comp_mul_eq_smul_endAngularForm_inf`).
  So the estimates at a translated end of a domain with a band chart
  (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Error`) apply, with no translation.
* **A bounded `t`-derivative in the metric**: `ρ^(-1/2) ∂t w_R` is bounded on `U` independently of
  `R`, for any centers in the disc `|w| ≤ 3 / 2` (in the namespace `TauCeti.Floer`,
  `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le_of_movingEnds`).
* **A small defect**: `ρ^(-1/2) F(w_R)` is `O(e^{-κ R})` in `Lᵖ(U, ρ ds dt)` for every `p`, by
  the theorem in the namespace `TauCeti.SymplecticForm`
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_of_associativity`.
* **Gluing.** Given right inverses of the linearized operator
  `D_{w_R} : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` (`TauCeti.SymplecticForm.floerConformalW1pOperator`)
  of norm at most `C₁` for every large `R`, some `ξ ∈ W^{1,p}_0(U)` of norm at most `C' e^{-κ R}`
  makes `w_R + ξ` a solution of the Floer equation of `K_τ` in jet form almost everywhere on `U`
  (in the namespace `TauCeti.SymplecticForm`,
  `exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_associativity`), and for
  `C^ℓ` data, `1 ≤ ℓ ≤ ∞`, a classical `C^ℓ` solution of it on `U` lies within `C'' e^{-κ R}` of
  `w_R` at every point
  (`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_associativity`, in the same
  namespace). These are the counterparts for the associativity family of the gluing
  theorems at a fixed end of the pair of pants,
  `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add` and
  `TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglueEnd`.

* **Gluing from regular pieces.** If `u` and `v` are regular, that is, the linearized operators
  `D_u : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right
  inverses, then the right inverses along `w_R` bounded independently of `R`
  (`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_associativity`, in
  the namespace `TauCeti.SymplecticForm`) give the classical solutions
  (`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_associativity_of_regular`, in the
  same namespace).

The target is a symplectic vector space.

## Main results

In the namespace `TauCeti.Floer`:

* `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le_of_movingEnds`: the
  `t`-derivative of the map pre-glued at the output end of a sphere with moving input ends, in its
  cylindrical metric, is bounded uniformly in the gluing parameter.

In the namespace `TauCeti.SymplecticForm`:

* `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_of_associativity`:
  the pre-gluing error at the output end for the associativity datum is `O(e^{-κ R})` in
  `Lᵖ(U, ρ ds dt)`.
* `eventually_continuousOn_and_exists_le_preglueEnd_of_associativity`: the inputs of the Newton
  iteration along the maps pre-glued at the output end, uniformly in `R`.
* `exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_associativity`: given
  uniformly bounded right inverses, the pre-glued map is within `C' e^{-κ R}` of a weak solution.
* `exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_associativity`: for `C^ℓ` data, it
  is within `C' e^{-κ R}` of a classical `C^ℓ` solution.
* `exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_associativity_of_regular`: the same
  when `u` and `v` are regular, instead of given uniformly bounded right inverses.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near a pre-glued curve.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open scoped ENNReal NNReal
open TauCeti.Complex (realChart_ofReal_add_one_mul)

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

open Real

/-- The output end chart of a sphere with moving input ends is the positive end chart `φ'_∞`
translated by `(0, 0)`, the form taken by the estimates at a translated end. -/
private theorem movingEndsOutputBandChart_chart_eq_add {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    (movingEndsOutputBandChart c).chart = fun ζ ↦ positiveEndChart inf ζ + ((0 : ℝ), (0 : ℝ)) := by
  rw [movingEndsOutputBandChart_chart]
  funext ζ
  rw [Prod.mk_zero_zero, add_zero]

/-- **The `t`-derivative of the map pre-glued at the output end of a sphere with moving input ends
is bounded uniformly in the gluing parameter.** Let the centers `c i` lie in the disc
`|w| ≤ 3 / 2`, let `u` be differentiable on the plane minus the centers with derivative at most `B`
in the cylindrical metric `ρ (ds² + dt²)` of `ρ = TauCeti.Floer.movingEndsWeight c`, let `v` be
differentiable with derivative at most `B`, of period one in `t`, and let `x` be a loop of period
one with derivative `X`. Suppose that `u ∘ φ'_∞` converges to `x` in `C¹` as `s → ∞`, and `v` to
`x` in `C⁰` as `s → -∞`, at an exponential rate, uniformly for `t ∈ [0, 1]`. Then the
`t`-derivative of the map `w_R = preglueEnd ∞ x u v R` pre-glued at the output end, measured in the
cylindrical metric, is bounded on the plane minus the centers by a constant independent of every
large gluing parameter `R`. This is the counterpart for spheres with moving input ends of
`TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`. -/
theorem exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le_of_movingEnds
    {ι : Type*} [Fintype ι] {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 3 / 2) {x X : ℝ → V}
    (hx : ∀ t, HasDerivAt x (X t) t) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hv : Differentiable ℝ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B C κ : ℝ}
    (hκ : 0 ≤ κ)
    (huB : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      ‖(√(movingEndsWeight c z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s)) :
    ∃ B', ∀ᶠ R in atTop, ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      ‖(√(movingEndsWeight c z))⁻¹ • fderiv ℝ (preglueEnd inf x u v R) z (0, 1)‖ ≤ B' := by
  have h :=
    exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart
    (isWeight_movingEndsWeight c).isOpen (c := ((0 : ℝ) : ℂ)) one_ne_zero
    (movingEndsOutputBandChart c)
    (by
      rw [movingEndsOutputBandChart_chart_eq_add,
        realChart_ofReal_add_one_mul_comp_positiveEndChart])
    (fun _ hζ ↦ movingEndsOutputBandChart_chart_mem hc hζ.le) (Or.inl rfl) pi_pos
    (fun _ hζ ↦ pi_le_movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight hζ)
    (fun _ hζ ↦ movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight_le hc hζ)
    hx hxp hu hv hvp hκ huB hvB
    (by simpa only [realChart_ofReal_add_one_mul, Prod.mk_zero_zero, add_zero,
      comp_apply] using hux)
    (by simpa only [realChart_ofReal_add_one_mul, Prod.mk_zero_zero, add_zero,
      comp_def] using hdux) hvx
  simpa only [Complex.ofReal_zero, preglueAffineEnd_zero_one] using h

end Floer

namespace SymplecticForm

open Floer Real

variable [FiniteDimensional ℝ V] {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jout : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}

/-! ### The pre-gluing error -/

/-- **The pre-gluing error at the output end of the associativity family in `Lᵖ` of the
cylindrical metric.** For `L > 2`, let `Hout` be a `C²` Hamiltonian of period one, with end
Hamiltonian `H'(t, y) = -Hout(-t, y)` in the positive end chart `φ'_∞`, and let `J` be almost
complex structures equal to a continuous family `J_∞(t)` beyond the height `R₁` of the output end.
Let `u` be `C¹` on the plane minus the centers `c_i` of the configuration at `τ` and solve there
the Floer equation of the associativity family `K_τ`, with `u ∘ φ'_∞` converging to a one-periodic
orbit `x` of `H'` in `C¹` at the exponential rate `κ > 0`, and let `v` be a `C¹` Floer cylinder of
period one in `t` for `(J_∞, H')` converging to `x` at the same rate as `s → -∞`. Then for every
exponent `p` and every large `R` the Floer operator of the map `w_R = preglueEnd ∞ x u v R`
pre-glued at the output end, measured in the cylindrical metric `ρ (ds² + dt²)` of
`ρ = TauCeti.Floer.movingEndsWeight c`, is exponentially small: `ρ^(-1/2) F(w_R)` lies in
`Lᵖ(U, ρ ds dt)` with norm at most `C' e^{-κ R}`. This is the counterpart for the associativity
family of the estimate at a fixed end of the pair of pants, in the namespace
`TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le`. -/
theorem
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_of_associativity
    (ω : SymplecticForm V) (hL : 2 < L) (τ : ℝ) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout))
    (hJout : Continuous (uncurry fun t y ↦ (Jout t y).toLinearMap.toContinuousLinearMap))
    (hJoutq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (huF : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * exp (κ * s))
    (p : ℝ≥0∞) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
            z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              y Complex.I)
            (preglueEnd inf x u v R) z) p
          (areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) ∧
        (eLpNorm (fun z ↦ (√(movingEndsWeight
              (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              y Complex.I)
            (preglueEnd inf x u v R) z) p
          (areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))).toReal ≤
          C' * exp (-(κ * R)) := by
  set c := associativityCenter (Real.exp (-(2 * π * L)) / 4) τ
  have hc (i : Fin 3) : ‖c i‖ ≤ 3 / 2 := norm_associativityCenter_le_of_nonneg (by linarith) τ i
  have hHe : positiveEndHamiltonian (fun _ : Puncture ↦ Hout) inf = fun t y ↦ -Hout (-t) y :=
    positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf
  have h :=
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_bandChart
    ω (isWeight_movingEndsWeight c).isOpen
    ((isWeight_movingEndsWeight c).continuousOn.aemeasurable
      (isWeight_movingEndsWeight c).isOpen.measurableSet)
    (c := ((0 : ℝ) : ℂ)) one_ne_zero (movingEndsOutputBandChart c)
    (by
      rw [movingEndsOutputBandChart_chart_eq_add,
        realChart_ofReal_add_one_mul_comp_positiveEndChart])
    (by rw [movingEndsOutputBandChart_scale]; funext ζ; rw [norm_one, one_mul])
    (fun _ hζ ↦ movingEndsOutputBandChart_chart_mem hc hζ.le)
    pi_pos (fun _ hζ ↦ pi_le_movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight hζ)
    (fun _ hζ ↦ movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight_le hc hζ)
    (K := associativityPerturbation H Hout G G' L τ) (H := fun _ ↦ Hout) (T₀ := max R₁ 2)
    (fun w y hw ↦ by
      simpa only [Complex.ofReal_zero] using
        associativityPerturbation_zero_add_one_mul_comp_mul_eq_smul_endAngularForm_inf
          (G := G) (G' := G') (H := H) hL τ hHout ((le_max_right R₁ 2).trans hw) y)
    hHout hHouts
    (fun ζ hζ ↦ by
      simpa only [realChart_ofReal_add_one_mul, Prod.mk_zero_zero, add_zero] using
        hJoutq ζ ((le_max_left R₁ 2).trans hζ))
    hJout (by simpa only [hHe] using hx) hxp hu huF hv hvp (by simpa only [hHe] using hvF) hκ
    (by simpa only [realChart_ofReal_add_one_mul, Prod.mk_zero_zero, add_zero, comp_apply] using
      hux)
    (by simpa only [hHe, realChart_ofReal_add_one_mul, Prod.mk_zero_zero, add_zero, comp_def] using
      hdux) hvx
    (by simpa only [hHe] using hdvx) p
  simpa only [Complex.ofReal_zero, preglueAffineEnd_zero_one] using h

/-! ### Gluing -/

/-- The uniform inputs of the Newton iteration along the maps `w_R = preglueEnd ∞ x u v R`
pre-glued at the output end of the associativity family: for every large `R` the map `w_R` is
continuous on the plane `U` minus the centers, its `t`-derivative in the cylindrical metric is
bounded by a constant `B'` independent of `R`, and its defect for the member `τ` is `O(e^{-κ R})`
in `Lᵖ(U, ρ ds dt)`. -/
theorem eventually_continuousOn_and_exists_le_preglueEnd_of_associativity
    (ω : SymplecticForm V) (hL : 2 < L) (τ : ℝ) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout))
    (hJout : Continuous (uncurry fun t y ↦ (Jout t y).toLinearMap.toContinuousLinearMap))
    (hJoutq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (huF : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ‖(√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
        fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (p : ℝ≥0∞) :
    (∀ᶠ R in atTop, ContinuousOn (preglueEnd inf x u v R) {z : ℝ × ℝ | ∀ i,
      Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) ∧
      (∃ B', ∀ᶠ R in atTop, ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        ‖(√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
          fderiv ℝ (preglueEnd inf x u v R) z (0, 1)‖ ≤ B') ∧
      ∃ CF, ∀ᶠ R in atTop,
        MemLp (fun z ↦ (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
              z))⁻¹ •
            ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd inf x u v R) z) p
            (areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) ∧
          (eLpNorm (fun z ↦ (√(movingEndsWeight
                (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
            ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd inf x u v R) z) p
            (areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))).toReal ≤
            CF * exp (-(κ * R)) := by
  have hc (i : Fin 3) : ‖associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i‖ ≤ 3 / 2 :=
    norm_associativityCenter_le_of_nonneg (by linarith) τ i
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ⟨?_,
    exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le_of_movingEnds hc hx hxp
      (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB hvB hux hdux
      hvx,
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_of_associativity
      ω hL τ hHout hHouts hJout hJoutq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p⟩
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact (contDiffOn_preglueEnd_inf (n := 0) (contDiff_zero.2 hxc) hxp (hv.of_le (by norm_num))
    hvp hR1 (isWeight_movingEndsWeight _).isOpen (hu.of_le (by norm_num))).continuousOn

/-- **Gluing a Floer cylinder at the output end of the associativity family, given uniformly
bounded right inverses.** For `L > 2`, let `u` be a `C¹` solution of the Floer equation of the
associativity family `K_τ` on the plane minus the centers `c_i` of the configuration at `τ`, for
structures `J` equal to `J_∞(t)` beyond the height `R₁` of the output end, with `u ∘ φ'_∞`
converging in `C¹` at the exponential rate `κ > 0` to a one-periodic orbit `x` of the end
Hamiltonian `H'(t, y) = -Hout(-t, y)`, and let `v` be a `C¹` Floer cylinder of the end data, of
period one in `t`, converging to `x` at the same rate as `s → -∞`; let the derivatives of `u` in
the cylindrical metric `ρ (ds² + dt²)` and of `v` be bounded. Let `2 < p < ∞`, and let the data
satisfy the bounds of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`. Suppose that for every
large `R` the linearized operator `D_{w_R} : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` along the map
`w_R = preglueEnd ∞ x u v R` pre-glued at the output end has a right inverse of norm at most `C₁`.
Then for every large `R` there is `ξ ∈ W^{1,p}_0(U)` of norm at most `C' e^{-κ R}` such that
`w_R + ξ` solves the Floer equation of `K_τ` in jet form, read in the orthonormal frame of the
cylindrical metric, almost everywhere on `U`. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_associativity
    (ω : SymplecticForm V) (hL : 2 < L) (τ : ℝ) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout))
    (hJout : Continuous (uncurry fun t y ↦ (Jout t y).toLinearMap.toContinuousLinearMap))
    (hJoutq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (huF : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ‖(√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
        fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)))
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G'') ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
    {CJ : ℝ} {K M N P : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith N (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I) z)
      (G'' z y) y)
    (hG'K : ∀ z y, ‖G'' z y‖ ≤ M) (hG'L : ∀ z, LipschitzWith P (G'' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
        Complex.I)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ i,
          Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
        W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
      (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
      ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧
      ∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
        (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
              fderiv ℝ (preglueEnd inf x u v R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
              Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.1 +
          (J z (preglueEnd inf x u v R z +
              continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z)).toLinearMap
            ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                fderiv ℝ (preglueEnd inf x u v R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
                Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.2) +
          ω.floerConformalZerothOrder
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              y Complex.I) z
            (preglueEnd inf x u v R z +
              continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z) = 0 := by
  -- The map `w_R` is continuous, its `t`-derivative in the cylindrical metric is bounded
  -- uniformly in `R`, and its defect is `O(e^{-κ R})`.
  obtain ⟨hw, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩ :=
    eventually_continuousOn_and_exists_le_preglueEnd_of_associativity ω hL τ hHout hHouts hJout
      hJoutq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB p
  exact ω.exists_eventually_exists_norm_le_ae_floerConformal_add (G' := fun _ ↦ G'')
    (hasBoundedGeometry_movingEndsWeight _) (finite_compl_setOf_forall_equivRealProdCLM_symm_ne _)
    hκ hw hB' hp hpt hCF hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG)
    (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ

/-- **Gluing a Floer cylinder at the output end of the associativity family gives classical
solutions.** Under the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_associativity`, with
`1 ≤ ℓ ≤ ∞` and `L > 4`, let moreover `u` and `v` be of class `C^ℓ`, the Hamiltonians `H i`,
`Hout`, `G` and `G'` of class `C^(ℓ+1)` and of period one, and the structures `J` of class `C^ℓ` on
`U × V`, for the plane `U` minus the centers. Suppose that for every large `R` the linearized
operator `D_{w_R} : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` along the map `w_R = preglueEnd ∞ x u v R`
pre-glued at the output end has a right inverse of norm at most `C₁`. Then for every large `R`
there is a map `w`, of class `C^ℓ` on `U`, which solves the Floer equation of the associativity
family `K_τ` at every point of `U` and lies within `C' e^{-κ R}` of `w_R` at every point of the
plane. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_associativity
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hL : 4 < L) (τ : ℝ)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ (ℓ + 1) (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ (ℓ + 1) (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ (ℓ + 1) (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContDiff ℝ (ℓ + 1) (uncurry G'))
    (hJout : Continuous (uncurry fun t y ↦ (Jout t y).toLinearMap.toContinuousLinearMap))
    (hJoutq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ ℓ u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (huF : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u z = 0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ‖(√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
        fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G'') ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
    {CJ : ℝ} {K M N P : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith N (J' z))
    (hGd : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I) z)
      (G'' z y) y)
    (hG'K : ∀ z y, ‖G'' z y‖ ≤ M) (hG'L : ∀ z, LipschitzWith P (G'' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
        Complex.I)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ i,
          Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
        W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
      (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w {z : ℝ × ℝ | ∀ i,
        Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ∧
      (∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I) w z = 0) ∧
      ∀ z, ‖w z - preglueEnd inf x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : (2 : ℕ∞) ≤ ℓ + 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr
  -- The associativity datum is of class `C^(ℓ+1)` off the centers.
  have hKℓ (w : ℂ) : ContDiffOn ℝ (ℓ + 1)
      (uncurry fun z x ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x w)
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ) := fun q hq ↦
    (contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's hL hq.1 q.2
      w).contDiffWithinAt
  obtain ⟨-, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩ :=
    eventually_continuousOn_and_exists_le_preglueEnd_of_associativity ω (by linarith) τ hHout
      (hHouts.of_le (WithTop.coe_le_coe.2 h2)) hJout hJoutq hx hxp (hu.of_le hℓ') huF
      (hv.of_le hℓ') hvp hvF hκ hux hdux hvx hdvx huB hvB p
  -- The orbit `x` is as regular as the end Hamiltonian, so `w_R` is `C^ℓ` off the centers.
  have hHe : positiveEndHamiltonian (fun _ : Puncture ↦ Hout) inf = fun t y ↦ -Hout (-t) y :=
    positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf
  have hxℓ : ContDiff ℝ ℓ x := (ω.contDiff_of_hasDerivAt_hamiltonianVectorField
    (hHe ▸ contDiff_uncurry_positiveEndHamiltonian (H := fun _ ↦ Hout) (q := inf) hHouts)
    hx).of_le le_self_add
  refine ω.exists_eventually_exists_floerOperator_eq_zero (G' := fun _ ↦ G'')
    (hasBoundedGeometry_movingEndsWeight _) (finite_compl_setOf_forall_equivRealProdCLM_symm_ne _)
    hℓ hκ ?_ hB' hp hpt hCF hJℓ (fun _ ↦ hKℓ 1) (fun _ ↦ hKℓ Complex.I) hJ'c (fun _ ↦ hG'c) hJC
    hJ hJ'K hJ'L (fun _ ↦ hGd) (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact contDiffOn_preglueEnd_inf hxℓ hxp hv hvp hR1 (isWeight_movingEndsWeight _).isOpen hu

/-- **Gluing a Floer cylinder at the output end of the associativity family from regular pieces.**
Under the hypotheses of
`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_associativity`, with the end
structures `J_∞(t)` of class `C¹` and essentially bounded coefficients of the linearized operators
along `u` and `v`, suppose instead of uniformly bounded right inverses along
the pre-glued maps that `u` and `v` are regular: the linearized operators
`D_u : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` of the cylindrical metric on the plane `U` minus the centers
and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses. Then for every large `R` there is a
map `w`, of class `C^ℓ` on `U`, which solves the Floer equation of the associativity family `K_τ`
at every point of `U` and lies within `C' e^{-κ R}` of the map `w_R = preglueEnd ∞ x u v R`
pre-glued at the output end at every point of the plane. The right inverses along `w_R` are those
of `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_associativity`.
This is the counterpart for the associativity family of
`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular`. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_associativity_of_regular
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hL : 4 < L) (τ : ℝ)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ (ℓ + 1) (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ (ℓ + 1) (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ (ℓ + 1) (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContDiff ℝ (ℓ + 1) (uncurry G'))
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ ℓ u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (huF : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u z = 0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ‖(√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
        fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G'') ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
    {CJ : ℝ} {K M N P : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith N (J' z))
    (hGd : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I) z)
      (G'' z y) y)
    (hG'K : ∀ z y, ‖G'' z y‖ ≤ M) (hG'L : ∀ z, LipschitzWith P (G'' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
        Complex.I)) y)
    {Qu : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
      W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p}
    (hQu : (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w {z : ℝ × ℝ | ∀ i,
        Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ∧
      (∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I) w z = 0) ∧
      ∀ z, ‖w z - preglueEnd inf x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ℓ + 1 := by
    have : (2 : ℕ∞) ≤ ℓ + 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ ℓ + 1 := by gcongr
    exact_mod_cast this
  have hU :=
    (isWeight_movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)).isOpen
  -- Beyond the height `0` of the output end the chart misses the centers, where `u` solves the
  -- Floer equation.
  have hmem {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) : positiveEndChart inf ζ ∈ {z : ℝ × ℝ | ∀ i,
      Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} :=
    fun i ↦ equivRealProdCLM_symm_positiveEndChart_inf_ne_associativityCenter (by linarith) τ hζ i
  -- The regular pieces give uniformly bounded right inverses along the pre-glued maps.
  obtain ⟨C₁, hQ⟩ :=
    exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_associativity ω
      hL τ hH (fun i ↦ (hHs i).of_le h2) hHout (hHouts.of_le h2) hG (hGs.of_le h2) hG'
      (hG's.of_le h2) hJout
      (fun z hz y ↦ (hJℓ.contDiffAt (prod_mem_nhds (hU.mem_nhds hz) univ_mem)).of_le hℓ')
      (R₁ := max R₁ 0) (fun ζ hζ ↦ hJoutq ζ ((le_max_left _ _).trans hζ)) hx hxp (hu.of_le hℓ')
      (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff J _ _ u _).1
        (huF _ (hmem ((le_max_right _ _).trans hζ))))
      (hv.of_le hℓ') hvp hvF hvBv hκ hux hdux hvx hdvx hM hp.le hpt hQu hQv
  exact exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_associativity ω hℓ hL τ hH hHs
    hHout hHouts hG hGs hG' hG's hJout.continuous hJoutq hx hxp hu huF hv hvp hvF hκ hux hdux hvx
    hdvx huB hvB hp hpt hJℓ hJ'c hG'c hJC hJ hJ'K hJ'L hGd hG'K hG'L hKs hKt hQ

end SymplecticForm

end TauCeti
