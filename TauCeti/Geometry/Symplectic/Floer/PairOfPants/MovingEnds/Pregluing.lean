/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Integral
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds
import TauCeti.Topology.Separation.Basic

/-!
# Patching the estimate of the formal adjoint on a sphere with moving input ends at a long neck

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, with
nonzero scales `a i`, and an output end at `∞`; its ends `e` are charted by
`TauCeti.Floer.movingEndChart c a e`, with longitudinal coordinate
`TauCeti.Floer.movingEndCoord c a e`. The associativity family of the pair-of-pants product lives
on such spheres. Gluing a Floer cylinder `v` that breaks off an end `e` of a solution `u` starts
from a pre-glued map `w`, which is `u` up to some height of the end and close to the translate of
`v` far out. The Newton iteration that corrects `w` to a solution needs a right inverse of the
linearized operator along `w` whose norm does not depend on the gluing parameter, and for regular
`u` and `v` it comes from an injectivity estimate for the formal adjoint `D^*_w`
(`TauCeti.SymplecticForm.floerLinearizationAdjoint`) with a constant independent of the gluing
parameter.

The energy of a covector field `η` is `TauCeti.SymplecticForm.adjointEnergy` for the end charts
`movingEndChart c a` beyond a height `T` and the truncation `Σ_T`
(`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`) as core, as in the semi-Fredholm
estimate of the adjoint on spheres with moving input ends. The adjoint is measured by
`∫ ρ⁻¹ ‖D^* η‖²` for the cylindrical weight `ρ` of the sphere
(`TauCeti.Floer.movingEndsWeight`). This file patches the injectivity estimate along `w` together
from two pieces:

* **the near part**, where `w = u`, from the injectivity estimate for `D^*_u` on all of the sphere,
  which expresses that `u` is regular;
* **the far part** of the end `e`, from an estimate for covector fields supported beyond a height
  `r` of the end, which is a hypothesis here.

The covector field is cut as `η = f η + (1 - f) η` by the cutoff `f = ψ((s_e - s₀) / (s₁ - s₀))`
of the longitudinal coordinate `s_e` of the end, for the smooth transition function `ψ`, rising
from `0` to `1` on a neck `[s₀, s₁]`. Read in the end chart, the error `D^*(f η) - f D^* η` is
`-(ψ' / det dψ_e) η'` for `η` read in the chart, and in `∫ ρ⁻¹ ‖·‖²` one Jacobian is absorbed by
the change of variables and the other by `ρ⁻¹ ≤ det dψ_e`: on the input end `i`,
`ρ⁻¹ ≤ |z - c i|²` and `det dψ_i = 4π² |z - c i|²`, and on the output end, beyond the height `0`,
`ρ⁻¹ ≤ 1 + |z|² ≤ 2 |z|²` and `det dφ'_∞ = 4π² |z|²`
(`TauCeti.Floer.inv_movingEndsWeight_le_det_fderiv_movingEndChart`). The ends of the sphere
overlap below the height `1`, so the patching runs at heights `T ≥ 1`, beyond which they are
disjoint (`TauCeti.Floer.movingEndCoord_le_one_of_ne`). The splitting of the energy, the absorption
of the error at a long neck and the transfer of the estimate of the near piece from `u` to `w` are
those of `TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching`.

## Main results

* `TauCeti.Floer.integrableOn_sobolevDensity_covectorPullback_movingEndChart`: read in an end
  chart, the energy density of a covector field with compact support in the sphere is integrable
  on every half-cylinder.
* `TauCeti.Floer.inv_movingEndsWeight_le_det_fderiv_movingEndChart`: beyond the height `0` of an
  end, the inverse of the cylindrical weight is at most the Jacobian of the end chart.
* `TauCeti.Floer.norm_sq_le_mul_inv_movingEndsWeight_of_two_lt_movingEndCoord_none` and
  `TauCeti.Floer.norm_sub_sq_le_mul_inv_movingEndsWeight_of_pos_movingEndCoord_some`: far out on
  an end, the Jacobian weights `|z|²` and `|z - c i|²` of the end charts are at most constant
  multiples of the inverse of the cylindrical weight.
* `adjointEnergy_movingEndChart_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq`, in the
  namespace `TauCeti.SymplecticForm`: if `w` agrees with `u` near the part `s_e ≤ s₁` of the
  sphere, `D^*_u` satisfies the injectivity estimate with constant `C₀`, `D^*_w` controls with
  constant `C₁` the energy in the chart of the end `e` of covector fields supported in `s_e > r`,
  and `8 (C₀ + C₁) M² ≤ (s₁ - s₀)²` with `1 ≤ T ≤ r < s₀`, then `D^*_w` satisfies the injectivity
  estimate with constant `8 (C₀ + C₁)`.

The target is a symplectic vector space. The estimate on the far part, the Sobolev completion and
the right inverse along `w` are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product, and on gluing Floer cylinders to their ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology Real
open TauCeti.Complex (realChart contDiff_realChart)

namespace TauCeti

namespace Floer

variable {ι : Type*} {c a : ι → ℂ}

/-! ### The end charts -/

/-- Beyond the height `1` of the output end or the height `0` of an input end, a point of the end
chart lies in the plane minus the centers. -/
private theorem movingEndChart_mem (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) {ζ : ℝ × ℝ}
    (hζ : 1 < ζ.1) :
    movingEndChart c a e ζ ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
  cases e with
  | none =>
    rw [movingEndChart_none]
    exact equivRealProdCLM_symm_positiveEndChart_inf_ne
      (fun j ↦ by linarith [hout j, norm_nonneg (a j)]) hζ
  | some i =>
    rw [movingEndChart_some]
    exact equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha i)
      (zero_lt_one.trans hζ)

/-- Read in an end chart, the energy density of a `C¹` covector field with compact support in the
plane minus the centers is integrable on every half-cylinder. -/
theorem integrableOn_sobolevDensity_covectorPullback_movingEndChart
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : ℝ × ℝ → V → V →L[ℝ] V}
    {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hw : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ContDiffAt ℝ 1 w z)
    (e : Option ι) {θ : ℝ × ℝ → V →L[ℝ] ℝ} (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    (hθS : tsupport θ ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) (b : ℝ) :
    IntegrableOn (sobolevDensity (covectorPullback (movingEndChart c a e) J w θ))
      (Ioi b ×ˢ Icc (0 : ℝ) 1) := by
  cases e with
  | none =>
    rw [movingEndChart_none]
    exact integrableOn_sobolevDensity_covectorPullback_positiveEndChart_inf
      (fun z hz ↦ hJ z (hθS hz)) (fun z hz ↦ hw z (hθS hz)) hθ hθc b
  | some i =>
    rw [movingEndChart_some]
    exact integrableOn_sobolevDensity_covectorPullback_realChart_add_mul_cylindricalEndLift
      (fun z hz ↦ hJ z (hθS hz)) (fun z hz ↦ hw z (hθS hz)) hθ (a i)
      (fun h ↦ hθS h i (Complex.equivRealProdCLM.symm_apply_apply (c i))) b

/-! ### The weight on the ends -/

section Weight

variable [Fintype ι]

/-- **The weight on the ends.** Beyond the height `0` of an end of a sphere with moving input ends,
the inverse of its cylindrical weight is at most the Jacobian of the end chart: on the input end
`i`, `ρ⁻¹ ≤ |z - c i|²` and the Jacobian is `4π² |z - c i|²`; on the output end, `|z| ≥ 2`, so
`ρ⁻¹ ≤ 1 + |z|² ≤ 2 |z|²` and the Jacobian is `4π² |z|²`. -/
theorem inv_movingEndsWeight_le_det_fderiv_movingEndChart (ha : ∀ i, a i ≠ 0) (e : Option ι)
    {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    (movingEndsWeight c (movingEndChart c a e ζ))⁻¹ ≤ (fderiv ℝ (movingEndChart c a e) ζ).det := by
  have hπ : 2 ≤ 4 * π ^ 2 := by nlinarith [Real.two_le_pi]
  cases e with
  | none =>
    rw [movingEndChart_none, det_fderiv_positiveEndChart, endCenter_inf, sub_zero]
    set z := Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)
    have hz : ‖z‖ = 2 * Real.exp (2 * π * ζ.1) := by
      rw [← norm_equivRealProdCLM_symm_positiveEndChart_inf ζ.1 ζ.2]
    have hz2 : 2 ≤ ‖z‖ := by
      rw [hz]
      nlinarith [Real.one_le_exp (by positivity : 0 ≤ 2 * π * ζ.1)]
    -- The weight is at least `(1 + |z|²)⁻¹`.
    have hρ : (1 + ‖z‖ ^ 2)⁻¹ ≤ movingEndsWeight c (positiveEndChart inf ζ) := by
      rw [movingEndsWeight_apply]
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
        inv_nonneg.2 (sq_nonneg ‖z - c j‖)
      linarith
    refine (inv_le_of_inv_le₀ (by positivity) hρ).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hπ (sq_nonneg ‖z‖)]
  | some i =>
    rw [movingEndChart_some, det_fderiv_realChart_add_mul_cylindricalEndLift]
    set z := Complex.equivRealProdCLM.symm
      (realChart (fun w ↦ c i + a i * zero.cylindricalEndLift w) ζ)
    have hd : 0 < ‖z - c i‖ := by
      rw [norm_equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_sub]
      have := norm_pos_iff.2 (ha i)
      positivity
    refine (inv_le_of_inv_le₀ (by positivity) (inv_norm_sub_sq_le_movingEndsWeight i _)).trans ?_
    nlinarith [sq_nonneg ‖z - c i‖]

/-- **The weight far out on the output end.** If every center satisfies `|c i| ≤ 2 exp (2π)`, then
beyond the height `2` of the output end `|z| ≥ 2 |c i|` for every center, so
`|z|² ≤ (4 |ι| + 1) ρ⁻¹` for the cylindrical weight `ρ`. -/
theorem norm_sq_le_mul_inv_movingEndsWeight_of_two_lt_movingEndCoord_none
    (hc : ∀ i, ‖c i‖ ≤ 2 * Real.exp (2 * π)) {z : ℝ × ℝ} (hz : 2 < movingEndCoord c a none z) :
    ‖Complex.equivRealProdCLM.symm z‖ ^ 2 ≤
      (4 * Fintype.card ι + 1) * (movingEndsWeight c z)⁻¹ := by
  have hz0 := equivRealProdCLM_symm_ne_zero_of_pos_movingEndCoord_none (by linarith)
  rw [movingEndCoord_none] at hz
  have hz' := (lt_fst_positiveEndCoord_inf_iff hz0).1 hz
  -- `|z| > 2 exp (4π) ≥ 4 exp (2π) ≥ 2 |c i|`.
  have he : 2 * Real.exp (2 * π) ≤ Real.exp (2 * π * 2) := by
    have h2 : 2 ≤ Real.exp (2 * π) := by
      linarith [Real.add_one_le_exp (2 * π), Real.two_le_pi]
    calc 2 * Real.exp (2 * π) ≤ Real.exp (2 * π) * Real.exp (2 * π) := by nlinarith
      _ = Real.exp (2 * π * 2) := by rw [← Real.exp_add]; ring_nf
  have hci (i : ι) : 2 * ‖c i‖ ≤ ‖Complex.equivRealProdCLM.symm z‖ := by linarith [hc i]
  rw [← div_eq_mul_inv, le_div_iff₀ (movingEndsWeight_pos c z), mul_comm]
  exact movingEndsWeight_mul_norm_sq_le hci

/-- **The weight on an input end.** If the discs `|w - c j| < |a j| / 2` are pairwise disjoint,
then beyond the height `0` of the input end `i`, `|z - c i|² ≤ K ρ⁻¹` for the cylindrical weight
`ρ` and `K = ∑ j (|a i| / |a j|)² + |a i|² / 4`. -/
theorem norm_sub_sq_le_mul_inv_movingEndsWeight_of_pos_movingEndCoord_some (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) {i : ι} {z : ℝ × ℝ}
    (hz : 0 < movingEndCoord c a (some i) z) :
    ‖Complex.equivRealProdCLM.symm z - c i‖ ^ 2 ≤
      ((∑ j, (‖a i‖ / ‖a j‖) ^ 2) + ‖a i‖ ^ 2 / 4) * (movingEndsWeight c z)⁻¹ := by
  have hzc : Complex.equivRealProdCLM.symm z ≠ c i := fun h ↦ by
    rw [movingEndCoord_some_eq_zero (.inr h)] at hz
    exact hz.false
  -- Beyond the height `0`, `|z - c i| < |a i| / 2`.
  have hpos : ¬ movingEndCoord c a (some i) z ≤ 0 := hz.not_ge
  rw [movingEndCoord_some_le_iff (ha i) hzc, mul_zero, neg_zero, Real.exp_zero, mul_one,
    not_le] at hpos
  rw [← div_eq_mul_inv, le_div_iff₀ (movingEndsWeight_pos c z), mul_comm]
  exact movingEndsWeight_mul_norm_sub_sq_le ha hsep hzc hpos.le

end Weight

/-! ### The cutoff along the neck -/

/-- The cutoff `ψ((s_e - s₀) / (s₁ - s₀))` of the end `e` of a sphere with moving input ends, for
the smooth transition function `ψ` and the longitudinal coordinate `s_e` of the end: it is `0`
where `s_e ≤ s₀` and `1` where `s_e ≥ s₁`. -/
private noncomputable def movingGluingCutoff (c a : ι → ℂ) (e : Option ι) (s₀ s₁ : ℝ)
    (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((movingEndCoord c a e z - s₀) / (s₁ - s₀))

private theorem movingGluingCutoff_mem_Icc (e : Option ι) (s₀ s₁ : ℝ) (z : ℝ × ℝ) :
    movingGluingCutoff c a e s₀ s₁ z ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem movingGluingCutoff_eq_zero {e : Option ι} {s₀ s₁ : ℝ} (hs : s₀ < s₁)
    {z : ℝ × ℝ} (h : movingEndCoord c a e z ≤ s₀) : movingGluingCutoff c a e s₀ s₁ z = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem movingGluingCutoff_eq_one {e : Option ι} {s₀ s₁ : ℝ} (hs : s₀ < s₁) {z : ℝ × ℝ}
    (h : s₁ ≤ movingEndCoord c a e z) : movingGluingCutoff c a e s₀ s₁ z = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The longitudinal coordinate of an end is smooth at a point of the plane minus the centers,
other than `0` on the output end. -/
private theorem contDiffAt_movingEndCoord_of_mem {e : Option ι} {z : ℝ × ℝ}
    (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i)
    (h₀ : e = none → Complex.equivRealProdCLM.symm z ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (movingEndCoord c a e) z :=
  contDiffAt_movingEndCoord (fun i _ _ ↦ hz i) h₀

/-- Near `0`, the longitudinal coordinate of the output end is at most `0`. -/
private theorem eventually_movingEndCoord_none_nonpos {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z = 0) :
    ∀ᶠ y in 𝓝 z, movingEndCoord c a none y ≤ 0 := by
  have hnhds : {y : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm y‖ < 2} ∈ 𝓝 z :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hz])
  filter_upwards [hnhds] with y hy
  exact movingEndCoord_none_le (c := c) (a := a) le_rfl
    (by rw [mul_zero, Real.exp_zero, mul_one]; exact hy.le)

/-- Near a point of the plane minus the centers below the height `s₀ > 0` of the end, the cutoff
vanishes. -/
private theorem movingGluingCutoff_eventuallyEq_zero {e : Option ι} {s₀ s₁ : ℝ} (hs₀ : 0 < s₀)
    (hs : s₀ < s₁) {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i)
    (h : movingEndCoord c a e z < s₀) :
    movingGluingCutoff c a e s₀ s₁ =ᶠ[𝓝 z] fun _ ↦ 0 := by
  by_cases h₀ : e = none ∧ Complex.equivRealProdCLM.symm z = 0
  · obtain ⟨rfl, h₀⟩ := h₀
    filter_upwards [eventually_movingEndCoord_none_nonpos (c := c) (a := a) h₀] with y hy
    exact movingGluingCutoff_eq_zero hs (hy.trans hs₀.le)
  · have hc := (contDiffAt_movingEndCoord_of_mem (a := a) (e := e) hz
      (fun he h0 ↦ h₀ ⟨he, h0⟩) (n := 0)).continuousAt
    filter_upwards [hc.eventually_lt continuousAt_const h] with y hy
    exact movingGluingCutoff_eq_zero hs hy.le

/-- Near a point of the plane minus the centers beyond the height `s₁ ≥ 0` of the end, the cutoff
is `1`. -/
private theorem movingGluingCutoff_eventuallyEq_one {e : Option ι} {s₀ s₁ : ℝ} (hs₁ : 0 ≤ s₁)
    (hs : s₀ < s₁) {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i)
    (h : s₁ < movingEndCoord c a e z) :
    movingGluingCutoff c a e s₀ s₁ =ᶠ[𝓝 z] fun _ ↦ 1 := by
  have h₀ : e = none → Complex.equivRealProdCLM.symm z ≠ 0 := by
    rintro rfl
    exact equivRealProdCLM_symm_ne_zero_of_pos_movingEndCoord_none (hs₁.trans_lt h)
  have hc := (contDiffAt_movingEndCoord_of_mem (a := a) hz h₀ (n := 0)).continuousAt
  filter_upwards [continuousAt_const.eventually_lt hc h] with y hy
  exact movingGluingCutoff_eq_one hs hy.le

/-- The cutoff is smooth on the plane minus the centers, for `s₀ > 0`: near `0` on the output end
it vanishes. -/
private theorem contDiffAt_movingGluingCutoff {e : Option ι} {s₀ s₁ : ℝ} (hs₀ : 0 < s₀)
    (hs : s₀ < s₁) {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i)
    {n : ℕ∞} : ContDiffAt ℝ n (movingGluingCutoff c a e s₀ s₁) z := by
  by_cases h₀ : e = none ∧ Complex.equivRealProdCLM.symm z = 0
  · obtain ⟨rfl, h₀⟩ := h₀
    refine contDiffAt_const.congr_of_eventuallyEq
      (movingGluingCutoff_eventuallyEq_zero hs₀ hs hz ?_)
    exact (movingEndCoord_none_le le_rfl (by simp [h₀])).trans_lt hs₀
  · exact Real.smoothTransition.contDiff.contDiffAt.comp z
      (((contDiffAt_movingEndCoord_of_mem hz fun he h0 ↦ h₀ ⟨he, h0⟩).sub
        contDiffAt_const).div_const _)

/-- Read in the chart of its end, the cutoff is a function of `s` alone. -/
private theorem movingGluingCutoff_comp_movingEndChart (ha : ∀ i, a i ≠ 0) (e : Option ι)
    (s₀ s₁ : ℝ) :
    movingGluingCutoff c a e s₀ s₁ ∘ movingEndChart c a e =
      fun ζ ↦ Real.smoothTransition ((ζ.1 - s₀) / (s₁ - s₀)) := by
  funext ζ
  simp only [comp_apply, movingGluingCutoff, movingEndCoord_movingEndChart (fun i _ ↦ ha i)]

/-- Off the image of the neck `[s₀, s₁] × [0, 1)` under the chart of its end, the cutoff has
derivative zero on the plane minus the centers, for `s₀ > 0`. -/
private theorem fderiv_movingGluingCutoff_eq_zero_of_notMem_image {e : Option ι} {s₀ s₁ : ℝ}
    (hs₀ : 0 < s₀) (hs : s₀ < s₁) {z : ℝ × ℝ}
    (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i)
    (hz' : z ∉ movingEndChart c a e '' (Icc s₀ s₁ ×ˢ Ico 0 1)) :
    fderiv ℝ (movingGluingCutoff c a e s₀ s₁) z = 0 := by
  -- Off the image of the neck, the longitudinal coordinate is not strictly inside the neck.
  have hneck : movingEndCoord c a e z ∉ Ioo s₀ s₁ := fun h ↦ by
    obtain ⟨ζ, hζ₁, hζ₂, hζ⟩ := exists_mem_Ico_movingEndChart_eq (hs₀.trans h.1)
    exact hz' ⟨ζ, ⟨⟨by rw [hζ₁]; exact h.1.le, by rw [hζ₁]; exact h.2.le⟩, hζ₂⟩, hζ⟩
  by_cases h₀ : e = none ∧ Complex.equivRealProdCLM.symm z = 0
  · obtain ⟨rfl, h₀⟩ := h₀
    rw [(movingGluingCutoff_eventuallyEq_zero hs₀ hs hz
      ((movingEndCoord_none_le le_rfl (by simp [h₀])).trans_lt hs₀)).fderiv_eq]
    simp
  · have hsd : HasFDerivAt (movingEndCoord c a e)
        (fderiv ℝ (movingEndCoord c a e) z) z :=
      ((contDiffAt_movingEndCoord_of_mem hz (fun he h0 ↦ h₀ ⟨he, h0⟩) (n := 1)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hf : HasFDerivAt (movingGluingCutoff c a e s₀ s₁)
        (deriv Real.smoothTransition ((movingEndCoord c a e z - s₀) / (s₁ - s₀)) •
          (s₁ - s₀)⁻¹ • fderiv ℝ (movingEndCoord c a e) z) z := by
      convert ((hsd.sub_const s₀).mul_const (s₁ - s₀)⁻¹).smoothTransition using 1
      · funext y
        simp only [movingGluingCutoff, div_eq_mul_inv]
      · simp only [div_eq_mul_inv]
    rw [hf.fderiv]
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hneck
    rcases hneck with h | h
    · rw [Real.smoothTransition.deriv_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_smul]
    · rw [Real.smoothTransition.deriv_of_one_le
        ((one_le_div (sub_pos.2 hs)).2 (sub_le_sub_right h s₀)), zero_smul]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The far piece `f η` is supported where `s_e > r`, for `r < s₀`. -/
private theorem tsupport_movingGluingCutoff_smul_subset {e : Option ι} {r s₀ s₁ : ℝ}
    (hs₀ : 0 < s₀) (hrs : r < s₀) (hs : s₀ < s₁) {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hηS : tsupport η ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) :
    tsupport (fun z ↦ movingGluingCutoff c a e s₀ s₁ z • η z) ⊆
      {z | (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) ∧ r < movingEndCoord c a e z} := by
  intro z hz
  have hzS := hηS (tsupport_smul_subset_right _ _ hz)
  refine ⟨hzS, lt_of_not_ge fun h ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [movingGluingCutoff_eventuallyEq_zero hs₀ hs hzS (h.trans_lt hrs)] with y hy
  simp [hy]

/-- The near piece `(1 - f) η` is supported where `s_e ≤ s₁`. -/
private theorem tsupport_one_sub_movingGluingCutoff_smul_subset {e : Option ι} {s₀ s₁ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs : s₀ < s₁) {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hηS : tsupport η ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) :
    tsupport (fun z ↦ (1 - movingGluingCutoff c a e s₀ s₁ z) • η z) ⊆
      {z | (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) ∧ movingEndCoord c a e z ≤ s₁} := by
  intro z hz
  have hzS := hηS (tsupport_smul_subset_right _ _ hz)
  refine ⟨hzS, le_of_not_gt fun h ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [movingGluingCutoff_eventuallyEq_one hs₁ hs hzS h] with y hy
  simp [hy]

end Floer

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-! ### The energy of the far piece -/

omit [FiniteDimensional ℝ V] in
/-- **A field beyond a height of one end only sees that end.** On a sphere with moving input ends
whose discs `|w - c i| < |a i| / 2` are pairwise disjoint and lie in the disc `|w| ≤ 2 exp (2π)`,
a covector field supported in the part `s_e > r` of the end `e`, with `1 ≤ T ≤ r`, vanishes on the
truncation `Σ_T` and, read in their charts, on the other ends beyond the height `1`, so its energy
is at most that of its pullback to the chart of `e` beyond the height `0`. -/
private theorem adjointEnergy_movingEndChart_le_of_tsupport_subset (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hw : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ContDiffAt ℝ 1 w z)
    (e : Option ι) {T r : ℝ} (hT : 1 ≤ T) (hTr : T ≤ r) {θ : ℝ × ℝ → V →L[ℝ] ℝ}
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    (hθS : tsupport θ ⊆
      {z | (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) ∧ r < movingEndCoord c a e z}) :
    adjointEnergy (movingEndChart c a)
        (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T) J w T θ ≤
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (movingEndChart c a e) J w θ) ζ := by
  rw [adjointEnergy_eq_setIntegral_of_forall_notMem_tsupport J w hT e
    (fun z hz h ↦ by
      linarith [(hθS h).2,
        ((mem_preimage_puncturedSphereTruncation_iff ha (by linarith)).1 hz).2 e])
    fun e' he' ζ hζ h ↦ by
      have hζ' : 1 < movingEndCoord c a e' (movingEndChart c a e' ζ) := by
        rwa [movingEndCoord_movingEndChart (fun i _ ↦ ha i)]
      linarith [(hθS h).2, movingEndCoord_le_one_of_ne hsep hout he' hζ']]
  exact setIntegral_mono_set
    (integrableOn_sobolevDensity_covectorPullback_movingEndChart hJ hw e hθ hθc
      (fun z hz ↦ (hθS hz).1) 0)
    (ae_of_all _ fun _ ↦ sobolevDensity_nonneg _ _)
    (ae_of_all _ fun _ hx ↦ prod_mono (Ioi_subset_Ioi (by linarith)) subset_rfl hx)

/-- **Patching the estimate of the formal adjoint at a long neck of a sphere with moving input
ends.** Let the sphere have nonzero scales `a i`, with the discs `|w - c i| < |a i| / 2` pairwise
disjoint and in the disc `|w| ≤ 2 exp (2π)`. Let `(J, K_s, K_t)` be data on the plane minus the
centers with `J` `C¹` and `K_s`, `K_t` `C²` along a map `w` that is `C¹` there, and let `u` be a
map that agrees with `w` near every point whose longitudinal coordinate `s_e` on the end `e` is at
most `s₁`. Suppose that

* **along `u`** the formal adjoint satisfies the injectivity estimate
  `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²` covector field `η` with compact support in the
  plane minus the centers, where `E_u(η)` is the energy `TauCeti.SymplecticForm.adjointEnergy` of
  `η` read beyond the height `T` in the end charts `TauCeti.Floer.movingEndChart c a` plus its
  energy on the truncation `Σ_T`, and `ρ` is the cylindrical weight
  `TauCeti.Floer.movingEndsWeight c`;
* **along `w`, far out on the end `e`**, every such `η` supported in the part `s_e > r` satisfies
  `∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ C₁ ∫ ρ⁻¹ ‖D^*_w η‖²`, with `η'` read in the
  chart of `e` (`TauCeti.Floer.covectorPullback`).

If `1 ≤ T ≤ r < s₀ < s₁` and the neck `[s₀, s₁]` is long, `8 (C₀ + C₁) M² ≤ (s₁ - s₀)²` for the
supremum `M` of the derivative of the smooth transition function, then `D^*_w` satisfies the
injectivity estimate `E_w(η) ≤ 8 (C₀ + C₁) ∫ ρ⁻¹ ‖D^*_w η‖²` on the whole sphere. -/
theorem adjointEnergy_movingEndChart_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq
    (ω : SymplecticForm V) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      ContDiffAt ℝ 2 (uncurry Kt) (z, w z))
    (hw : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ContDiffAt ℝ 1 w z)
    (e : Option ι) {T r s₀ s₁ C₀ C₁ : ℝ} (hT : 1 ≤ T) (hTr : T ≤ r) (hrs : r < s₀)
    (hs : s₀ < s₁) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hneck : 8 * (C₀ + C₁) * (⨆ s, deriv Real.smoothTransition s) ^ 2 ≤ (s₁ - s₀) ^ 2)
    (hwu : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      movingEndCoord c a e z ≤ s₁ → w =ᶠ[𝓝 z] u)
    (hu : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} →
      adjointEnergy (movingEndChart c a)
          (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T) J u T η ≤
        C₀ * ∫ z, (movingEndsWeight c z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2)
    (hfar : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆
        {z | (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) ∧ r < movingEndCoord c a e z} →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (movingEndChart c a e) J w η) ζ ≤
        C₁ * ∫ z, (movingEndsWeight c z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2)
    ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄ (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) :
    adjointEnergy (movingEndChart c a)
        (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T) J w T η ≤
      8 * (C₀ + C₁) *
        ∫ z, (movingEndsWeight c z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 := by
  have hD : IsOpen {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} :=
    isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous
  have hs₀ : 0 < s₀ := by linarith
  set f := movingGluingCutoff c a e s₀ s₁
  have hf : ContDiffOn ℝ 2 f {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} :=
    fun z hz ↦ (contDiffAt_movingGluingCutoff hs₀ hs hz).contDiffWithinAt
  have hc (g : ℝ × ℝ → ℝ) : HasCompactSupport (fun z ↦ g z • η z) :=
    hηc.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right _ _))
  -- The far piece `f η` only sees the end `e` beyond the height `r`.
  have hfarS := tsupport_movingGluingCutoff_smul_subset (a := a) (e := e) hs₀ hrs hs hηS
  have h₁ : ContDiff ℝ 2 fun z ↦ f z • η z :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right hf hη.contDiffOn hD hηS
  -- The near piece `(1 - f) η` lives where `s_e ≤ s₁`, where `w = u`.
  have hnearS :=
    tsupport_one_sub_movingGluingCutoff_smul_subset (a := a) (e := e) (by linarith) hs hηS
  have h₂ : ContDiff ℝ 2 fun z ↦ (1 - f z) • η z :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right
      (contDiffOn_const.sub hf) hη.contDiffOn hD hηS
  have hnear := adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq ω
    (movingEndChart c a) (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T)
    J Ks Kt (fun z ↦ (movingEndsWeight c z)⁻¹) T C₀
    (fun z hz ↦ hwu z (hnearS hz).1 (hnearS hz).2) (hu h₂ (hc _) fun z hz ↦ (hnearS hz).1)
  have hψS (ζ : ℝ × ℝ) (hζ : ζ ∈ Icc s₀ s₁ ×ˢ Ico (0 : ℝ) 1) :=
    movingEndChart_mem ha hsep hout e (show 1 < ζ.1 by linarith [hζ.1.1])
  exact adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_cutoff ω hD hJ hKs hKt hw
    ((isWeight_movingEndsWeight c).continuousOn.inv₀ fun z _ ↦ (movingEndsWeight_pos c z).ne')
    (fun z ↦ inv_nonneg.2 (movingEndsWeight_nonneg c z)) (fun e ↦ contDiff_movingEndChart c a e)
    (isCompact_preimage_puncturedSphereTruncation c a T)
    (fun e' _ hθ hθc hθS ↦
      integrableOn_sobolevDensity_covectorPullback_movingEndChart hJ hw e' hθ hθc hθS T)
    rfl (hTr.trans_lt hrs) hs hC₀ hC₁ hneck (injOn_movingEndChart ha e _) hψS
    (fun ζ _ ↦ isComplexLinearMap_fderiv_movingEndChart c a e ζ)
    (fun ζ _ ↦ inv_pos.2 (movingEndsWeight_pos c _))
    (fun ζ hζ ↦ inv_movingEndsWeight_le_det_fderiv_movingEndChart ha e (hs₀.le.trans hζ.1.1))
    (hf.of_le one_le_two) (fun z _ ↦ movingGluingCutoff_mem_Icc e s₀ s₁ z)
    (movingGluingCutoff_comp_movingEndChart ha e s₀ s₁)
    (fun z hz hz' ↦ fderiv_movingGluingCutoff_eq_zero_of_notMem_image hs₀ hs hz hz')
    (hη.of_le one_le_two) hηc hηS
    ((adjointEnergy_movingEndChart_le_of_tsupport_subset ha hsep hout hJ hw e hT hTr
      (h₁.of_le one_le_two) (hc f) hfarS).trans (hfar h₁ (hc f) hfarS)) hnear

end SymplecticForm

end TauCeti
