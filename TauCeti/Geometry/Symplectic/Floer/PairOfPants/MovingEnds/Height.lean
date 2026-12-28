/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Height
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The height function of a sphere with moving input ends

On each end of a sphere with moving input ends, the plane minus centers `c i`, the cylindrical
metric `ρ |dw|²` with `ρ(w) = ∑ i |w - c i|⁻² + (1 + |w|²)⁻¹` (`TauCeti.Floer.movingEndsWeight`) is
comparable to that of a half-cylinder. This file defines the function

`τ(w) = log (1 + |w|²) + ½ log ρ(w)` (`TauCeti.Floer.movingEndsHeight`)

and proves that it is a height function for this metric
(`TauCeti.Floer.isHeight_movingEndsHeight`), for every finite family of centers. Up to a bounded
function it is `-log |w - c i|` near the center `c i` and `log |w|` near `∞`, which are the
coordinates along the axes of the ends up to the factor `2π`.

* Its gradient is at most `6 √ρ`, whatever the centers are
  (`TauCeti.Floer.norm_fderiv_movingEndsHeight_le`).
* Since `√ρ ≥ (1 + |w|²)^(-1/2)` and `√ρ ≥ |w - c i|⁻¹`, `τ(w) ≤ r` gives `|w| ≤ e^r` and
  `|w - c i| ≥ e^(-r)`, so the sublevel sets are compact.
* On the band `|τ - x| ≤ 1`, let `d` be the least of `√(1 + |w|²)` and the distances `|w - c i|`.
  Then `ρ` is comparable to `d⁻²`, and `(1 + |w|²) / d` to `e^x`. If `d = √(1 + |w|²)` then `d` is
  comparable to `e^x`. If `d = |w - c i|` then `d` is comparable to `e^x` when `d² ≥ 1 + |c i|²`,
  and to `(1 + |c i|²) e^(-x)` otherwise. So the band is a union of `2 |ι| + 1` sets, each contained
  in a disc whose radius is comparable to `d`, and its area is bounded independently of `x`.

With the bounded geometry of the weight (`TauCeti.Floer.hasBoundedGeometry_movingEndsWeight`) these
are the hypotheses on the metric under which the Fredholm property and the index of a
Cauchy–Riemann operator pass from `W^{1,2}` to `W^{1,p}`
(`TauCeti.ConformalSobolev.IsCauchyRiemannField.isFredholm_and_index_eq_of_H1`).

## Main definitions

* `TauCeti.Floer.movingEndsHeight`: the height `log (1 + |w|²) + ½ log ρ(w)`.

## Main results

* `TauCeti.Floer.isHeight_movingEndsHeight`: it is a height function for the cylindrical metric of
  the sphere with moving input ends.

## References

* R. Lockhart and R. McOwen, *Elliptic differential operators on noncompact manifolds*, Ann. Scuola
  Norm. Sup. Pisa Cl. Sci. (4) 12 (1985), 409-447, on exponential weights along cylindrical ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1, on
  Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti.Floer

variable {ι : Type*} [Fintype ι]

/-- The **height** `τ(w) = log (1 + |w|²) + ½ log ρ(w)` of a sphere with moving input ends, for its
cylindrical weight `ρ`, in the real coordinates `ℝ × ℝ ≃ ℂ`. Near the center `c i` it is
`-log |w - c i|` and near `∞` it is `log |w|`, up to a bounded function. -/
def movingEndsHeight (c : ι → ℂ) (z : ℝ × ℝ) : ℝ :=
  Real.log (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2) + Real.log (movingEndsWeight c z) / 2

/-- The definition of the height of a sphere with moving input ends. -/
theorem movingEndsHeight_apply (c : ι → ℂ) (z : ℝ × ℝ) :
    movingEndsHeight c z =
      Real.log (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2) + Real.log (movingEndsWeight c z) / 2 :=
  (rfl)

/-- `e^τ = (1 + |w|²) √ρ` for the height `τ` and the cylindrical weight `ρ` of a sphere with moving
input ends. -/
theorem exp_movingEndsHeight (c : ι → ℂ) (z : ℝ × ℝ) :
    Real.exp (movingEndsHeight c z) =
      (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2) * √(movingEndsWeight c z) := by
  have hρ := movingEndsWeight_pos c z
  rw [movingEndsHeight_apply, ← Real.log_sqrt hρ.le, Real.exp_add, Real.exp_log (by positivity),
    Real.exp_log (Real.sqrt_pos.2 hρ)]

/-! ### The gradient -/

/-- The function `q = s + |w - b|²`, for `s ≥ 0`, has gradient at most `4 √q`. -/
private theorem exists_hasFDerivAt_add_norm_sub_sq {s : ℝ} (hs : 0 ≤ s) (b : ℂ) (z : ℝ × ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun y ↦ s + ‖Complex.equivRealProdCLM.symm y - b‖ ^ 2) L z ∧
      ‖L‖ ≤ 4 * √(s + ‖Complex.equivRealProdCLM.symm z - b‖ ^ 2) := by
  set w := Complex.equivRealProdCLM.symm z - b with hw
  have h := ((Complex.equivRealProdCLM.symm.hasFDerivAt (x := z)).sub_const b).norm_sq.const_add s
  refine ⟨_, h, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
  rw [← hw]
  have hd : ‖w‖ ≤ √(s + ‖w‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hi := abs_real_inner_le_norm w (Complex.equivRealProdCLM.symm v)
  have hv := norm_equivRealProdCLM_symm_le_two_mul v
  calc _ = 2 * |inner ℝ w (Complex.equivRealProdCLM.symm v)| := by
        simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          ContinuousLinearEquiv.coe_coe, nsmul_eq_mul, Real.norm_eq_abs, abs_mul]
        norm_num
    _ ≤ 2 * (√(s + ‖w‖ ^ 2) * (2 * ‖v‖)) := by
        gcongr
        exact hi.trans (by gcongr)
    _ = _ := by ring

/-- The inverse of `q = s + |w - b|²`, for `s ≥ 0`, has gradient at most `4 q⁻¹ √(q⁻¹)` where `q` is
positive. -/
private theorem exists_hasFDerivAt_inv_add_norm_sub_sq {s : ℝ} (hs : 0 ≤ s) {b : ℂ} {z : ℝ × ℝ}
    (hq : 0 < s + ‖Complex.equivRealProdCLM.symm z - b‖ ^ 2) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun y ↦ (s + ‖Complex.equivRealProdCLM.symm y - b‖ ^ 2)⁻¹) L z ∧
      ‖L‖ ≤ 4 * (s + ‖Complex.equivRealProdCLM.symm z - b‖ ^ 2)⁻¹ *
        √((s + ‖Complex.equivRealProdCLM.symm z - b‖ ^ 2)⁻¹) := by
  obtain ⟨L, hL, hLn⟩ := exists_hasFDerivAt_add_norm_sub_sq hs b z
  refine ⟨_, (hasDerivAt_inv hq.ne').comp_hasFDerivAt z hL, ?_⟩
  set q := s + ‖Complex.equivRealProdCLM.symm z - b‖ ^ 2
  have hsq : √q ^ 2 = q := Real.sq_sqrt hq.le
  have : 0 < √q := Real.sqrt_pos.2 hq
  rw [norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg (by positivity), Real.sqrt_inv]
  calc _ ≤ (q ^ 2)⁻¹ * (4 * √q) := by gcongr
    _ = _ := by
      field_simp
      linear_combination hsq

variable {c : ι → ℂ} {z : ℝ × ℝ}

/-- The gradient of the cylindrical weight `ρ` of a sphere with moving input ends is at most
`4 ρ √ρ`. -/
private theorem exists_hasFDerivAt_movingEndsWeight
    (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (movingEndsWeight c) L z ∧
      ‖L‖ ≤ 4 * movingEndsWeight c z * √(movingEndsWeight c z) := by
  have hq (i : ι) : 0 < 0 + ‖Complex.equivRealProdCLM.symm z - c i‖ ^ 2 := by
    rw [zero_add]
    exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hz i))) 2
  choose L hL hLn using fun i ↦ exists_hasFDerivAt_inv_add_norm_sub_sq le_rfl (hq i)
  obtain ⟨L₀, hL₀, hLn₀⟩ := exists_hasFDerivAt_inv_add_norm_sub_sq zero_le_one (b := 0) (z := z)
    (by positivity)
  simp only [zero_add, sub_zero] at hL hLn hL₀ hLn₀
  refine ⟨_, ((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hL i).add hL₀)
    |>.congr_of_eventuallyEq (.of_forall fun y ↦ movingEndsWeight_apply c y), ?_⟩
  calc _ ≤ (∑ i, ‖L i‖) + ‖L₀‖ := (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ ≤ (∑ i, 4 * (‖Complex.equivRealProdCLM.symm z - c i‖ ^ 2)⁻¹ * √(movingEndsWeight c z)) +
        4 * (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2)⁻¹ * √(movingEndsWeight c z) := by
      gcongr with i
      · exact (hLn i).trans (by gcongr; exact inv_norm_sub_sq_le_movingEndsWeight i z)
      · exact hLn₀.trans (by gcongr; exact inv_one_add_norm_sq_le_movingEndsWeight c z)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← add_mul, ← mul_add, ← movingEndsWeight_apply]

/-- **The height of a sphere with moving input ends has bounded gradient** in its cylindrical
metric: `‖dτ‖ ≤ 6 √ρ`, whatever the centers are. -/
theorem norm_fderiv_movingEndsHeight_le (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) :
    ‖fderiv ℝ (movingEndsHeight c) z‖ ≤ 6 * √(movingEndsWeight c z) := by
  have hρ := movingEndsWeight_pos c z
  obtain ⟨L, hL, hLn⟩ := exists_hasFDerivAt_movingEndsWeight hz
  obtain ⟨L₀, hL₀, hLn₀⟩ := exists_hasFDerivAt_add_norm_sub_sq zero_le_one 0 z
  simp only [sub_zero] at hL₀ hLn₀
  set q := 1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2
  have hq0 : 0 < q := by positivity
  have hτ := ((hL₀.log hq0.ne').add ((hL.log hρ.ne').mul_const (2 : ℝ)⁻¹)).congr_of_eventuallyEq
    (.of_forall fun y ↦ movingEndsHeight_apply c y)
  have h₀ : ‖q⁻¹ • L₀‖ ≤ 4 * √(movingEndsWeight c z) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ q⁻¹ * (4 * √q) := by gcongr
      _ = 4 * √(q⁻¹) := by
        have hsq : √q ^ 2 = q := Real.sq_sqrt hq0.le
        have : 0 < √q := Real.sqrt_pos.2 hq0
        rw [Real.sqrt_inv]
        field_simp
        exact hsq
      _ ≤ _ := by gcongr; exact inv_one_add_norm_sq_le_movingEndsWeight c z
  have h₁ : ‖(2 : ℝ)⁻¹ • (movingEndsWeight c z)⁻¹ • L‖ ≤ 2 * √(movingEndsWeight c z) := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg
      (by positivity)]
    calc _ ≤ 2⁻¹ * ((movingEndsWeight c z)⁻¹ *
          (4 * movingEndsWeight c z * √(movingEndsWeight c z))) := by gcongr
      _ = _ := by field_simp; norm_num
  rw [hτ.fderiv]
  exact (norm_add_le_of_le h₀ h₁).trans_eq (by ring)

/-- The height of a sphere with moving input ends is smooth off the centers. -/
theorem contDiffOn_movingEndsHeight (c : ι → ℂ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (movingEndsHeight c) {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
  have he : ContDiff ℝ n Complex.equivRealProdCLM.symm := Complex.equivRealProdCLM.symm.contDiff
  have h₀ : ContDiff ℝ n fun z : ℝ × ℝ ↦ 1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2 :=
    contDiff_const.add (he.norm_sq ℝ)
  have hρ : ContDiffOn ℝ n (movingEndsWeight c)
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
    rw [funext (movingEndsWeight_apply c)]
    refine (ContDiffOn.sum fun i _ ↦ ?_).add (h₀.contDiffOn.inv fun z _ ↦ by positivity)
    exact ((he.sub contDiff_const).norm_sq ℝ).contDiffOn.inv fun z hz ↦
      pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hz i)))
  exact (h₀.contDiffOn.log fun z _ ↦ by positivity).add
    ((hρ.log fun z _ ↦ (movingEndsWeight_pos c z).ne').div_const 2)

/-! ### The sublevel sets -/

/-- The points of height at most `r` of a sphere with moving input ends lie in the disc of radius
`e^r`. -/
theorem norm_le_exp_of_movingEndsHeight_le {r : ℝ} (h : movingEndsHeight c z ≤ r) :
    ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp r := by
  refine le_trans ?_ (Real.exp_le_exp.2 h)
  rw [exp_movingEndsHeight]
  set q := 1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2
  have : 0 < q := by positivity
  calc _ ≤ √q := Real.le_sqrt_of_sq_le (by linarith)
    _ = q * √(q⁻¹) := by rw [Real.sqrt_inv, ← div_eq_mul_inv, Real.div_sqrt]
    _ ≤ _ := by gcongr; exact inv_one_add_norm_sq_le_movingEndsWeight c z

/-- The points of height at most `r` of a sphere with moving input ends have distance at least
`e^(-r)` to every center. -/
theorem exp_neg_le_norm_sub_of_movingEndsHeight_le {r : ℝ} (h : movingEndsHeight c z ≤ r) {i : ι}
    (hz : Complex.equivRealProdCLM.symm z ≠ c i) :
    Real.exp (-r) ≤ ‖Complex.equivRealProdCLM.symm z - c i‖ := by
  have hρ := Real.sqrt_pos.2 (movingEndsWeight_pos c z)
  refine le_trans ?_ (inv_sqrt_movingEndsWeight_le_norm_sub i hz)
  rw [Real.exp_neg]
  refine inv_anti₀ hρ (le_trans ?_ (Real.exp_le_exp.2 h))
  rw [exp_movingEndsHeight]
  exact le_mul_of_one_le_left hρ.le (by nlinarith [sq_nonneg ‖Complex.equivRealProdCLM.symm z‖])

/-- The sublevel sets of the absolute value of the height of a sphere with moving input ends are
compact. -/
theorem isCompact_setOf_abs_movingEndsHeight_le (c : ι → ℂ) (r : ℝ) :
    IsCompact {z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} |
      |movingEndsHeight c z| ≤ r} := by
  have he := Complex.equivRealProdCLM.symm.continuous
  set K : Set (ℝ × ℝ) := {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp r} ∩
    {z | ∀ i, Real.exp (-r) ≤ ‖Complex.equivRealProdCLM.symm z - c i‖}
  have hKc : IsCompact K := (isCompact_setOf_norm_equivRealProdCLM_symm_le _).inter_right <| by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (he.sub continuous_const).norm
  have hKU : K ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := fun z hz i h ↦ by
    have := hz.2 i
    rw [h, sub_self, norm_zero] at this
    exact (Real.exp_pos _).not_ge this
  have hcl := ((contDiffOn_movingEndsHeight c (n := 0)).continuousOn.mono hKU).abs
    |>.preimage_isClosed_of_isClosed hKc.isClosed (isClosed_Iic (a := r))
  convert hKc.of_isClosed_subset hcl inter_subset_left using 1
  refine Subset.antisymm (fun z hz ↦ ⟨?_, hz.2⟩) fun z hz ↦ ⟨hKU hz.1, hz.2⟩
  have hr := (le_abs_self _).trans hz.2
  exact ⟨norm_le_exp_of_movingEndsHeight_le hr,
    fun i ↦ exp_neg_le_norm_sub_of_movingEndsHeight_le hr (hz.1 i)⟩

/-! ### The area of the bands -/

/-- A set on which `|w - b|² ≤ Q` and `ρ ≤ M` has area at most `π M Q` in the metric `ρ |dw|²`. -/
private theorem areaMeasure_le_of_forall_norm_sub_sq_le {U S : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {b : ℂ}
    {Q M A : ℝ} (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hA : M * Q ≤ A)
    (hS : ∀ z ∈ S, ‖Complex.equivRealProdCLM.symm z - b‖ ^ 2 ≤ Q ∧ ρ z ≤ M) :
    ConformalSobolev.areaMeasure U ρ S ≤ ENNReal.ofReal A * NNReal.pi := by
  have hsub : S ⊆ Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall b √Q := fun z hz ↦ by
    rw [mem_preimage, mem_closedBall_iff_norm]
    exact Real.le_sqrt_of_sq_le (hS z hz).1
  rw [ConformalSobolev.areaMeasure_def, withDensity_apply']
  calc _ ≤ ∫⁻ _ in S, ENNReal.ofReal M ∂volume.restrict U :=
        setLIntegral_mono measurable_const fun z hz ↦ ENNReal.ofReal_le_ofReal (hS z hz).2
    _ ≤ ENNReal.ofReal M * volume (Metric.closedBall b √Q) := by
      rw [setLIntegral_const, ← Complex.measurePreserving_equivRealProdCLM_symm.measure_preimage
        measurableSet_closedBall.nullMeasurableSet]
      gcongr
      exact Measure.restrict_le_self
    _ = ENNReal.ofReal (M * Q) * NNReal.pi := by
      rw [Complex.volume_closedBall, ← mul_assoc, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        ← ENNReal.ofReal_mul hM, Real.sq_sqrt hQ]
    _ ≤ _ := by gcongr

/-- If `D > 0` is at most `1 + |w|²` and at most every `|w - c i|²`, then the cylindrical weight of
a sphere with moving input ends is at most `(|ι| + 1) / D`. -/
private theorem movingEndsWeight_le_card_add_one_div {D : ℝ} (hD : 0 < D)
    (hDE : D ≤ 1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2)
    (hDi : ∀ i, D ≤ ‖Complex.equivRealProdCLM.symm z - c i‖ ^ 2) :
    movingEndsWeight c z ≤ (Fintype.card ι + 1) / D := by
  calc movingEndsWeight c z = (∑ i, (‖Complex.equivRealProdCLM.symm z - c i‖ ^ 2)⁻¹) +
        (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2)⁻¹ := movingEndsWeight_apply c z
    _ ≤ (∑ _i : ι, D⁻¹) + D⁻¹ := by gcongr with i; exact hDi i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- On the band `|τ - x| ≤ 1`, the number `(1 + |w|²)² ρ` is `e^(2x)` up to the factor `e²`. -/
private theorem sq_mul_movingEndsWeight_le_and_le {x : ℝ} (h : |movingEndsHeight c z - x| ≤ 1) :
    (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2) ^ 2 * movingEndsWeight c z ≤
        Real.exp 2 * Real.exp (2 * x) ∧
      Real.exp (2 * x) ≤
        Real.exp 2 * ((1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2) ^ 2 * movingEndsWeight c z) := by
  have hexp : (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2) ^ 2 * movingEndsWeight c z =
      Real.exp (2 * movingEndsHeight c z) := by
    rw [two_mul (movingEndsHeight c z), Real.exp_add, exp_movingEndsHeight, ← pow_two, mul_pow,
      Real.sq_sqrt (movingEndsWeight_nonneg c z)]
  obtain ⟨hl, hu⟩ := abs_le.1 h
  rw [hexp, ← Real.exp_add, ← Real.exp_add]
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

/-- The estimate at a point `w` of a band whose nearest center is `b`, with `D = |w - b|²`,
`E = 1 + |w|²` and `e = 1 + |b|²`: if `D ≥ e` then `D` is comparable to `Y = e^(2x)`, and otherwise
to `e² / Y`. -/
private theorem le_and_le_or_le_and_le_of_band {N G Y D E e ρ : ℝ} (hN : 0 < N) (hG : 0 < G)
    (hY : 0 < Y) (hD : 0 < D) (he : 0 < e) (hDE : D ≤ E) (hEe : E ≤ 2 * e + 2 * D)
    (heE : e ≤ 2 * E + 2 * D) (hρN : ρ ≤ N / D) (hρ : D⁻¹ ≤ ρ) (hup : E ^ 2 * ρ ≤ G * Y)
    (hlo : Y ≤ G * (E ^ 2 * ρ)) :
    (D ≤ G * Y ∧ ρ ≤ 16 * N ^ 2 * G / Y) ∨
      (D ≤ 16 * N * G * e ^ 2 / Y ∧ ρ ≤ 16 * N * G * Y / e ^ 2) := by
  have h₃ : E ^ 2 ≤ G * Y * D := by
    rw [← div_le_iff₀ hD, div_eq_mul_inv]
    exact le_trans (by gcongr) hup
  have h₄ : D * Y ≤ G * N * E ^ 2 := by
    calc D * Y ≤ D * (G * (E ^ 2 * (N / D))) := by
          gcongr
          exact hlo.trans (by gcongr)
      _ = _ := by field_simp
  rcases le_total e D with h | h
  · refine .inl ⟨le_of_mul_le_mul_right (by nlinarith) hD, hρN.trans ?_⟩
    have h₅ : E ^ 2 ≤ 16 * D ^ 2 := by nlinarith
    have h₆ : Y ≤ G * N * (16 * D) := by
      refine le_of_mul_le_mul_left ?_ hD
      calc D * Y ≤ G * N * (16 * D ^ 2) := h₄.trans (by gcongr)
        _ = _ := by ring
    rw [div_le_div_iff₀ hD hY]
    calc N * Y ≤ N * (G * N * (16 * D)) := by gcongr
      _ = _ := by ring
  · have h₅ : E ^ 2 ≤ 16 * e ^ 2 := by nlinarith
    have h₆ : e ^ 2 ≤ 16 * E ^ 2 := by nlinarith
    refine .inr ⟨?_, hρN.trans ?_⟩
    · rw [le_div_iff₀ hY]
      calc _ ≤ G * N * (16 * e ^ 2) := h₄.trans (by gcongr)
        _ = _ := by ring
    · rw [div_le_div_iff₀ hD (by positivity)]
      calc N * e ^ 2 ≤ N * (16 * (G * Y * D)) := by gcongr; exact h₆.trans (by gcongr)
        _ = _ := by ring

/-- The three kinds of points of a band. Let `Y = e^(2x)`, `G = e²` and `N = |ι| + 1`, let `ρ` be
the cylindrical weight and `D` the least of `1 + |w|²` and the `|w - c i|²`. Then
`D⁻¹ ≤ ρ ≤ N D⁻¹`, and on the band `Y / G ≤ (1 + |w|²)² ρ ≤ G Y`. This bounds `D` from above and
from below, in one way if `D = 1 + |w|²`, and in two ways if `D = |w - c i|²`, according to whether
`D` is at least `1 + |c i|²`. -/
private theorem norm_sq_le_or_exists_norm_sub_sq_le_of_abs_movingEndsHeight_sub_le
    (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) {x N G Y : ℝ}
    (hN : N = Fintype.card ι + 1) (hG : G = Real.exp 2) (hY : Y = Real.exp (2 * x))
    (h : |movingEndsHeight c z - x| ≤ 1) :
    (‖Complex.equivRealProdCLM.symm z‖ ^ 2 ≤ G * Y ∧ movingEndsWeight c z ≤ N ^ 2 * G / Y) ∨
    ∃ i, (‖Complex.equivRealProdCLM.symm z - c i‖ ^ 2 ≤ G * Y ∧
        movingEndsWeight c z ≤ 16 * N ^ 2 * G / Y) ∨
      (‖Complex.equivRealProdCLM.symm z - c i‖ ^ 2 ≤ 16 * N * G * (1 + ‖c i‖ ^ 2) ^ 2 / Y ∧
        movingEndsWeight c z ≤ 16 * N * G * Y / (1 + ‖c i‖ ^ 2) ^ 2) := by
  have hN0 : 0 < N := hN ▸ by positivity
  have hG0 : 0 < G := hG ▸ Real.exp_pos _
  have hY0 : 0 < Y := hY ▸ Real.exp_pos _
  obtain ⟨hup, hlo⟩ := sq_mul_movingEndsWeight_le_and_le h
  rw [← hG, ← hY] at hup hlo
  set w := Complex.equivRealProdCLM.symm z
  set E := 1 + ‖w‖ ^ 2
  have hE0 : 0 < E := by positivity
  by_cases hcase : ∀ i, E ≤ ‖w - c i‖ ^ 2
  · left
    have h₁ : movingEndsWeight c z ≤ N / E :=
      hN ▸ movingEndsWeight_le_card_add_one_div hE0 le_rfl hcase
    have h₃ : E ≤ G * Y := by
      refine le_trans ?_ hup
      calc E = E ^ 2 * E⁻¹ := by field_simp
        _ ≤ _ := by gcongr; exact inv_one_add_norm_sq_le_movingEndsWeight c z
    have h₄ : Y ≤ G * (N * E) := by
      refine hlo.trans ?_
      calc _ ≤ G * (E ^ 2 * (N / E)) := by gcongr
        _ = _ := by field_simp
    refine ⟨(le_add_of_nonneg_left zero_le_one).trans h₃, h₁.trans ?_⟩
    rw [div_le_div_iff₀ hE0 hY0]
    calc N * Y ≤ N * (G * (N * E)) := by gcongr
      _ = _ := by ring
  · right
    push Not at hcase
    obtain ⟨i₀, hi₀⟩ := hcase
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i ↦ ‖w - c i‖ ^ 2)
      ⟨i₀, Finset.mem_univ _⟩
    have hD0 : 0 < ‖w - c i‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hz i))) 2
    have hDE : ‖w - c i‖ ^ 2 ≤ E := (hi i₀ (Finset.mem_univ _)).trans hi₀.le
    refine ⟨i, le_and_le_or_le_and_le_of_band hN0 hG0 hY0 hD0 (by positivity) hDE ?_ ?_
      (hN ▸ movingEndsWeight_le_card_add_one_div hD0 hDE fun j ↦ hi j (Finset.mem_univ _))
      (inv_norm_sub_sq_le_movingEndsWeight i z) hup hlo⟩
    · have := norm_le_norm_add_norm_sub' w (c i)
      nlinarith [sq_nonneg (‖c i‖ - ‖w - c i‖), norm_nonneg w]
    · have := norm_le_norm_add_norm_sub w (c i)
      nlinarith [sq_nonneg (‖w‖ - ‖w - c i‖), norm_nonneg (c i)]

/-- **The bands of the height of a sphere with moving input ends have bounded area** in its
cylindrical metric: for `n` input ends, the area of `{|τ - x| ≤ 1}` is at most
`(2 n + 1) · 256 (n + 1)² e⁴ π`, for every `x` and all centers. -/
theorem areaMeasure_abs_movingEndsHeight_sub_le (c : ι → ℂ) (x : ℝ) :
    ConformalSobolev.areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)
        {z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} |
          |movingEndsHeight c z - x| ≤ 1} ≤
      (2 * Fintype.card ι + 1) *
        (ENNReal.ofReal (256 * (Fintype.card ι + 1) ^ 2 * Real.exp 4) * NNReal.pi) := by
  set N : ℝ := Fintype.card ι + 1 with hN
  set G := Real.exp 2 with hG
  set Y := Real.exp (2 * x) with hY
  set U : Set (ℝ × ℝ) := {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
  set A := ENNReal.ofReal (256 * N ^ 2 * Real.exp 4) * NNReal.pi
  have hN0 : 0 < N := by positivity
  have hG0 : 0 < G := Real.exp_pos _
  have hY0 : 0 < Y := Real.exp_pos _
  have hG4 : Real.exp 4 = G ^ 2 := by rw [hG, ← Real.exp_natCast_mul]; norm_num
  let S (b : ℂ) (Q M : ℝ) : Set (ℝ × ℝ) :=
    {z | ‖Complex.equivRealProdCLM.symm z - b‖ ^ 2 ≤ Q ∧ movingEndsWeight c z ≤ M}
  have hS (b : ℂ) {Q M : ℝ} (hQ : 0 ≤ Q) (hM : 0 ≤ M) (h : M * Q ≤ 256 * N ^ 2 * Real.exp 4) :
      ConformalSobolev.areaMeasure U (movingEndsWeight c) (S b Q M) ≤ A :=
    areaMeasure_le_of_forall_norm_sub_sq_le hQ hM h fun _ hz ↦ hz
  calc _ ≤ ConformalSobolev.areaMeasure U (movingEndsWeight c)
        (S 0 (G * Y) (N ^ 2 * G / Y) ∪ ⋃ i, (S (c i) (G * Y) (16 * N ^ 2 * G / Y) ∪
          S (c i) (16 * N * G * (1 + ‖c i‖ ^ 2) ^ 2 / Y)
            (16 * N * G * Y / (1 + ‖c i‖ ^ 2) ^ 2))) := by
        refine measure_mono fun z hz ↦ ?_
        simpa only [S, mem_union, mem_iUnion, mem_ofPred, sub_zero] using
          norm_sq_le_or_exists_norm_sub_sq_le_of_abs_movingEndsHeight_sub_le hz.1 hN hG hY hz.2
    _ ≤ A + ∑ _i : ι, (A + A) := by
        refine (measure_union_le _ _).trans (add_le_add (hS 0 (by positivity) (by positivity) ?_)
          ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            (measure_union_le _ _).trans (add_le_add (hS _ (by positivity) (by positivity) ?_)
              (hS _ (by positivity) (by positivity) ?_)))))
        · rw [hG4]
          field_simp
          norm_num
        · rw [hG4]
          field_simp
          norm_num
        · rw [hG4]
          field_simp
          norm_num
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **The height of a sphere with moving input ends is a height function** for its cylindrical
metric, for every finite family of centers: it is `C¹` off the centers with bounded gradient, its
sublevel sets are compact, and its bands of width `2` have bounded area. -/
theorem isHeight_movingEndsHeight (c : ι → ℂ) :
    ConformalSobolev.IsHeight {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
      (movingEndsWeight c) (movingEndsHeight c) where
  contDiffOn := contDiffOn_movingEndsHeight c
  exists_norm_fderiv_le := ⟨6, fun _ hz ↦ norm_fderiv_movingEndsHeight_le hz⟩
  isCompact_abs_le := isCompact_setOf_abs_movingEndsHeight_le c
  exists_areaMeasure_le := ⟨_, by finiteness, areaMeasure_abs_movingEndsHeight_sub_le c⟩

end TauCeti.Floer
