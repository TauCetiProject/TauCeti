/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Fredholm
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# The linearized operator along the input-exchange family is Fredholm

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on the pair of pants
`S = ℂ ∖ {0, 1}`. Each member is the pair-of-pants datum far out on the two input ends, and on the
output end it is the pair-of-pants datum translated by `c`: it is `H_∞(t) dt` in the end chart
`c + φ'_∞` recentred at `c`, not in the standard end chart `φ'_∞`. The realization
`D_u : W^{1,2}_0(S, F) → L²(S, F)` of its linearized operator for the cylindrical metric has
finite-dimensional kernel and closed range
(`TauCeti.SymplecticForm.finiteDimensional_ker_floerConformalSobolevOperator_of_recentered`). This
file proves that its cokernel is finite too, so that `D_u` is Fredholm, for data with a recentred
output end (`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_recentered`) and
along the whole input-exchange family
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_exchangePerturbation`).

The finiteness of the cokernel comes from a right parametrix spliced from local inverses, as for
the pair of pants
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_endParametrix`).
The core pieces are those of the pair of pants, and so are the pieces of the two input ends
(`hasEndParametrixPiece_floerConformalJetCoeff_of_isNondegenerateFixedPt`, in the namespace
`TauCeti.SymplecticForm`). The new piece is the output end, where the parametrix is still
transferred along the standard end chart `φ'_∞`, so its inverse must be that of the end model in
the standard chart
(`TauCeti.Floer.hasEndParametrixPiece_of_tendsto_endModelCoeff`). This needs the
coefficient field of `D_u` read in the standard chart to converge to that end model
(`exists_ae_norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_recentered`, in the
namespace `TauCeti.SymplecticForm`), which gives the end piece of the output end
(`hasEndParametrixPiece_floerConformalJetCoeff_of_recentered`, in the same
namespace).

* **Translating the data.** The translates by `c` of the data and of `u` are, far out, the
  pair-of-pants datum and a solution of its Floer equation in the standard chart, so their
  coefficient field converges to the end model there
  (`eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt`, in the namespace
  `TauCeti.SymplecticForm`).
  At the point `φ'_∞(ζ')` it is the coefficient field of the original data at
  `z = φ'_∞(ζ') + c`, except that the weight is read at `φ'_∞(ζ')` rather than at `z`.
* **Comparing the charts.** The point `z = φ'_∞(ζ)` is also `φ'_∞(ζ') + c`. Writing `Z` for `z` as
  a complex number, far out the translation by `c` changes `|Z|² ρ(Z)`, which tends to `2`, the
  weight `ρ(Z)` relative to `ρ(Z - c)`, and the direction `Z / |Z|`, by vanishing amounts
  (`|c| ≤ 1` while `|Z| → ∞`). The direction is `exp (2π i t)` at `ζ = (s, t)`
  (`TauCeti.Floer.equivRealProdCLM_symm_positiveEndChart_inf_div_norm`), so the angular
  coordinates of `ζ` and `ζ'` are close on the circle, and the end model, a continuous function of
  period one in `t`, is uniformly continuous in `exp (2π i t)`. The jet coefficients of the transfer
  along the chart at `ζ` and `ζ'` differ by the difference of the weighted conformal scales `r √ρ`
  and of the unit tangents of the chart (`TauCeti.Floer.norm_transferCoeff_one_sub_le`).
* **Uniformly in the translation.** These amounts vanish uniformly for `|c| ≤ 1`, so far out on
  the output end the coefficient field of data translated by any `|c| ≤ 1` is uniformly close to
  that of the data themselves
  (`TauCeti.SymplecticForm.exists_forall_norm_floerConformalJetCoeff_comp_sub_sub_le`): both are
  close to the end model in the standard chart, and the jet coefficient of the transfer along the
  chart has a right inverse of norm at most `2`. This is what makes the linearized operators along
  the input-exchange family depend continuously on `c`.

The index of `D_u` is not computed here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product and its graded
  commutativity.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on real Cauchy–Riemann operators on surfaces with cylindrical ends and their
  parametrices spliced from local inverses.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Topology Manifold

namespace TauCeti.Floer

/-- The quantity `|Z|² ρ(Z)` for the cylindrical weight `ρ(Z) = |Z|⁻² + |Z - 1|⁻²` of the pair of
pants in complex coordinates. Far out it tends to `2`, and the weighted conformal scale `r √ρ` of
the output end chart is `2π` times its square root. -/
private def weightNormSq (Z : ℂ) : ℝ := ‖Z‖ ^ 2 * ((‖Z‖ ^ 2)⁻¹ + (‖Z - 1‖ ^ 2)⁻¹)

/-- In terms of the point `z` of the plane, `√(|Z|² ρ(Z)) = |Z| √ρ(z)`. -/
private theorem sqrt_weightNormSq_eq (z : ℝ × ℝ) :
    √(weightNormSq (Complex.equivRealProdCLM.symm z)) =
      ‖Complex.equivRealProdCLM.symm z‖ * √(cylindricalWeight z) := by
  rw [weightNormSq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    cylindricalWeight_apply, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]

/-- The weighted conformal scale `r √ρ` of the output end chart is `2π √(|Z|² ρ(Z))`. -/
private theorem positiveEndChartScale_inf_mul_sqrt_cylindricalWeight (ζ : ℝ × ℝ) :
    positiveEndChartScale inf ζ * √(cylindricalWeight (positiveEndChart inf ζ)) =
      2 * π * √(weightNormSq (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ))) := by
  rw [positiveEndChartScale_apply, endCenter_inf, sub_zero, sqrt_weightNormSq_eq]
  ring

/-- Far out, `|Z|² ρ(Z)` is `1 + |(1 - Z⁻¹)⁻¹|²`, a continuous function of `Z⁻¹` near `0`. -/
private theorem weightNormSq_eq {Z : ℂ} (hZ : Z ≠ 0) (hZ1 : Z ≠ 1) :
    weightNormSq Z = 1 + ‖(1 - Z⁻¹)⁻¹‖ ^ 2 := by
  have h1 : (1 - Z⁻¹)⁻¹ = Z / (Z - 1) := by
    field_simp [sub_ne_zero.2 hZ1]
  have hZn : ‖Z‖ ≠ 0 := norm_ne_zero_iff.2 hZ
  rw [weightNormSq, h1, norm_div, mul_add, mul_inv_cancel₀ (pow_ne_zero 2 hZn), div_pow,
    div_eq_mul_inv]

/-- In the variable `w = Z⁻¹` and for `c` near `c₀`, the quantities compared in
`exists_forall_le_norm_weightNormSq` are close to their values at `w = 0`: there both weights
`|Z|² ρ(Z) = 1 + |(1 - w)⁻¹|²` and `|Z - c|² ρ(Z - c)` are `2`, and `g = 1 - c w = (Z - c) / Z` is
`1`. -/
private theorem eventually_nhds_weightNormSq {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (c₀ : ℝ) :
    ∀ᶠ p : ℂ × ℝ in 𝓝 ((0 : ℂ), c₀),
      |√(1 + ‖(1 - p.1)⁻¹‖ ^ 2) - √(1 + ‖(1 - p.1 / (1 - (p.2 : ℂ) * p.1))⁻¹‖ ^ 2)| < η ∧
      |1 - √(1 + ‖(1 - p.1)⁻¹‖ ^ 2) / √(1 + ‖(1 - p.1 / (1 - (p.2 : ℂ) * p.1))⁻¹‖ ^ 2) *
        ‖1 - (p.2 : ℂ) * p.1‖| < η ∧
      ‖1 - (1 - (p.2 : ℂ) * p.1) / (‖1 - (p.2 : ℂ) * p.1‖ : ℂ)‖ < δ ∧
      1 + ‖(1 - p.1)⁻¹‖ ^ 2 < 4 ∧ ‖p.1‖ < 1 / 2 ∧ ‖p.1 / (1 - (p.2 : ℂ) * p.1)‖ < 1 / 2 ∧
      1 / 2 < ‖1 - (p.2 : ℂ) * p.1‖ := by
  set g : ℂ × ℝ → ℂ := fun p ↦ 1 - (p.2 : ℂ) * p.1
  set A : ℂ × ℝ → ℝ := fun p ↦ √(1 + ‖(1 - p.1)⁻¹‖ ^ 2)
  set B : ℂ × ℝ → ℝ := fun p ↦ √(1 + ‖(1 - p.1 / g p)⁻¹‖ ^ 2)
  set D : ℂ × ℝ → ℝ := fun p ↦ ‖1 - g p / (‖g p‖ : ℂ)‖
  have hg : ContinuousAt g ((0 : ℂ), c₀) := by fun_prop
  have hg0 : g ((0 : ℂ), c₀) = 1 := by simp [g]
  have hgn : ‖g ((0 : ℂ), c₀)‖ ≠ 0 := by simp [hg0]
  have h1 : ContinuousAt (fun p : ℂ × ℝ ↦ 1 + ‖(1 - p.1)⁻¹‖ ^ 2) ((0 : ℂ), c₀) :=
    continuousAt_const.add (((continuousAt_const.sub continuousAt_fst).inv₀ (by simp)).norm.pow 2)
  have hA : ContinuousAt A ((0 : ℂ), c₀) := h1.sqrt
  have hB : ContinuousAt B ((0 : ℂ), c₀) :=
    (continuousAt_const.add (((continuousAt_const.sub (continuousAt_fst.div hg
      (by simp [hg0]))).inv₀ (by simp [hg0])).norm.pow 2)).sqrt
  have hD : ContinuousAt D ((0 : ℂ), c₀) :=
    (continuousAt_const.sub (hg.div (Complex.continuous_ofReal.continuousAt.comp hg.norm)
      (by simpa using hgn))).norm
  have hs2 : (0 : ℝ) < √(1 + 1) := by positivity
  have hA0 : A ((0 : ℂ), c₀) = √(1 + 1) := by simp [A]
  have hB0 : B ((0 : ℂ), c₀) = √(1 + 1) := by simp [B, hg0]
  refine (hA.sub hB).abs.eventually_lt continuousAt_const ?_ |>.and <|
    ((continuousAt_const.sub ((hA.div hB (by rw [hB0]; exact hs2.ne')).mul
      hg.norm)).abs.eventually_lt continuousAt_const ?_).and <|
    (hD.eventually_lt continuousAt_const ?_).and <|
    (h1.eventually_lt continuousAt_const ?_).and <|
    (continuousAt_fst.norm.eventually_lt continuousAt_const ?_).and <|
    ((continuousAt_fst.div hg (by simp [hg0])).norm.eventually_lt continuousAt_const ?_).and
      (continuousAt_const.eventually_lt hg.norm ?_)
  · simpa [hA0, hB0] using hη
  · simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, hA0, hB0, hg0, div_self hs2.ne',
      norm_one, mul_one, sub_self, abs_zero]
    exact hη
  · simpa [D, hg0] using hδ
  · norm_num
  · norm_num
  · simp
  · norm_num [hg0]

/-- **Far out, a translation by at most `1` barely changes the weight and the direction.** For
tolerances `η, δ > 0` there is a radius `R` beyond which, for every real `c` with `|c| ≤ 1`,
`√(|Z|² ρ(Z))` and `√(|Z - c|² ρ(Z - c))` differ by less than `η`, their ratio times
`|1 - c Z⁻¹| = |Z - c| / |Z|` (which is `√ρ(Z) / √ρ(Z - c)`) is within `η` of `1`, the directions
of `Z` and `Z - c` differ by less than `δ`, `|Z|² ρ(Z) ≤ 4` and `|Z| ≥ 2`. In the variable
`w = Z⁻¹` these quantities are continuous at `w = 0` jointly in `c`
(`eventually_nhds_weightNormSq`), so the radius can be chosen uniformly on the compact interval
`|c| ≤ 1`. -/
private theorem exists_forall_le_norm_weightNormSq {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ R, ∀ c : ℝ, |c| ≤ 1 → ∀ Z : ℂ, R ≤ ‖Z‖ →
      |√(weightNormSq Z) - √(weightNormSq (Z - c))| < η ∧
      |1 - √(weightNormSq Z) / √(weightNormSq (Z - c)) * ‖1 - c * Z⁻¹‖| < η ∧
      ‖Z / ‖Z‖ - (Z - c) / ‖Z - c‖‖ < δ ∧ weightNormSq Z ≤ 4 ∧ 2 ≤ ‖Z‖ := by
  -- On the compact interval `|c| ≤ 1` this holds uniformly for `w` near `0`.
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
      (P := fun w c ↦ |√(1 + ‖(1 - w)⁻¹‖ ^ 2) - √(1 + ‖(1 - w / (1 - (c : ℂ) * w))⁻¹‖ ^ 2)| < η ∧
        |1 - √(1 + ‖(1 - w)⁻¹‖ ^ 2) / √(1 + ‖(1 - w / (1 - (c : ℂ) * w))⁻¹‖ ^ 2) *
          ‖1 - (c : ℂ) * w‖| < η ∧
        ‖1 - (1 - (c : ℂ) * w) / (‖1 - (c : ℂ) * w‖ : ℂ)‖ < δ ∧ 1 + ‖(1 - w)⁻¹‖ ^ 2 < 4 ∧
        ‖w‖ < 1 / 2 ∧ ‖w / (1 - (c : ℂ) * w)‖ < 1 / 2 ∧ 1 / 2 < ‖1 - (c : ℂ) * w‖)
      fun c₀ _ ↦ eventually_nhds_weightNormSq hη hδ c₀)
  refine ⟨2 / r, fun c hc Z hZ ↦ ?_⟩
  have hZpos : 0 < ‖Z‖ := (by positivity : (0 : ℝ) < 2 / r).trans_le hZ
  have hZ0 : Z ≠ 0 := norm_pos_iff.1 hZpos
  have hw : dist Z⁻¹ 0 < r := by
    rw [dist_zero_right, norm_inv]
    calc ‖Z‖⁻¹ ≤ (2 / r)⁻¹ := inv_anti₀ (by positivity) hZ
      _ < r := by rw [inv_div]; linarith
  obtain ⟨hab, hq, hd, h4, hw2, hwg, hg2⟩ := hball hw c (abs_le.1 hc)
  have hg0 : 1 - (c : ℂ) * Z⁻¹ ≠ 0 := norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 2).trans hg2)
  -- `Z - c = Z g`, so `(Z - c)⁻¹ = w / g`, and both `Z` and `Z - c` lie off the unit disc.
  have hZc : Z - c = Z * (1 - c * Z⁻¹) := by field_simp
  have hinv : (Z - c)⁻¹ = Z⁻¹ / (1 - c * Z⁻¹) := by rw [hZc, mul_inv, div_eq_mul_inv]
  have h2Z : 2 < ‖Z‖ := by
    rw [norm_inv] at hw2
    rwa [inv_lt_comm₀ hZpos (by norm_num), one_div, inv_inv] at hw2
  have h2Zc : 2 < ‖Z - c‖ := by
    have hZc0 : Z - c ≠ 0 := by rw [hZc]; exact mul_ne_zero hZ0 hg0
    rw [← hinv, norm_inv] at hwg
    rwa [inv_lt_comm₀ (norm_pos_iff.2 hZc0) (by norm_num), one_div, inv_inv] at hwg
  have hne1 {W : ℂ} (hW : 2 < ‖W‖) : W ≠ 1 := by rintro rfl; norm_num at hW
  have hne0 {W : ℂ} (hW : 2 < ‖W‖) : W ≠ 0 := by rintro rfl; norm_num at hW
  have hfZ : weightNormSq Z = 1 + ‖(1 - Z⁻¹)⁻¹‖ ^ 2 := weightNormSq_eq hZ0 (hne1 h2Z)
  have hfZc : weightNormSq (Z - c) = 1 + ‖(1 - Z⁻¹ / (1 - c * Z⁻¹))⁻¹‖ ^ 2 := by
    rw [weightNormSq_eq (hne0 h2Zc) (hne1 h2Zc), hinv]
  refine ⟨by rwa [hfZ, hfZc], by rwa [hfZ, hfZc], ?_, by rw [hfZ]; exact h4.le, h2Z.le⟩
  -- The directions differ by the factor `g / |g|`.
  have hdir : Z / ‖Z‖ - (Z - c) / ‖Z - c‖ =
      Z / ‖Z‖ * (1 - (1 - c * Z⁻¹) / (‖1 - c * Z⁻¹‖ : ℂ)) := by
    have hgn : (‖1 - (c : ℂ) * Z⁻¹‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hg0)
    have hZn : (‖Z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hZpos.ne'
    rw [hZc, norm_mul, Complex.ofReal_mul]
    field_simp [hgn, hZn]
  rw [hdir, norm_mul, norm_div, Complex.norm_real, norm_norm, div_self hZpos.ne', one_mul]
  exact hd

/-- With `|Z|² ρ(Z) ≤ 4` at `Z = φ'_∞(ζ)`, the jet coefficient of the transfer along the output end
chart with the cutoff `1` has norm at most `4π + 2`. -/
private theorem norm_transferCoeff_inf_one_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ζ : ℝ × ℝ}
    (h4 : weightNormSq (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) ≤ 4) :
    ‖(positiveEndBandChart inf).transferCoeff (V := V) cylindricalWeight (fun _ ↦ 1) ζ‖ ≤
      4 * π + 2 := by
  have h := (positiveEndBandChart inf).norm_transferCoeff_le (V := V) cylindricalWeight
    (fun _ ↦ 1) ζ
  simp only [positiveEndBandChart_chart, positiveEndBandChart_scale, abs_one, mul_one,
    fderiv_const_apply, norm_zero, mul_zero, add_zero,
    positiveEndChartScale_inf_mul_sqrt_cylindricalWeight] at h
  have hs : √(weightNormSq (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ))) ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt h4
  nlinarith [Real.pi_pos]

/-- If `φ'_∞(ζ) = φ'_∞(ζ') + c`, the jet coefficients of the transfer along the output end chart
with the cutoff `1` at `ζ` and `ζ'` differ by at most `2π η + 2η`, when the weighted scales
`√(|Z|² ρ(Z))` at `Z = φ'_∞(ζ)` and `Z - c` and the unit tangents at `ζ` and `ζ'` differ by less
than `η`. -/
private theorem norm_transferCoeff_inf_one_sub_le_of_eq_add {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {c η : ℝ} {ζ ζ' : ℝ × ℝ} {Z : ℂ}
    (hζζ' : positiveEndChart inf ζ = positiveEndChart inf ζ' + (c, 0))
    (hZ : Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) = Z)
    (h1 : |√(weightNormSq Z) - √(weightNormSq (Z - c))| < η)
    (he : ‖endUnitTangent inf ζ - endUnitTangent inf ζ'‖ < η) :
    ‖(positiveEndBandChart inf).transferCoeff (V := V) cylindricalWeight (fun _ ↦ 1) ζ -
        (positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ'‖ ≤
      2 * π * η + 2 * η := by
  subst hZ
  refine (norm_transferCoeff_one_sub_le inf ζ ζ').trans ?_
  rw [positiveEndChartScale_inf_mul_sqrt_cylindricalWeight,
    positiveEndChartScale_inf_mul_sqrt_cylindricalWeight,
    equivRealProdCLM_symm_positiveEndChart_inf_eq_sub hζζ', ← mul_sub, abs_mul,
    abs_of_pos (by positivity)]
  gcongr

/-- **Assembling four comparisons.** If `a` is within `η B` of `a'` with `‖a'‖ ≤ 2B`, `T` has norm
at most `4π + 2` and is within `2π η + 2η` of `T'`, `a' T'` is within `ε / 4` of `g'` and `g'`
within `η` of `g`, and `η (40 B + 1) ≤ ε / 4`, then `a T` is within `ε` of `g`. -/
private theorem norm_comp_sub_le_of_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a a' : F →L[ℝ] G} {T T' : E →L[ℝ] F} {g g' : E →L[ℝ] G} {B η ε : ℝ} (hη : 0 ≤ η)
    (hB : 0 ≤ B) (hε : 0 < ε) (hηε : η * (40 * B + 1) ≤ ε / 4) (ha : ‖a - a'‖ ≤ η * B)
    (ha' : ‖a'‖ ≤ 2 * B) (hT : ‖T‖ ≤ 4 * π + 2) (hTT : ‖T - T'‖ ≤ 2 * π * η + 2 * η)
    (h' : ‖a'.comp T' - g'‖ ≤ ε / 4) (hg : ‖g' - g‖ ≤ η) : ‖a.comp T - g‖ ≤ ε := by
  have hsplit :
      a.comp T - g = (a - a').comp T + a'.comp (T - T') + (a'.comp T' - g') + (g' - g) := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [hsplit]
  refine norm_add₄_le.trans ?_
  have hηB : 0 ≤ η * B := mul_nonneg hη hB
  have hc1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ha hT (norm_nonneg _) hηB)
  have hc2 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ha' hTT (norm_nonneg _) (by linarith))
  have hπ := mul_le_mul_of_nonneg_left Real.pi_le_four hηB
  have hsum : η * B * (4 * π + 2) + 2 * B * (2 * π * η + 2 * η) ≤ η * B * 38 := by
    calc η * B * (4 * π + 2) + 2 * B * (2 * π * η + 2 * η) = 8 * (η * B * π) + 6 * (η * B) := by
          ring
      _ ≤ 8 * (η * B * 4) + 6 * (η * B) := by gcongr
      _ = η * B * 38 := by ring
  have hηε' : η * B * 38 + η ≤ ε / 4 := by nlinarith only [hηε, hηB]
  linarith only [hc1, hc2, h', hg, hsum, hηε', hε]

/-- On the output end the weight `|Z|² ρ(Z) = 1 + |Z|² / |Z - 1|²` is at least `1`. -/
private theorem one_le_weightNormSq {Z : ℂ} (hZ : Z ≠ 0) : 1 ≤ weightNormSq Z := by
  rw [weightNormSq, mul_add, mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hZ))]
  exact le_add_of_nonneg_right (by positivity)

/-- At every point of the output end, a linear map on jets is controlled by its composition with
the jet coefficient of the transfer along the end chart with the cutoff `1`: that coefficient
scales the value slot by `r √ρ = 2π √(|Z|² ρ(Z)) ≥ 1` and rotates the two derivative slots, so it
has a right inverse of norm at most `2`. -/
private theorem norm_le_two_mul_norm_comp_transferCoeff_inf_one {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : V × V × V →L[ℝ] W) (ζ : ℝ × ℝ) :
    ‖A‖ ≤
      2 * ‖A.comp ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ)‖ := by
  set r := positiveEndChartScale inf ζ
  set a := (fderiv ℝ (positiveEndChart inf) ζ (1, 0)).1
  set b := (fderiv ℝ (positiveEndChart inf) ζ (1, 0)).2
  set k := r * √(cylindricalWeight (positiveEndChart inf ζ))
  have hr : 0 < r := positiveEndChartScale_pos inf ζ
  have hab : (a / r) * (a / r) + (b / r) * (b / r) = 1 := by
    have h := sq_positiveEndChartScale_eq_sq_add_sq inf ζ
    field_simp
    linear_combination -h
  have har : |a / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]; exact abs_fst_fderiv_positiveEndChart_le inf ζ
  have hbr : |b / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]; exact abs_snd_fderiv_positiveEndChart_le inf ζ
  have hk : 1 ≤ k := by
    have hZ := equivRealProdCLM_symm_positiveEndChart_ne_endCenter inf ζ
    rw [endCenter_inf] at hZ
    have h1 := Real.one_le_sqrt.2 (one_le_weightNormSq hZ)
    simp only [k, r, positiveEndChartScale_inf_mul_sqrt_cylindricalWeight]
    nlinarith [Real.two_le_pi]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  -- The preimage of `v`: undo the scaling of the value slot and the rotation of the derivatives.
  set v' : V × V × V := (k⁻¹ • v.1, (a / r) • v.2.1 + (b / r) • v.2.2,
    (-(b / r)) • v.2.1 + (a / r) • v.2.2)
  have hv' : (positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ v' = v := by
    rw [ConformalBandChart.transferCoeff_apply, positiveEndBandChart_chart,
      positiveEndBandChart_scale]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [v', mul_one, smul_smul]
      rw [show r * √(cylindricalWeight (positiveEndChart inf ζ)) = k from rfl,
        mul_inv_cancel₀ (by positivity), one_smul]
    · simp only [v', fderiv_const_apply, zero_apply, mul_zero, one_mul, smul_add,
        smul_smul]
      linear_combination (norm := module) hab • v.2.1
    · simp only [v', fderiv_const_apply, zero_apply, mul_zero, one_mul, smul_add,
        smul_smul]
      linear_combination (norm := module) hab • v.2.2
  have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h21 : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have h22 : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  have hrot (p q : ℝ) (hp : |p| ≤ 1) (hq : |q| ≤ 1) : ‖p • v.2.1 + q • v.2.2‖ ≤ 2 * ‖v‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg p, abs_nonneg q, norm_nonneg v.2.1, norm_nonneg v.2.2]
  have hv'n : ‖v'‖ ≤ 2 * ‖v‖ := by
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨hrot _ _ har hbr,
      hrot _ _ (by rwa [abs_neg]) har⟩⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    calc k⁻¹ * ‖v.1‖ ≤ 1 * ‖v.1‖ := by gcongr; exact inv_le_one_of_one_le₀ hk
      _ ≤ 2 * ‖v‖ := by linarith [norm_nonneg v]
  set T := (positiveEndBandChart inf).transferCoeff (V := V) cylindricalWeight (fun _ ↦ 1) ζ
  calc ‖A v‖ = ‖A.comp T v'‖ := by
        rw [ContinuousLinearMap.comp_apply, hv']
    _ ≤ ‖A.comp T‖ * ‖v'‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖A.comp T‖ * (2 * ‖v‖) := by gcongr
    _ = 2 * ‖A.comp T‖ * ‖v‖ := by ring

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The pointwise comparison with the end model across the recentring.** Let
`z = φ'_∞(ζ) = φ'_∞(ζ') + c`, with `Z = z` read in `ℂ`. Suppose that at `Z` the translation by `c`
changes `√(|Z|² ρ(Z))` by less than `η` and the weight by a factor within `η` of `1`, with
`|Z|² ρ(Z) ≤ 4`; that the unit tangents of the chart at `ζ` and `ζ'`, and the values of `G`
there, differ by less than `η`; that the coefficient field of the data translated by `c`, read at
`ζ'` in the standard chart, is within `ε / 4` of `G`; and that `‖M(z)‖ ≤ B` with
`η (40 B + 1) ≤ ε / 4`, `η ≤ 1`. Then `M` read at `ζ` in the standard chart is within `ε` of `G`. -/
private theorem norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_eq_add
    (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V)
    {c : ℝ} (G : ℝ × ℝ → V × V × V →L[ℝ] V) {ζ ζ' : ℝ × ℝ}
    (hζζ' : positiveEndChart inf ζ = positiveEndChart inf ζ' + (c, 0)) {B η ε : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) (hηε : η * (40 * B + 1) ≤ ε / 4)
    (hMB : ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (positiveEndChart inf ζ)‖ ≤ B)
    {Z : ℂ} (hZ : Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) = Z)
    (h1 : |√(weightNormSq Z) - √(weightNormSq (Z - c))| < η)
    (h2 : |1 - √(weightNormSq Z) / √(weightNormSq (Z - c)) * ‖1 - (c : ℂ) * Z⁻¹‖| < η)
    (h4 : weightNormSq Z ≤ 4) (he : ‖endUnitTangent inf ζ - endUnitTangent inf ζ'‖ < η)
    (hg : ‖G ζ' - G ζ‖ < η)
    (h5 : ‖(ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (z + (c, 0)))
        (fun z ↦ Ks (z + (c, 0))) (fun z ↦ Kt (z + (c, 0))) (fun z ↦ u (z + (c, 0)))
        (positiveEndChart inf ζ')).comp
            ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ') - G ζ'‖ ≤
          ε / 4) :
    ‖(ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (positiveEndChart inf ζ)).comp
        ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) - G ζ‖ ≤ ε := by
  set M := ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u
  set M' := ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (z + (c, 0)))
    (fun z ↦ Ks (z + (c, 0))) (fun z ↦ Kt (z + (c, 0))) (fun z ↦ u (z + (c, 0)))
  set T := fun ζ ↦ (positiveEndBandChart inf).transferCoeff (V := V) cylindricalWeight (fun _ ↦ 1) ζ
  subst hZ
  have hW := equivRealProdCLM_symm_positiveEndChart_inf_eq_sub hζζ'
  have hZ0 : 0 < ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖ := by
    have := equivRealProdCLM_symm_positiveEndChart_ne_endCenter inf ζ
    rw [endCenter_inf] at this
    exact norm_pos_iff.2 this
  have hW0 : 0 < ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) - c‖ := by
    have := equivRealProdCLM_symm_positiveEndChart_ne_endCenter inf ζ'
    rw [endCenter_inf, hW] at this
    exact norm_pos_iff.2 this
  have hfZ := sqrt_weightNormSq_eq (positiveEndChart inf ζ)
  have hfW := sqrt_weightNormSq_eq (positiveEndChart inf ζ')
  rw [hW] at hfW
  set Z := Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hMB
  have hρz := sqrt_cylindricalWeight_positiveEndChart_pos inf ζ
  have hρw := sqrt_cylindricalWeight_positiveEndChart_pos inf ζ'
  -- (a) The weight: `√(f Z) / √(f (Z - c)) |1 - c Z⁻¹| = √ρ(z) / √ρ(w)`.
  have hq : √(weightNormSq Z) / √(weightNormSq (Z - c)) * ‖1 - (c : ℂ) * Z⁻¹‖ =
      √(cylindricalWeight (positiveEndChart inf ζ)) /
        √(cylindricalWeight (positiveEndChart inf ζ')) := by
    rw [hfZ, hfW, show (1 : ℂ) - c * Z⁻¹ = (Z - c) / Z by field_simp [norm_pos_iff.1 hZ0], norm_div]
    field_simp
  have ha1 : ‖M (positiveEndChart inf ζ) - M' (positiveEndChart inf ζ')‖ ≤ η * B :=
    (norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_comp_add_le ω cylindricalWeight J Ks Kt
      u hζζ'.symm hρz).trans (mul_le_mul (hq ▸ h2).le hMB (norm_nonneg _) hη.le)
  -- (b) Assemble with the comparison of the transfer coefficients at `ζ` and `ζ'`.
  have ha3 : ‖M' (positiveEndChart inf ζ')‖ ≤ 2 * B := by
    have h := norm_sub_le (M (positiveEndChart inf ζ))
      (M (positiveEndChart inf ζ) - M' (positiveEndChart inf ζ'))
    rw [sub_sub_cancel] at h
    nlinarith [mul_le_mul_of_nonneg_right hη1 hB0]
  exact norm_comp_sub_le_of_le hη.le hB0 hε hηε ha1 ha3 (norm_transferCoeff_inf_one_le h4)
    (norm_transferCoeff_inf_one_sub_le_of_eq_add hζζ' rfl h1 he) h5 hg.le

/-- **The translated data converge to the end model in the standard chart.** Under the
hypotheses of `exists_ae_norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_recentered`,
the translates by `c` of the data and of `u` are, beyond the height `R₁` of the standard chart
`φ'_∞`, the pair-of-pants data and a solution of their Floer equation, so their coefficient field
read along `φ'_∞` is eventually uniformly within `ε` of the end model of `x`. -/
private theorem eventually_forall_norm_floerConformalJetCoeff_comp_add_comp_transferCoeff_sub_lt
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → DifferentiableAt ℝ u (positiveEndChart inf ζ + (c, 0)))
    (hF : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv Ks Kt u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    {x : ℝ → V} (hxc : Continuous x)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) x atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (z + (c, 0)) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (z + (c, 0))) (fun z ↦ Kt (z + (c, 0))) (fun z ↦ u (z + (c, 0)))
          (positiveEndChart inf (s, t))).comp
              ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
        endModelCoeff inf (fun t ↦ Je t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
          (s, t)‖ < ε :=
  ω.eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt hH hHs hJe
    (J := fun z ↦ J (z + (c, 0))) (Ks := fun z ↦ Ks (z + (c, 0)))
    (Kt := fun z ↦ Kt (z + (c, 0))) (u := fun z ↦ u (z + (c, 0))) (T := R₁) hJeq
    (fun ζ hζ ↦ hK _ (by rwa [fst_positiveEndCoord_positiveEndChart]))
    (fun ζ hζ ↦ DifferentiableAt.comp (positiveEndChart inf ζ) (hu ζ hζ)
      (differentiableAt_id.add_const ((c, 0) : ℝ × ℝ)))
    (fun ζ hζ ↦ by
      rw [ω.perturbedFDeriv_comp_add_right]
      exact hF _ (by rwa [fst_positiveEndCoord_positiveEndChart]))
    (β := fun _ ↦ 1) (fun _ _ ↦ ⟨rfl, by simp⟩) hxc hux hδ hε

/-- Along a continuous loop `x`, the end data of the output end, the structures
`t ↦ J_∞(t, x(t))` of a `C¹` family and the linearizations `t ↦ dX_{H_∞(t)}(x(t))` of a jointly
`C²` Hamiltonian, are continuous. -/
private theorem continuous_endData (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ}
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {x : ℝ → V} (hxc : Continuous x) :
    (Continuous fun t ↦ (Je t (x t)).toLinearMap.toContinuousLinearMap) ∧
      Continuous fun t ↦
        fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t) :=
  ⟨hJe.continuous.comp (continuous_id.prodMk hxc),
    ω.continuous_fderiv_hamiltonianVectorField_positiveEndHamiltonian hHs hxc⟩

/-- **Far out, translating by at most `1` barely changes the chart data.** Let `x` be a continuous
loop of period one along which the structures `J_∞(t, x(t))` have period one. For every `η > 0`
there is a height `T₀` such that, for every real `c` with `|c| ≤ 1`, every `T ≥ 0` and every `ζ`
beyond the height `max (T + 1) T₀` of the output end, the point `z = φ'_∞(ζ)`, read as `Z` in `ℂ`,
is `φ'_∞(ζ') + c` for some `ζ'` beyond the height `T` with `t ∈ [0, 1)`; at `Z` the translation
by `c` changes `√(|Z|² ρ(Z))` by less than `η` and the weight by a factor within `η` of `1`,
`|Z|² ρ(Z) ≤ 4`, and the unit tangents of the chart and the end models of `x` at `ζ` and `ζ'`
differ by less than `η`. -/
private theorem exists_forall_exists_positiveEndChart_inf_eq_add_and_lt (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {x : ℝ → V} (hxc : Continuous x) (hxp : Periodic x 1)
    (hJxp : Periodic (fun t ↦ Je t (x t)) 1) {η : ℝ} (hη : 0 < η) :
    ∃ T₀ : ℝ, ∀ c : ℝ, |c| ≤ 1 → ∀ T : ℝ, 0 ≤ T → ∀ ζ : ℝ × ℝ, max (T + 1) T₀ < ζ.1 →
      ∀ Z : ℂ, Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) = Z →
      ∃ ζ' : ℝ × ℝ, T < ζ'.1 ∧ ζ'.2 ∈ Ico (0 : ℝ) 1 ∧
        positiveEndChart inf ζ = positiveEndChart inf ζ' + (c, 0) ∧
        |√(weightNormSq Z) - √(weightNormSq (Z - c))| < η ∧
        |1 - √(weightNormSq Z) / √(weightNormSq (Z - c)) * ‖1 - (c : ℂ) * Z⁻¹‖| < η ∧
        weightNormSq Z ≤ 4 ∧ ‖endUnitTangent inf ζ - endUnitTangent inf ζ'‖ < η ∧
        ‖endModelCoeff inf (fun t ↦ Je t (x t))
            (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t)) ζ -
          endModelCoeff inf (fun t ↦ Je t (x t))
            (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
            ζ'‖ < η := by
  obtain ⟨hJxc, hSc⟩ := continuous_endData ω hHs hJe hxc
  obtain ⟨δ, hδpos, hang⟩ := exists_pos_forall_norm_endModelCoeff_sub_lt inf hJxc hSc hJxp
    (fun t ↦ by simp only [hxp t, periodic_positiveEndHamiltonian (hH inf) t]) hη
  obtain ⟨R, hR⟩ := exists_forall_le_norm_weightNormSq hη hδpos
  refine ⟨R, fun c hc T hT ζ hζ Z hZ ↦ ?_⟩
  subst hZ
  -- Read the point `z = φ'_∞(ζ)` in the recentred chart: `z = φ'_∞(ζ') + c`; far out
  -- `|z| = 2 exp (2π ζ₁)` exceeds `R`.
  obtain ⟨ζ', hζ'1, hζ'2, hζζ'⟩ := exists_positiveEndChart_inf_eq_add hc hT
    ((le_max_left _ _).trans_lt hζ)
  have hRZ := le_norm_equivRealProdCLM_symm_positiveEndChart_inf (R := R) (ζ := ζ)
    (max_le ((le_max_right _ _).trans hζ.le) (by linarith [(le_max_left (T + 1) R).trans hζ.le]))
  obtain ⟨h1, h2, h3, h4, -⟩ := hR c hc _ hRZ
  obtain ⟨he, hg⟩ := hang ζ ζ' (by
    rw [Circle.coe_exp, Circle.coe_exp, ← equivRealProdCLM_symm_positiveEndChart_inf_div_norm,
      ← equivRealProdCLM_symm_positiveEndChart_inf_div_norm,
      equivRealProdCLM_symm_positiveEndChart_inf_eq_sub hζζ']
    exact h3)
  exact ⟨ζ', hζ'1, hζ'2, hζζ', h1, h2, h4, he, hg⟩

/-- **The linearized operator with a recentred output end converges to the end model in the
standard end chart.** Let `|c| ≤ 1`, and far out on the output end, beyond the height `R₁` of the
end chart `c + φ'_∞` recentred at `c`, let the Floer data be cylindrical, `J(φ'_∞(s, t) + c) =
J_∞(t)` for a `C¹` family `J_∞`, with the pair-of-pants perturbation of period-one Hamiltonians
`H_q` (with `H_∞` jointly `C²`) translated by `c`; let `u` be differentiable and solve the Floer
equation there, and let the loops of `u` read in the recentred chart converge uniformly to a
continuous loop `x` of period one, with slice defect tending uniformly to zero. If the coefficient
field `M` of the linearized operator on the conformal jets of the cylindrical weight is
essentially bounded on `S`, then `M` read in the standard end chart `φ'_∞` with the cutoff `1`
converges in `L^∞` to the end model `TauCeti.Floer.endModelCoeff` of the orbit `x`: for every
`ε > 0`, beyond some height it is within `ε` of the end model almost everywhere.

The two charts differ by the translation by `c`, which far out on the end moves points by an
amount that is small compared with their distance to the centre: it changes the weighted
conformal scale `r √ρ`, the direction of the chart and the angular coordinate by vanishing
amounts, while the translated data are the pair-of-pants data in the standard chart. -/
theorem exists_ae_norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_recentered
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc : |c| ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → DifferentiableAt ℝ u (positiveEndChart inf ζ + (c, 0)))
    (hF : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv Ks Kt u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {x : ℝ → V} (hxc : Continuous x) (hxp : Periodic x 1)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) x atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ᵐ ζ ∂stripMeasure, T₀ < ζ.1 →
      ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (positiveEndChart inf ζ)).comp
              ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
        endModelCoeff inf (fun t ↦ Je t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
          ζ‖ ≤ ε := by
  -- The coefficient field is essentially bounded along the end chart, by `B ≥ 1`.
  have hφ := quasiMeasurePreserving_positiveEndChart inf
  have hMb := ae_le_lpNorm_exponent_top (hM.comp_quasiMeasurePreserving_top hφ)
  set B := lpNorm (ω.floerConformalJetCoeff cylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u ∘ positiveEndChart inf) ∞
      stripMeasure + 1
  -- Choose the tolerance `η`, then the height `R` beyond which the charts are close and `T₄`.
  set η := min 1 (ε / (4 * (40 * B + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity [show (1 : ℝ) ≤ B by simp [B]])
  have hηε : η * (40 * B + 1) ≤ ε / 4 := by
    rw [← le_div_iff₀ (by positivity [show (1 : ℝ) ≤ B by simp [B]]), div_div]
    exact min_le_right _ _
  obtain ⟨R, hR⟩ := exists_forall_exists_positiveEndChart_inf_eq_add_and_lt ω hH hHs hJe hxc hxp
    (periodic_apply_of_forall_positiveEndChart_add_eq inf (c, 0) hJeq hxp) hη
  -- Far out, the translated data are those of the pair of pants in the standard chart.
  obtain ⟨T₄, hT₄⟩ := eventually_atTop.1
    (ω.eventually_forall_norm_floerConformalJetCoeff_comp_add_comp_transferCoeff_sub_lt hH hHs
      hJe hJeq hK hu hF hxc hux hδ (by positivity : 0 < ε / 4))
  set T₁ := max T₄ (max R₁ 0)
  refine ⟨max (T₁ + 1) R, ?_⟩
  filter_upwards [hMb] with ζ hζM hζ
  -- Read the point `z = φ'_∞(ζ)` in the recentred chart: `z = φ'_∞(ζ') + c`.
  have hT₁ : 0 ≤ T₁ := (le_max_right R₁ 0).trans (le_max_right _ _)
  obtain ⟨ζ', hζ'1, hζ'2, hζζ', h1, h2, h4, he, hg⟩ := hR c hc T₁ hT₁ ζ hζ _ rfl
  have h5 := hT₄ ζ'.1 ((le_max_left _ _).trans hζ'1.le) ζ'.2 (Ico_subset_Icc_self hζ'2)
  rw [Prod.mk.eta] at h5
  exact norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_eq_add ω _ Ks Kt u _ hζζ' hη
    (min_le_left _ _) hε hηε (hζM.trans (le_add_of_nonneg_right zero_le_one)) rfl h1 h2 h4 he
    (by rw [norm_sub_rev]; exact hg) h5.le

/-- **Translating the data barely changes the weight in front of the zeroth-order term.** Let
`z = φ'_∞(ζ) = φ'_∞(ζ') + c` with `Z = z` read in `ℂ`, and suppose that at `Z` the translation by
`c` changes the weight by a factor within `η ≤ 1/2` of `1`. Then the coefficient field on conformal
jets at `z` of the data and map translated by `c` is at most twice the coefficient field of the
data at `z - c`: only the weight is read at a different point, and the two weights differ by a
factor less than `2`. -/
private theorem norm_floerConformalJetCoeff_comp_sub_le (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) {c : ℝ}
    {ζ ζ' : ℝ × ℝ} (hζζ' : positiveEndChart inf ζ = positiveEndChart inf ζ' + (c, 0)) {η : ℝ}
    (hη : η ≤ 1 / 2) {Z : ℂ} (hZ : Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) = Z)
    (h2 : |1 - √(weightNormSq Z) / √(weightNormSq (Z - c)) * ‖1 - (c : ℂ) * Z⁻¹‖| < η) :
    ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (z - (c, 0))) (fun z ↦ Ks (z - (c, 0)))
        (fun z ↦ Kt (z - (c, 0))) (fun z ↦ u (z - (c, 0))) (positiveEndChart inf ζ)‖ ≤
      2 * ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (positiveEndChart inf ζ')‖ := by
  subst hZ
  have hW := equivRealProdCLM_symm_positiveEndChart_inf_eq_sub hζζ'
  have hZ0 : 0 < ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖ := by
    have := equivRealProdCLM_symm_positiveEndChart_ne_endCenter inf ζ
    rw [endCenter_inf] at this
    exact norm_pos_iff.2 this
  have hW0 : 0 < ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) - c‖ := by
    have := equivRealProdCLM_symm_positiveEndChart_ne_endCenter inf ζ'
    rw [endCenter_inf, hW] at this
    exact norm_pos_iff.2 this
  have hfZ := sqrt_weightNormSq_eq (positiveEndChart inf ζ)
  have hfW := sqrt_weightNormSq_eq (positiveEndChart inf ζ')
  rw [hW] at hfW
  have hρz := sqrt_cylindricalWeight_positiveEndChart_pos inf ζ
  have hρw := sqrt_cylindricalWeight_positiveEndChart_pos inf ζ'
  set Z := Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)
  -- The ratio of the weights is `q = √ρ(z) / √ρ(z - c)`, within `1/2` of `1`.
  have hq : √(weightNormSq Z) / √(weightNormSq (Z - c)) * ‖1 - (c : ℂ) * Z⁻¹‖ =
      √(cylindricalWeight (positiveEndChart inf ζ)) /
        √(cylindricalWeight (positiveEndChart inf ζ')) := by
    rw [hfZ, hfW, show (1 : ℂ) - c * Z⁻¹ = (Z - c) / Z by field_simp [norm_pos_iff.1 hZ0], norm_div]
    field_simp
  rw [hq] at h2
  set q := √(cylindricalWeight (positiveEndChart inf ζ)) /
    √(cylindricalWeight (positiveEndChart inf ζ'))
  have hq2 : 1 / 2 < q := by linarith [(abs_lt.1 h2).2]
  have hinv : |1 - √(cylindricalWeight (positiveEndChart inf ζ')) /
      √(cylindricalWeight (positiveEndChart inf ζ))| ≤ 1 := by
    have hqi : √(cylindricalWeight (positiveEndChart inf ζ')) /
        √(cylindricalWeight (positiveEndChart inf ζ)) = q⁻¹ := by rw [inv_div]
    have hq0 : 0 < q := by linarith
    rw [hqi, abs_le]
    constructor
    · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_comm₀ hq0 (by norm_num)]
      norm_num; linarith
    · linarith [inv_pos.2 hq0]
  set M := ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u
  set Mc := ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (z - (c, 0)))
    (fun z ↦ Ks (z - (c, 0))) (fun z ↦ Kt (z - (c, 0))) (fun z ↦ u (z - (c, 0)))
  have h : ‖M (positiveEndChart inf ζ') - Mc (positiveEndChart inf ζ)‖ ≤
      |1 - √(cylindricalWeight (positiveEndChart inf ζ')) /
        √(cylindricalWeight (positiveEndChart inf ζ))| * ‖M (positiveEndChart inf ζ')‖ := by
    have h := norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_comp_add_le ω
      cylindricalWeight J Ks Kt u (v := -(c, 0)) (w := positiveEndChart inf ζ)
      (z := positiveEndChart inf ζ') (by rw [hζζ', add_neg_cancel_right]) hρw
    simp only [← sub_eq_add_neg] at h
    exact h
  have h3 : ‖M (positiveEndChart inf ζ') - Mc (positiveEndChart inf ζ)‖ ≤
      ‖M (positiveEndChart inf ζ')‖ :=
    h.trans (mul_le_of_le_one_left (norm_nonneg _) hinv)
  calc ‖Mc (positiveEndChart inf ζ)‖ =
        ‖M (positiveEndChart inf ζ') - (M (positiveEndChart inf ζ') -
          Mc (positiveEndChart inf ζ))‖ := by rw [sub_sub_cancel]
    _ ≤ ‖M (positiveEndChart inf ζ')‖ +
        ‖M (positiveEndChart inf ζ') - Mc (positiveEndChart inf ζ)‖ := norm_sub_le _ _
    _ ≤ 2 * ‖M (positiveEndChart inf ζ')‖ := by linarith

/-- Far out on the output end the coefficient field of pair-of-pants data, read in the standard
chart over a period, is bounded: it converges to the end model, which is bounded, and the jet
coefficient of the transfer along the chart has a right inverse of norm at most `2`. -/
private theorem exists_forall_norm_floerConformalJetCoeff_positiveEndChart_inf_le
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun x ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) x 1) ∧
      Kt (positiveEndChart inf ζ) = fun x ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) x Complex.I)
    {u : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → DifferentiableAt ℝ u (positiveEndChart inf ζ))
    (hF : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    {x : ℝ → V} (hxc : Continuous x)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) x atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1)) :
    ∃ B T : ℝ, 0 ≤ B ∧ ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (positiveEndChart inf ζ)‖ ≤
          B := by
  set Jx : ℝ → AlmostComplexStructure V := fun t ↦ Je t (x t)
  set S : ℝ → V →L[ℝ] V :=
    fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t)
  set G := endModelCoeff inf Jx S
  obtain ⟨hJxc, hSc⟩ := continuous_endData ω hHs hJe hxc
  -- The end model only depends on the angle, continuously, so it is bounded.
  obtain ⟨BG, hBG⟩ := (isCompact_singleton.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1) (f := G) (by
      rw [show G = fun ζ ↦ (endModelRotation inf Jx ζ).comp (stationaryJetCoeff Jx S ζ) from
        funext fun ζ ↦ endModelCoeff_def inf Jx S ζ]
      exact ((continuous_endModelRotation inf hJxc).clm_comp
        (continuous_stationaryJetCoeff hJxc hSc)).continuousOn)
  have hG {ζ : ℝ × ℝ} (h : ζ.2 ∈ Icc (0 : ℝ) 1) : ‖G ζ‖ ≤ BG := by
    rw [show G ζ = G (0, ζ.2) from endModelCoeff_eq_of_snd_eq inf Jx S rfl]
    exact hBG _ ⟨rfl, h⟩
  have hBG0 : 0 ≤ BG := (norm_nonneg _).trans (hG (ζ := (0, 0)) ⟨le_rfl, zero_le_one⟩)
  -- Far out the field read in the chart is within `1` of the end model.
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (ω.eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt hH hHs hJe
      (β := fun _ ↦ 1) hJeq hK hu hF (fun _ _ ↦ ⟨rfl, by simp⟩) hxc hux hδ one_pos)
  refine ⟨2 * (BG + 1), T, by positivity, fun ζ h1 h2 ↦ ?_⟩
  have h := hT ζ.1 h1 ζ.2 h2
  rw [Prod.mk.eta] at h
  refine (norm_le_two_mul_norm_comp_transferCoeff_inf_one _ ζ).trans ?_
  linarith [norm_le_insert' ((ω.floerConformalJetCoeff cylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (positiveEndChart inf ζ)).comp
      ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ)) (G ζ), hG h2]

/-- **The pointwise comparison of a translate with the data.** Let
`z = φ'_∞(ζ) = φ'_∞(ζ') + c` with `Z = z` read in `ℂ`. Suppose that at `Z` the translation by `c`
changes `√(|Z|² ρ(Z))` by less than `η` and the weight by a factor within `η ≤ 1/2` of `1`, with
`|Z|² ρ(Z) ≤ 4`; that the unit tangents of the chart at `ζ` and `ζ'`, and the values of `G` there,
differ by less than `η`; that the coefficient field `M` of the data, read in the standard chart, is
within `ε / 16` of `G` at `ζ` and at `ζ'`; and that `2 ‖M(φ'_∞(ζ'))‖ ≤ B` with
`η (40 B + 1) ≤ ε / 16`. Then at `z` the coefficient fields of the data translated by `c` and of
the data themselves differ by at most `ε`. -/
private theorem norm_floerConformalJetCoeff_comp_sub_sub_le_of_eq_add (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) {c : ℝ}
    (G : ℝ × ℝ → V × V × V →L[ℝ] V) {ζ ζ' : ℝ × ℝ}
    (hζζ' : positiveEndChart inf ζ = positiveEndChart inf ζ' + (c, 0)) {B η ε : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hε : 0 < ε) (hηε : η * (40 * B + 1) ≤ ε / 4 / 4)
    (hMB : 2 * ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (positiveEndChart inf ζ')‖ ≤ B)
    {Z : ℂ} (hZ : Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) = Z)
    (h1 : |√(weightNormSq Z) - √(weightNormSq (Z - c))| < η)
    (h2 : |1 - √(weightNormSq Z) / √(weightNormSq (Z - c)) * ‖1 - (c : ℂ) * Z⁻¹‖| < η)
    (h4 : weightNormSq Z ≤ 4) (he : ‖endUnitTangent inf ζ - endUnitTangent inf ζ'‖ < η)
    (hg : ‖G ζ - G ζ'‖ < η)
    (hζM : ‖(ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (positiveEndChart inf ζ)).comp
      ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) - G ζ‖ < ε / 4 / 4)
    (hζ'M : ‖(ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (positiveEndChart inf ζ')).comp
      ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ') - G ζ'‖ <
        ε / 4 / 4) :
    ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (z - (c, 0)))
        (fun z ↦ Ks (z - (c, 0))) (fun z ↦ Kt (z - (c, 0))) (fun z ↦ u (z - (c, 0)))
        (positiveEndChart inf ζ) -
      ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (positiveEndChart inf ζ)‖ ≤ ε := by
  set M := ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u
  set Mc := ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (z - (c, 0)))
    (fun z ↦ Ks (z - (c, 0))) (fun z ↦ Kt (z - (c, 0))) (fun z ↦ u (z - (c, 0)))
  set T := (positiveEndBandChart inf).transferCoeff (V := V) cylindricalWeight (fun _ ↦ 1)
  -- The translated field at `ζ` is bounded, so it is within `ε / 4` of the end model.
  have hcM := norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_eq_add ω
    (fun z ↦ J (z - (c, 0))) (fun z ↦ Ks (z - (c, 0))) (fun z ↦ Kt (z - (c, 0)))
    (fun z ↦ u (z - (c, 0))) G hζζ' hη (hη2.trans (by norm_num)) (by positivity) hηε
    ((norm_floerConformalJetCoeff_comp_sub_le ω J Ks Kt u hζζ' hη2 hZ h2).trans hMB) hZ h1 h2 h4 he
    (by rw [norm_sub_rev]; exact hg) (by simp only [add_sub_cancel_right]; exact hζ'M.le)
  -- Both fields are within `ε / 4` of the end model in the chart, hence within `ε` of each other.
  refine (norm_le_two_mul_norm_comp_transferCoeff_inf_one _ ζ).trans ?_
  rw [ContinuousLinearMap.sub_comp]
  have := norm_sub_le_norm_sub_add_norm_sub ((Mc (positiveEndChart inf ζ)).comp (T ζ)) (G ζ)
    ((M (positiveEndChart inf ζ)).comp (T ζ))
  rw [norm_sub_rev (G ζ)] at this
  linarith

/-- **Far out on the output end, translating the data by at most `1` barely changes the linearized
operator.** Let the Floer data be, beyond the height `R₁` of the output end chart `φ'_∞`, the
structures `J(φ'_∞(s, t)) = J_∞(t)` of a `C¹` family and the pair-of-pants perturbation of
period-one Hamiltonians `H_q` with `H_∞` jointly `C²`, and let `u` be differentiable and solve the
Floer equation there, with loops converging uniformly to a continuous loop `x` of period one and
slice defect tending uniformly to zero. Then for every `ε > 0` there is a height `T` beyond which,
for every real `c` with `|c| ≤ 1`, the coefficient field on conformal jets of the data and map
translated by `c`, `z ↦ (J, K_s, K_t, u)(z - c)`, is within `ε` of that of the data and map
themselves.

Both coefficient fields, read in the standard chart, converge to the end model of `x`, and this
convergence is uniform in `c`: far out, the translation by `c` changes the weighted conformal scale,
the direction of the chart and the angular coordinate by amounts which vanish uniformly for
`|c| ≤ 1`. -/
theorem exists_forall_norm_floerConformalJetCoeff_comp_sub_sub_le
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun x ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) x 1) ∧
      Kt (positiveEndChart inf ζ) = fun x ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) x Complex.I)
    {u : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → DifferentiableAt ℝ u (positiveEndChart inf ζ))
    (hF : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    {x : ℝ → V} (hxc : Continuous x) (hxp : Periodic x 1)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) x atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ c : ℝ, |c| ≤ 1 → ∀ z : ℝ × ℝ, T < (positiveEndCoord inf z).1 →
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (z - (c, 0)) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (z - (c, 0))) (fun z ↦ Kt (z - (c, 0))) (fun z ↦ u (z - (c, 0))) z -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ ε := by
  -- Far out the field of the data is bounded by `B₀` and within `ε / 16` of the end model.
  obtain ⟨B₀, T₂, hB₀, hMB₀⟩ := exists_forall_norm_floerConformalJetCoeff_positiveEndChart_inf_le
    ω hH hHs hJe hJeq hK hu hF hxc hux hδ
  obtain ⟨T₄, hT₄⟩ := eventually_atTop.1
    (ω.eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt hH hHs hJe
      (β := fun _ ↦ 1) hJeq hK hu hF (fun _ _ ↦ ⟨rfl, by simp⟩) hxc hux hδ
      (by positivity : 0 < ε / 4 / 4))
  -- Choose the tolerance `η`, then the height `R` beyond which the charts are close.
  have hB : 0 < 40 * (2 * B₀) + 1 := by positivity
  set η := min (1 / 2) (ε / 4 / (4 * (40 * (2 * B₀) + 1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηε : η * (40 * (2 * B₀) + 1) ≤ ε / 4 / 4 := by
    rw [← le_div_iff₀ hB, div_div]
    exact min_le_right _ _
  obtain ⟨R, hR⟩ := exists_forall_exists_positiveEndChart_inf_eq_add_and_lt ω hH hHs hJe hxc hxp
    (periodic_apply_of_forall_positiveEndChart_add_eq inf 0
      (fun ζ hζ ↦ by rw [add_zero]; exact hJeq ζ hζ) hxp) hη
  set T₁ := max T₄ (max T₂ (max R₁ 0))
  have hT₁ : 0 ≤ T₁ := (le_max_right R₁ 0).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨max (T₁ + 1) R, fun c hc z hz ↦ ?_⟩
  -- Read `z` as `φ'_∞(ζ)` with `t ∈ [0, 1)`, and as `φ'_∞(ζ') + c` in the recentred chart.
  have hz0 : Complex.equivRealProdCLM.symm z ≠ 0 := fun h0 ↦ by
    rw [fst_positiveEndCoord, h0, ← endCenter_inf, re_endCoord_endCenter, mul_zero] at hz
    linarith [le_max_left (T₁ + 1) R]
  have h2z : 2 < ‖Complex.equivRealProdCLM.symm z‖ := by
    have h := (lt_fst_positiveEndCoord_inf_iff (r := 0) hz0).1
      (by linarith [le_max_left (T₁ + 1) R])
    rwa [mul_zero, Real.exp_zero, mul_one] at h
  obtain ⟨ζ, ⟨-, hζ2⟩, rfl⟩ := mem_image_positiveEndChart_inf_of_two_lt_norm h2z
  rw [fst_positiveEndCoord_positiveEndChart] at hz
  obtain ⟨ζ', hζ'1, hζ'2, hζζ', h1, h2, h4, he, hg⟩ := hR c hc T₁ hT₁ ζ hz _ rfl
  have hT₄T₁ : T₄ ≤ T₁ := le_max_left _ _
  have hT₂T₁ : T₂ ≤ T₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hζM := hT₄ ζ.1 (by linarith [le_max_left (T₁ + 1) R]) ζ.2 (Ico_subset_Icc_self hζ2)
  have hζ'M := hT₄ ζ'.1 (by linarith) ζ'.2 (Ico_subset_Icc_self hζ'2)
  rw [Prod.mk.eta] at hζM hζ'M
  exact norm_floerConformalJetCoeff_comp_sub_sub_le_of_eq_add ω
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u _ hζζ' hη
    (min_le_left _ _) hε hηε (by linarith [hMB₀ ζ' (by linarith) (Ico_subset_Icc_self hζ'2)]) rfl
    h1 h2 h4 he hg hζM hζ'M

section Fredholm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The output-end contribution to a right parametrix for a recentred output end.** Under the
hypotheses of `exists_ae_norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_recentered`,
if the stationary cylinder operator `∂s + J_∞(t, x(t)) (∂t - dX_{H'_∞(t)}(x(t)))` is invertible on
`W^{1,2}(ℝ × S¹, F)`, then the output end carries an end piece of a right parametrix of `D_u` in the
standard end chart `φ'_∞` (`TauCeti.Floer.HasEndParametrixPiece`): an operator `Q` such that `D_u`
applied to the transfer `β · (Q h ∘ ψ)` along `φ'_∞`, for a cutoff `β` living far enough out on the
end, is the transfer of `β(φ'_∞) h + K h + E h` with `K` compact and `‖E‖ ≤ B ε`. This is the
recentred counterpart of
`hasEndParametrixPiece_floerConformalJetCoeff`. -/
theorem hasEndParametrixPiece_floerConformalJetCoeff_of_recentered
    (ω : SymplecticForm F) {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc : |c| ≤ 1)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F}
    (hJe : ContDiff ℝ 1 fun p : ℝ × F ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hK : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → F}
    (hu : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → DifferentiableAt ℝ u (positiveEndChart inf ζ + (c, 0)))
    (hF : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv Ks Kt u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] F))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {x : ℝ → F} (hxc : Continuous x) (hxp : Periodic x 1)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) x atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    (hD : (stationarySobolevOperator (fun t ↦ Je t (x t)) fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t)).IsInvertible) :
    HasEndParametrixPiece inf (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) :=
  hasEndParametrixPiece_of_tendsto_endModelCoeff inf hM
    (hJe.continuous.comp (continuous_id.prodMk hxc))
    (ω.continuous_fderiv_hamiltonianVectorField_positiveEndHamiltonian hHs hxc) hD
    fun _ hε ↦ ω.exists_ae_norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_recentered hH
      hHs hc hJe hJeq hK hu hF hM hxc hxp hux hδ hε

/-- **The linearized operator with a recentred output end is Fredholm.** Let `F` be a
finite-dimensional complex inner product space whose symplectic form `ω` is `Im ⟪·, ·⟫`, let `H_q`
be jointly `C³` period-one Hamiltonians on the three ends of the pair of pants `S = ℂ ∖ {0, 1}`,
with nondegenerate one-periodic orbits `x_q` of the end Hamiltonians, and let `0 ≤ c ≤ 1`. Let
`(J, K_s, K_t)` be Floer data on `S` which far out on the input ends are the structures `J_q(t)` of
a `C¹` family and the pair-of-pants perturbation of the `H_q` in the positive end charts `φ'_q`,
and far out on the output end are the structures `J_∞(t)` and the pair-of-pants perturbation
translated by `c`, in the end chart `c + φ'_∞` recentred at `c`; the structures `J_q(t)` are
compatible with `ω` and `C²` in `t` along `x_q`. Let `u` be `C¹` on `S`, solve the Floer equation
far out on the ends, and converge there, in these end charts, to the orbits `x_q`, while on all of
`S` the structures `J(z, u z)` are `ω`-compatible and the data are regular along `u`. Then the
realization `D_u : W^{1,2}_0(S, F) → L²(S, F)` of the linearized Floer operator for the
cylindrical metric is Fredholm. -/
theorem isFredholm_floerConformalSobolevOperator_of_recentered
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → F}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : ∀ q, Periodic (x q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Je : Puncture → ℝ → F → AlmostComplexStructure F} {R₁ : ℝ}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (x q t)).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hK : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv Ks Kt u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, q ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : ∀ q, q ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hcabs : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hM := ω.memLp_floerConformalJetCoeff_of_recentered hH hHs₂ hcabs
    (fun q ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt).continuousOn) hJe hJeq
    hJeq_inf hK hK_inf hJ hKs hKt hu hF hF_inf hux hux_inf hδ hδ_inf
  refine isFredholm_floerConformalSobolevOperator_of_endParametrix ω hω (hX zero)
    (contDiff_uncurry_positiveEndHamiltonian (hHs zero)) (periodic_positiveEndHamiltonian (hH zero))
    (hx zero) (hxp zero) (hnd zero) (fun z hz ↦ (hJ z hz).continuousAt.comp
      (f := fun z ↦ (z, u z)) (continuousAt_id.prodMk (hu z hz).continuousAt)) hc hM
    (ω.finiteDimensional_ker_floerConformalSobolevOperator_of_recentered hH hHs₂ hc₀ hc₁ hX hx hnd
      hJe hJex hJeq hJeq_inf hK hK_inf hJ hKs hKt hu hc hF hF_inf hux hux_inf hδ hδ_inf)
    fun q ↦ ?_
  set R := max R₁ 1
  have hR₁ : R₁ ≤ R := le_max_left _ _
  have hR1 : 1 ≤ R := le_max_right _ _
  by_cases hq : q = inf
  · -- The output end: the end model is reached in the standard chart by translating by `c`.
    subst hq
    exact ω.hasEndParametrixPiece_floerConformalJetCoeff_of_recentered
      hH (hHs₂ inf) hcabs (hJe inf) (R₁ := R) (fun ζ hζ ↦ hJeq_inf ζ (hR₁.trans hζ))
      (fun z hz ↦ hK_inf z (hR₁.trans hz))
      (fun ζ hζ ↦ (hu _ (positiveEndChart_inf_add_mem_thricePuncturedSphereReal hcabs
        (hR1.trans hζ))).differentiableAt one_ne_zero)
      (fun z hz ↦ hF_inf z (hR₁.trans hz)) hM
      (continuous_iff_continuousAt.2 fun t ↦ (hx inf t).continuousAt) (hxp inf) hux_inf hδ_inf
      (isInvertible_stationarySobolevOperator_of_compatible ω hω (hX inf)
        (contDiff_uncurry_positiveEndHamiltonian (hHs inf))
        (periodic_positiveEndHamiltonian (hH inf)) (hx inf) (hxp inf) (hnd inf) (hJex inf)
        (hJx inf) (periodic_apply_of_forall_positiveEndChart_add_eq inf (c, 0) hJeq_inf (hxp inf)))
  · -- An input end: far out the data are those of the pair of pants.
    exact ω.hasEndParametrixPiece_floerConformalJetCoeff_of_isNondegenerateFixedPt hω hH (hHs q)
      (hX q) (hx q) (hxp q) (hnd q) (hJe q) (hJex q) (hJx q) (hJeq q hq) (hK q hq)
      (fun z hz _ ↦ (hu z hz).differentiableAt one_ne_zero) (hF q hq) hM (hux q hq) (hδ q hq)

/-- **The linearized operator along the input-exchange family is Fredholm.** Let `F` be a
finite-dimensional complex inner product space whose symplectic form `ω` is `Im ⟪·, ·⟫`, let `H_q`
be jointly `C³` period-one Hamiltonians on the three ends of the pair of pants `S = ℂ ∖ {0, 1}`,
with nondegenerate one-periodic orbits `x_q` of the end Hamiltonians, and let `0 ≤ c ≤ 1`. For
the member `K_c = TauCeti.Floer.exchangePerturbation H c` of the input-exchange family, whose
output end is recentred at `c`, and structures `J` which far out on the ends are `C¹` families
`J_q(t)`, compatible with `ω` and `C²` in `t` along `x_q`, let `u` be `C¹` on `S`, solve the Floer
equation of `(J, K_c)` far out on the ends and converge there, in the end charts of `K_c`, to the
orbits `x_q`, while `J(z, u z)` is `ω`-compatible on all of `S`. Then the realization
`D_u : W^{1,2}_0(S, F) → L²(S, F)` of the linearized Floer operator of `(J, K_c)` for the
cylindrical metric is Fredholm. -/
theorem isFredholm_floerConformalSobolevOperator_exchangePerturbation
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → F}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : ∀ q, Periodic (x q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Je : Puncture → ℝ → F → AlmostComplexStructure F} {R₁ : ℝ}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (x q t)).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] F))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, q ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : ∀ q, q ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).IsFredholm := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  -- Beyond the height `max R₁ 2`, `K_c` is the pair-of-pants datum on the input ends and its
  -- translate by `c` on the output end.
  have hR₁ : R₁ ≤ max R₁ 2 := le_max_left _ _
  have h1 {r : ℝ} (hr : max R₁ 2 ≤ r) : 1 < r := by linarith [le_max_right R₁ 2]
  exact ω.isFredholm_floerConformalSobolevOperator_of_recentered hω hH hHs hc₀ hc₁ hX hx hxp hnd
    hJe hJex hJx (fun q hq ζ hζ ↦ hJeq q hq ζ (hR₁.trans hζ))
    (fun ζ hζ ↦ hJeq_inf ζ (hR₁.trans hζ))
    (fun q hq _ _ hz ↦ by
      have h := exchangePerturbation_eq_of_pos_fst_positiveEndCoord (H := H) hc₀ hc₁ hq
        (by linarith [h1 hz])
      exact ⟨funext fun x ↦ by rw [h], funext fun x ↦ by rw [h]⟩)
    (fun _ hz ↦ by
      have h := exchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord (H := H) hc₀ hc₁ (h1 hz)
      exact ⟨funext fun x ↦ by rw [h], funext fun x ↦ by rw [h]⟩) hJ
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs₂ c hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs₂ c hz (u z) Complex.I) hu hc
    (fun q hq z hz hzR ↦ hF q hq z hz (hR₁.trans hzR)) (fun z hz ↦ hF_inf z (hR₁.trans hz)) hux
    hux_inf hδ hδ_inf

end Fredholm

end TauCeti.SymplecticForm
