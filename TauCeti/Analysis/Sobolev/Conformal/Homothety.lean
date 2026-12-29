/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Cutoff
public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Analysis.Sobolev.JetOperator
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Operator.RightInverse
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Gluing right inverses along cut-off homotheties

Let `ρ (ds² + dt²)` be a conformal metric on an open subset `U` of the plane, and suppose that `U`
is covered by two pieces, each of which is identified by a homothety `z ↦ b z + d` with a part of
another domain `U'` with its metric `ρ' (ds² + dt²)`, up to a bounded distortion `Λ` of the metrics.
Sections over `U'`, cut off by a function `β` supported in the piece, then transfer to sections over
`U`, boundedly for the `W^{1,p}` norms of the two metrics. This file proves the linear gluing
theorem for first-order operators in this situation. If the operator `D` over `U` is close on each
piece to the pull-back of an operator `D'` over the corresponding `U'` which has a right inverse,
and if the derivatives of the cutoffs are small in the metric `ρ`, then `D` has a right inverse,
with norm bounded in terms of `Λ`, the bound on the cutoffs and the norms of the two given right
inverses only.

The spheres obtained by plumbing two punctured spheres along a long neck are covered in this way by
the two pieces: the plumbing map is a homothety, and the constants do not depend on the length of
the neck.

**The argument.** On orthonormal jets `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)`, the transfer of a section
is the multiplication operator by `TauCeti.ConformalSobolev.homothetyCoeff`, composed with the
homothety (`TauCeti.ConformalSobolev.IsCutHomothety.pullbackW1p`). Conjugating the given right
inverses by the transfer, after restricting the right-hand side to the two parts `S` and `U ∖ S` on
which the cutoffs are `1`, gives an operator `Q` such that `D Q` differs from the identity by at
most `1/2` (`TauCeti.ConformalSobolev.IsCutHomothety.`
`exists_norm_jetOperator_sub_indicatorMultiplication_le`), and a Neumann series corrects `Q`
(`MeasureTheory.Lp.exists_rightInverse_of_norm_sub_indicatorMultiplication_le`).

## Main definitions

In the namespace `TauCeti.ConformalSobolev`:

* `homothetyLp`: `Lᵖ` functions read through a homothety on a measurable set.
* `homothetyScale`: the factor `b √(ρ'(b z + d) / ρ(z))` between the two metrics.
* `homothetyCoeff`: the coefficient field of the transfer of sections on orthonormal jets.
* `IsCutHomothety U ρ U' ρ' b d β B Λ`: the homothety `z ↦ b z + d` and the cutoff `β` identify a
  piece of `U` with a piece of `U'`, with bound `B` on the cutoff and distortion `Λ` of the metrics.
* `IsCutHomothety.pullbackW1p`: the transfer `W^{1,p}_0(U', ρ') → W^{1,p}_0(U, ρ)`.

## Main results

* `IsCutHomothety.pullbackW1p_toW1p`: on test sections, the transfer is `ξ ↦ (z ↦ β(z) ξ(b z + d))`.
* `IsCutHomothety.norm_pullbackW1p_apply_le`: the transfer has norm at most `3 B Λ³`.
* `IsCutHomothety.exists_norm_jetOperator_sub_indicatorMultiplication_le`: a right inverse over `U'`
  gives an approximate right inverse over the piece.
* `norm_orthonormalJet_le_of_homothety`, `eLpNorm_indicator_orthonormalJet_le_of_homothety`: a
  homothety which distorts the metrics by at most the factor `Λ` increases orthonormal jets by at
  most the factor `Λ`, and their `Lᵖ` norms by at most the factor `Λ³`.
* `exists_rightInverse_of_isCutHomothety`: **the linear gluing theorem**.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on approximate right inverses along a pre-glued curve.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.ConformalSobolev

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E]
variable {U U' A : Set (ℝ × ℝ)} {ρ ρ' : ℝ × ℝ → ℝ} {b K : ℝ} {d : ℝ × ℝ} {p : ℝ≥0∞}

/-! ### Functions read through a homothety -/

/-- The inverse homothety undoes the homothety. -/
theorem inv_smul_smul_add_add_neg {b : ℝ} (hb : b ≠ 0) (d z : ℝ × ℝ) :
    b⁻¹ • (b • z + d) + -(b⁻¹ • d) = z := by
  rw [smul_add, inv_smul_smul₀ hb, add_neg_cancel_right]

/-- The homothety undoes the inverse homothety. -/
theorem smul_inv_smul_add_neg_add {b : ℝ} (hb : b ≠ 0) (d w : ℝ × ℝ) :
    b • (b⁻¹ • w + -(b⁻¹ • d)) + d = w := by
  rw [smul_add, smul_inv_smul₀ hb, smul_neg, smul_inv_smul₀ hb, neg_add_cancel_right]

/-- **A homothety distorts the area measures by the ratio of the weights.** If on a measurable set
`A` the homothety `z ↦ b z + d` maps into `U'` and `ρ(z) ≤ K b² ρ'(b z + d)`, then the image under
it of the area measure of `ρ` on `U ∩ A` is at most `K` times the area measure of `ρ'` on `U'`. -/
theorem map_restrict_areaMeasure_homothety_le (hU : MeasurableSet U) (hb : b ≠ 0)
    (hK : 0 ≤ K) (hA : MeasurableSet A)
    (h : ∀ z ∈ U ∩ A, b • z + d ∈ U' ∧ ρ z ≤ K * (b ^ 2 * ρ' (b • z + d))) :
    ((areaMeasure U ρ).restrict A).map (fun z ↦ b • z + d) ≤
      ENNReal.ofReal K • areaMeasure U' ρ' := by
  have hg : Measurable fun z : ℝ × ℝ ↦ b • z + d := by fun_prop
  refine Measure.le_iff.2 fun S hS ↦ ?_
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  set P := U ∩ (A ∩ (fun z ↦ b • z + d) ⁻¹' S)
  have hP : MeasurableSet P := hU.inter (hA.inter (hg hS))
  have hPS : P ⊆ (fun z ↦ d + b • z) ⁻¹' (S ∩ U') := fun z hz ↦ by
    rw [mem_preimage, add_comm]
    exact ⟨hz.2.2, (h z ⟨hz.1, hz.2.1⟩).1⟩
  have hb2 : ENNReal.ofReal (b ^ 2) * ENNReal.ofReal |(b ^ 2)⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg b), abs_of_nonneg (by positivity),
      mul_inv_cancel₀ (pow_ne_zero 2 hb), ENNReal.ofReal_one]
  calc ((areaMeasure U ρ).restrict A).map (fun z ↦ b • z + d) S
      = ∫⁻ z in P, ENNReal.ofReal (ρ z) := by
        rw [Measure.map_apply hg hS, Measure.restrict_apply (hg hS), areaMeasure_def,
          withDensity_apply _ ((hg hS).inter hA), Measure.restrict_restrict ((hg hS).inter hA),
          inter_comm _ A, inter_comm _ U]
    _ ≤ ∫⁻ z in P, ENNReal.ofReal K * (ENNReal.ofReal (b ^ 2) *
          ENNReal.ofReal (ρ' (d + b • z))) := by
        refine setLIntegral_mono' hP fun z hz ↦ ?_
        have hz' := (h z ⟨hz.1, hz.2.1⟩).2
        rw [← ENNReal.ofReal_mul (sq_nonneg b), ← ENNReal.ofReal_mul hK, add_comm d]
        exact ENNReal.ofReal_le_ofReal hz'
    _ ≤ ∫⁻ z in (fun z ↦ d + b • z) ⁻¹' (S ∩ U'), ENNReal.ofReal K * (ENNReal.ofReal (b ^ 2) *
          ENNReal.ofReal (ρ' (d + b • z))) := lintegral_mono_set hPS
    _ = ENNReal.ofReal K * ∫⁻ w in S ∩ U', ENNReal.ofReal (ρ' w) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          Measure.setLIntegral_comp_add_smul volume (fun w ↦ ENNReal.ofReal (ρ' w)) d hb,
          Module.finrank_prod, Module.finrank_self, ← mul_assoc (ENNReal.ofReal (b ^ 2)), hb2,
          one_mul]
    _ = (ENNReal.ofReal K • areaMeasure U' ρ') S := by
        rw [_root_.smul_apply, smul_eq_mul, areaMeasure_def, withDensity_apply _ hS,
          Measure.restrict_restrict hS]

/-- Almost-everywhere properties for the area measure of `ρ'` on `U'` pull back along a homothety,
on the set where it distorts the area measures by a bounded factor. -/
theorem ae_areaMeasure_homothety (hU : MeasurableSet U) (hb : b ≠ 0) (hK : 0 ≤ K)
    (hA : MeasurableSet A)
    (h : ∀ z ∈ U ∩ A, b • z + d ∈ U' ∧ ρ z ≤ K * (b ^ 2 * ρ' (b • z + d))) {P : ℝ × ℝ → Prop}
    (hP : ∀ᵐ w ∂areaMeasure U' ρ', P w) : ∀ᵐ z ∂areaMeasure U ρ, z ∈ A → P (b • z + d) := by
  have hac := (Measure.absolutelyContinuous_of_le
    (map_restrict_areaMeasure_homothety_le hU hb hK hA h)).trans
      (Measure.smul_absolutelyContinuous (c := ENNReal.ofReal K))
  exact (ae_restrict_iff' hA).1 (ae_of_ae_map (by fun_prop) (hac.ae_le hP))

variable [Fact (1 ≤ p)]

/-- **Functions read through a homothety, cut off to a set.** The operator `f ↦ 1_A(z) f(b z + d)`
from `Lᵖ(U', ρ')` to `Lᵖ(U, ρ)`, for a measurable set `A` on which the homothety distorts the area
measures by at most the factor `K`. -/
def homothetyLp (hU : MeasurableSet U) (hb : b ≠ 0) (hK : 0 ≤ K) (hA : MeasurableSet A)
    (h : ∀ z ∈ U ∩ A, b • z + d ∈ U' ∧ ρ z ≤ K * (b ^ 2 * ρ' (b • z + d))) :
    Lp E p (areaMeasure U' ρ') →L[ℝ] Lp E p (areaMeasure U ρ) :=
  (extendByZeroRestrict ℝ (areaMeasure U ρ) hA.nullMeasurableSet).toContinuousLinearMap.comp
    (Lp.compOfMapLeSmul ℝ (f := fun z ↦ b • z + d) (by fun_prop) ENNReal.ofReal_ne_top
      (map_restrict_areaMeasure_homothety_le hU hb hK hA h))

/-- The operator `homothetyLp` is composition with the homothety on `A`, and zero off `A`. -/
theorem coeFn_homothetyLp (hU : MeasurableSet U) (hb : b ≠ 0) (hK : 0 ≤ K) (hA : MeasurableSet A)
    (h : ∀ z ∈ U ∩ A, b • z + d ∈ U' ∧ ρ z ≤ K * (b ^ 2 * ρ' (b • z + d)))
    (f : Lp E p (areaMeasure U' ρ')) :
    homothetyLp hU hb hK hA h f =ᵐ[areaMeasure U ρ] A.indicator fun z ↦ f (b • z + d) := by
  refine (coeFn_extendByZeroRestrict (𝕜 := ℝ) hA.nullMeasurableSet _).trans ?_
  filter_upwards [(ae_restrict_iff' hA).1 (Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ)
    (f := fun z ↦ b • z + d) (by fun_prop) ENNReal.ofReal_ne_top
      (map_restrict_areaMeasure_homothety_le hU hb hK hA h) f)] with z hz
  by_cases hzA : z ∈ A
  · rw [indicator_of_mem hzA, indicator_of_mem hzA]
    exact hz hzA
  · rw [indicator_of_notMem hzA, indicator_of_notMem hzA]

/-- The operator `homothetyLp` does not depend on the bound `K` on the distortion. -/
theorem homothetyLp_congr {K' : ℝ} (hU : MeasurableSet U) (hb : b ≠ 0) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (hA : MeasurableSet A) (h : ∀ z ∈ U ∩ A, b • z + d ∈ U' ∧ ρ z ≤ K * (b ^ 2 * ρ' (b • z + d)))
    (h' : ∀ z ∈ U ∩ A, b • z + d ∈ U' ∧ ρ z ≤ K' * (b ^ 2 * ρ' (b • z + d))) :
    (homothetyLp hU hb hK hA h : Lp E p (areaMeasure U' ρ') →L[ℝ] Lp E p (areaMeasure U ρ)) =
      homothetyLp hU hb hK' hA h' :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext
    ((coeFn_homothetyLp hU hb hK hA h f).trans (coeFn_homothetyLp hU hb hK' hA h' f).symm)

/-- For a distortion `K ≥ 1`, the operator `homothetyLp` has norm at most `K`, for every exponent.
-/
theorem norm_homothetyLp_apply_le (hU : MeasurableSet U) (hb : b ≠ 0) (hK : 1 ≤ K)
    (hA : MeasurableSet A)
    (h : ∀ z ∈ U ∩ A, b • z + d ∈ U' ∧ ρ z ≤ K * (b ^ 2 * ρ' (b • z + d)))
    (f : Lp E p (areaMeasure U' ρ')) :
    ‖homothetyLp hU hb (zero_le_one.trans hK) hA h f‖ ≤ K * ‖f‖ := by
  have h₁ := Lp.norm_compOfMapLeSmul_le (𝕜 := ℝ) (f := fun z : ℝ × ℝ ↦ b • z + d) (by fun_prop)
    ENNReal.ofReal_ne_top
    (map_restrict_areaMeasure_homothety_le hU hb (zero_le_one.trans hK) hA h) f
  refine ((LinearIsometry.norm_map _ _).trans_le h₁).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (zero_le_one.trans hK)]
  exact Real.rpow_le_self_of_one_le hK
    (by simpa using ENNReal.one_sub_one_div_toReal_nonneg (Fact.out : 1 ≤ p))

/-! ### Cut-off jets read through a homothety -/

/-- **The scale of a homothety between two conformal metrics.** The factor
`b √(ρ'(b z + d)) / √(ρ(z))` by which `z ↦ b z + d` stretches lengths, with the sign of `b`: it
relates the derivatives of a section and of its pull-back in orthonormal frames. -/
def homothetyScale (ρ ρ' : ℝ × ℝ → ℝ) (b : ℝ) (d z : ℝ × ℝ) : ℝ :=
  b * √(ρ' (b • z + d)) / √(ρ z)

/-- The definition of the scale of a homothety. -/
theorem homothetyScale_def (ρ ρ' : ℝ × ℝ → ℝ) (b : ℝ) (d z : ℝ × ℝ) :
    homothetyScale ρ ρ' b d z = b * √(ρ' (b • z + d)) / √(ρ z) :=
  (rfl)

/-- The absolute value of the scale of a homothety, as a quotient of square roots. -/
theorem abs_homothetyScale_eq (ρ ρ' : ℝ × ℝ → ℝ) (b : ℝ) (d z : ℝ × ℝ) :
    |homothetyScale ρ ρ' b d z| = √(b ^ 2 * ρ' (b • z + d)) / √(ρ z) := by
  rw [homothetyScale_def, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq_eq_abs]

/-- A homothety which enlarges the metric at `z` by at most the factor `Λ` has scale at most `Λ`
there. -/
theorem abs_homothetyScale_le_of_le {Λ : ℝ} (hΛ : 0 ≤ Λ) {z : ℝ × ℝ}
    (h : b ^ 2 * ρ' (b • z + d) ≤ Λ ^ 2 * ρ z) : |homothetyScale ρ ρ' b d z| ≤ Λ := by
  rw [abs_homothetyScale_eq]
  refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) hΛ ?_
  rw [← Real.sqrt_sq hΛ, ← Real.sqrt_mul (sq_nonneg Λ)]
  exact Real.sqrt_le_sqrt h

/-- The operator which multiplies the value of a jet by `s` and keeps its derivatives has norm at
most `Λ` if `|s| ≤ Λ` and `1 ≤ Λ`. -/
theorem norm_smul_fst_prod_snd_le {s Λ : ℝ} (hΛ : 1 ≤ Λ) (hs : |s| ≤ Λ) :
    ‖(s • ContinuousLinearMap.fst ℝ V (V × V)).prod (ContinuousLinearMap.snd ℝ V (V × V))‖ ≤ Λ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hΛ) fun x ↦ ?_
  refine norm_prod_le_iff.2 ⟨?_, (norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg _) hΛ)⟩
  rw [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hs (norm_fst_le x) (norm_nonneg _) (zero_le_one.trans hΛ)

variable (V) in
/-- **The coefficient field of the transfer of sections.** The orthonormal jet at `z` of the section
`β(z) ξ(b z + d)` is this operator applied to the orthonormal jet of `ξ` at `b z + d`
(`TauCeti.ConformalSobolev.orthonormalJet_smul_comp_homothety`): the derivatives are multiplied by
the scale, and then the jet is cut off by `β`. -/
def homothetyCoeff (ρ ρ' : ℝ × ℝ → ℝ) (b : ℝ) (d : ℝ × ℝ) (β : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    V × V × V →L[ℝ] V × V × V :=
  (cutoffCoeff V ρ β z).comp ((ContinuousLinearMap.fst ℝ V (V × V)).prod
    (homothetyScale ρ ρ' b d z • ContinuousLinearMap.snd ℝ V (V × V)))

/-- The coefficient field of the transfer of sections, evaluated on a jet. -/
@[simp]
theorem homothetyCoeff_apply (ρ ρ' : ℝ × ℝ → ℝ) (b : ℝ) (d : ℝ × ℝ) (β : ℝ × ℝ → ℝ) (z : ℝ × ℝ)
    (x : V × V × V) :
    homothetyCoeff V ρ ρ' b d β z x =
      (β z • x.1,
        (β z * homothetyScale ρ ρ' b d z) • x.2.1 + (fderiv ℝ β z (1, 0) / √(ρ z)) • x.1,
        (β z * homothetyScale ρ ρ' b d z) • x.2.2 + (fderiv ℝ β z (0, 1) / √(ρ z)) • x.1) := by
  simp [homothetyCoeff, mul_smul]

/-- A cut-off jet is the rescaled jet times the cutoff, plus a jet with vanishing value which
carries the derivative of the cutoff. -/
private theorem homothetyCoeff_apply_eq_add (ρ ρ' : ℝ × ℝ → ℝ) (b : ℝ) (d : ℝ × ℝ)
    (β : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (x : V × V × V) :
    homothetyCoeff V ρ ρ' b d β z x =
      (β z • x.1, (β z * homothetyScale ρ ρ' b d z) • x.2) +
        (0, (fderiv ℝ β z (1, 0) / √(ρ z)) • x.1, (fderiv ℝ β z (0, 1) / √(ρ z)) • x.1) := by
  rw [homothetyCoeff_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- Off the support of the cutoff, cut-off jets vanish. -/
theorem homothetyCoeff_of_notMem_tsupport {β : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hz : z ∉ tsupport β) :
    homothetyCoeff V ρ ρ' b d β z = 0 := by
  rw [homothetyCoeff, cutoffCoeff_of_eventuallyEq (b := 0) (notMem_tsupport_iff_eventuallyEq.1 hz),
    zero_smul, ContinuousLinearMap.zero_comp]

/-- **The orthonormal jet of a cut-off section read through a homothety.** The jet of
`β(w) ξ(b w + d)` at `z` for the weight `ρ` is `homothetyCoeff` applied to the jet of `ξ` at
`b z + d` for the weight `ρ'`. -/
theorem orthonormalJet_smul_comp_homothety {β : ℝ × ℝ → ℝ} {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hβ : DifferentiableAt ℝ β z) (hξ : DifferentiableAt ℝ ξ (b • z + d))
    (hρ' : 0 < ρ' (b • z + d)) :
    orthonormalJet ρ (fun w ↦ β w • ξ (b • w + d)) z =
      homothetyCoeff V ρ ρ' b d β z (orthonormalJet ρ' ξ (b • z + d)) := by
  have hs : √(ρ' (b • z + d)) ≠ 0 := (Real.sqrt_pos.2 hρ').ne'
  have hg : HasFDerivAt (fun z : ℝ × ℝ ↦ b • z + d) (b • ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
    ((hasFDerivAt_id z).const_smul b).add_const d
  have hξg : HasFDerivAt (fun w ↦ ξ (b • w + d))
      ((fderiv ℝ ξ (b • z + d)).comp (b • ContinuousLinearMap.id ℝ (ℝ × ℝ))) z :=
    HasFDerivAt.comp z hξ.hasFDerivAt hg
  rw [homothetyCoeff_apply, orthonormalJet_apply, orthonormalJet_apply,
    (hβ.hasFDerivAt.fun_smul hξg).fderiv, homothetyScale_def]
  have key (v : ℝ × ℝ) : (√(ρ z))⁻¹ • ((β z • (fderiv ℝ ξ (b • z + d)).comp
      (b • ContinuousLinearMap.id ℝ (ℝ × ℝ)) +
        (fderiv ℝ β z).smulRight (ξ (b • z + d))) v) =
      (β z * (b * √(ρ' (b • z + d)) / √(ρ z))) •
        (√(ρ' (b • z + d)))⁻¹ • fderiv ℝ ξ (b • z + d) v +
          (fderiv ℝ β z v / √(ρ z)) • ξ (b • z + d) := by
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_add,
      smul_smul, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, map_smul]
    congr 2 <;> field_simp
  exact Prod.ext rfl (Prod.ext (key _) (key _))

/-- **The pointwise bound for jets read through a homothety.** If near `z` the map `f` is `g` read
through the homothety `z ↦ b z + d`, which enlarges the metric at `z` by at most the factor `Λ ≥ 1`,
then the orthonormal jet of `f` at `z` is at most `Λ` times that of `g` at the image. -/
theorem norm_orthonormalJet_le_of_homothety {Λ : ℝ} (hΛ : 1 ≤ Λ) {z : ℝ × ℝ}
    (hw : 0 < ρ' (b • z + d)) (h : b ^ 2 * ρ' (b • z + d) ≤ Λ ^ 2 * ρ z) {f g : ℝ × ℝ → V}
    (hfg : f =ᶠ[𝓝 z] fun w ↦ g (b • w + d)) (hg : DifferentiableAt ℝ g (b • z + d)) :
    ‖orthonormalJet ρ f z‖ ≤ Λ * ‖orthonormalJet ρ' g (b • z + d)‖ := by
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hj : orthonormalJet ρ f z = ((orthonormalJet ρ' g (b • z + d)).1,
      homothetyScale ρ ρ' b d z • (orthonormalJet ρ' g (b • z + d)).2) := by
    have := orthonormalJet_smul_comp_homothety (V := V) (ρ := ρ) (β := fun _ ↦ 1)
      (differentiableAt_const _) hg hw
    simp only [one_smul] at this
    rw [orthonormalJet_apply, hfg.fderiv_eq, hfg.eq_of_nhds,
      ← orthonormalJet_apply ρ (fun w ↦ g (b • w + d)), this]
    ext <;> simp
  rw [hj, Prod.norm_def]
  refine max_le ((norm_fst_le (orthonormalJet ρ' g (b • z + d))).trans
    (le_mul_of_one_le_left (norm_nonneg _) hΛ)) ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (abs_homothetyScale_le_of_le hΛ₀ h) (norm_snd_le _) (norm_nonneg _) hΛ₀

/-- **Jets read through a homothety.** Suppose that at the points of `U` in a measurable set `A` the
homothety `z ↦ b z + d` maps into `U'` and distorts the metrics by at most the factor `Λ`, and that
near these points `f` is `g` read through the homothety. Then the `Lᵖ(U, ρ)` norm on `A` of the
orthonormal jet of `f` is at most `Λ³` times the `Lᵖ(U', ρ')` norm of that of `g`. -/
theorem eLpNorm_indicator_orthonormalJet_le_of_homothety (hU : MeasurableSet U) (hb : b ≠ 0)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hA : MeasurableSet A) (hρ' : ∀ w ∈ U', 0 < ρ' w)
    (h : ∀ z ∈ U ∩ A, b • z + d ∈ U' ∧ ρ z ≤ Λ ^ 2 * (b ^ 2 * ρ' (b • z + d)))
    (h' : ∀ z ∈ U ∩ A, b ^ 2 * ρ' (b • z + d) ≤ Λ ^ 2 * ρ z) {f g : ℝ × ℝ → V}
    (hfg : ∀ z ∈ U ∩ A, f =ᶠ[𝓝 z] fun w ↦ g (b • w + d))
    (hg : ∀ z ∈ U ∩ A, DifferentiableAt ℝ g (b • z + d))
    (hfm : AEStronglyMeasurable (orthonormalJet ρ f) (areaMeasure U ρ)) :
    eLpNorm (A.indicator (orthonormalJet ρ f)) p (areaMeasure U ρ) ≤
      ENNReal.ofReal (Λ ^ 3) * eLpNorm (orthonormalJet ρ' g) p (areaMeasure U' ρ') := by
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hK : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have hmap := map_restrict_areaMeasure_homothety_le hU hb (zero_le_one.trans hK) hA h
  calc eLpNorm (A.indicator (orthonormalJet ρ f)) p (areaMeasure U ρ)
      = eLpNorm (orthonormalJet ρ f) p ((areaMeasure U ρ).restrict A) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet
    _ ≤ ENNReal.ofReal Λ * eLpNorm ((orthonormalJet ρ' g) ∘ fun z ↦ b • z + d) p
          ((areaMeasure U ρ).restrict A) := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfm.restrict ?_ p
        rw [ae_restrict_iff' hA]
        filter_upwards [ae_areaMeasure_mem hU] with z hzU hzA using
          norm_orthonormalJet_le_of_homothety hΛ (hρ' _ (h z ⟨hzU, hzA⟩).1)
            (h' z ⟨hzU, hzA⟩) (hfg z ⟨hzU, hzA⟩) (hg z ⟨hzU, hzA⟩)
    _ ≤ ENNReal.ofReal Λ * (ENNReal.ofReal (Λ ^ 2) *
          eLpNorm (orthonormalJet ρ' g) p (areaMeasure U' ρ')) := by
        gcongr
        refine (eLpNorm_comp_le_of_map_le_smul (by fun_prop) hmap p).trans ?_
        gcongr
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le hK
          (by simpa using ENNReal.one_sub_one_div_toReal_nonneg (Fact.out : 1 ≤ p)))
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hΛ₀, ← pow_succ']

/-! ### Cut-off homotheties -/

/-- **A cut-off homothety.** The homothety `z ↦ b z + d` and the cutoff `β` identify a piece of the
domain `U`, with the metric of weight `ρ`, with a piece of the domain `U'`, with the metric of
weight `ρ'`. The cutoff and its derivative in the metric `ρ` are bounded by `B`, and on the support
of `β` the homothety distorts the metrics by at most the factor `Λ`. -/
structure IsCutHomothety (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ) (U' : Set (ℝ × ℝ)) (ρ' : ℝ × ℝ → ℝ)
    (b : ℝ) (d : ℝ × ℝ) (β : ℝ × ℝ → ℝ) (B Λ : ℝ) : Prop where
  /-- The function `ρ` is a conformal weight on `U`. -/
  isWeight : IsWeight U ρ
  /-- The function `ρ'` is a conformal weight on `U'`. -/
  isWeight' : IsWeight U' ρ'
  /-- The homothety is invertible. -/
  ne_zero : b ≠ 0
  /-- The cutoff is of class `C²` on the plane. -/
  contDiff : ContDiff ℝ 2 β
  /-- The cutoff is bounded by `B`. -/
  abs_le : ∀ z ∈ U, |β z| ≤ B
  /-- The derivative of the cutoff is bounded by `B` in the metric of weight `ρ`. -/
  norm_fderiv_le : ∀ z ∈ U, ‖fderiv ℝ β z‖ ≤ B * √(ρ z)
  /-- On the support of the cutoff, the homothety maps points of `U`, and only those, to `U'`. -/
  mem_iff : ∀ z ∈ tsupport β, (b • z + d ∈ U' ↔ z ∈ U)
  /-- The bound on the distortion is at least one. -/
  one_le : 1 ≤ Λ
  /-- The homothety shrinks lengths by at most the factor `Λ` on the support of the cutoff. -/
  weight_le : ∀ z ∈ U ∩ tsupport β, ρ z ≤ Λ ^ 2 * (b ^ 2 * ρ' (b • z + d))
  /-- The homothety stretches lengths by at most the factor `Λ` on the support of the cutoff. -/
  le_weight : ∀ z ∈ U ∩ tsupport β, b ^ 2 * ρ' (b • z + d) ≤ Λ ^ 2 * ρ z

namespace IsCutHomothety

variable {β : ℝ × ℝ → ℝ} {B Λ : ℝ}

/-- The points of `U` in the support of the cutoff are mapped to `U'`, with area distorted by at
most the factor `Λ²`. -/
theorem mem_and_weight_le (h : IsCutHomothety U ρ U' ρ' b d β B Λ) :
    ∀ z ∈ U ∩ tsupport β, b • z + d ∈ U' ∧ ρ z ≤ Λ ^ 2 * (b ^ 2 * ρ' (b • z + d)) := fun z hz ↦
  ⟨(h.mem_iff z hz.2).2 hz.1, h.weight_le z hz⟩

/-- On the support of the cutoff, the scale is nonzero. -/
theorem abs_homothetyScale_pos (h : IsCutHomothety U ρ U' ρ' b d β B Λ) {z : ℝ × ℝ} (hz : z ∈ U)
    (hzβ : z ∈ tsupport β) : 0 < |homothetyScale ρ ρ' b d z| := by
  have hρ := h.isWeight.pos z hz
  have hρ' := h.isWeight'.pos _ ((h.mem_iff z hzβ).2 hz)
  have hb := h.ne_zero
  rw [abs_homothetyScale_eq]
  positivity

/-- On the support of the cutoff, the scale is at most `Λ`. -/
theorem abs_homothetyScale_le (h : IsCutHomothety U ρ U' ρ' b d β B Λ) {z : ℝ × ℝ} (hz : z ∈ U)
    (hzβ : z ∈ tsupport β) : |homothetyScale ρ ρ' b d z| ≤ Λ :=
  abs_homothetyScale_le_of_le (zero_le_one.trans h.one_le) (h.le_weight z ⟨hz, hzβ⟩)

/-- On the support of the cutoff, the inverse of the scale is at most `Λ`. -/
theorem inv_abs_homothetyScale_le (h : IsCutHomothety U ρ U' ρ' b d β B Λ) {z : ℝ × ℝ}
    (hz : z ∈ U) (hzβ : z ∈ tsupport β) : |homothetyScale ρ ρ' b d z|⁻¹ ≤ Λ := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  have hb := h.ne_zero
  have hρ' := h.isWeight'.pos _ ((h.mem_iff z hzβ).2 hz)
  rw [abs_homothetyScale_eq, inv_div, div_le_iff₀ (Real.sqrt_pos.2 (by positivity)),
    ← Real.sqrt_sq hΛ, ← Real.sqrt_mul (sq_nonneg Λ)]
  exact Real.sqrt_le_sqrt (h.weight_le z ⟨hz, hzβ⟩)

/-- The scale is continuous at the points of `U` in the support of the cutoff. -/
theorem continuousAt_homothetyScale (h : IsCutHomothety U ρ U' ρ' b d β B Λ) {z : ℝ × ℝ}
    (hz : z ∈ U) (hzβ : z ∈ tsupport β) : ContinuousAt (homothetyScale ρ ρ' b d) z := by
  have hz' := (h.mem_iff z hzβ).2 hz
  have h₁ : ContinuousAt (fun z ↦ ρ' (b • z + d)) z :=
    ContinuousAt.comp (f := fun z : ℝ × ℝ ↦ b • z + d)
      (h.isWeight'.continuousOn.continuousAt (h.isWeight'.isOpen.mem_nhds hz')) (by fun_prop)
  have h₂ := h.isWeight.continuousOn.continuousAt (h.isWeight.isOpen.mem_nhds hz)
  exact (continuousAt_const.mul h₁.sqrt).div h₂.sqrt
    (Real.sqrt_pos.2 (h.isWeight.pos z hz)).ne'

/-- The bound on the cutoff is nonnegative as soon as `U` is nonempty. -/
theorem nonneg (h : IsCutHomothety U ρ U' ρ' b d β B Λ) {z : ℝ × ℝ} (hz : z ∈ U) : 0 ≤ B :=
  (abs_nonneg _).trans (h.abs_le z hz)

/-- The coefficient field of the transfer of sections is at most `3 B Λ` on `U`. -/
theorem norm_homothetyCoeff_le (h : IsCutHomothety U ρ U' ρ' b d β B Λ) {z : ℝ × ℝ}
    (hz : z ∈ U) : ‖homothetyCoeff V ρ ρ' b d β z‖ ≤ 3 * B * Λ := by
  have hB := h.nonneg hz
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  by_cases hzβ : z ∈ tsupport β
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (norm_cutoffCoeff_le (h.abs_le z hz) (h.norm_fderiv_le z hz)) ?_ (norm_nonneg _)
      (by positivity))
    refine ContinuousLinearMap.opNorm_le_bound _ hΛ fun x ↦ ?_
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
    refine max_le ?_ ?_
    · exact (norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg _) h.one_le)
    · rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (h.abs_homothetyScale_le hz hzβ) (norm_snd_le x) (norm_nonneg _) hΛ
  · rw [homothetyCoeff_of_notMem_tsupport hzβ, norm_zero]
    positivity

/-- The coefficient field of the transfer of sections is essentially bounded. -/
theorem memLp_homothetyCoeff (h : IsCutHomothety U ρ U' ρ' b d β B Λ) :
    MemLp (homothetyCoeff V ρ ρ' b d β) ∞ (areaMeasure U ρ) := by
  have hU := h.isWeight.isOpen.measurableSet
  have hc : ContinuousOn (homothetyCoeff V ρ ρ' b d β) U := fun z hz ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hzβ : z ∈ tsupport β
    · have hs := h.continuousAt_homothetyScale hz hzβ
      have hρ := (h.isWeight.continuousOn.continuousAt (h.isWeight.isOpen.mem_nhds hz)).sqrt
      have hρ0 : √(ρ z) ≠ 0 := (Real.sqrt_pos.2 (h.isWeight.pos z hz)).ne'
      have hdβ (v : ℝ × ℝ) : ContinuousAt (fun z ↦ fderiv ℝ β z v / √(ρ z)) z :=
        (((h.contDiff.continuous_fderiv two_ne_zero).clm_apply continuous_const).continuousAt).div
          hρ hρ0
      have heq : homothetyCoeff V ρ ρ' b d β = fun z ↦
          β z • (ContinuousLinearMap.inl ℝ V (V × V)).comp (ContinuousLinearMap.fst ℝ V (V × V)) +
            (β z * homothetyScale ρ ρ' b d z) • (ContinuousLinearMap.inr ℝ V (V × V)).comp
              (ContinuousLinearMap.snd ℝ V (V × V)) +
            (fderiv ℝ β z (1, 0) / √(ρ z)) • (ContinuousLinearMap.inr ℝ V (V × V)).comp
              ((ContinuousLinearMap.inl ℝ V V).comp (ContinuousLinearMap.fst ℝ V (V × V))) +
            (fderiv ℝ β z (0, 1) / √(ρ z)) • (ContinuousLinearMap.inr ℝ V (V × V)).comp
              ((ContinuousLinearMap.inr ℝ V V).comp (ContinuousLinearMap.fst ℝ V (V × V))) := by
        funext z
        ext x <;> simp
      rw [heq]
      have hβ := h.contDiff.continuous.continuousAt (x := z)
      exact (((hβ.smul continuousAt_const).add ((hβ.mul hs).smul continuousAt_const)).add
        ((hdβ _).smul continuousAt_const)).add ((hdβ _).smul continuousAt_const)
    · refine (continuousAt_const (y := (0 : V × V × V →L[ℝ] V × V × V))).congr ?_
      filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hzβ] with w hw
      exact (homothetyCoeff_of_notMem_tsupport hw).symm
  refine memLp_top_of_bound ((hc.aestronglyMeasurable hU).mono_ac areaMeasure_absolutelyContinuous)
    (3 * B * Λ) ?_
  filter_upwards [ae_areaMeasure_mem hU] with z hz
  exact h.norm_homothetyCoeff_le hz

/-- **The transfer of a test section is a test section.** If `ξ` is `C²` with compact support in
`U'`, then `z ↦ β(z) ξ(b z + d)` is `C²` with compact support in `U`. -/
theorem smul_comp_mem_testSection (h : IsCutHomothety U ρ U' ρ' b d β B Λ) {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ testSection V U') : (fun z ↦ β z • ξ (b • z + d)) ∈ testSection V U := by
  obtain ⟨hξ2, hξc, hξU⟩ := mem_testSection_iff.1 hξ
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.smulOfNeZero b h.ne_zero).trans (Homeomorph.addRight d)
  have hsupp : tsupport (fun z ↦ ξ (b • z + d)) = e ⁻¹' tsupport ξ :=
    tsupport_comp_eq_preimage ξ e
  refine mem_testSection_iff.2 ⟨h.contDiff.smul (hξ2.comp (by fun_prop)),
    (hξc.comp_homeomorph e).smul_left, fun z hz ↦ ?_⟩
  have hzβ : z ∈ tsupport β := tsupport_smul_subset_left β _ hz
  have hzξ : z ∈ tsupport (fun z ↦ ξ (b • z + d)) := tsupport_smul_subset_right β _ hz
  rw [hsupp] at hzξ
  exact (h.mem_iff z hzβ).1 (hξU hzξ)

variable (E p) in
/-- **Functions on `U'` pulled back along a cut-off homothety.** The operator from `Lᵖ(U', ρ')` to
`Lᵖ(U, ρ)` which composes with the homothety on the support of the cutoff and is zero off it. -/
def pullbackLp (h : IsCutHomothety U ρ U' ρ' b d β B Λ) :
    Lp E p (areaMeasure U' ρ') →L[ℝ] Lp E p (areaMeasure U ρ) :=
  homothetyLp h.isWeight.isOpen.measurableSet h.ne_zero (sq_nonneg Λ)
    (isClosed_tsupport β).measurableSet h.mem_and_weight_le

/-- The operator `pullbackLp` composes with the homothety on the support of the cutoff. -/
theorem coeFn_pullbackLp (h : IsCutHomothety U ρ U' ρ' b d β B Λ)
    (f : Lp E p (areaMeasure U' ρ')) :
    h.pullbackLp E p f =ᵐ[areaMeasure U ρ] (tsupport β).indicator fun z ↦ f (b • z + d) :=
  coeFn_homothetyLp ..

/-- The operator `pullbackLp` does not depend on the constants `B` and `Λ`. -/
theorem pullbackLp_congr {B' Λ' : ℝ} (h : IsCutHomothety U ρ U' ρ' b d β B Λ)
    (h' : IsCutHomothety U ρ U' ρ' b d β B' Λ') : h.pullbackLp E p = h'.pullbackLp E p :=
  homothetyLp_congr ..

/-- The operator `pullbackLp` has norm at most `Λ²`. -/
theorem norm_pullbackLp_apply_le (h : IsCutHomothety U ρ U' ρ' b d β B Λ)
    (f : Lp E p (areaMeasure U' ρ')) : ‖h.pullbackLp E p f‖ ≤ Λ ^ 2 * ‖f‖ :=
  norm_homothetyLp_apply_le h.isWeight.isOpen.measurableSet h.ne_zero (one_le_pow₀ h.one_le) _ _ f

/-- **The transfer of the jet of a test section.** The transfer of jets carries the jet of a test
section `ξ` on `U'` to the jet of the test section `z ↦ β(z) ξ(b z + d)` on `U`. -/
private theorem jetOperator_homothetyCoeff_toW1p (h : IsCutHomothety U ρ U' ρ' b d β B Λ)
    (ξ : testSection V U') : jetOperator p (areaMeasure U ρ) (homothetyCoeff V ρ ρ' b d β)
      (h.pullbackLp (V × V × V) p (toW1p p h.isWeight' ξ)) =
        jetLp p h.isWeight ⟨_, h.smul_comp_mem_testSection ξ.property⟩ := by
  have hξ := mem_testSection_iff.1 ξ.property
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator h.memLp_homothetyCoeff (h.pullbackLp (V × V × V) p
    (toW1p p h.isWeight' ξ)), h.coeFn_pullbackLp (toW1p p h.isWeight' ξ :
      Lp (V × V × V) p (areaMeasure U' ρ')),
    coeFn_jetLp p h.isWeight ⟨_, h.smul_comp_mem_testSection ξ.property⟩,
    ae_areaMeasure_mem h.isWeight.isOpen.measurableSet,
    ae_areaMeasure_homothety h.isWeight.isOpen.measurableSet h.ne_zero (sq_nonneg Λ)
      (isClosed_tsupport β).measurableSet h.mem_and_weight_le
      (coeFn_jetLp p h.isWeight' ξ)] with z h₁ h₂ h₃ hz h₄
  rw [h₁, h₂, h₃]
  by_cases hzβ : z ∈ tsupport β
  · rw [indicator_of_mem hzβ, coe_toW1p, h₄ hzβ, ← orthonormalJet_smul_comp_homothety
      (h.contDiff.differentiable two_ne_zero z) (hξ.1.differentiable two_ne_zero _)
      (h.isWeight'.pos _ ((h.mem_iff z hzβ).2 hz))]
  · rw [homothetyCoeff_of_notMem_tsupport hzβ, orthonormalJet_eq_zero_of_notMem_tsupport
      fun hz' ↦ hzβ (tsupport_smul_subset_left β _ hz'), zero_apply]

/-- The transfer of jets carries `W^{1,p}_0(U', ρ')` into `W^{1,p}_0(U, ρ)`: it carries jets of test
sections to jets of test sections. -/
theorem jetOperator_homothetyCoeff_mem_W1p (h : IsCutHomothety U ρ U' ρ' b d β B Λ)
    (x : W1p V U' ρ' p) : jetOperator p (areaMeasure U ρ) (homothetyCoeff V ρ ρ' b d β)
      (h.pullbackLp (V × V × V) p x) ∈ W1p V U ρ p := by
  refine W1p_induction p h.isWeight' (P := fun x ↦ jetOperator p (areaMeasure U ρ)
    (homothetyCoeff V ρ ρ' b d β) (h.pullbackLp (V × V × V) p x) ∈ W1p V U ρ p) ?_ (fun ξ ↦ ?_) x
  · have hcl : IsClosed (W1p V U ρ p : Set (Lp (V × V × V) p (areaMeasure U ρ))) := by
      rw [coe_W1p p h.isWeight]
      exact isClosed_closure
    exact hcl.preimage
      ((jetOperator p (areaMeasure U ρ) (homothetyCoeff V ρ ρ' b d β)).continuous.comp
        ((h.pullbackLp (V × V × V) p).continuous.comp continuous_subtypeVal))
  · rw [h.jetOperator_homothetyCoeff_toW1p]
    exact jetLp_mem_W1p p h.isWeight _

variable (V p) in
/-- **The transfer of sections along a cut-off homothety.** The bounded operator
`W^{1,p}_0(U', ρ') → W^{1,p}_0(U, ρ)` which extends `ξ ↦ (z ↦ β(z) ξ(b z + d))` from test sections.
-/
def pullbackW1p (h : IsCutHomothety U ρ U' ρ' b d β B Λ) : W1p V U' ρ' p →L[ℝ] W1p V U ρ p :=
  (((jetOperator p (areaMeasure U ρ) (homothetyCoeff V ρ ρ' b d β)).comp
    (h.pullbackLp (V × V × V) p)).comp (W1p V U' ρ' p).subtypeL).codRestrict (W1p V U ρ p)
      h.jetOperator_homothetyCoeff_mem_W1p

/-- The jets of the transferred sections. -/
@[simp]
theorem coe_pullbackW1p (h : IsCutHomothety U ρ U' ρ' b d β B Λ) (x : W1p V U' ρ' p) :
    (h.pullbackW1p V p x : Lp (V × V × V) p (areaMeasure U ρ)) =
      jetOperator p (areaMeasure U ρ) (homothetyCoeff V ρ ρ' b d β)
        (h.pullbackLp (V × V × V) p x) :=
  (rfl)

/-- The transfer of sections does not depend on the constants `B` and `Λ`. -/
theorem pullbackW1p_congr {B' Λ' : ℝ} (h : IsCutHomothety U ρ U' ρ' b d β B Λ)
    (h' : IsCutHomothety U ρ U' ρ' b d β B' Λ') : h.pullbackW1p V p = h'.pullbackW1p V p :=
  ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by
    rw [coe_pullbackW1p, coe_pullbackW1p, h.pullbackLp_congr h']

/-- On test sections, the transfer of sections is `ξ ↦ (z ↦ β(z) ξ(b z + d))`. -/
@[simp]
theorem pullbackW1p_toW1p (h : IsCutHomothety U ρ U' ρ' b d β B Λ) (ξ : testSection V U') :
    h.pullbackW1p V p (toW1p p h.isWeight' ξ) =
      toW1p p h.isWeight ⟨_, h.smul_comp_mem_testSection ξ.property⟩ :=
  Subtype.ext ((h.coe_pullbackW1p _).trans
    ((h.jetOperator_homothetyCoeff_toW1p ξ).trans (coe_toW1p ..).symm))

/-- **The transfer of sections has norm at most `3 B Λ³`.** -/
theorem norm_pullbackW1p_apply_le (h : IsCutHomothety U ρ U' ρ' b d β B Λ) (hB : 0 ≤ B)
    (x : W1p V U' ρ' p) : ‖h.pullbackW1p V p x‖ ≤ 3 * B * Λ ^ 3 * ‖x‖ := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  rw [← Submodule.norm_coe, coe_pullbackW1p]
  refine (norm_jetOperator_apply_le h.memLp_homothetyCoeff (C := 3 * B * Λ) ?_ _).trans ?_
  · filter_upwards [ae_areaMeasure_mem h.isWeight.isOpen.measurableSet] with z hz
    exact h.norm_homothetyCoeff_le hz
  · refine (mul_le_mul_of_nonneg_left (h.norm_pullbackLp_apply_le _) (by positivity)).trans_eq ?_
    rw [Submodule.norm_coe]
    ring

/-! ### Splicing right inverses -/

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set (ℝ × ℝ)}

/-- Division of `Lᵖ` functions by the scale of a cut-off homothety on a measurable set `S` which
meets `U` inside the support of the cutoff. -/
private theorem exists_invScaleLp (h : IsCutHomothety U ρ U' ρ' b d β B Λ) (hS : MeasurableSet S)
    (hSβ : ∀ z ∈ U ∩ S, z ∈ tsupport β) :
    ∃ L : Lp W p (areaMeasure U ρ) →L[ℝ] Lp W p (areaMeasure U ρ),
      (∀ η, ‖L η‖ ≤ Λ * ‖η‖) ∧ ∀ η, ∀ᵐ z ∂areaMeasure U ρ, z ∈ S →
        L η z = (homothetyScale ρ ρ' b d z)⁻¹ • η z := by
  have hU := h.isWeight.isOpen.measurableSet
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  set σ : ℝ × ℝ → W →L[ℝ] W := (U ∩ S).indicator fun z ↦
    (homothetyScale ρ ρ' b d z)⁻¹ • ContinuousLinearMap.id ℝ W
  have hσb (z : ℝ × ℝ) : ‖σ z‖ ≤ Λ := by
    by_cases hz : z ∈ U ∩ S
    · simp only [σ, indicator_of_mem hz]
      rw [norm_smul, norm_inv, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le).trans
        (h.inv_abs_homothetyScale_le hz.1 (hSβ z hz))
    · simpa only [σ, indicator_of_notMem hz, norm_zero] using hΛ
  have hσ : MemLp σ ∞ (areaMeasure U ρ) := by
    refine memLp_top_of_bound (AEStronglyMeasurable.mono_ac areaMeasure_absolutelyContinuous
      ((aestronglyMeasurable_indicator_iff (hU.inter hS)).2 ?_)) Λ (.of_forall hσb)
    refine ContinuousOn.aestronglyMeasurable (fun z hz ↦ ?_) (hU.inter hS) |>.mono_measure
      (Measure.restrict_mono_measure Measure.restrict_le_self _)
    have hs := h.continuousAt_homothetyScale hz.1 (hSβ z hz)
    exact ((hs.inv₀ (abs_pos.1 (h.abs_homothetyScale_pos hz.1 (hSβ z hz)))).smul
      continuousAt_const).continuousWithinAt
  refine ⟨Lp.operatorMultiplication p (hσ.toLp σ), fun η ↦ Lp.norm_le_mul_norm_of_ae_le_mul ?_,
    fun η ↦ ?_⟩ <;>
  filter_upwards [Lp.operatorMultiplication_ae (hσ.toLp σ) η, hσ.coeFn_toLp,
    ae_areaMeasure_mem hU] with z h₁ h₂ hz
  · rw [h₁, h₂]
    exact (σ z).le_of_opNorm_le (hσb z) _
  · intro hzS
    rw [h₁, h₂]
    simp [σ, indicator_of_mem (show z ∈ U ∩ S from ⟨hz, hzS⟩)]

/-- **Transporting functions back along a cut-off homothety.** Let `S` be measurable and meet `U`
inside the support of the cutoff `β`. Then functions `η` on `U` are sent to functions `L η` on `U'`,
with norm at most `Λ³`, so that the pull-back of `L η` along the homothety, multiplied by its scale,
is the restriction of `η` to `S` on the support of `β`. -/
theorem exists_pushforwardLp (h : IsCutHomothety U ρ U' ρ' b d β B Λ) (hS : MeasurableSet S)
    (hSβ : ∀ z ∈ U ∩ S, z ∈ tsupport β) :
    ∃ L : Lp W p (areaMeasure U ρ) →L[ℝ] Lp W p (areaMeasure U' ρ'),
      (∀ η, ‖L η‖ ≤ Λ ^ 3 * ‖η‖) ∧ ∀ η, ∀ᵐ z ∂areaMeasure U ρ, z ∈ tsupport β →
        homothetyScale ρ ρ' b d z • L η (b • z + d) = S.indicator η z := by
  have hU := h.isWeight.isOpen.measurableSet
  have hU' := h.isWeight'.isOpen.measurableSet
  have hgg := inv_smul_smul_add_add_neg h.ne_zero d
  have hgg' := smul_inv_smul_add_neg_add h.ne_zero d
  -- The set `S`, read in the domain `U'`.
  set S' : Set (ℝ × ℝ) := (fun w ↦ b⁻¹ • w + -(b⁻¹ • d)) ⁻¹' (U ∩ S)
  have hS' : MeasurableSet S' :=
    (show Measurable fun w : ℝ × ℝ ↦ b⁻¹ • w + -(b⁻¹ • d) by fun_prop) (hU.inter hS)
  have hback : ∀ w ∈ U' ∩ S', b⁻¹ • w + -(b⁻¹ • d) ∈ U ∧
      ρ' w ≤ Λ ^ 2 * (b⁻¹ ^ 2 * ρ (b⁻¹ • w + -(b⁻¹ • d))) := fun w hw ↦ by
    have hle := h.le_weight _ ⟨hw.2.1, hSβ _ hw.2⟩
    rw [hgg'] at hle
    refine ⟨hw.2.1, ?_⟩
    have hb2 : 0 < b ^ 2 := by have := h.ne_zero; positivity
    rw [inv_pow, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ hb2]
    linarith
  obtain ⟨mul, hmuln, hmul⟩ := h.exists_invScaleLp (W := W) (p := p) hS hSβ
  refine ⟨(homothetyLp hU' (inv_ne_zero h.ne_zero) (sq_nonneg Λ) hS' hback).comp mul,
    fun η ↦ ?_, fun η ↦ ?_⟩
  · refine (norm_homothetyLp_apply_le hU' (inv_ne_zero h.ne_zero)
      (one_le_pow₀ h.one_le) hS' hback _).trans
        ((mul_le_mul_of_nonneg_left (hmuln η) (sq_nonneg Λ)).trans_eq (by ring))
  · filter_upwards [ae_areaMeasure_homothety h.isWeight.isOpen.measurableSet h.ne_zero (sq_nonneg Λ)
        (isClosed_tsupport β).measurableSet h.mem_and_weight_le
        (coeFn_homothetyLp hU' (inv_ne_zero h.ne_zero) (sq_nonneg Λ) hS' hback (mul η)),
      hmul η, ae_areaMeasure_mem hU] with z h₁ h₂ hz hzβ
    rw [ContinuousLinearMap.comp_apply, h₁ hzβ]
    by_cases hzS : z ∈ S
    · have hz' : b • z + d ∈ S' := by
        rw [mem_preimage, hgg]; exact ⟨hz, hzS⟩
      rw [indicator_of_mem hz', hgg, h₂ hzS, indicator_of_mem hzS]
      exact smul_inv_smul₀ (abs_pos.1 (h.abs_homothetyScale_pos hz hzβ)) _
    · have hz' : b • z + d ∉ S' := by
        rw [mem_preimage, hgg]; exact fun hz' ↦ hzS hz'.2
      rw [indicator_of_notMem hz', indicator_of_notMem hzS, smul_zero]

omit [Fact (1 ≤ p)] in
/-- **The error of the transfer at a point.** Let `N` be within `ε` of `N'` precomposed with the
rescaling of the value of the jet by the scale `λ`. Then `N`, applied to the transfer of a jet `x`,
is `β λ N' x` up to `B Λ ε ‖x‖` and the contribution `C δ ‖x‖` of the derivative of the cutoff,
where `δ` bounds the latter in the metric `ρ`, and `C` bounds `N` if the derivative of `β` does not
vanish at `z`. -/
theorem norm_comp_homothetyCoeff_sub_le (h : IsCutHomothety U ρ U' ρ' b d β B Λ)
    {N N' : V × V × V →L[ℝ] W} {z : ℝ × ℝ} (hz : z ∈ U) (hzβ : z ∈ tsupport β) {ε δ C : ℝ}
    (hN : ‖N - N'.comp ((homothetyScale ρ ρ' b d z • ContinuousLinearMap.fst ℝ V (V × V)).prod
      (ContinuousLinearMap.snd ℝ V (V × V)))‖ ≤ ε)
    (hδ : ‖fderiv ℝ β z‖ ≤ δ * √(ρ z)) (hC₀ : 0 ≤ C) (hC : fderiv ℝ β z ≠ 0 → ‖N‖ ≤ C) :
    ‖N.comp (homothetyCoeff V ρ ρ' b d β z) - (β z * homothetyScale ρ ρ' b d z) • N'‖ ≤
      B * Λ * ε + C * δ := by
  set s := homothetyScale ρ ρ' b d z
  set P := (s • ContinuousLinearMap.fst ℝ V (V × V)).prod (ContinuousLinearMap.snd ℝ V (V × V))
  have hρ : 0 < √(ρ z) := Real.sqrt_pos.2 (h.isWeight.pos z hz)
  have hB := h.nonneg hz
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  have hε : 0 ≤ ε := (norm_nonneg _).trans hN
  have hs : |s| ≤ Λ := h.abs_homothetyScale_le hz hzβ
  have hδ₀ : 0 ≤ δ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hδ) hρ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  -- The cut-off jet is the rescaled jet plus a jet with vanishing value, which carries `dβ`.
  set y : V × V × V := (β z • x.1, (β z * s) • x.2)
  set y' : V × V × V := (0, (fderiv ℝ β z (1, 0) / √(ρ z)) • x.1,
    (fderiv ℝ β z (0, 1) / √(ρ z)) • x.1)
  have hsplit : homothetyCoeff V ρ ρ' b d β z x = y + y' := homothetyCoeff_apply_eq_add ..
  have hP : N' (P y) = (β z * s) • N' x := by
    rw [← map_smul]
    congr 1
    simp [P, y, Prod.smul_def, smul_smul, mul_comm]
  have hy : ‖y‖ ≤ B * Λ * ‖x‖ := by
    have hβB := h.abs_le z hz
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hβB.trans (le_mul_of_one_le_right hB h.one_le)) (norm_fst_le x)
        (norm_nonneg _) (by positivity)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul hβB hs (abs_nonneg _) hB) (norm_snd_le x)
        (norm_nonneg _) (by positivity)
  have hy' : ‖N y'‖ ≤ C * δ * ‖x‖ := by
    by_cases h₀ : fderiv ℝ β z = 0
    · have : y' = 0 := by simp [y', h₀]
      rw [this, map_zero, norm_zero]
      positivity
    have hd (w : ℝ × ℝ) (hw : ‖w‖ ≤ 1) : ‖(fderiv ℝ β z w / √(ρ z)) • x.1‖ ≤ δ * ‖x‖ := by
      rw [norm_smul, norm_div, Real.norm_of_nonneg hρ.le]
      exact mul_le_mul ((div_le_iff₀ hρ).2 (((fderiv ℝ β z).unit_le_opNorm w hw).trans hδ))
        (norm_fst_le x) (norm_nonneg _) hδ₀
    rw [mul_assoc]
    refine N.le_of_opNorm_le_of_le (hC h₀) (norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2
      ⟨hd _ (by simp [Prod.norm_def]), hd _ (by simp [Prod.norm_def])⟩⟩)
    simpa [y'] using by positivity
  calc ‖(N.comp (homothetyCoeff V ρ ρ' b d β z) - (β z * s) • N') x‖
      = ‖(N - N'.comp P) y + N y'‖ := by
        rw [sub_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          hsplit, map_add, hP]
        congr 1
        rw [FunLike.coe_smul, Pi.smul_apply]
        abel
    _ ≤ ε * (B * Λ * ‖x‖) + C * δ * ‖x‖ :=
        norm_add_le_of_le ((N - N'.comp P).le_of_opNorm_le_of_le hN hy) hy'
    _ = (B * Λ * ε + C * δ) * ‖x‖ := by ring

/-- **Splicing a right inverse along a cut-off homothety.** Let `M` be within `ε` of the pull-back
of `M'` on the support of `β`, let `β = 1` on `U ∩ S`, let the derivative of `β` be at most `δ` in
the metric `ρ`, and let `M` be bounded by `C` at the points of `U` where the derivative of `β` does
not vanish. Then a right inverse `Q'` over `U'` of the operator of `M'` gives an operator `Q` over
`U` such that the operator of `M` applied to `Q η` is the restriction of `η` to `S`, up to
`(B Λ ε + C δ) Λ⁵ ‖Q'‖ ‖η‖`. -/
theorem exists_norm_jetOperator_sub_indicatorMultiplication_le
    (h : IsCutHomothety U ρ U' ρ' b d β B Λ) (hB : 0 ≤ B) (hS : MeasurableSet S)
    (hβS : ∀ z ∈ U ∩ S, β z = 1) {M M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (areaMeasure U ρ)) (hM' : MemLp M' ∞ (areaMeasure U' ρ')) {ε δ C : ℝ}
    (hε : 0 ≤ ε) (hδ₀ : 0 ≤ δ) (hC₀ : 0 ≤ C) (hMM' : ∀ z ∈ U ∩ tsupport β,
      ‖M z - (M' (b • z + d)).comp ((homothetyScale ρ ρ' b d z •
        ContinuousLinearMap.fst ℝ V (V × V)).prod (ContinuousLinearMap.snd ℝ V (V × V)))‖ ≤ ε)
    (hδ : ∀ z ∈ U, ‖fderiv ℝ β z‖ ≤ δ * √(ρ z)) (hC : ∀ z ∈ U, fderiv ℝ β z ≠ 0 → ‖M z‖ ≤ C)
    {Q' : Lp W p (areaMeasure U' ρ') →L[ℝ] W1p V U' ρ' p}
    (hQ' : ((jetOperator p (areaMeasure U' ρ') M').comp (W1p V U' ρ' p).subtypeL).comp Q' =
      ContinuousLinearMap.id ℝ _) :
    ∃ Q : Lp W p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p, ‖Q‖ ≤ 3 * B * Λ ^ 6 * ‖Q'‖ ∧
      ∀ η, ‖jetOperator p (areaMeasure U ρ) M (Q η) - Lp.indicatorMultiplication ℝ p hS η‖ ≤
        (B * Λ * ε + C * δ) * Λ ^ 5 * ‖Q'‖ * ‖η‖ := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  have hSβ : ∀ z ∈ U ∩ S, z ∈ tsupport β := fun z hz ↦
    subset_tsupport β (by rw [Function.mem_support, hβS z hz]; exact one_ne_zero)
  obtain ⟨L, hLn, hL⟩ := h.exists_pushforwardLp (W := W) (p := p) hS hSβ
  refine ⟨(h.pullbackW1p V p).comp (Q'.comp L), ContinuousLinearMap.opNorm_le_bound _
    (by positivity) fun η ↦ ?_, fun η ↦ ?_⟩
  · calc ‖h.pullbackW1p V p (Q' (L η))‖ ≤ 3 * B * Λ ^ 3 * (‖Q'‖ * (Λ ^ 3 * ‖η‖)) :=
          (h.norm_pullbackW1p_apply_le hB _).trans (mul_le_mul_of_nonneg_left
            ((Q'.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hLn η) (norm_nonneg _)))
            (by positivity))
      _ = 3 * B * Λ ^ 6 * ‖Q'‖ * ‖η‖ := by ring
  -- The section on `U'` which `Q'` provides.
  set x := Q' (L η)
  have hx : jetOperator p (areaMeasure U' ρ') M' x = L η := congr($hQ' (L η))
  have hxn : ‖x‖ ≤ ‖Q'‖ * (Λ ^ 3 * ‖η‖) :=
    (Q'.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hLn η) (norm_nonneg _))
  have hpt : ∀ᵐ z ∂areaMeasure U ρ, ‖(jetOperator p (areaMeasure U ρ) M (h.pullbackW1p V p x) -
      Lp.indicatorMultiplication ℝ p hS η : Lp W p (areaMeasure U ρ)) z‖ ≤
        (B * Λ * ε + C * δ) * ‖h.pullbackLp (V × V × V) p x z‖ := by
    filter_upwards [Lp.coeFn_sub (jetOperator p (areaMeasure U ρ) M (h.pullbackW1p V p x))
        (Lp.indicatorMultiplication ℝ p hS η), Lp.indicatorMultiplication_ae (𝕜 := ℝ) hS η,
      coeFn_jetOperator hM (h.pullbackW1p V p x : Lp (V × V × V) p (areaMeasure U ρ)),
      coeFn_jetOperator h.memLp_homothetyCoeff (h.pullbackLp (V × V × V) p x),
      h.coeFn_pullbackLp (x : Lp (V × V × V) p (areaMeasure U' ρ')), hL η,
      ae_areaMeasure_homothety h.isWeight.isOpen.measurableSet h.ne_zero (sq_nonneg Λ)
        (isClosed_tsupport β).measurableSet h.mem_and_weight_le
        (coeFn_jetOperator hM' (x : Lp (V × V × V) p (areaMeasure U' ρ'))),
      ae_areaMeasure_mem h.isWeight.isOpen.measurableSet] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ hz
    rw [h₁, Pi.sub_apply, h₂, h₃, coe_pullbackW1p, h₄, h₅]
    by_cases hzβ : z ∈ tsupport β
    · have h₈ : S.indicator η z = (β z * homothetyScale ρ ρ' b d z) •
          M' (b • z + d) ((x : Lp (V × V × V) p (areaMeasure U' ρ')) (b • z + d)) := by
        rw [← h₇ hzβ, hx, mul_smul, h₆ hzβ]
        by_cases hzS : z ∈ S
        · rw [hβS z ⟨hz, hzS⟩, one_smul]
        · rw [indicator_of_notMem hzS, smul_zero]
      rw [h₈, indicator_of_mem hzβ]
      exact ((M z).comp (homothetyCoeff V ρ ρ' b d β z) - (β z * homothetyScale ρ ρ' b d z) •
        M' (b • z + d)).le_of_opNorm_le (h.norm_comp_homothetyCoeff_sub_le hz hzβ
          (hMM' z ⟨hz, hzβ⟩) (hδ z hz) hC₀ (hC z hz)) _
    · rw [homothetyCoeff_of_notMem_tsupport hzβ,
        indicator_of_notMem (fun hzS ↦ hzβ (hSβ z ⟨hz, hzS⟩))]
      simpa using by positivity
  calc _ ≤ (B * Λ * ε + C * δ) * ‖h.pullbackLp (V × V × V) p x‖ :=
        Lp.norm_le_mul_norm_of_ae_le_mul hpt
    _ ≤ (B * Λ * ε + C * δ) * (Λ ^ 2 * (‖Q'‖ * (Λ ^ 3 * ‖η‖))) := by
        refine mul_le_mul_of_nonneg_left ((h.norm_pullbackLp_apply_le _).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hxn (by positivity)
    _ = (B * Λ * ε + C * δ) * Λ ^ 5 * ‖Q'‖ * ‖η‖ := by ring

omit [Fact (1 ≤ p)] in
/-- **Essential bounds pull back.** If `M` is within `ε` of the pull-back of the essentially bounded
field `M'` on the support of the cutoff `β`, then `M` is essentially bounded there, by `ε` plus
`Λ` times the essential supremum of `M'`. -/
theorem ae_norm_le (h : IsCutHomothety U ρ U' ρ' b d β B Λ) {M M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM' : MemLp M' ∞ (areaMeasure U' ρ')) {ε : ℝ} (hMM' : ∀ z ∈ U ∩ tsupport β,
      ‖M z - (M' (b • z + d)).comp ((homothetyScale ρ ρ' b d z •
        ContinuousLinearMap.fst ℝ V (V × V)).prod (ContinuousLinearMap.snd ℝ V (V × V)))‖ ≤ ε) :
    ∀ᵐ z ∂areaMeasure U ρ, z ∈ tsupport β →
      ‖M z‖ ≤ (eLpNorm M' ∞ (areaMeasure U' ρ')).toReal * Λ + ε := by
  filter_upwards [ae_areaMeasure_homothety h.isWeight.isOpen.measurableSet h.ne_zero (sq_nonneg Λ)
    (isClosed_tsupport β).measurableSet h.mem_and_weight_le (ae_le_lpNorm_exponent_top hM'),
    ae_areaMeasure_mem h.isWeight.isOpen.measurableSet] with z h₁ hz hzβ
  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (hMM' z ⟨hz, hzβ⟩))
  exact mul_le_mul (h₁ hzβ) (norm_smul_fst_prod_snd_le h.one_le (h.abs_homothetyScale_le hz hzβ))
    (norm_nonneg _) ENNReal.toReal_nonneg

omit [Fact (1 ≤ p)] in
/-- **Essential boundedness along two cut-off homotheties.** If one of two cutoffs is `1` at each
point of `U`, and the measurable field `M` is within `ε` of the pull-back of an essentially bounded
field on the support of each of them, then `M` is essentially bounded. -/
theorem memLp_top {U₁ U₂ : Set (ℝ × ℝ)} {ρ₁ ρ₂ β₁ β₂ : ℝ × ℝ → ℝ} {b₁ b₂ : ℝ} {d₁ d₂ : ℝ × ℝ}
    {ε : ℝ} (h₁ : IsCutHomothety U ρ U₁ ρ₁ b₁ d₁ β₁ B Λ)
    (h₂ : IsCutHomothety U ρ U₂ ρ₂ b₂ d₂ β₂ B Λ) (hβ₁ : ∀ z ∈ U ∩ S, β₁ z = 1)
    (hβ₂ : ∀ z ∈ U ∩ Sᶜ, β₂ z = 1) {M M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : AEStronglyMeasurable M (areaMeasure U ρ)) (hM₁ : MemLp M₁ ∞ (areaMeasure U₁ ρ₁))
    (hM₂ : MemLp M₂ ∞ (areaMeasure U₂ ρ₂))
    (hMM₁ : ∀ z ∈ U ∩ tsupport β₁,
      ‖M z - (M₁ (b₁ • z + d₁)).comp ((homothetyScale ρ ρ₁ b₁ d₁ z •
        ContinuousLinearMap.fst ℝ V (V × V)).prod (ContinuousLinearMap.snd ℝ V (V × V)))‖ ≤ ε)
    (hMM₂ : ∀ z ∈ U ∩ tsupport β₂,
      ‖M z - (M₂ (b₂ • z + d₂)).comp ((homothetyScale ρ ρ₂ b₂ d₂ z •
        ContinuousLinearMap.fst ℝ V (V × V)).prod (ContinuousLinearMap.snd ℝ V (V × V)))‖ ≤ ε) :
    MemLp M ∞ (areaMeasure U ρ) := by
  have hsupp {β : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (h : β z = 1) : z ∈ tsupport β :=
    subset_tsupport β (by rw [Function.mem_support, h]; exact one_ne_zero)
  refine memLp_top_of_bound hM
    (max ((eLpNorm M₁ ∞ (areaMeasure U₁ ρ₁)).toReal * Λ + ε)
      ((eLpNorm M₂ ∞ (areaMeasure U₂ ρ₂)).toReal * Λ + ε)) ?_
  filter_upwards [h₁.ae_norm_le hM₁ hMM₁, h₂.ae_norm_le hM₂ hMM₂,
    ae_areaMeasure_mem h₁.isWeight.isOpen.measurableSet] with z hz₁ hz₂ hz
  by_cases hzS : z ∈ S
  · exact le_max_of_le_left (hz₁ (hsupp (hβ₁ z ⟨hz, hzS⟩)))
  · exact le_max_of_le_right (hz₂ (hsupp (hβ₂ z ⟨hz, hzS⟩)))

end IsCutHomothety

/-- **The linear gluing theorem along two cut-off homotheties.** Let two cut-off homotheties, with
constants `B` and `Λ`, identify pieces of the domain `U` with pieces of `U₁` and `U₂`, with the
first cutoff equal to `1` on a measurable set `S` and the second off `S`. Let `M`, `M₁` and `M₂` be
coefficient fields of first-order operators on orthonormal jets, `M` measurable and `M₁`, `M₂`
essentially bounded, such that

* on the support of each cutoff, `M` is within `ε` of the pull-back of `M₁`, respectively `M₂`;
* the derivatives of the cutoffs are at most `δ` in the metric of `U`, and `M` is at most `C` at the
  points where they do not vanish.

If the operators of `M₁` and `M₂` have right inverses `Q₁` and `Q₂`, and `ε` and `δ` are small in
terms of `B`, `Λ`, `C` and the norms of `Q₁` and `Q₂`, then the operator of `M` over `U` has a right
inverse of norm at most `6 B Λ⁶ (‖Q₁‖ + ‖Q₂‖)`. -/
theorem exists_rightInverse_of_isCutHomothety {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {U₁ U₂ S : Set (ℝ × ℝ)} {ρ₁ ρ₂ β₁ β₂ : ℝ × ℝ → ℝ} {b₁ b₂ : ℝ} {d₁ d₂ : ℝ × ℝ}
    {B Λ ε δ C : ℝ} (h₁ : IsCutHomothety U ρ U₁ ρ₁ b₁ d₁ β₁ B Λ)
    (h₂ : IsCutHomothety U ρ U₂ ρ₂ b₂ d₂ β₂ B Λ) (hB : 0 ≤ B) (hε : 0 ≤ ε) (hδ₀ : 0 ≤ δ)
    (hC₀ : 0 ≤ C) (hS : MeasurableSet S) (hβ₁ : ∀ z ∈ U ∩ S, β₁ z = 1)
    (hβ₂ : ∀ z ∈ U ∩ Sᶜ, β₂ z = 1) {M M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : AEStronglyMeasurable M (areaMeasure U ρ)) (hM₁ : MemLp M₁ ∞ (areaMeasure U₁ ρ₁))
    (hM₂ : MemLp M₂ ∞ (areaMeasure U₂ ρ₂))
    (hMM₁ : ∀ z ∈ U ∩ tsupport β₁,
      ‖M z - (M₁ (b₁ • z + d₁)).comp ((homothetyScale ρ ρ₁ b₁ d₁ z •
        ContinuousLinearMap.fst ℝ V (V × V)).prod (ContinuousLinearMap.snd ℝ V (V × V)))‖ ≤ ε)
    (hMM₂ : ∀ z ∈ U ∩ tsupport β₂,
      ‖M z - (M₂ (b₂ • z + d₂)).comp ((homothetyScale ρ ρ₂ b₂ d₂ z •
        ContinuousLinearMap.fst ℝ V (V × V)).prod (ContinuousLinearMap.snd ℝ V (V × V)))‖ ≤ ε)
    (hδ₁ : ∀ z ∈ U, ‖fderiv ℝ β₁ z‖ ≤ δ * √(ρ z)) (hδ₂ : ∀ z ∈ U, ‖fderiv ℝ β₂ z‖ ≤ δ * √(ρ z))
    (hC₁ : ∀ z ∈ U, fderiv ℝ β₁ z ≠ 0 → ‖M z‖ ≤ C)
    (hC₂ : ∀ z ∈ U, fderiv ℝ β₂ z ≠ 0 → ‖M z‖ ≤ C)
    {Q₁ : Lp W p (areaMeasure U₁ ρ₁) →L[ℝ] W1p V U₁ ρ₁ p}
    (hQ₁ : ((jetOperator p (areaMeasure U₁ ρ₁) M₁).comp (W1p V U₁ ρ₁ p).subtypeL).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W p (areaMeasure U₂ ρ₂) →L[ℝ] W1p V U₂ ρ₂ p}
    (hQ₂ : ((jetOperator p (areaMeasure U₂ ρ₂) M₂).comp (W1p V U₂ ρ₂ p).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (hsmall : (B * Λ * ε + C * δ) * Λ ^ 5 * (‖Q₁‖ + ‖Q₂‖) ≤ 1 / 2) :
    ∃ Q : Lp W p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p,
      ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).comp Q =
        ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ 6 * B * Λ ^ 6 * (‖Q₁‖ + ‖Q₂‖) := by
  replace hM := h₁.memLp_top h₂ hβ₁ hβ₂ hM hM₁ hM₂ hMM₁ hMM₂
  obtain ⟨P₁, hP₁, hPS⟩ := h₁.exists_norm_jetOperator_sub_indicatorMultiplication_le hB hS hβ₁ hM
    hM₁ hε hδ₀ hC₀ hMM₁ hδ₁ hC₁ hQ₁
  obtain ⟨P₂, hP₂, hPS'⟩ := h₂.exists_norm_jetOperator_sub_indicatorMultiplication_le hB hS.compl
    hβ₂ hM hM₂ hε hδ₀ hC₀ hMM₂ hδ₂ hC₂ hQ₂
  obtain ⟨Q, hQ, hQn⟩ := Lp.exists_rightInverse_of_norm_sub_indicatorMultiplication_le hS
    ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL) hPS hPS' (by linarith)
  exact ⟨Q, hQ, by linarith⟩

end TauCeti.ConformalSobolev
