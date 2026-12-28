/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
import TauCeti.Geometry.Symplectic.Floer.QuadraticEstimate

/-!
# The linearized Floer operator read through a conformal band chart

Let `Φ` be a conformal band chart (`TauCeti.ConformalBandChart`) with chart `φ` and conformal
scale `r`, and write `(a, b) = dφ(ζ)(1, 0)`, so that `a² + b² = r²`. Transferring sections along
`φ` turns the linearized Floer operator on the conformal jets `(√ρ ξ, ∂s ξ, ∂t ξ)` of a weight `ρ`
(`TauCeti.SymplecticForm.floerConformalJetCoeff`) into the first-order operator whose coefficient
field at `ζ` is its coefficient field at `φ(ζ)` composed with the jet coefficient of the transfer
(`TauCeti.ConformalBandChart.transferCoeff`). This file compares that coefficient field with the
coefficient field on jets (`TauCeti.SymplecticForm.floerJetCoeff`) of Floer data on the cylinder
along `u ∘ φ` followed by the rotation `r⁻¹ (a + b J)`, when the zeroth-order parts of the two
operators are related as the pullback along the holomorphic map `φ` relates them
(`TauCeti.SymplecticForm.floerLinearizationCoeff_perturbationPullback_eq_sub`):
`C_end = a C - b J C - b (dJ(·)) F`, with `F` the Floer operator at `φ(ζ)`. Then the two differ by
`r⁻¹ b (a + b J) (dJ(·) F)`, since `(a + b J) (a - b J) = r²`, and so by at most
`(1 + ‖J‖)² ‖dJ‖ ‖F_end‖` once `r ‖F‖ ≤ (1 + ‖J‖) ‖F_end‖`.

The ends of the pair of pants, read in their end charts, and the end of a PSS plane, read in its
end lift, are the two instances.

## Main results

* `TauCeti.SymplecticForm.norm_floerConformalJetCoeff_chart_comp_transferCoeff_sub_le`: the
  linearized operator read through a conformal band chart is the rotated operator of the cylinder
  data, up to the Floer operator.
* `TauCeti.ConformalBandChart.norm_le_mul_norm_mul_norm_jet_of_norm_smul_sub_smul_le`: a quadratic
  bound on a section and an operator value read in the chart is a quadratic bound by the conformal
  jet on the plane.
* `TauCeti.SymplecticForm.exists_pos_forall_norm_le_mul_norm_mul_norm_jet_of_floerOperator_eq_zero`:
  the quadratic estimate for solutions of the Floer equation on a cylindrical end, read on the plane
  through a conformal band chart.
-/

public section

noncomputable section

namespace TauCeti.SymplecticForm

open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Set (ℝ × ℝ)}

/-- For an almost complex structure `J` and `|a|, |b| ≤ r` with `r > 0`, the vector
`r⁻¹ b (a X + b J X)` has norm at most `(1 + ‖J‖) r ‖X‖`: `|r⁻¹ b| ≤ 1` and
`‖(a + b J) X‖ ≤ r (1 + ‖J‖) ‖X‖`. -/
private theorem norm_inv_mul_smul_smul_add_smul_le (J : AlmostComplexStructure V) {a b r : ℝ}
    (hr : 0 < r) (ha : |a| ≤ r) (hb : |b| ≤ r) (X : V) :
    ‖(r⁻¹ * b) • (a • X + b • J X)‖ ≤ (1 + ‖J.toLinearMap.toContinuousLinearMap‖) * (r * ‖X‖) := by
  calc _ ≤ 1 * (r * ‖X‖ + r * (‖J.toLinearMap.toContinuousLinearMap‖ * ‖X‖)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hr]
        gcongr
        · exact (inv_mul_le_one₀ hr).2 hb
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
        · gcongr
        · gcongr
          exact J.toLinearMap.toContinuousLinearMap.le_opNorm _
    _ = _ := by ring

/-- **The linearized operator read through a conformal band chart.** Let `Φ` be a conformal band
chart with chart `φ` and conformal scale `r`, let `(a, b) = dφ(ζ)(1, 0)`, let the weight `ρ` be
positive at `φ(ζ)`, and let the structures `J_e` of Floer data `(J_e, K_s', K_t')` on the cylinder
be `J(φ(ζ))` at `ζ`. Suppose the zeroth-order part of the linearized operator of these data along
`f ∘ φ` at `ζ` is `a C - b J C - b (dJ(·)) F`, where `C` and `F` are the zeroth-order part and the
Floer operator of the data `(J, K_s, K_t)` along `f` at `φ(ζ)`, `J = J(φ(ζ), f(φ(ζ)))` and `dJ` is
the target derivative of `J(φ(ζ), ·)`, and that `r ‖F‖ ≤ (1 + ‖J‖) ‖F_end‖`, where `F_end` is the
Floer operator of the cylinder data along `f ∘ φ` at `ζ`. Then the coefficient field on conformal
jets at `φ(ζ)`, composed with the jet coefficient of the transfer along `φ` with the cutoff `1`,
differs from `r⁻¹ (a + b J)` composed with the coefficient field on jets of the cylinder data along
`f ∘ φ` at `ζ` by at most `(1 + ‖J‖)² ‖dJ‖ ‖F_end‖`. -/
theorem norm_floerConformalJetCoeff_chart_comp_transferCoeff_sub_le (ω : SymplecticForm V)
    (Φ : ConformalBandChart U) {ρ : ℝ × ℝ → ℝ} {J Je : ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} {f : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hρ : 0 < ρ (Φ.chart ζ))
    (hJ : Je ζ = J (Φ.chart ζ))
    (hC : ω.floerLinearizationCoeff (fun p y ↦ (Je p y).toLinearMap.toContinuousLinearMap) Ks' Kt'
        (f ∘ Φ.chart) ζ =
      (fderiv ℝ Φ.chart ζ (1, 0)).1 • ω.floerLinearizationCoeff
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt f (Φ.chart ζ) -
        (fderiv ℝ Φ.chart ζ (1, 0)).2 •
          ((J (Φ.chart ζ) (f (Φ.chart ζ))).toLinearMap.toContinuousLinearMap.comp
            (ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              Ks Kt f (Φ.chart ζ))) -
        (fderiv ℝ Φ.chart ζ (1, 0)).2 •
          (fderiv ℝ (fun y ↦ (J (Φ.chart ζ) y).toLinearMap.toContinuousLinearMap)
            (f (Φ.chart ζ))).flip
            (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt f
              (Φ.chart ζ)))
    (hF : Φ.scale ζ * ‖ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        Ks Kt f (Φ.chart ζ)‖ ≤
      (1 + ‖(J (Φ.chart ζ) (f (Φ.chart ζ))).toLinearMap.toContinuousLinearMap‖) *
        ‖ω.floerOperator (fun p y ↦ (Je p y).toLinearMap.toContinuousLinearMap) Ks' Kt'
          (f ∘ Φ.chart) ζ‖) :
    ‖(ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt f
          (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) -
        ((Φ.scale ζ)⁻¹ • ((fderiv ℝ Φ.chart ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
            (fderiv ℝ Φ.chart ζ (1, 0)).2 •
              (J (Φ.chart ζ) (f (Φ.chart ζ))).toLinearMap.toContinuousLinearMap)).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p y).toLinearMap.toContinuousLinearMap) Ks' Kt'
            (f ∘ Φ.chart) ζ)‖ ≤
      (1 + ‖(J (Φ.chart ζ) (f (Φ.chart ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ‖fderiv ℝ (fun y ↦ (J (Φ.chart ζ) y).toLinearMap.toContinuousLinearMap)
          (f (Φ.chart ζ))‖ *
        ‖ω.floerOperator (fun p y ↦ (Je p y).toLinearMap.toContinuousLinearMap) Ks' Kt'
          (f ∘ Φ.chart) ζ‖ := by
  have hr := Φ.scale_pos ζ
  have hdet := Φ.sq_scale ζ
  have hb := Φ.abs_snd_fderiv_chart_le ζ
  set L := J (Φ.chart ζ) (f (Φ.chart ζ)) with hL_def
  set a := (fderiv ℝ Φ.chart ζ (1, 0)).1 with ha_def
  set b := (fderiv ℝ Φ.chart ζ (1, 0)).2 with hb_def
  set r := Φ.scale ζ with hr_def
  set s := √(ρ (Φ.chart ζ)) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 hρ
  set F := ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt f
    (Φ.chart ζ)
  set Fe := ω.floerOperator (fun p y ↦ (Je p y).toLinearMap.toContinuousLinearMap) Ks' Kt'
    (f ∘ Φ.chart) ζ
  set dJ := fderiv ℝ (fun y ↦ (J (Φ.chart ζ) y).toLinearMap.toContinuousLinearMap) (f (Φ.chart ζ))
  set ℓ := ‖L.toLinearMap.toContinuousLinearMap‖
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  -- The difference is `r⁻¹ b (a + b J) (dJ(·) F)`, since `(a + b J) (a - b J) = r²`.
  have hD : ((ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks
        Kt f (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) -
      (r⁻¹ • (a • ContinuousLinearMap.id ℝ V + b • L.toLinearMap.toContinuousLinearMap)).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p y).toLinearMap.toContinuousLinearMap) Ks' Kt'
          (f ∘ Φ.chart) ζ)) v = (r⁻¹ * b) • (a • dJ v.1 F + b • L (dJ v.1 F)) := by
    have hCv := congrArg (fun A : V →L[ℝ] V ↦ A v.1) hC
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, LinearMap.coe_toContinuousLinearMap'] at hCv
    simp only [sub_apply, ContinuousLinearMap.comp_apply, floerConformalJetCoeff_apply,
      ConformalBandChart.transferCoeff_apply, floerJetCoeff_apply, fderiv_const_apply,
      Function.comp_apply, smul_apply, add_apply, ContinuousLinearMap.id_apply, zero_apply,
      mul_zero, zero_smul, zero_add, one_mul, mul_one, LinearMap.coe_toContinuousLinearMap', hCv,
      map_add, map_sub, map_smul, hJ]
    simp only [← hL_def, ← ha_def, ← hb_def, ← hr_def, ← hs_def, L.apply_apply, smul_smul]
    -- The weight factor cancels, and `r⁻¹ (a² + b²) = r`.
    rw [show s⁻¹ * (r * s) = r⁻¹ * (a ^ 2 + b ^ 2) by rw [← hdet]; field_simp]
    module
  rw [hD]
  have hX : r * ‖dJ v.1 F‖ ≤ (1 + ℓ) * ‖dJ‖ * ‖Fe‖ * ‖v‖ := by
    calc r * ‖dJ v.1 F‖ ≤ r * (‖dJ‖ * ‖v‖ * ‖F‖) := by
          gcongr
          exact (le_opNorm₂ dJ v.1 F).trans (by gcongr; exact norm_fst_le v)
      _ = ‖dJ‖ * ‖v‖ * (r * ‖F‖) := by ring
      _ ≤ ‖dJ‖ * ‖v‖ * ((1 + ℓ) * ‖Fe‖) := by gcongr
      _ = _ := by ring
  calc _ ≤ (1 + ℓ) * (r * ‖dJ v.1 F‖) :=
        norm_inv_mul_smul_smul_add_smul_le L hr (Φ.abs_fst_fderiv_chart_le ζ) hb _
    _ ≤ (1 + ℓ) * ((1 + ℓ) * ‖dJ‖ * ‖Fe‖ * ‖v‖) := by gcongr
    _ = _ := by ring

end TauCeti.SymplecticForm

namespace TauCeti.ConformalBandChart

open TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set (ℝ × ℝ)}
  (Φ : ConformalBandChart U) {ρ : ℝ × ℝ → ℝ} {ξ : ℝ × ℝ → V} {ζ : ℝ × ℝ} {M : ℝ}

/-- **The angular derivative in the chart is bounded by the conformal jet.** Where the weighted
conformal scale `r √ρ` is at most `M`, the derivative of `ξ ∘ φ` in the angular direction is at most
`4 M` times the conformal jet `(√ρ ξ, ∂s ξ, ∂t ξ)` of `ξ` over `√ρ`, at the image point. -/
theorem norm_fderiv_comp_chart_stdComplexLineImag_le_mul_norm_jet (hρ : 0 < ρ (Φ.chart ζ))
    (hM : Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ M) (hξ : DifferentiableAt ℝ ξ (Φ.chart ζ)) :
    ‖fderiv ℝ (ξ ∘ Φ.chart) ζ stdComplexLineImag‖ ≤
      4 * M * ((√(ρ (Φ.chart ζ)))⁻¹ * ‖jet ρ ξ (Φ.chart ζ)‖) := by
  have h := Φ.norm_fderiv_comp_chart_le (ζ := ζ)
    (B := (√(ρ (Φ.chart ζ)))⁻¹ * (2 * ‖jet ρ ξ (Φ.chart ζ)‖)) hξ (Real.sqrt_pos.2 hρ) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      gcongr
      exact norm_fderiv_le_two_mul_norm_jet ρ ξ _)
  refine ((ContinuousLinearMap.le_opNorm_of_le _ (c := 1) ?_).trans_eq (mul_one _)).trans
    (h.trans ((mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq (by ring)))
  simp [stdComplexLineImag_eq]

/-- **From the chart back to the plane.** Let `(a, b) = dφ(ζ)(1, 0)`, let the weighted conformal
scale `r √ρ` lie between `1` and `M` at `ζ`, and let `J₀` be an almost complex structure of norm at
most `C`. A quadratic bound `‖a D - b J₀ D‖ ≤ A ‖ξ(z)‖ (‖∂t (ξ ∘ φ)(ζ)‖ + ‖ξ(z)‖)`, `z = φ(ζ)`, of a
vector `D` gives a bound of `‖D‖` by `‖ξ(z)‖` and the conformal jet of `ξ` at `z`. For `D` the value
of a linearized Floer operator at `z`, `a D - b J₀ D` is its reading in the chart. -/
theorem norm_le_mul_norm_mul_norm_jet_of_norm_smul_sub_smul_le (hρ : 0 < ρ (Φ.chart ζ))
    (h1 : 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) (hM : Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ M)
    (hξ : DifferentiableAt ℝ ξ (Φ.chart ζ)) [FiniteDimensional ℝ V] (J₀ : AlmostComplexStructure V)
    {D : V} {A C : ℝ} (hA : 0 ≤ A) (hC : ‖J₀.toLinearMap.toContinuousLinearMap‖ ≤ C)
    (h : ‖(fderiv ℝ Φ.chart ζ stdComplexLineReal).1 • D -
        (fderiv ℝ Φ.chart ζ stdComplexLineReal).2 • J₀ D‖ ≤
      A * ‖ξ (Φ.chart ζ)‖ *
        (‖fderiv ℝ (ξ ∘ Φ.chart) ζ stdComplexLineImag‖ + ‖ξ (Φ.chart ζ)‖)) :
    ‖D‖ ≤ (1 + C) * (A * (4 * M + 1)) * ‖ξ (Φ.chart ζ)‖ * ‖jet ρ ξ (Φ.chart ζ)‖ := by
  have hdt := Φ.norm_fderiv_comp_chart_stdComplexLineImag_le_mul_norm_jet hρ hM hξ
  have h0 := norm_le_inv_sqrt_mul_norm_jet hρ ξ
  rw [stdComplexLineReal_eq] at h
  set z := Φ.chart ζ
  have hs : 0 < √(ρ z) := Real.sqrt_pos.2 hρ
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans hC
  have hrD : Φ.scale ζ * ‖D‖ ≤ (1 + C) * (A * ‖ξ z‖ *
      ((4 * M + 1) * ((√(ρ z))⁻¹ * ‖jet ρ ξ z‖))) := by
    refine (J₀.mul_norm_le_mul_norm_smul_sub_smul (Φ.sq_scale ζ).symm (Φ.scale_pos ζ) D).trans
      (mul_le_mul (by linarith) (h.trans ?_) (norm_nonneg _) (by linarith))
    gcongr
    linarith
  calc ‖D‖ ≤ (Φ.scale ζ * √(ρ z)) * ‖D‖ := le_mul_of_one_le_left (norm_nonneg _) h1
    _ = √(ρ z) * (Φ.scale ζ * ‖D‖) := by ring
    _ ≤ √(ρ z) * _ := mul_le_mul_of_nonneg_left hrD hs.le
    _ = _ := by field_simp

end TauCeti.ConformalBandChart

namespace TauCeti.SymplecticForm

open Function Set TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The quadratic estimate on a cylindrical end, read on the plane.** Let `J_e(t, x)` and
`H_e(t, x)` be Floer data which do not depend on `s`, of class `C²` and `C³`, let `B` be compact and
let `C` and `M` be constants. There are `δ > 0` and `A ≥ 0` such that the following holds for every
conformal band chart `φ` with conformal scale `r`, every weight `ρ`, and every `ζ = (s, t)` with
`t ∈ [0, 1]` and `1 ≤ r √ρ ≤ M` at `ζ`.

Let `v` and `w` be differentiable at `z = φ(ζ)`, with `v(z) ∈ B`, `ρ^(-1/2) ‖dv‖ ≤ C` at `z` and
`‖ξ(z)‖ ≤ δ` for `ξ = w - v`, and suppose that `v ∘ φ` and `w ∘ φ` solve the Floer equation of
`(J_e, H_e)` at `ζ`. If the linearized operator of `(J_e, H_e)` along `v ∘ φ` sends `ξ ∘ φ` to
`a D - b J_e D` at `ζ`, for `(a, b) = dφ(ζ)(1, 0)`, then
`‖D‖ ≤ A ‖ξ(z)‖ ‖(√ρ ξ, ∂s ξ, ∂t ξ)(z)‖`. Here `D` is the value at `z` of the linearized operator of
the data on the plane which are `(J_e, H_e)` in the chart. -/
theorem exists_pos_forall_norm_le_mul_norm_mul_norm_jet_of_floerOperator_eq_zero
    (ω : SymplecticForm V) {Je : ℝ → V → AlmostComplexStructure V} {He : ℝ → V → ℝ} {B : Set V}
    (hB : IsCompact B)
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hHe : ContDiff ℝ 3 (uncurry He)) (C M : ℝ) :
    ∃ δ > 0, ∃ A ≥ 0, ∀ {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U) {ρ : ℝ × ℝ → ℝ}
      {v w : ℝ × ℝ → V} {ζ : ℝ × ℝ} {D : V}, ζ.2 ∈ Icc 0 1 →
      1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)) → Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ M →
      DifferentiableAt ℝ v (Φ.chart ζ) → DifferentiableAt ℝ w (Φ.chart ζ) → v (Φ.chart ζ) ∈ B →
      ‖(√(ρ (Φ.chart ζ)))⁻¹ • fderiv ℝ v (Φ.chart ζ)‖ ≤ C → ‖(w - v) (Φ.chart ζ)‖ ≤ δ →
      ω.floerOperator (fun ζ y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun ζ ↦ He ζ.2) (v ∘ Φ.chart) ζ = 0 →
      ω.floerOperator (fun ζ y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun ζ ↦ He ζ.2) (w ∘ Φ.chart) ζ = 0 →
      ω.floerLinearization (fun ζ y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun ζ ↦ He ζ.2) (v ∘ Φ.chart) ((w - v) ∘ Φ.chart) ζ =
        (fderiv ℝ Φ.chart ζ stdComplexLineReal).1 • D -
          (fderiv ℝ Φ.chart ζ stdComplexLineReal).2 • Je ζ.2 (v (Φ.chart ζ)) D →
      ‖D‖ ≤ A * ‖(w - v) (Φ.chart ζ)‖ * ‖jet ρ (w - v) (Φ.chart ζ)‖ := by
  have hL : IsCompact (Icc (0 : ℝ) 1 ×ˢ B) := isCompact_Icc.prod hB
  -- The end structure and the end vector field are bounded on `[0, 1] × B`.
  obtain ⟨CJ, hCJ⟩ := hL.exists_bound_of_continuousOn hJe.continuous.continuousOn
  obtain ⟨CX, hCX⟩ := hL.exists_bound_of_continuousOn
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 2) hHe).continuous.continuousOn
  obtain ⟨δ, hδ, A, hA, h⟩ :=
    ω.exists_pos_forall_norm_floerLinearization_le_of_floerOperator_eq_zero
    hL (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0)
    (Kt := He) (fun _ _ ↦ hJe.contDiffAt) (fun _ _ ↦ contDiffAt_const)
    (fun _ _ ↦ hHe.contDiffAt) (2 * C * M + CX)
  refine ⟨δ, hδ, (1 + |CJ|) * (A * (4 * |M| + 1)), by positivity,
    fun Φ ρ v w ζ D hζ h1 hM hv hw hvB hC hξ hFv hFw hD ↦ ?_⟩
  have hs : 0 < √(ρ (Φ.chart ζ)) :=
    pos_of_mul_pos_right (zero_lt_one.trans_le h1) (Φ.scale_pos ζ).le
  have hζB : (ζ.2, (v ∘ Φ.chart) ζ) ∈ Icc (0 : ℝ) 1 ×ˢ B := ⟨hζ, hvB⟩
  have hφ := Φ.differentiable_chart ζ
  refine Φ.norm_le_mul_norm_mul_norm_jet_of_norm_smul_sub_smul_le (Real.sqrt_pos.1 hs) h1
    (hM.trans (le_abs_self M)) (hw.sub hv) (Je ζ.2 (v (Φ.chart ζ))) hA.le
    ((hCJ _ hζB).trans (le_abs_self _)) ?_
  rw [← hD]
  refine h Prod.snd (v ∘ Φ.chart) ((w - v) ∘ Φ.chart) ζ (hv.comp ζ hφ) ((hw.sub hv).comp ζ hφ) hζB
    ?_ hξ hFv (by rwa [← Pi.add_comp, add_sub_cancel])
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hCX _ hζB))
  refine ((ContinuousLinearMap.le_opNorm_of_le _ (c := 1) ?_).trans_eq (mul_one _)).trans
    ((Φ.norm_fderiv_comp_chart_le hv hs hC).trans ?_)
  · simp [stdComplexLineImag_eq]
  · have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
    gcongr

end TauCeti.SymplecticForm
