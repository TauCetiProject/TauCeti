/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Homothety

/-!
# Lower bounds for first-order operators along cut-off homotheties

Let two cut-off homotheties `z ↦ bᵢ z + dᵢ` identify pieces of a domain `U` of the plane, with the
metric of a conformal weight `ρ`, with pieces of domains `Uᵢ` with weights `ρᵢ`, with bounded
distortion, one of the cutoffs being `1` at each point of `U`. If the coefficient field `M` of a
first-order operator `D` on `U` is close to the pull-backs of coefficient fields `Mᵢ` on `Uᵢ`, then
right inverses of the operators `Dᵢ` of `Mᵢ` splice to one of `D`
(`TauCeti.ConformalSobolev.exists_rightInverse_of_isCutHomothety`). This file proves the dual
statement: if the operators `Dᵢ : W^{1,p}_0(Uᵢ, ρᵢ) → Lᵖ(Uᵢ, ρᵢ)` are bounded below, then so is
`D : W^{1,p}_0(U, ρ) → Lᵖ(U, ρ)`, with a constant depending only on the bounds of the cutoffs,
on the distortion and on the constants of the `Dᵢ`. In particular `D` is injective, with
a bound which is uniform along families of splicings such as glued surfaces whose neck length tends
to infinity.

**The argument.** The inverse of a cut-off homothety is a cut-off homothety, with the cutoff read in
the other domain (`IsCutHomothety.symm`). It moves a section `x` on `U`, cut off to the `i`-th
piece, to a section `yᵢ` on `Uᵢ`. Since the value of a jet and its derivatives are rescaled by
inverse factors, `M` and `Mᵢ` are also close when compared on `Uᵢ`, and so `Dᵢ yᵢ` is bounded by
`D x` up to a small multiple of `‖x‖`: the error consists of the distance of the coefficients and of
the slope of the cutoff. Conversely the part of `x` where the `i`-th cutoff is `1` is bounded by
`yᵢ`. Summing the two parts, `‖x‖ ≤ C (‖D x‖ + ε ‖x‖)`, and the last term is absorbed.

## Main results

In the namespace `TauCeti.ConformalSobolev`:

* `IsCutHomothety.symm`: the inverse of a cut-off homothety.
* `IsCutHomothety.norm_jetOperator_pullbackW1p_symm_le`: the operator of the piece, applied to a
  section moved to the piece, is controlled by the operator on `U`.
* `IsCutHomothety.norm_indicatorMultiplication_le_norm_pullbackW1p_symm`: a section is controlled by
  its cut-off to the piece, where the cutoff is `1`.
* `norm_le_mul_norm_jetOperator_of_isCutHomothety`: **the lower bound** along two cut-off
  homotheties.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the linearized operators along a pre-glued
  curve.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.ConformalSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
variable {U U' S : Set (ℝ × ℝ)} {ρ ρ' β : ℝ × ℝ → ℝ} {b B Λ : ℝ} {d : ℝ × ℝ} {p : ℝ≥0∞}

/-- The scale of the inverse homothety is the inverse of the scale. -/
theorem homothetyScale_inv (hb : b ≠ 0) (z : ℝ × ℝ) :
    homothetyScale ρ' ρ b⁻¹ (-(b⁻¹ • d)) (b • z + d) = (homothetyScale ρ ρ' b d z)⁻¹ := by
  rw [homothetyScale_def, homothetyScale_def, inv_smul_smul_add_add_neg hb, inv_div, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv]
  ring

namespace IsCutHomothety

/-- The inverse homothety stretches lengths by at most the factor `Λ` on the support of the
cutoff. -/
private theorem norm_inv_mul_sqrt_le (h : IsCutHomothety U ρ U' ρ' b d β B Λ) {w : ℝ × ℝ}
    (hw : w ∈ U') (hwβ : b⁻¹ • w + -(b⁻¹ • d) ∈ tsupport β) :
    ‖b⁻¹‖ * √(ρ (b⁻¹ • w + -(b⁻¹ • d))) ≤ Λ * √(ρ' w) := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  have hz := (h.mem_iff _ hwβ).1 (by rwa [smul_inv_smul_add_neg_add h.ne_zero])
  have hle := h.weight_le _ ⟨hz, hwβ⟩
  have hb2 : 0 < b ^ 2 := by have := h.ne_zero; positivity
  rw [smul_inv_smul_add_neg_add h.ne_zero] at hle
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_sq hΛ,
    ← Real.sqrt_mul (sq_nonneg Λ)]
  refine Real.sqrt_le_sqrt ?_
  rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ hb2]
  linarith

/-- The derivative of the cutoff, read in the other domain: a bound by `δ` in the metric `ρ` becomes
a bound by `δ Λ` in the metric `ρ'`. -/
private theorem norm_fderiv_cutoff_symm_le (h : IsCutHomothety U ρ U' ρ' b d β B Λ) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : ∀ z ∈ U, ‖fderiv ℝ β z‖ ≤ δ * √(ρ z)) {w : ℝ × ℝ} (hw : w ∈ U') :
    ‖fderiv ℝ (fun w ↦ β (b⁻¹ • w + -(b⁻¹ • d))) w‖ ≤ δ * Λ * √(ρ' w) := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  rw [fderiv_comp_smul (f := fun w ↦ β (w + -(b⁻¹ • d))), fderiv_comp_add_right, norm_smul]
  by_cases hwβ : b⁻¹ • w + -(b⁻¹ • d) ∈ tsupport β
  · have hz := (h.mem_iff _ hwβ).1 (by rwa [smul_inv_smul_add_neg_add h.ne_zero])
    calc ‖b⁻¹‖ * ‖fderiv ℝ β (b⁻¹ • w + -(b⁻¹ • d))‖
        ≤ ‖b⁻¹‖ * (δ * √(ρ (b⁻¹ • w + -(b⁻¹ • d)))) := by
          gcongr
          exact hδ _ hz
      _ = δ * (‖b⁻¹‖ * √(ρ (b⁻¹ • w + -(b⁻¹ • d)))) := by ring
      _ ≤ δ * (Λ * √(ρ' w)) :=
          mul_le_mul_of_nonneg_left (norm_inv_mul_sqrt_le h hw hwβ) hδ₀
      _ = δ * Λ * √(ρ' w) := by ring
  · rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hwβ, norm_zero, mul_zero]
    positivity

/-- **The inverse of a cut-off homothety**, with the cutoff read in the other domain. The bound on
the cutoff is multiplied by the distortion, since the derivative of the cutoff is now measured in
the other metric. -/
theorem symm (h : IsCutHomothety U ρ U' ρ' b d β B Λ) (hB : 0 ≤ B) :
    IsCutHomothety U' ρ' U ρ b⁻¹ (-(b⁻¹ • d)) (fun w ↦ β (b⁻¹ • w + -(b⁻¹ • d))) (B * Λ) Λ := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  have hgg' := smul_inv_smul_add_neg_add h.ne_zero d
  have hb2 : 0 < b ^ 2 := by have := h.ne_zero; positivity
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    (Homeomorph.smulOfNeZero b⁻¹ (inv_ne_zero h.ne_zero)).trans (Homeomorph.addRight (-(b⁻¹ • d)))
  have hsupp : tsupport (fun w ↦ β (b⁻¹ • w + -(b⁻¹ • d))) = e ⁻¹' tsupport β :=
    tsupport_comp_eq_preimage β e
  have hmem {w : ℝ × ℝ} (hw : w ∈ tsupport fun w ↦ β (b⁻¹ • w + -(b⁻¹ • d))) :
      b⁻¹ • w + -(b⁻¹ • d) ∈ tsupport β := by rwa [hsupp] at hw
  have hU {w : ℝ × ℝ} (hw : b⁻¹ • w + -(b⁻¹ • d) ∈ tsupport β) :
      b⁻¹ • w + -(b⁻¹ • d) ∈ U ↔ w ∈ U' := by
    rw [← h.mem_iff _ hw, hgg']
  refine ⟨h.isWeight', h.isWeight, inv_ne_zero h.ne_zero, h.contDiff.comp (by fun_prop),
    fun w hw ↦ ?_, fun w hw ↦ norm_fderiv_cutoff_symm_le h hB h.norm_fderiv_le hw,
    fun w hw ↦ hU (hmem hw), h.one_le, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · by_cases hwβ : b⁻¹ • w + -(b⁻¹ • d) ∈ tsupport β
    · exact (h.abs_le _ ((hU hwβ).2 hw)).trans (le_mul_of_one_le_right hB h.one_le)
    · rw [image_eq_zero_of_notMem_tsupport hwβ, abs_zero]
      positivity
  · have hle := h.le_weight _ ⟨(hU (hmem hw.2)).2 hw.1, hmem hw.2⟩
    rw [hgg'] at hle
    rw [inv_pow, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ hb2]
    linarith
  · have hle := h.weight_le _ ⟨(hU (hmem hw.2)).2 hw.1, hmem hw.2⟩
    rw [hgg'] at hle
    rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ hb2]
    linarith

/-- If `N` is within `ε` of `N'` precomposed with the rescaling of the value of the jet by the
scale of the homothety, then `N'` is within `Λ ε` of `N` precomposed with the inverse rescaling. -/
private theorem norm_sub_comp_inv_scale_le (h : IsCutHomothety U ρ U' ρ' b d β B Λ)
    {N N' : V × V × V →L[ℝ] W} {z : ℝ × ℝ} (hz : z ∈ U) (hzβ : z ∈ tsupport β) {ε : ℝ}
    (hN : ‖N - N'.comp ((homothetyScale ρ ρ' b d z • ContinuousLinearMap.fst ℝ V (V × V)).prod
      (ContinuousLinearMap.snd ℝ V (V × V)))‖ ≤ ε) :
    ‖N' - N.comp (((homothetyScale ρ ρ' b d z)⁻¹ • ContinuousLinearMap.fst ℝ V (V × V)).prod
      (ContinuousLinearMap.snd ℝ V (V × V)))‖ ≤ Λ * ε := by
  set s := homothetyScale ρ ρ' b d z
  have hs : s ≠ 0 := abs_pos.1 (h.abs_homothetyScale_pos hz hzβ)
  set P := (s • ContinuousLinearMap.fst ℝ V (V × V)).prod (ContinuousLinearMap.snd ℝ V (V × V))
  set P' := (s⁻¹ • ContinuousLinearMap.fst ℝ V (V × V)).prod (ContinuousLinearMap.snd ℝ V (V × V))
  have hPP : P.comp P' = ContinuousLinearMap.id ℝ _ := by
    ext x <;> simp [P, P', hs]
  have hN' : N' - N.comp P' = -((N - N'.comp P).comp P') := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, hPP,
      ContinuousLinearMap.comp_id, neg_sub]
  rw [hN', norm_neg, mul_comm]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hN
    (norm_smul_fst_prod_snd_le h.one_le
      (by simpa [abs_inv] using h.inv_abs_homothetyScale_le hz hzβ))
    (norm_nonneg _) ((norm_nonneg _).trans hN))

/-- **The error of the inverse transfer at a point.** The hypotheses are those of the comparison of
`M` with `M'` along the homothety; the conclusion compares, at the point `w` of `U'` corresponding
to `z`, the operator `M'` applied to a jet cut off and read in `U'` with `M` applied to the jet. -/
private theorem norm_comp_homothetyCoeff_symm_sub_le (h : IsCutHomothety U ρ U' ρ' b d β B Λ)
    (hB : 0 ≤ B) {M M' : ℝ × ℝ → V × V × V →L[ℝ] W} {ε δ C : ℝ} (hδ₀ : 0 ≤ δ) (hC₀ : 0 ≤ C)
    (hMM' : ∀ z ∈ U ∩ tsupport β,
      ‖M z - (M' (b • z + d)).comp ((homothetyScale ρ ρ' b d z •
        ContinuousLinearMap.fst ℝ V (V × V)).prod (ContinuousLinearMap.snd ℝ V (V × V)))‖ ≤ ε)
    (hδ : ∀ z ∈ U, ‖fderiv ℝ β z‖ ≤ δ * √(ρ z)) (hC : ∀ z ∈ U, fderiv ℝ β z ≠ 0 → ‖M z‖ ≤ C)
    {z : ℝ × ℝ} (hz : z ∈ U) (hzβ : z ∈ tsupport β) :
    ‖(M' (b • z + d)).comp (homothetyCoeff V ρ' ρ b⁻¹ (-(b⁻¹ • d))
        (fun w ↦ β (b⁻¹ • w + -(b⁻¹ • d))) (b • z + d)) -
      (β z * (homothetyScale ρ ρ' b d z)⁻¹) • M z‖ ≤ B * Λ ^ 3 * ε + Λ ^ 2 * (C + ε) * δ := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  have hgg := inv_smul_smul_add_add_neg h.ne_zero d z
  have hz' := (h.mem_iff z hzβ).2 hz
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hMM' z ⟨hz, hzβ⟩)
  have hN := norm_sub_comp_inv_scale_le h hz hzβ (hMM' z ⟨hz, hzβ⟩)
  have hz'β : b • z + d ∈ tsupport fun w ↦ β (b⁻¹ • w + -(b⁻¹ • d)) := by
    have := tsupport_comp_eq_preimage β ((Homeomorph.smulOfNeZero b⁻¹
      (inv_ne_zero h.ne_zero)).trans (Homeomorph.addRight (-(b⁻¹ • d))))
    exact this.symm.subset (show b⁻¹ • (b • z + d) + -(b⁻¹ • d) ∈ tsupport β by rwa [hgg])
  have key := (h.symm hB).norm_comp_homothetyCoeff_sub_le (N := M' (b • z + d)) (N' := M z)
    (ε := Λ * ε) (δ := δ * Λ) (C := Λ * (C + ε)) hz' hz'β
    (by rwa [homothetyScale_inv h.ne_zero]) (norm_fderiv_cutoff_symm_le h hδ₀ hδ hz')
    (by positivity) fun h₀ ↦ ?_
  · rw [homothetyScale_inv h.ne_zero, hgg] at key
    exact key.trans_eq (by ring)
  · have hd : fderiv ℝ β z ≠ 0 := fun h₁ ↦ h₀ (by
      rw [fderiv_comp_smul (f := fun w ↦ β (w + -(b⁻¹ • d))), fderiv_comp_add_right, hgg, h₁,
        smul_zero])
    refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC z hz hd)
        (norm_smul_fst_prod_snd_le h.one_le
          (by simpa [abs_inv] using h.inv_abs_homothetyScale_le hz hzβ))
        (norm_nonneg _) hC₀)) hN).trans_eq (by ring))

/-- **A jet is controlled by its cut-off read in the other domain**, at a point where the cutoff is
`1`. The derivatives of the section are recovered from those of the cut-off section and from the
value of the section, multiplied by the derivative of the cutoff. -/
private theorem norm_le_mul_norm_homothetyCoeff_symm_apply
    (h : IsCutHomothety U ρ U' ρ' b d β B Λ) (hB : 0 ≤ B) {z : ℝ × ℝ} (hz : z ∈ U)
    (hβ : β z = 1) (x : V × V × V) :
    ‖x‖ ≤ Λ * (1 + B * Λ) * ‖homothetyCoeff V ρ' ρ b⁻¹ (-(b⁻¹ • d))
      (fun w ↦ β (b⁻¹ • w + -(b⁻¹ • d))) (b • z + d) x‖ := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  have hzβ : z ∈ tsupport β :=
    subset_tsupport β (by rw [Function.mem_support, hβ]; exact one_ne_zero)
  have hz' := (h.mem_iff z hzβ).2 hz
  have hs₀ := abs_pos.1 (h.abs_homothetyScale_pos hz hzβ)
  have hs := h.abs_homothetyScale_le hz hzβ
  have hρ' : 0 < √(ρ' (b • z + d)) := Real.sqrt_pos.2 (h.isWeight'.pos _ hz')
  have hd := (h.symm hB).norm_fderiv_le _ hz'
  rw [homothetyCoeff_apply, homothetyScale_inv h.ne_zero, inv_smul_smul_add_add_neg h.ne_zero, hβ]
  set s := homothetyScale ρ ρ' b d z
  set D := fderiv ℝ (fun w ↦ β (b⁻¹ • w + -(b⁻¹ • d))) (b • z + d)
  set y : V × V × V := ((1 : ℝ) • x.1,
    (1 * s⁻¹) • x.2.1 + (D (1, 0) / √(ρ' (b • z + d))) • x.1,
    (1 * s⁻¹) • x.2.2 + (D (0, 1) / √(ρ' (b • z + d))) • x.1) with hy
  have hx₁ : ‖x.1‖ ≤ ‖y‖ := by simp [hy]
  have hfac : 1 ≤ Λ * (1 + B * Λ) := one_le_mul_of_one_le_of_one_le h.one_le
    (le_add_of_nonneg_right (by positivity))
  -- A derivative of the section, recovered from that of the cut-off section.
  have hder (u : V) (v : V) (e : ℝ × ℝ) (he : ‖e‖ ≤ 1)
      (hv : v = (1 * s⁻¹) • u + (D e / √(ρ' (b • z + d))) • x.1) (hvy : ‖v‖ ≤ ‖y‖) :
      ‖u‖ ≤ Λ * (1 + B * Λ) * ‖y‖ := by
    have hu : u = s • (v - (D e / √(ρ' (b • z + d))) • x.1) := by
      rw [hv, add_sub_cancel_right, one_mul, smul_inv_smul₀ hs₀]
    have hDe : ‖(D e / √(ρ' (b • z + d))) • x.1‖ ≤ B * Λ * ‖y‖ := by
      rw [norm_smul, norm_div, Real.norm_of_nonneg hρ'.le]
      exact mul_le_mul ((div_le_iff₀ hρ').2 ((D.unit_le_opNorm e he).trans hd)) hx₁
        (norm_nonneg _) (by positivity)
    rw [hu, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul hs ((norm_sub_le_of_le hvy hDe).trans_eq (by ring)) (norm_nonneg _) hΛ
  refine norm_prod_le_iff.2 ⟨hx₁.trans (le_mul_of_one_le_left (norm_nonneg _) hfac),
    norm_prod_le_iff.2 ⟨hder x.2.1 y.2.1 (1, 0) (by simp [Prod.norm_def]) rfl
      ((norm_fst_le y.2).trans (norm_snd_le y)),
      hder x.2.2 y.2.2 (0, 1) (by simp [Prod.norm_def]) rfl
      ((norm_snd_le y.2).trans (norm_snd_le y))⟩⟩

variable [Fact (1 ≤ p)]

/-- The jet of a section cut off and read in the other domain. -/
private theorem coeFn_pullbackW1p_symm (h : IsCutHomothety U ρ U' ρ' b d β B Λ) (hB : 0 ≤ B)
    (x : W1p V U ρ p) :
    ((h.symm hB).pullbackW1p V p x : Lp (V × V × V) p (areaMeasure U' ρ')) =ᵐ[areaMeasure U' ρ']
      fun w ↦ homothetyCoeff V ρ' ρ b⁻¹ (-(b⁻¹ • d)) (fun w ↦ β (b⁻¹ • w + -(b⁻¹ • d))) w
        ((h.symm hB).pullbackLp (V × V × V) p x w) := by
  rw [coe_pullbackW1p]
  exact coeFn_jetOperator (h.symm hB).memLp_homothetyCoeff _

/-- **The operator of the piece, applied to a section moved to the piece.** Let `M` be within `ε` of
the pull-back of `M'` on the support of the cutoff, let the derivative of the cutoff be at most `δ`
in the metric `ρ`, and let `M` be bounded by `C` where it does not vanish. For `x ∈ W^{1,p}_0(U, ρ)`
let `y ∈ W^{1,p}_0(U', ρ')` be `x` cut off and read in `U'`. Then the operator of `M'` applied to
`y` is controlled by the operator of `M` applied to `x`, up to a small multiple of `‖x‖`. -/
theorem norm_jetOperator_pullbackW1p_symm_le (h : IsCutHomothety U ρ U' ρ' b d β B Λ) (hB : 0 ≤ B)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (areaMeasure U ρ))
    (hM' : MemLp M' ∞ (areaMeasure U' ρ')) {ε δ C : ℝ} (hε : 0 ≤ ε) (hδ₀ : 0 ≤ δ) (hC₀ : 0 ≤ C)
    (hMM' : ∀ z ∈ U ∩ tsupport β,
      ‖M z - (M' (b • z + d)).comp ((homothetyScale ρ ρ' b d z •
        ContinuousLinearMap.fst ℝ V (V × V)).prod (ContinuousLinearMap.snd ℝ V (V × V)))‖ ≤ ε)
    (hδ : ∀ z ∈ U, ‖fderiv ℝ β z‖ ≤ δ * √(ρ z)) (hC : ∀ z ∈ U, fderiv ℝ β z ≠ 0 → ‖M z‖ ≤ C)
    (x : W1p V U ρ p) :
    ‖jetOperator p (areaMeasure U' ρ') M' ((h.symm hB).pullbackW1p V p x)‖ ≤
      B * Λ ^ 3 * ‖jetOperator p (areaMeasure U ρ) M x‖ +
        (B * Λ ^ 5 * ε + Λ ^ 4 * (C + ε) * δ) * ‖x‖ := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  have h' := h.symm hB
  set f := jetOperator p (areaMeasure U ρ) M x
  have hpt : ∀ᵐ w ∂areaMeasure U' ρ',
      ‖jetOperator p (areaMeasure U' ρ') M' (h'.pullbackW1p V p x) w‖ ≤
        B * Λ * ‖h'.pullbackLp W p f w‖ +
          (B * Λ ^ 3 * ε + Λ ^ 2 * (C + ε) * δ) * ‖h'.pullbackLp (V × V × V) p x w‖ := by
    filter_upwards [coeFn_jetOperator hM' (h'.pullbackW1p V p x : Lp (V × V × V) p _),
      coeFn_pullbackW1p_symm h hB x, h'.coeFn_pullbackLp (x : Lp (V × V × V) p (areaMeasure U ρ)),
      h'.coeFn_pullbackLp f, ae_areaMeasure_homothety h'.isWeight.isOpen.measurableSet h'.ne_zero
        (sq_nonneg Λ) (isClosed_tsupport _).measurableSet h'.mem_and_weight_le
        (coeFn_jetOperator hM (x : Lp (V × V × V) p (areaMeasure U ρ))),
      ae_areaMeasure_mem h'.isWeight.isOpen.measurableSet] with w h₁ h₂ h₃ h₄ h₅ hw
    rw [h₁, h₂]
    by_cases hwβ : w ∈ tsupport fun w ↦ β (b⁻¹ • w + -(b⁻¹ • d))
    · set z := b⁻¹ • w + -(b⁻¹ • d) with hzw
      have hz : z ∈ U := (h'.mem_iff w hwβ).2 hw
      have hzβ : z ∈ tsupport β := by
        have := tsupport_comp_eq_preimage β ((Homeomorph.smulOfNeZero b⁻¹
          (inv_ne_zero h.ne_zero)).trans (Homeomorph.addRight (-(b⁻¹ • d))))
        exact this.subset hwβ
      have hwz : b • z + d = w := smul_inv_smul_add_neg_add h.ne_zero d w
      have herr := norm_comp_homothetyCoeff_symm_sub_le h hB hδ₀ hC₀ hMM' hδ hC hz hzβ
      rw [hwz] at herr
      rw [h₃, h₄, indicator_of_mem hwβ, indicator_of_mem hwβ, h₅ hwβ, ← hzw]
      set v := (x : Lp (V × V × V) p (areaMeasure U ρ)) z
      have hmain : ‖((β z * (homothetyScale ρ ρ' b d z)⁻¹) • M z) v‖ ≤ B * Λ * ‖M z v‖ := by
        rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, norm_mul, norm_inv, Real.norm_eq_abs,
          Real.norm_eq_abs]
        gcongr
        exacts [h.abs_le z hz, h.inv_abs_homothetyScale_le hz hzβ]
      have := ContinuousLinearMap.le_of_opNorm_le _ herr v
      rw [sub_apply, ContinuousLinearMap.comp_apply] at this
      exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hmain this)
    · rw [homothetyCoeff_of_notMem_tsupport hwβ, zero_apply, map_zero, norm_zero]
      positivity
  calc _ ≤ B * Λ * ‖h'.pullbackLp W p f‖ + (B * Λ ^ 3 * ε + Λ ^ 2 * (C + ε) * δ) *
          ‖h'.pullbackLp (V × V × V) p x‖ :=
        Lp.norm_le_add_of_ae_norm_le (by positivity) (by positivity) hpt
    _ ≤ B * Λ * (Λ ^ 2 * ‖f‖) + (B * Λ ^ 3 * ε + Λ ^ 2 * (C + ε) * δ) * (Λ ^ 2 * ‖x‖) := by
        gcongr
        exacts [h'.norm_pullbackLp_apply_le f, h'.norm_pullbackLp_apply_le _]
    _ = _ := by ring

/-- **A section is controlled by its cut-off to the piece.** If the cutoff is `1` on `U ∩ S`, then
the restriction to `S` of the jet of `x ∈ W^{1,p}_0(U, ρ)` is bounded by the section of
`W^{1,p}_0(U', ρ')` obtained by cutting `x` off and reading it in `U'`. -/
theorem norm_indicatorMultiplication_le_norm_pullbackW1p_symm
    (h : IsCutHomothety U ρ U' ρ' b d β B Λ) (hB : 0 ≤ B) (hS : MeasurableSet S)
    (hβS : ∀ z ∈ U ∩ S, β z = 1) (x : W1p V U ρ p) :
    ‖Lp.indicatorMultiplication ℝ p hS (x : Lp (V × V × V) p (areaMeasure U ρ))‖ ≤
      Λ ^ 3 * (1 + B * Λ) * ‖(h.symm hB).pullbackW1p V p x‖ := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  have h' := h.symm hB
  set y := h'.pullbackW1p V p x
  have hpt : ∀ᵐ z ∂areaMeasure U ρ,
      ‖Lp.indicatorMultiplication ℝ p hS (x : Lp (V × V × V) p (areaMeasure U ρ)) z‖ ≤
        Λ * (1 + B * Λ) * ‖h.pullbackLp (V × V × V) p y z‖ := by
    filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ) hS
        (x : Lp (V × V × V) p (areaMeasure U ρ)),
      h.coeFn_pullbackLp (y : Lp (V × V × V) p (areaMeasure U' ρ')),
      ae_areaMeasure_homothety h.isWeight.isOpen.measurableSet h.ne_zero (sq_nonneg Λ)
        (isClosed_tsupport β).measurableSet h.mem_and_weight_le
        ((coeFn_pullbackW1p_symm h hB x).and
          (h'.coeFn_pullbackLp (x : Lp (V × V × V) p (areaMeasure U ρ)))),
      ae_areaMeasure_mem h.isWeight.isOpen.measurableSet] with z h₁ h₂ h₃ hz
    rw [h₁]
    by_cases hzS : z ∈ S
    · have hβ := hβS z ⟨hz, hzS⟩
      have hzβ : z ∈ tsupport β :=
        subset_tsupport β (by rw [Function.mem_support, hβ]; exact one_ne_zero)
      have hgg := inv_smul_smul_add_add_neg h.ne_zero d z
      have hz'β : b • z + d ∈ tsupport fun w ↦ β (b⁻¹ • w + -(b⁻¹ • d)) :=
        subset_tsupport _ (by rw [Function.mem_support, hgg, hβ]; exact one_ne_zero)
      rw [indicator_of_mem hzS, h₂, indicator_of_mem hzβ, (h₃ hzβ).1, (h₃ hzβ).2,
        indicator_of_mem hz'β, hgg]
      exact norm_le_mul_norm_homothetyCoeff_symm_apply h hB hz hβ _
    · rw [indicator_of_notMem hzS, norm_zero]
      positivity
  calc _ ≤ Λ * (1 + B * Λ) * ‖h.pullbackLp (V × V × V) p y‖ := Lp.norm_le_mul_norm_of_ae_le_mul hpt
    _ ≤ Λ * (1 + B * Λ) * (Λ ^ 2 * ‖y‖) := by
        gcongr
        exact h.norm_pullbackLp_apply_le _
    _ = _ := by ring

end IsCutHomothety

variable [Fact (1 ≤ p)]

/-- **The lower bound along two cut-off homotheties.** Let two cut-off homotheties, with constants
`B` and `Λ`, identify pieces of the domain `U` with pieces of `U₁` and `U₂`, with the first cutoff
equal to `1` on a measurable set `S` and the second off `S`. Let `M`, `M₁` and `M₂` be coefficient
fields of first-order operators on orthonormal jets, `M` measurable and `M₁`, `M₂` essentially
bounded, such that

* on the support of each cutoff, `M` is within `ε` of the pull-back of `M₁`, respectively `M₂`;
* the derivatives of the cutoffs are at most `δ` in the metric of `U`, and `M` is at most `C` at the
  points where they do not vanish.

If the operators of `M₁` and `M₂` are bounded below, `‖y‖ ≤ Nᵢ ‖Dᵢ y‖`, and `ε` and `δ` are small in
terms of `B`, `Λ`, `C`, `N₁` and `N₂`, then the operator `D` of `M` over `U` is bounded below:
`‖x‖ ≤ 2 B Λ⁶ (1 + B Λ) (N₁ + N₂) ‖D x‖`. -/
theorem norm_le_mul_norm_jetOperator_of_isCutHomothety {U₁ U₂ : Set (ℝ × ℝ)}
    {ρ₁ ρ₂ β₁ β₂ : ℝ × ℝ → ℝ} {b₁ b₂ : ℝ} {d₁ d₂ : ℝ × ℝ} {ε δ C N₁ N₂ : ℝ}
    (h₁ : IsCutHomothety U ρ U₁ ρ₁ b₁ d₁ β₁ B Λ) (h₂ : IsCutHomothety U ρ U₂ ρ₂ b₂ d₂ β₂ B Λ)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hδ₀ : 0 ≤ δ) (hC₀ : 0 ≤ C) (hS : MeasurableSet S)
    (hβ₁ : ∀ z ∈ U ∩ S, β₁ z = 1) (hβ₂ : ∀ z ∈ U ∩ Sᶜ, β₂ z = 1)
    {M M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : AEStronglyMeasurable M (areaMeasure U ρ))
    (hM₁ : MemLp M₁ ∞ (areaMeasure U₁ ρ₁)) (hM₂ : MemLp M₂ ∞ (areaMeasure U₂ ρ₂))
    (hMM₁ : ∀ z ∈ U ∩ tsupport β₁,
      ‖M z - (M₁ (b₁ • z + d₁)).comp ((homothetyScale ρ ρ₁ b₁ d₁ z •
        ContinuousLinearMap.fst ℝ V (V × V)).prod (ContinuousLinearMap.snd ℝ V (V × V)))‖ ≤ ε)
    (hMM₂ : ∀ z ∈ U ∩ tsupport β₂,
      ‖M z - (M₂ (b₂ • z + d₂)).comp ((homothetyScale ρ ρ₂ b₂ d₂ z •
        ContinuousLinearMap.fst ℝ V (V × V)).prod (ContinuousLinearMap.snd ℝ V (V × V)))‖ ≤ ε)
    (hδ₁ : ∀ z ∈ U, ‖fderiv ℝ β₁ z‖ ≤ δ * √(ρ z)) (hδ₂ : ∀ z ∈ U, ‖fderiv ℝ β₂ z‖ ≤ δ * √(ρ z))
    (hC₁ : ∀ z ∈ U, fderiv ℝ β₁ z ≠ 0 → ‖M z‖ ≤ C)
    (hC₂ : ∀ z ∈ U, fderiv ℝ β₂ z ≠ 0 → ‖M z‖ ≤ C) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    (hD₁ : ∀ y : W1p V U₁ ρ₁ p, ‖y‖ ≤ N₁ * ‖jetOperator p (areaMeasure U₁ ρ₁) M₁ y‖)
    (hD₂ : ∀ y : W1p V U₂ ρ₂ p, ‖y‖ ≤ N₂ * ‖jetOperator p (areaMeasure U₂ ρ₂) M₂ y‖)
    (hsmall : Λ ^ 3 * (1 + B * Λ) * (N₁ + N₂) *
      (B * Λ ^ 5 * ε + Λ ^ 4 * (C + ε) * δ) ≤ 1 / 2) (x : W1p V U ρ p) :
    ‖x‖ ≤ 2 * B * Λ ^ 6 * (1 + B * Λ) * (N₁ + N₂) * ‖jetOperator p (areaMeasure U ρ) M x‖ := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h₁.one_le
  have hM' := h₁.memLp_top h₂ hβ₁ hβ₂ hM hM₁ hM₂ hMM₁ hMM₂
  have key₁ := (h₁.norm_indicatorMultiplication_le_norm_pullbackW1p_symm hB hS hβ₁ x).trans
    (mul_le_mul_of_nonneg_left ((hD₁ _).trans (mul_le_mul_of_nonneg_left
      (h₁.norm_jetOperator_pullbackW1p_symm_le hB hM' hM₁ hε hδ₀ hC₀ hMM₁ hδ₁ hC₁ x) hN₁))
      (by positivity))
  have key₂ := (h₂.norm_indicatorMultiplication_le_norm_pullbackW1p_symm hB hS.compl hβ₂ x).trans
    (mul_le_mul_of_nonneg_left ((hD₂ _).trans (mul_le_mul_of_nonneg_left
      (h₂.norm_jetOperator_pullbackW1p_symm_le hB hM' hM₂ hε hδ₀ hC₀ hMM₂ hδ₂ hC₂ x) hN₂))
      (by positivity))
  have hsplit := Lp.norm_le_norm_indicatorMultiplication_add_compl (𝕜 := ℝ) hS
    (x : Lp (V × V × V) p (areaMeasure U ρ))
  rw [Submodule.norm_coe] at hsplit
  linear_combination 2 * (hsplit + key₁ + key₂) + 2 * ‖x‖ * hsmall

end TauCeti.ConformalSobolev
