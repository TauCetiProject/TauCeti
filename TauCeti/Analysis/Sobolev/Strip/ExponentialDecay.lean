/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Cutoff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.Holder

/-!
# Exponential decay for invertible first-order operators on the strip and the cylinder

Let `1 ≤ p ≤ ∞` and let `S` be a space of sections `ξ : ℝ × ℝ → V` over the strip `ℝ × [0, 1]`
with jets in `Lᵖ`, invariant under multiplication by `C²` functions of `s`
(`TauCeti.StripSobolev.IsCutoffInvariant`), and let `jetClosure p S` be the closure of its jets,
a Sobolev space `W^{1,p}`. The two examples are the strip with boundary values in two subspaces
`F₀` and `F₁`, such as totally real or Lagrangian subspaces
(`TauCeti.StripSobolev.W1p F₀ F₁ p`), and the cylinder `ℝ × S¹`
(`TauCeti.CylinderSobolev.W1p V p`). Let `D ξ = G (ξ, ∂s ξ, ∂t ξ)` be a first-order operator with
an essentially bounded coefficient field `G`, realized from `jetClosure p S` to
`Lᵖ(ℝ × [0, 1], W)` by `TauCeti.jetOperator p stripMeasure G`. This file proves that if `D` is
an isomorphism of Banach spaces, it is also bounded below on the spaces with exponential weights
`e^{κ(s)}` of small slope: there are `δ > 0` and `C` such that

`‖e^{κ} ξ‖_{Lᵖ} ≤ C ‖e^{κ} D ξ‖_{Lᵖ}`

for every `ξ ∈ W^{1,p}` and every `C²` function `κ` bounded below with `|κ'| ≤ δ`, where on the
left `ξ` stands for its whole jet `(ξ, ∂s ξ, ∂t ξ)`
(`TauCeti.StripSobolev.exists_pos_forall_eLpNorm_exp_smul_le`). Both sides are taken in
`ℝ≥0∞` and may be infinite.

Taking `κ(s) = δ √(1 + (s - a)²)` gives the **exponential decay of the inverse**: if `D ξ`
vanishes for `|s - a| > r`, then `‖e^{δ |s - a|} ξ‖_{Lᵖ} ≤ C e^{δ r} ‖D ξ‖_{Lᵖ}`
(`TauCeti.StripSobolev.exists_pos_forall_eLpNorm_exp_mul_abs_smul_le`). Since
`|s - a| ≥ |b - a| - 1` on `[b - 1, b + 1] × [0, 1]`, the jet of `ξ` has `Lᵖ` norm at most
`C e^{δ} e^{-δ (|b - a| - r)} ‖D ξ‖_{Lᵖ}` there: the inverse of `D` has an exponentially decaying
kernel. Typical operators `D` are the Cauchy–Riemann operator `∂s + J ∂t` of the strip with
boundary values in two transverse Lagrangian subspaces, invertible on `W^{1,2}`
(`TauCeti.StripSobolev.isInvertible_cauchyRiemann`), and on the cylinder the
translation-invariant operator `∂s + J_t (∂t - S_t)` at a nondegenerate orbit, which is invertible
on `W^{1,2}` for every `C²` loop of compatible structures
(`TauCeti.SymplecticForm.isInvertible_stationarySobolevOperator_of_compatible`).

The argument conjugates `D` by the weight. Multiplication by `β = e^{-κ(s)}` preserves `W^{1,p}`
(`TauCeti.StripSobolev.cutoffL`), and since `∂s (β ζ) = β (∂s ζ - κ' ζ)`, the operator `D`
applied to `β ζ` is `β` times the operator of the coefficient field `G - κ'(s) G ∘ sSlot`, which
differs from `G` by at most `δ ‖G‖_∞` in essential supremum. For `δ` small this perturbed
operator is invertible with inverse at most twice that of `D`, uniformly in `κ`
(`TauCeti.isInvertible_jetOperator_add_comp_subtypeL_and_norm_inverse_le`).
Given `ξ` with `e^{κ} D ξ ∈ Lᵖ`, let `ζ` be the preimage of `e^{κ} D ξ` under the perturbed
operator; then `D (β ζ) = D ξ`, so `ξ = β ζ` by injectivity of `D`, and `e^{κ} ξ` is `ζ` corrected
by `κ' ζ` in the `s` slot.

## Main results

* `TauCeti.StripSobolev.exists_pos_forall_eLpNorm_exp_smul_le`: an invertible first-order
  operator on `jetClosure p S` is bounded below on the spaces with exponential weights of small
  slope, uniformly in the weight.
* `TauCeti.StripSobolev.exists_pos_forall_eLpNorm_exp_mul_abs_smul_le`: exponential decay of
  the solution away from the support of the data.

## References

* R. B. Lockhart and R. C. McOwen, *Elliptic differential operators on noncompact manifolds*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 12 (1985), 409–447, on operators on exponentially
  weighted spaces of cylindrical ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the operators `∂s + J₀ (∂t - S(t))` on the cylinder.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TauCeti.StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] [IsCutoffInvariant S]

/-! ### Conjugation by an exponential weight -/

section Conjugation

/-- **Conjugating a jet map by an exponential weight.** Applying `L` to the jet of `e^{-κ(s)} ζ` is
applying `L - κ'(s) L ∘ sSlot` to the jet of `ζ` and multiplying by `e^{-κ(s)}`: in
`∂s (e^{-κ} ζ) = e^{-κ} (∂s ζ - κ' ζ)` the derivative of the weight moves into the `s` slot. -/
private theorem apply_cutoffCoeff_exp_neg (L : V × V × V →L[ℝ] W) {κ : ℝ → ℝ} {z : ℝ × ℝ}
    (hκ : DifferentiableAt ℝ κ z.1) (v : V × V × V) :
    L (cutoffCoeff V (fun s ↦ Real.exp (-κ s)) z v) =
      Real.exp (-κ z.1) • (L + -deriv κ z.1 • L.comp (sSlot V)) v := by
  rw [cutoffCoeff_def, deriv_exp (f := fun s ↦ -κ s) hκ.neg, deriv.fun_neg]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    map_add, map_smul, smul_add, smul_smul]

/-- Undoing the weight on the jet of `e^{-κ(s)} ζ` gives back the jet of `ζ` with `κ' ζ` subtracted
in the `s` slot; its norm is at most `(1 + |κ'(s)|) ‖ζ‖`. -/
private theorem norm_exp_smul_cutoffCoeff_exp_neg_le {κ : ℝ → ℝ} {z : ℝ × ℝ}
    (hκ : DifferentiableAt ℝ κ z.1) (v : V × V × V) :
    ‖Real.exp (κ z.1) • cutoffCoeff V (fun s ↦ Real.exp (-κ s)) z v‖ ≤
      (1 + |deriv κ z.1|) * ‖v‖ := by
  have h := apply_cutoffCoeff_exp_neg (ContinuousLinearMap.id ℝ (V × V × V)) hκ v
  rw [ContinuousLinearMap.id_apply] at h
  rw [h, Real.exp_neg, smul_inv_smul₀ (Real.exp_ne_zero _), add_mul, one_mul]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_neg]
  exact mul_le_mul_of_nonneg_left (norm_sSlot_apply_le v) (abs_nonneg _)

/-- The jet operator of `G` applied to multiplication by `e^{-κ(s)}` is `e^{-κ(s)}` times the jet
operator of the conjugated coefficient field `G - κ'(s) G ∘ sSlot`. -/
private theorem jetOperator_jetOperator_cutoffCoeff_exp_neg_ae_eq
    {G : ℝ × ℝ → V × V × V →L[ℝ] W} (hG : MemLp G ∞ stripMeasure) {κ : ℝ → ℝ}
    (hκ : Differentiable ℝ κ) (hβ : MemLp (cutoffCoeff V fun s ↦ Real.exp (-κ s)) ∞
      stripMeasure)
    (hP : MemLp (fun z ↦ -deriv κ z.1 • (G z).comp (sSlot V)) ∞ stripMeasure)
    (ζ : Lp (V × V × V) p stripMeasure) :
    jetOperator p stripMeasure G
        (jetOperator p stripMeasure (cutoffCoeff V fun s ↦ Real.exp (-κ s)) ζ) =ᵐ[stripMeasure]
      fun z ↦ Real.exp (-κ z.1) •
        jetOperator p stripMeasure (G + fun z ↦ -deriv κ z.1 • (G z).comp (sSlot V)) ζ z := by
  filter_upwards [coeFn_jetOperator hG
      (jetOperator p stripMeasure (cutoffCoeff V fun s ↦ Real.exp (-κ s)) ζ),
    coeFn_jetOperator hβ ζ, coeFn_jetOperator (hG.add hP) ζ] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, apply_cutoffCoeff_exp_neg (G z) (hκ z.1), Pi.add_apply]

end Conjugation

/-! ### The weighted estimate -/

/-- The correction `-κ'(s) G ∘ sSlot` of the coefficient field under conjugation by `e^{κ(s)}` is
essentially bounded, by `d ‖G‖_∞` when `|κ'| ≤ d`. -/
private theorem memLp_and_ae_norm_le {G : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hG : MemLp G ∞ stripMeasure) {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ) {d : ℝ} (hd : 0 ≤ d)
    (hκ' : ∀ s, |deriv κ s| ≤ d) :
    MemLp (fun z ↦ -deriv κ z.1 • (G z).comp (sSlot V)) ∞ stripMeasure ∧
      ∀ᵐ z ∂stripMeasure, ‖-deriv κ z.1 • (G z).comp (sSlot V)‖ ≤ d * lpNorm G ∞ stripMeasure := by
  have hb : ∀ᵐ z ∂stripMeasure,
      ‖-deriv κ z.1 • (G z).comp (sSlot V)‖ ≤ d * lpNorm G ∞ stripMeasure := by
    filter_upwards [ae_le_lpNorm_exponent_top hG] with z hz
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    calc |deriv κ z.1| * ‖(G z).comp (sSlot V)‖ ≤ d * (‖G z‖ * 1) :=
          mul_le_mul (hκ' _) ((G z).opNorm_comp_le _ |>.trans
            (mul_le_mul_of_nonneg_left (opNorm_sSlot_le V) (norm_nonneg _))) (norm_nonneg _) hd
      _ ≤ d * lpNorm G ∞ stripMeasure := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hz hd
  exact ⟨memLp_top_of_bound ((((hκ.continuous_deriv le_rfl).comp continuous_fst).neg
    |>.aestronglyMeasurable).smul
      (hG.clm_comp ∞ (memLp_top_const (sSlot V))).aestronglyMeasurable) _ hb, hb⟩

/-- **Solving through the conjugated operator.** If `D` is injective on `W^{1,p}` and
`ζ ∈ W^{1,p}` solves the conjugated equation `(G - κ' G ∘ sSlot) ζ = e^{κ} D ξ`, then `ξ` is
`e^{-κ(s)} ζ`, for a `C²` function `κ` bounded below with `κ'` bounded. -/
private theorem coe_ae_eq_cutoffCoeff_exp_neg {G : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hG : MemLp G ∞ stripMeasure)
    (hD : Function.Injective ((jetOperator p stripMeasure G).comp (jetClosure p S).subtypeL))
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ) {m d : ℝ} (hm : ∀ s, m ≤ κ s)
    (hκ' : ∀ s, |deriv κ s| ≤ d)
    (hP : MemLp (fun z ↦ -deriv κ z.1 • (G z).comp (sSlot V)) ∞ stripMeasure) {x ζ : jetClosure p S}
    (h : jetOperator p stripMeasure (G + fun z ↦ -deriv κ z.1 • (G z).comp (sSlot V))
        (ζ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ Real.exp (κ z.1) •
        jetOperator p stripMeasure G (x : Lp (V × V × V) p stripMeasure) z) :
    (x : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] fun z ↦
      cutoffCoeff V (fun s ↦ Real.exp (-κ s)) z ((ζ : Lp (V × V × V) p stripMeasure) z) := by
  have hκ₁ : Differentiable ℝ κ := hκ.differentiable (by norm_num)
  -- Multiplication by `β = e^{-κ(s)}`, with `|β|, |β'| ≤ e^{-m} (1 + d)`.
  have hβle (s : ℝ) : Real.exp (-κ s) ≤ Real.exp (-m) := Real.exp_le_exp.2 (neg_le_neg (hm s))
  have hd : 0 ≤ d := (abs_nonneg _).trans (hκ' 0)
  have hβB (s : ℝ) : |Real.exp (-κ s)| ≤ Real.exp (-m) * (1 + d) := by
    rw [abs_of_pos (Real.exp_pos _)]
    nlinarith [hβle s, Real.exp_pos (-m)]
  have hβ'B (s : ℝ) : |deriv (fun s ↦ Real.exp (-κ s)) s| ≤ Real.exp (-m) * (1 + d) := by
    rw [deriv_exp (f := fun s ↦ -κ s) (hκ₁ s).neg, deriv.fun_neg, abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _)]
    nlinarith [hβle s, Real.exp_pos (-m), Real.exp_pos (-κ s), hκ' s, abs_nonneg (deriv κ s)]
  have hβ : ContDiff ℝ 2 fun s ↦ Real.exp (-κ s) := hκ.neg.exp
  have hβm := memLp_cutoffCoeff (V := V) (hβ.of_le one_le_two) hβB hβ'B
  -- `D (β ζ) = D ξ`, so `ξ = β ζ`.
  have hDy :
      (jetOperator p stripMeasure G).comp (jetClosure p S).subtypeL (cutoffL p hβ hβB hβ'B ζ) =
        (jetOperator p stripMeasure G).comp (jetClosure p S).subtypeL x := by
    refine Lp.ext ?_
    filter_upwards [jetOperator_jetOperator_cutoffCoeff_exp_neg_ae_eq hG hκ₁ hβm hP
        (ζ : Lp (V × V × V) p stripMeasure), h] with z h₁ h₂
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, coe_cutoffL]
    rw [h₁, h₂, Real.exp_neg, inv_smul_smul₀ (Real.exp_ne_zero _)]
  rw [← hD hDy, coe_cutoffL]
  exact coeFn_jetOperator hβm _

omit [Fact (1 ≤ p)] in
/-- **Undoing the weight.** If `ξ = e^{-κ(s)} ζ` for a `C¹` function `κ` with `|κ'| ≤ d`, then
`‖e^{κ} ξ‖_{Lᵖ} ≤ (1 + d) ‖ζ‖_{Lᵖ}`, for the whole jets of `ξ` and `ζ`. -/
private theorem eLpNorm_exp_smul_le_of_ae_eq {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ) {d : ℝ}
    (hκ' : ∀ s, |deriv κ s| ≤ d) {x ζ : Lp (V × V × V) p stripMeasure}
    (hx : x =ᵐ[stripMeasure] fun z ↦ cutoffCoeff V (fun s ↦ Real.exp (-κ s)) z (ζ z)) :
    eLpNorm (fun z ↦ Real.exp (κ z.1) • x z) p stripMeasure ≤
      ENNReal.ofReal (1 + d) * eLpNorm ζ p stripMeasure := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((Real.continuous_exp.comp (hκ.continuous.comp continuous_fst)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)) ?_ p
  filter_upwards [hx] with z hz
  rw [Pi.smul_apply', Function.comp_apply, Function.comp_apply, hz]
  exact (norm_exp_smul_cutoffCoeff_exp_neg_le ((hκ.differentiable one_ne_zero) z.1) _).trans
    (by gcongr; exact hκ' _)

/-- **Invertible first-order operators are bounded below on exponentially weighted spaces.** Let
`G` be an essentially bounded coefficient field whose operator
`D : W^{1,p} = jetClosure p S → Lᵖ(ℝ × [0, 1], W)` is an isomorphism of Banach spaces. There are
`δ > 0` and `C` such that for every `C²` function `κ` bounded below with `|κ'| ≤ δ` and every
`ξ ∈ W^{1,p}`, `‖e^{κ(s)} ξ‖_{Lᵖ} ≤ C ‖e^{κ(s)} D ξ‖_{Lᵖ}`, where on the left `ξ` is the whole
jet `(ξ, ∂s ξ, ∂t ξ)`. Both sides are taken in `ℝ≥0∞` and may be infinite. -/
theorem exists_pos_forall_eLpNorm_exp_smul_le [CompleteSpace V]
    {G : ℝ × ℝ → V × V × V →L[ℝ] W} (hG : MemLp G ∞ stripMeasure)
    (hD : ((jetOperator p stripMeasure G).comp (jetClosure p S).subtypeL).IsInvertible) :
    ∃ δ > 0, ∃ C : ℝ≥0, ∀ ⦃κ : ℝ → ℝ⦄, ContDiff ℝ 2 κ → BddBelow (range κ) →
      (∀ s, |deriv κ s| ≤ δ) → ∀ x : jetClosure p S,
        eLpNorm (fun z ↦ Real.exp (κ z.1) • (x : Lp (V × V × V) p stripMeasure) z) p
            stripMeasure ≤
          C * eLpNorm (fun z ↦ Real.exp (κ z.1) •
            jetOperator p stripMeasure G (x : Lp (V × V × V) p stripMeasure) z) p stripMeasure := by
  set M := ‖((jetOperator p stripMeasure G).comp (jetClosure p S).subtypeL).inverse‖
  set K := lpNorm G ∞ stripMeasure
  have hM : 0 ≤ M := ContinuousLinearMap.opNorm_nonneg _
  have hK : 0 ≤ K := lpNorm_nonneg
  set δ : ℝ := 1 / (2 * (M + 1) * (K + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, Real.toNNReal ((1 + δ) * (2 * (M + 1))), fun κ hκ hκb hκ' x ↦ ?_⟩
  set f : ℝ × ℝ → W := fun z ↦
    Real.exp (κ z.1) • jetOperator p stripMeasure G (x : Lp (V × V × V) p stripMeasure) z
  rcases eq_or_ne (eLpNorm f p stripMeasure) ∞ with hf | hf
  · rw [hf, ENNReal.mul_top (ENNReal.coe_ne_zero.2 (Real.toNNReal_pos.2 (by positivity)).ne')]
    exact le_top
  have hfm : MemLp f p stripMeasure :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').2 hf.lt_top
  -- The conjugated operator differs from `D` by at most `δ K`, so it is invertible with inverse
  -- at most `2 M`.
  obtain ⟨hP, hPb⟩ := memLp_and_ae_norm_le hG (hκ.of_le one_le_two) hδ.le hκ'
  have hsmall : M * (δ * K) ≤ 1 / 2 := by
    have h : M * (δ * K) = M * K / (2 * (M + 1) * (K + 1)) := by simp only [δ]; ring
    rw [h, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hB, hBn⟩ := isInvertible_jetOperator_add_comp_subtypeL_and_norm_inverse_le hG hP hD
    (by positivity) hPb hsmall
  set B := (jetOperator p stripMeasure (G + fun z ↦ -deriv κ z.1 • (G z).comp (sSlot V))).comp
    (jetClosure p S).subtypeL
  -- `ζ` solves the conjugated equation, and `ξ = e^{-κ} ζ`.
  set ζ := B.inverse (hfm.toLp f)
  have hBζ : jetOperator p stripMeasure (G + fun z ↦ -deriv κ z.1 • (G z).comp (sSlot V))
      (ζ : Lp (V × V × V) p stripMeasure) = hfm.toLp f := by
    simpa [B] using hB.self_apply_inverse (hfm.toLp f)
  obtain ⟨m, hm⟩ := hκb
  have hx := coe_ae_eq_cutoffCoeff_exp_neg hG hD.injective hκ (fun s ↦ hm ⟨s, rfl⟩) hκ' hP
    (hBζ ▸ hfm.coeFn_toLp)
  have hζ : ‖ζ‖ ≤ 2 * (M + 1) * (eLpNorm f p stripMeasure).toReal := by
    calc ‖ζ‖ ≤ ‖B.inverse‖ * ‖hfm.toLp f‖ := B.inverse.le_opNorm _
      _ ≤ 2 * (M + 1) * ‖hfm.toLp f‖ := by gcongr; linarith
      _ = _ := by rw [Lp.norm_toLp]
  calc _ ≤ ENNReal.ofReal (1 + δ) * eLpNorm (ζ : Lp (V × V × V) p stripMeasure) p stripMeasure :=
        eLpNorm_exp_smul_le_of_ae_eq (hκ.of_le one_le_two) hκ' hx
    _ = ENNReal.ofReal ((1 + δ) * ‖ζ‖) := by
      rw [ENNReal.ofReal_mul (by positivity), ← Submodule.norm_coe ζ, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    _ ≤ ENNReal.ofReal ((1 + δ) * (2 * (M + 1)) * (eLpNorm f p stripMeasure).toReal) :=
        ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; gcongr)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hf,
        ENNReal.ofNNReal_toNNReal]

/-! ### Exponential decay away from the support of the data -/

/-- **Exponential decay for invertible first-order operators.** Let `G` be an essentially bounded
coefficient field whose operator `D : W^{1,p} = jetClosure p S → Lᵖ(ℝ × [0, 1], W)` is an
isomorphism of Banach spaces. There are `δ > 0` and `C` such that, whenever `D ξ` vanishes
for `|s - a| > r`, `‖e^{δ |s - a|} ξ‖_{Lᵖ} ≤ C e^{δ r} ‖D ξ‖_{Lᵖ}`, where on the left `ξ` is the
whole jet `(ξ, ∂s ξ, ∂t ξ)`. In particular the jet of `ξ` over `[b - 1, b + 1] × [0, 1]` has `Lᵖ`
norm at most `C e^{δ} e^{-δ (|b - a| - r)} ‖D ξ‖_{Lᵖ}`. -/
theorem exists_pos_forall_eLpNorm_exp_mul_abs_smul_le [CompleteSpace V]
    {G : ℝ × ℝ → V × V × V →L[ℝ] W} (hG : MemLp G ∞ stripMeasure)
    (hD : ((jetOperator p stripMeasure G).comp (jetClosure p S).subtypeL).IsInvertible) :
    ∃ δ > 0, ∃ C : ℝ≥0, ∀ (a r : ℝ) (x : jetClosure p S),
      (∀ᵐ z ∂stripMeasure,
        r < |z.1 - a| → jetOperator p stripMeasure G (x : Lp (V × V × V) p stripMeasure) z = 0) →
      eLpNorm (fun z ↦ Real.exp (δ * |z.1 - a|) • (x : Lp (V × V × V) p stripMeasure) z) p
          stripMeasure ≤
        C * ENNReal.ofReal (Real.exp (δ * r)) *
          eLpNorm (jetOperator p stripMeasure G (x : Lp (V × V × V) p stripMeasure)) p
            stripMeasure := by
  obtain ⟨δ, hδ, C, h⟩ := exists_pos_forall_eLpNorm_exp_smul_le hG hD
  refine ⟨δ, hδ, C * Real.toNNReal (Real.exp δ), fun a r x hx ↦ ?_⟩
  set κ : ℝ → ℝ := fun s ↦ δ * √(1 + (s - a) ^ 2)
  have hκ : ContDiff ℝ 2 κ :=
    contDiff_const.mul (Real.contDiff_sqrt_one_add_sq.comp (contDiff_id.sub contDiff_const))
  have hκ' (s : ℝ) : |deriv κ s| ≤ δ := by
    rw [deriv_comp_sub_const (f := fun t ↦ δ * √(1 + t ^ 2))]
    exact (Real.abs_deriv_mul_sqrt_one_add_sq_le δ (s - a)).trans_eq (abs_of_pos hδ)
  have hκb : BddBelow (range κ) := ⟨0, by rintro _ ⟨s, rfl⟩; positivity⟩
  -- `√(1 + u²)` lies between `|u|` and `|u| + 1`.
  have habs (u : ℝ) : |u| ≤ √(1 + u ^ 2) := Real.abs_le_sqrt (by linarith [sq_nonneg u])
  have hsq (u : ℝ) : √(1 + u ^ 2) ≤ |u| + 1 := by
    simpa [Real.norm_eq_abs, sq_abs, add_comm] using sqrt_one_add_norm_sq_le u
  have hcont : Continuous fun z : ℝ × ℝ ↦ Real.exp (κ z.1) :=
    Real.continuous_exp.comp (hκ.continuous.comp continuous_fst)
  -- The weight `e^{δ |s - a|}` is at most `e^{κ}`.
  have hle₁ : eLpNorm (fun z ↦ Real.exp (δ * |z.1 - a|) • (x : Lp (V × V × V) p stripMeasure) z)
      p stripMeasure ≤
        eLpNorm (fun z ↦ Real.exp (κ z.1) • (x : Lp (V × V × V) p stripMeasure) z) p
          stripMeasure := by
    refine eLpNorm_mono ((Real.continuous_exp.comp (continuous_const.mul
      ((continuous_fst.sub continuous_const).abs))).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable _)) fun z ↦ ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (habs _) hδ.le)) (norm_nonneg _)
  -- On the support of `D ξ`, `e^{κ} ≤ e^{δ (r + 1)}`.
  have hle₂ : eLpNorm (fun z ↦ Real.exp (κ z.1) •
      jetOperator p stripMeasure G (x : Lp (V × V × V) p stripMeasure) z) p stripMeasure ≤
        ENNReal.ofReal (Real.exp (δ * (r + 1))) *
          eLpNorm (jetOperator p stripMeasure G (x : Lp (V × V × V) p stripMeasure)) p
            stripMeasure := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) ?_ p
    filter_upwards [hx] with z hz
    rw [Pi.smul_apply', norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases lt_or_ge r |z.1 - a| with hr | hr
    · rw [hz hr, norm_zero, mul_zero, mul_zero]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      ((hsq _).trans (by linarith)) hδ.le)) (norm_nonneg _)
  calc _ ≤ _ := hle₁
    _ ≤ _ := h hκ hκb hκ' x
    _ ≤ C * (ENNReal.ofReal (Real.exp (δ * (r + 1))) *
          eLpNorm (jetOperator p stripMeasure G (x : Lp (V × V × V) p stripMeasure)) p
            stripMeasure) := by gcongr
    _ = _ := by
      rw [mul_add, mul_one, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]
      ring

end TauCeti.StripSobolev
