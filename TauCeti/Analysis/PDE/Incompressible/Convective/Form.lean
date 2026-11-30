/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
public import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Embedding
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The convective form on `H¹`

Let `E` be a real inner product space of dimension `d ∈ {2, 3, 4}` and `F` a real Hilbert space.
Write `H¹(E, F)` for the first-order Sobolev space `TauCeti.WeakDerivStep volume ⊤ 2 (id)` of
`F`-valued fields on `E`. Since `H¹ ⊆ L⁴`, the convective form of the Navier–Stokes equations,

`b(u, v, w) = ∫ ⟪(u · ∇) v, w⟫ = ∫ ⟪∇v(x) (u(x)), w(x)⟫`,

is a continuous trilinear form on `H¹(E, E) × H¹(E, F) × H¹(E, F)`. This file constructs it as
`TauCeti.convectiveForm`. With `C = TauCeti.ladyzhenskayaConst d`, which is `1` for `d = 2`,

`|b(u, v, w)| ≤ C² ‖u‖₂ ^ (1 - d / 4) ‖∇u‖₂ ^ (d / 4) ‖∇v‖₂ ‖w‖₂ ^ (1 - d / 4) ‖∇w‖₂ ^ (d / 4)`.

The exponents `(1 - d / 4, d / 4)` are `(1 / 2, 1 / 2)` in dimension two and `(1 / 4, 3 / 4)` in
dimension three. Here `‖∇u‖₂` is the `L²` norm of the pointwise operator norm of `∇u`. The operator
norm is at most the Hilbert–Schmidt norm, so the same bounds hold with the Hilbert–Schmidt norm.

For a divergence-free field `u` the form is antisymmetric in its last two arguments. This moves the
derivative onto the test field, so the functional `b(u, v, ·)` on `H¹(E, F)` has norm at most
`‖u‖₄ ‖v‖₄`. In particular

`‖b(u, u, ·)‖ ≤ C² ‖u‖₂ ^ (2 - d / 2) ‖∇u‖₂ ^ (d / 2)`,

that is, `‖u‖₂ ‖∇u‖₂` in dimension two and `C² ‖u‖₂ ^ (1 / 2) ‖∇u‖₂ ^ (3 / 2)` in dimension three.
Restricting the functional to a subspace of `H¹(E, E)`, such as the divergence-free fields, does
not increase its norm. For a time-dependent divergence-free field `u` in the energy class
`L^∞(L²) ∩ L²(H¹)`, the functional `b(u, u, ·)` lies in `L^{4/d}` in time. The exponent is `2` in
dimension two, and `4 / 3` in dimension three.

## Main declarations

* `TauCeti.convectiveForm`: the convective form on `H¹`, with its defining formula
  `TauCeti.convectiveForm_apply`.
* `TauCeti.norm_convectiveForm_apply_le`, `TauCeti.norm_convectiveForm_apply_le_mul_rpow`: the
  bounds on `b(u, v, w)` by `‖u‖₄ ‖∇v‖₂ ‖w‖₄` and by the `L²` norms.
* `TauCeti.convectiveForm_apply_eq_neg_of_isSolenoidalOn`,
  `TauCeti.convectiveForm_apply_self_of_isSolenoidalOn`: `b(u, v, w) = -b(u, w, v)` and
  `b(u, v, v) = 0` for a divergence-free field `u`.
* `TauCeti.norm_convectiveForm_le_of_isSolenoidalOn`,
  `TauCeti.norm_convectiveForm_self_le_of_isSolenoidalOn`: the bounds on the functionals
  `b(u, v, ·)` and `b(u, u, ·)` for a divergence-free field `u`.
* `TauCeti.eLpNorm_convectiveForm_comp_le`, `TauCeti.memLp_convectiveForm_comp`: integrability in
  time of `b(u(t), v(t), ·)`.

## References

* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, Chapter II, §1 and
  Chapter III, §3.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

/-- The exponent `s` with `1 / s = 1 / 4 + 1 / 2` is conjugate to `4`. -/
private theorem holderConjugate_inv_four_add_inv_two :
    ENNReal.HolderConjugate (4⁻¹ + 2⁻¹)⁻¹ 4 :=
  ⟨by rw [inv_inv, inv_one, add_right_comm, ENNReal.inv_four_add_inv_four,
    ENNReal.inv_two_add_inv_two]⟩

/-- The weak derivative of a field in `H¹(E, F)`, as a class for the volume measure instead of its
restriction to `⊤`. -/
private def weakFDerivVolumeL :
    WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E)))) →L[ℝ]
      Lp (E →L[ℝ] F) 2 (volume : Measure E) :=
  (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume)).toLinearIsometry
    |>.toContinuousLinearMap.comp (WeakDerivStep.weakFDerivL _)

/-- Passing from the restriction to `⊤` to the volume measure does not change the
representative. -/
private theorem weakFDerivVolumeL_apply_apply (v : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) (x : E) :
    weakFDerivVolumeL v x = WeakDerivStep.weakFDeriv _ v x := by
  rw [← WeakDerivStep.weakFDerivL_apply]
  exact coeFn_castLpₗᵢ (𝕜 := ℝ) _ _ x

variable (F) in
/-- **The convective form** `b(u, v, w) = ∫ ⟪(u · ∇) v, w⟫ = ∫ ⟪∇v(x) (u(x)), w(x)⟫` on
`H¹(E, E) × H¹(E, F) × H¹(E, F)`, as a continuous trilinear form, in dimension `d ∈ {2, 3, 4}`. -/
def convectiveForm (hd : finrank ℝ E ∈ Icc 2 4) :
    WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))) →L[ℝ]
    WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E)))) →L[ℝ]
    StrongDual ℝ (WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :=
  letI s : ℝ≥0∞ := (4⁻¹ + 2⁻¹)⁻¹
  haveI : ENNReal.HolderTriple 4 2 s := ENNReal.HolderTriple.of 4 2
  haveI : s.HolderConjugate 4 := holderConjugate_inv_four_add_inv_two
  haveI : Fact (1 ≤ s) := ⟨ENNReal.HolderConjugate.one_le s 4⟩
  (compL ℝ _ _ _ (((innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).lpPairing volume s 4).flip.comp
      (WeakDerivStep.toLpFourL hd)).flip).comp
    (((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).flip.holderL volume 4 2 s).bilinearComp
      (WeakDerivStep.toLpFourL hd) weakFDerivVolumeL)

variable (hd : finrank ℝ E ∈ Icc 2 4)
  (u : WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))))
  (v w : WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E)))))

/-- The defining formula `b(u, v, w) = ∫ ⟪(u · ∇) v, w⟫` of the convective form. -/
theorem convectiveForm_apply :
    convectiveForm F hd u v w =
      ∫ x, ⟪WeakDerivStep.weakFDeriv _ v x (WeakDerivStep.prev _ u x),
        WeakDerivStep.prev _ w x⟫_ℝ := by
  let s : ℝ≥0∞ := (4⁻¹ + 2⁻¹)⁻¹
  have : ENNReal.HolderTriple 4 2 s := ENNReal.HolderTriple.of 4 2
  have : s.HolderConjugate 4 := holderConjugate_inv_four_add_inv_two
  have : Fact (1 ≤ s) := ⟨ENNReal.HolderConjugate.one_le s 4⟩
  -- This unfolds the compositions in the definition. Rewriting with their `_apply` lemmas times
  -- out on the nested operator spaces.
  have h : convectiveForm F hd u v w = (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).lpPairing volume s 4
      ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).flip.holder s (WeakDerivStep.toLpFourL hd u)
        (weakFDerivVolumeL v)) (WeakDerivStep.toLpFourL hd w) := rfl
  rw [h, lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_holder (r := s) (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).flip
      (WeakDerivStep.toLpFourL hd u) (weakFDerivVolumeL v),
    WeakDerivStep.coeFn_toLpFourL hd u, WeakDerivStep.coeFn_toLpFourL hd w] with x hx hu hw
  rw [hx, hu, hw, weakFDerivVolumeL_apply_apply, flip_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply]

/-- **Hölder's inequality for the convective form**: `|b(u, v, w)| ≤ ‖u‖₄ ‖∇v‖₂ ‖w‖₄`. -/
theorem norm_convectiveForm_apply_le :
    ‖convectiveForm F hd u v w‖ ≤ ‖WeakDerivStep.toLpFourL hd u‖ *
      (‖WeakDerivStep.weakFDeriv _ v‖ * ‖WeakDerivStep.toLpFourL hd w‖) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by rw [ENNReal.inv_four_add_inv_four]⟩
  have hu := Lp.memLp (WeakDerivStep.toLpFourL hd u)
  have hV := Lp.memLp_of_restrict_coe_opens_top (WeakDerivStep.weakFDeriv _ v)
  have hw := Lp.memLp (WeakDerivStep.toLpFourL hd w)
  rw [convectiveForm_apply]
  calc _ ≤ ∫ x, ‖WeakDerivStep.toLpFourL hd u x‖ *
        (‖WeakDerivStep.weakFDeriv _ v x‖ * ‖WeakDerivStep.toLpFourL hd w x‖) := by
        refine norm_integral_le_of_norm_le
          (hu.integrable_norm_mul_norm_mul_norm (r := 2) (s := 2) hV hw) ?_
        filter_upwards [WeakDerivStep.coeFn_toLpFourL hd u,
          WeakDerivStep.coeFn_toLpFourL hd w] with x hux hwx
        rw [hux, hwx, ← mul_assoc, mul_comm ‖_‖ ‖_‖]
        exact (norm_inner_le_norm _ _).trans (by gcongr; exact le_opNorm _ _)
    _ ≤ _ := by
        rw [Lp.norm_def, Lp.norm_def (WeakDerivStep.weakFDeriv _ v), Lp.norm_def,
          eLpNorm_restrict_coe_opens_top]
        exact integral_norm_mul_norm_mul_norm_le (s := 2) hu hV hw

/-- **The bound on the convective form** in dimension `d ∈ {2, 3, 4}`:
`|b(u, v, w)| ≤ C² ‖u‖₂ ^ (1 - d / 4) ‖∇u‖₂ ^ (d / 4) ‖∇v‖₂ ‖w‖₂ ^ (1 - d / 4) ‖∇w‖₂ ^ (d / 4)`
with `C = TauCeti.ladyzhenskayaConst d`. For `d = 2` the constant is `1` and all the exponents
other than that of `‖∇v‖₂` are `1 / 2`. For `d = 3` they are `1 / 4` and `3 / 4`. -/
theorem norm_convectiveForm_apply_le_mul_rpow :
    ‖convectiveForm F hd u v w‖ ≤ ladyzhenskayaConst (finrank ℝ E) ^ 2 *
      (‖WeakDerivStep.prev _ u‖ ^ (1 - finrank ℝ E / 4 : ℝ) *
        ‖WeakDerivStep.weakFDeriv _ u‖ ^ (finrank ℝ E / 4 : ℝ)) *
      ‖WeakDerivStep.weakFDeriv _ v‖ *
      (‖WeakDerivStep.prev _ w‖ ^ (1 - finrank ℝ E / 4 : ℝ) *
        ‖WeakDerivStep.weakFDeriv _ w‖ ^ (finrank ℝ E / 4 : ℝ)) := by
  refine (norm_convectiveForm_apply_le hd u v w).trans ?_
  grw [WeakDerivStep.norm_toLpFourL_apply_le hd u, WeakDerivStep.norm_toLpFourL_apply_le hd w]
  exact le_of_eq (by ring)

/-! ### Divergence-free fields -/

variable {u}

/-- **Antisymmetry of the convective form**: `b(u, v, w) = -b(u, w, v)` for a divergence-free
field `u`. -/
theorem convectiveForm_apply_eq_neg_of_isSolenoidalOn
    (hu : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ u)) :
    convectiveForm F hd u v w = -convectiveForm F hd u w v := by
  have h := hu.integral_inner_apply_eq_neg_integral_inner_apply
    (WeakDerivStep.hasWeakFDerivOn_base_prev _ v) (WeakDerivStep.hasWeakFDerivOn_base_prev _ w)
    (WeakDerivStep.memLp_prev_four hd u) (Lp.memLp_of_restrict_coe_opens_top _)
    (WeakDerivStep.memLp_prev_four hd v) (WeakDerivStep.memLp_prev_four hd w)
    (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top _)
  rw [convectiveForm_apply, convectiveForm_apply]
  simpa only [real_inner_comm, ContinuousLinearMap.id_apply] using h

/-- **The convective form vanishes on a diagonal**: `b(u, v, v) = 0` for a divergence-free
field `u`. -/
theorem convectiveForm_apply_self_of_isSolenoidalOn
    (hu : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ u)) :
    convectiveForm F hd u v v = 0 :=
  self_eq_neg.1 (convectiveForm_apply_eq_neg_of_isSolenoidalOn hd v v hu)

/-- **The convective term in the dual of `H¹`**: for a divergence-free field `u`, the functional
`b(u, v, ·)` has norm at most `‖u‖₄ ‖v‖₄`. -/
theorem norm_convectiveForm_le_of_isSolenoidalOn
    (hu : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ u)) :
    ‖convectiveForm F hd u v‖ ≤
      ‖WeakDerivStep.toLpFourL hd u‖ * ‖WeakDerivStep.toLpFourL hd v‖ := by
  refine opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [convectiveForm_apply_eq_neg_of_isSolenoidalOn hd v w hu, norm_neg]
  refine (norm_convectiveForm_apply_le hd u w v).trans ?_
  grw [WeakDerivStep.norm_weakFDeriv_le _ w]
  exact le_of_eq (by ring)

/-- **The quadratic convective term in the dual of `H¹`**, in dimension `d ∈ {2, 3, 4}`: for a
divergence-free field `u`, `‖b(u, u, ·)‖ ≤ C² ‖u‖₂ ^ (2 - d / 2) ‖∇u‖₂ ^ (d / 2)` with
`C = TauCeti.ladyzhenskayaConst d`. The bound is `‖u‖₂ ‖∇u‖₂` for `d = 2` and
`C² ‖u‖₂ ^ (1 / 2) ‖∇u‖₂ ^ (3 / 2)` for `d = 3`. -/
theorem norm_convectiveForm_self_le_of_isSolenoidalOn
    (hu : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ u)) :
    ‖convectiveForm E hd u u‖ ≤ ladyzhenskayaConst (finrank ℝ E) ^ 2 *
      ‖WeakDerivStep.prev _ u‖ ^ (2 - finrank ℝ E / 2 : ℝ) *
      ‖WeakDerivStep.weakFDeriv _ u‖ ^ (finrank ℝ E / 2 : ℝ) := by
  have hsq {x : ℝ} (hx : 0 ≤ x) (e : ℝ) : (x ^ e) ^ 2 = x ^ (2 * e) := by
    rw [mul_comm, Real.rpow_mul hx, Real.rpow_two]
  refine (norm_convectiveForm_le_of_isSolenoidalOn hd u hu).trans ?_
  rw [← sq]
  grw [WeakDerivStep.norm_toLpFourL_apply_le hd u]
  rw [mul_pow, mul_pow, hsq (norm_nonneg _), hsq (norm_nonneg _)]
  exact le_of_eq (by ring_nf)

/-! ### Time-dependent fields -/

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {u : α → WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
  {v : α → WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))}

/-- **Hölder's inequality in time for a trilinear form** `B`. Let `1/p + 1/q = 1/r`. If
`‖B(x(t), y(t), ·)‖ ≤ ‖a(t)‖ ‖c(t)‖` almost everywhere, then `‖B(x, y, ·)‖_r ≤ ‖a‖_p ‖c‖_q`.

This step is proved for abstract spaces and then applied to `TauCeti.convectiveForm`. On the dual
of the Sobolev space itself, identifying the operator-norm topology with the topology that instance
search finds times out. -/
private theorem eLpNorm_trilinear_comp_le {X Y Z A C : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup A] [NormedAddCommGroup C] {p q r : ℝ≥0∞}
    [p.HolderTriple q r] (B : X →L[ℝ] Y →L[ℝ] StrongDual ℝ Z) {x : α → X} {y : α → Y}
    {a : α → A} {c : α → C} (hx : AEStronglyMeasurable x ν) (hy : AEStronglyMeasurable y ν)
    (ha : AEStronglyMeasurable a ν) (hc : AEStronglyMeasurable c ν)
    (h : ∀ᵐ t ∂ν, ‖B (x t) (y t)‖ ≤ ‖a t‖ * ‖c t‖) :
    eLpNorm (fun t ↦ B (x t) (y t)) r ν ≤ eLpNorm a p ν * eLpNorm c q ν := by
  refine (eLpNorm_mono_ae_real (B.aestronglyMeasurable_comp₂ hx hy) h).trans ?_
  have hac := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r) ha.norm hc.norm
  rwa [eLpNorm_norm _ ha, eLpNorm_norm _ hc] at hac

/-- **The convective term in time**: for families `u(t)` and `v(t)` in `H¹`, with `u(t)`
divergence-free for almost every `t`,
`‖b(u, v, ·)‖_{L^{4/d}((H¹)*)} ≤ ‖u‖_{L^{8/d}(L⁴)} ‖v‖_{L^{8/d}(L⁴)}`. The theorem
`TauCeti.WeakDerivStep.eLpNorm_toLpFourL_comp_le` bounds the two factors by the energy norms. -/
theorem eLpNorm_convectiveForm_comp_le (hu : AEStronglyMeasurable u ν)
    (hv : AEStronglyMeasurable v ν)
    (hdiv : ∀ᵐ t ∂ν, IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ (u t))) :
    eLpNorm (fun t ↦ convectiveForm F hd (u t) (v t)) (4 / finrank ℝ E) ν ≤
      eLpNorm (fun t ↦ WeakDerivStep.toLpFourL hd (u t)) (8 / finrank ℝ E) ν *
        eLpNorm (fun t ↦ WeakDerivStep.toLpFourL hd (v t)) (8 / finrank ℝ E) ν := by
  have : ENNReal.HolderTriple (8 / finrank ℝ E) (8 / finrank ℝ E) (4 / finrank ℝ E) := ⟨by
    simp only [ENNReal.inv_div (.inl (ENNReal.natCast_ne_top _)) (.inr (OfNat.ofNat_ne_zero _))]
    rw [← two_mul, ← mul_div_assoc, (by norm_num : (8 : ℝ≥0∞) = 2 * 4),
      ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]⟩
  exact eLpNorm_trilinear_comp_le (convectiveForm F hd) hu hv
    ((WeakDerivStep.toLpFourL hd).continuous.comp_aestronglyMeasurable hu)
    ((WeakDerivStep.toLpFourL hd).continuous.comp_aestronglyMeasurable hv)
    (hdiv.mono fun t ht ↦ norm_convectiveForm_le_of_isSolenoidalOn hd (v t) ht)

/-- **The convective term of a field in the energy class** in dimension `d ∈ {2, 3, 4}`: if `u(t)`
and `v(t)` are families in `H¹` that lie in `L^∞(L²)`, with gradients in `L²(L²)`, and `u(t)` is
divergence-free for almost every `t`, then `b(u, v, ·)` lies in `L^{4/d}((H¹)*)`. The exponent is
`2` for `d = 2` and `4 / 3` for `d = 3`. -/
theorem memLp_convectiveForm_comp (hu : AEStronglyMeasurable u ν) (hv : AEStronglyMeasurable v ν)
    (hdiv : ∀ᵐ t ∂ν, IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ (u t)))
    (hu2 : MemLp (fun t ↦ WeakDerivStep.prev _ (u t)) ∞ ν)
    (hU : MemLp (fun t ↦ WeakDerivStep.weakFDeriv _ (u t)) 2 ν)
    (hv2 : MemLp (fun t ↦ WeakDerivStep.prev _ (v t)) ∞ ν)
    (hV : MemLp (fun t ↦ WeakDerivStep.weakFDeriv _ (v t)) 2 ν) :
    MemLp (fun t ↦ convectiveForm F hd (u t) (v t)) (4 / finrank ℝ E) ν :=
  memLp_iff.2 ((eLpNorm_convectiveForm_comp_le hd hu hv hdiv).trans_lt (ENNReal.mul_lt_top
    (WeakDerivStep.memLp_toLpFourL_comp hd hu hu2 hU).eLpNorm_lt_top
    (WeakDerivStep.memLp_toLpFourL_comp hd hv hv2 hV).eLpNorm_lt_top))

end TauCeti
