/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
public import TauCeti.Analysis.PDE.Incompressible.Sobolev
public import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Embedding
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Restrict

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

Restricted to the divergence-free space `H¹_σ(E)`, the form gives the convective term of the
Navier–Stokes equations in the Gelfand triple `H¹_σ(E) ↪ L²_σ(E) ↪ (H¹_σ(E))*`: the bilinear map
`B(u, v) = ℙ (u · ∇) v` from `H¹_σ(E) × H¹_σ(E)` to `(H¹_σ(E))*`, which sends `w` to `b(u, v, w)`.

## Main declarations

* `TauCeti.convectiveForm`: the convective form on `H¹`, with its defining formula
  `TauCeti.convectiveForm_apply`.
* `TauCeti.norm_convectiveForm_apply_le`, `TauCeti.norm_convectiveForm_apply_le_mul_rpow`: the
  bounds on `b(u, v, w)` by `‖u‖₄ ‖∇v‖₂ ‖w‖₄` and by the `L²` norms.
* `TauCeti.convectiveForm_apply_eq_neg_of_isSolenoidalOn`,
  `TauCeti.convectiveForm_apply_self_eq_zero_of_isSolenoidalOn`: `b(u, v, w) = -b(u, w, v)`
  and `b(u, v, v) = 0` for a divergence-free field `u`.
* `TauCeti.norm_convectiveForm_le_of_isSolenoidalOn`,
  `TauCeti.norm_convectiveForm_self_le_of_isSolenoidalOn`: the bounds on the functionals
  `b(u, v, ·)` and `b(u, u, ·)` for a divergence-free field `u`.
* `TauCeti.SolenoidalW1p.convectiveForm_eq_integral`: `b(v, φ, v) = ∫ ⟪v, (v · ∇) φ⟫` for fields
  `v` and `φ` of `H¹_σ(E)` with `φ` a test field.
* `TauCeti.eLpNorm_convectiveForm_comp_le`, `TauCeti.memLp_convectiveForm_comp`: integrability in
  time of `b(u(t), v(t), ·)`.
* `TauCeti.SolenoidalW1p.convectiveFormL`: the convective term `B(u, v) = ℙ (u · ∇) v` from
  `H¹_σ(E) × H¹_σ(E)` to `(H¹_σ(E))*`, with the cancellation `B(u, v) v = 0`
  (`TauCeti.SolenoidalW1p.convectiveFormL_apply_apply_self`), the bounds
  `|B(u, v) w| ≤ C² ‖u‖₂ ^ (1 - d / 4) ‖∇u‖₂ ^ (d / 4) ‖∇v‖₂ ‖w‖₂ ^ (1 - d / 4) ‖∇w‖₂ ^ (d / 4)`
  (`TauCeti.SolenoidalW1p.norm_convectiveFormL_apply_apply_apply_le`, with the planar case
  `|B(u, v) w| ≤ √(‖u‖₂ ‖∇u‖₂) ‖∇v‖₂ √(‖w‖₂ ‖∇w‖₂)` in
  `TauCeti.SolenoidalW1p.norm_convectiveFormL_apply_apply_apply_le_of_finrank_eq_two`) and
  `‖B(u, u)‖ ≤ C² ‖u‖₂ ^ (2 - d / 2) ‖∇u‖₂ ^ (d / 2)`
  (`TauCeti.SolenoidalW1p.norm_convectiveFormL_apply_self_le`), and integrability in time
  (`TauCeti.SolenoidalW1p.memLp_convectiveFormL_comp`).
* `TauCeti.SolenoidalW1p.norm_convectiveFormL_apply_apply_le`: the bound `‖B(u, v)‖ ≤ ‖u‖₄ ‖v‖₄`
  in `(H¹_σ)*`.
* `TauCeti.SolenoidalW1p.norm_convectiveFormL_apply_self_le_of_finrank_eq_two`,
  `TauCeti.SolenoidalW1p.norm_convectiveFormL_apply_self_le_of_finrank_eq_three`: the bounds on
  `B(u, u)` in dimensions two and three.
* `TauCeti.SolenoidalW1p.eLpNorm_convectiveFormL_comp_le`: the bound on `B(u, v)` in `L^{4/d}` in
  time, for families `u(t)` and `v(t)`.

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
  (compL ℝ _ _ _ (((innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).lpPairing volume (4⁻¹ + 2⁻¹)⁻¹ 4).flip.comp
      (WeakDerivStep.toLpFourL hd)).flip).comp
    (((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).flip.holderL volume 4 2 (4⁻¹ + 2⁻¹)⁻¹).bilinearComp
      (WeakDerivStep.toLpFourL hd)
      (WeakDerivStep.topWeakFDerivL (ContinuousLinearMap.id ℝ
        (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))))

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
  -- This unfolds the compositions in the definition. Rewriting with their `_apply` lemmas times
  -- out on the nested operator spaces.
  have h : convectiveForm F hd u v w =
      (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).lpPairing volume (4⁻¹ + 2⁻¹)⁻¹ 4
      ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).flip.holder (4⁻¹ + 2⁻¹)⁻¹
        (WeakDerivStep.toLpFourL hd u) (WeakDerivStep.topWeakFDerivL _ v))
        (WeakDerivStep.toLpFourL hd w) := rfl
  rw [h, lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_holder (r := (4⁻¹ + 2⁻¹)⁻¹) (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).flip
      (WeakDerivStep.toLpFourL hd u) (WeakDerivStep.topWeakFDerivL _ v),
    WeakDerivStep.coeFn_toLpFourL hd u, WeakDerivStep.coeFn_toLpFourL hd w] with x hx hu hw
  rw [hx, hu, hw, WeakDerivStep.coeFn_topWeakFDerivL, flip_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply]

/-- **Hölder's inequality for the convective form**: `|b(u, v, w)| ≤ ‖u‖₄ ‖∇v‖₂ ‖w‖₄`. -/
theorem norm_convectiveForm_apply_le :
    ‖convectiveForm F hd u v w‖ ≤ ‖WeakDerivStep.toLpFourL hd u‖ *
      (‖WeakDerivStep.weakFDeriv _ v‖ * ‖WeakDerivStep.toLpFourL hd w‖) := by
  have hu := Lp.memLp (WeakDerivStep.toLpFourL hd u)
  have hV := Lp.memLp_of_restrict_coe_opens_top (WeakDerivStep.weakFDeriv _ v)
  have hw := Lp.memLp (WeakDerivStep.toLpFourL hd w)
  have h : ∫ x, ⟪WeakDerivStep.weakFDeriv _ v x (WeakDerivStep.prev _ u x),
      WeakDerivStep.prev _ w x⟫_ℝ = ∫ x, ⟪WeakDerivStep.weakFDeriv _ v x
        (WeakDerivStep.toLpFourL hd u x), WeakDerivStep.toLpFourL hd w x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [WeakDerivStep.coeFn_toLpFourL hd u,
      WeakDerivStep.coeFn_toLpFourL hd w] with x hux hwx
    rw [hux, hwx]
  rw [convectiveForm_apply, h, Lp.norm_def, Lp.norm_def (WeakDerivStep.weakFDeriv _ v),
    Lp.norm_def, eLpNorm_restrict_coe_opens_top]
  exact (norm_integral_inner_apply_le_of_holderTriple hu hV hw).trans_eq (by ring)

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
theorem convectiveForm_apply_self_eq_zero_of_isSolenoidalOn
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

/-! ### Solenoidal fields against test fields -/

open scoped Distributions in
/-- Against an element `φ'` of `H¹_σ(E)` whose weak derivative is the class of the derivative of a
test field `φ`, the convective form `b(v, φ', v)` is `∫ ⟪v, (v · ∇) φ⟫`. -/
theorem SolenoidalW1p.convectiveForm_eq_integral {φ : 𝓓((⊤ : Opens E), E)}
    {φ' : SolenoidalW1p E 2 (volume : Measure E)}
    (h : weakFDerivL E 2 volume φ' =
      TestFunction.ambientToLp ℝ 2 volume (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))
    (v : SolenoidalW1p E 2 (volume : Measure E)) :
    convectiveForm E hd (subtypeₗᵢ E 2 volume v) (subtypeₗᵢ E 2 volume φ')
        (subtypeₗᵢ E 2 volume v) =
      ∫ x, ⟪(toLpL E 2 volume v : Lp E 2 (volume : Measure E)) x,
        fderiv ℝ (φ : E → E) x ((toLpL E 2 volume v : Lp E 2 (volume : Measure E)) x)⟫_ℝ := by
  rw [convectiveForm_apply, coeFn_weakFDeriv_subtypeₗᵢ, coeFn_prev_subtypeₗᵢ, h]
  refine integral_congr_ae ?_
  filter_upwards [TestFunction.coeFn_ambientToLp_fderivCLM (p := 2) (ν := volume) (k := ⊤) le_top
    φ] with x hx
  rw [hx, real_inner_comm]

/-! ### Time-dependent fields -/

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {u : α → WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
  {v : α → WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))}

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
    rw [ENNReal.inv_eight_div_natCast, ENNReal.inv_four_div_natCast, ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]⟩
  -- Instance search for the normed structure of this dual space times out, so it is given here.
  let _ : NormedAddCommGroup (StrongDual ℝ (WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E)))))) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (StrongDual ℝ (WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E)))))) :=
    ContinuousLinearMap.toNormedSpace
  have hm : AEStronglyMeasurable (fun t ↦ convectiveForm F hd (u t) (v t)) ν :=
    ContinuousLinearMap.aestronglyMeasurable_comp₂ (𝕜 := ℝ) (convectiveForm F hd) hu hv
  rw [← one_mul (eLpNorm _ (8 / _) ν)]
  refine hm.eLpNorm_le_mul_eLpNorm_mul_eLpNorm_of_ae_eNorm_le (hdiv.mono fun t ht ↦ ?_)
  rw [one_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_convectiveForm_le_of_isSolenoidalOn hd (v t) ht)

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
  (memLp_iff_eLpNorm_of_ne_zero (ENNReal.div_pos (by norm_num) (ENNReal.natCast_ne_top _)).ne').2
    ((eLpNorm_convectiveForm_comp_le hd hu hv hdiv).trans_lt (ENNReal.mul_lt_top
      (WeakDerivStep.memLp_toLpFourL_comp hd hu hu2 hU).eLpNorm_lt_top
      (WeakDerivStep.memLp_toLpFourL_comp hd hv hv2 hV).eLpNorm_lt_top))

/-! ### The convective term on `H¹_σ` -/

namespace SolenoidalW1p

/-- **The convective term on `H¹_σ(E)`**, in dimension `d ∈ {2, 3, 4}`: the bilinear map
`B(u, v) = ℙ (u · ∇) v` from `H¹_σ(E) × H¹_σ(E)` to the dual of `H¹_σ(E)`, which sends `w` to the
convective form `b(u, v, w) = ∫ ⟪(u · ∇) v, w⟫`
(`TauCeti.SolenoidalW1p.convectiveFormL_apply_apply_apply`). It is the restriction of
`TauCeti.convectiveForm` to divergence-free fields. -/
def convectiveFormL :
    SolenoidalW1p E 2 (volume : Measure E) →L[ℝ] SolenoidalW1p E 2 (volume : Measure E) →L[ℝ]
      StrongDual ℝ (SolenoidalW1p E 2 (volume : Measure E)) :=
  (compL ℝ _ _ _ (precomp ℝ (subtypeₗᵢ E 2 volume).toContinuousLinearMap)).comp
    ((TauCeti.convectiveForm E hd).bilinearComp (subtypeₗᵢ E 2 volume).toContinuousLinearMap
      (subtypeₗᵢ E 2 volume).toContinuousLinearMap)

variable (u v w : SolenoidalW1p E 2 (volume : Measure E))

/-- The functional `B(u, v)` on `H¹_σ(E)` is the convective form `b(u, v, ·)` on `H¹(E, E)`,
restricted to divergence-free fields. -/
theorem convectiveFormL_apply_apply :
    convectiveFormL hd u v = (TauCeti.convectiveForm E hd (subtypeₗᵢ E 2 volume u)
      (subtypeₗᵢ E 2 volume v)).comp (subtypeₗᵢ E 2 volume).toContinuousLinearMap :=
  (rfl)

/-- The defining formula `B(u, v) w = ∫ ⟪(u · ∇) v, w⟫` of the convective term on `H¹_σ(E)`. -/
theorem convectiveFormL_apply_apply_apply :
    convectiveFormL hd u v w = ∫ x, ⟪weakFDerivL E 2 volume v x
      ((toLpL E 2 volume u : Lp E 2 volume) x), (toLpL E 2 volume w : Lp E 2 volume) x⟫_ℝ := by
  rw [convectiveFormL_apply_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, convectiveForm_apply]
  simp only [weakFDerivL_apply, coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL,
    WeakDerivStep.coeFn_topWeakFDerivL, ContinuousLinearMap.id_apply]

/-- Restricting a functional to `H¹_σ(E)` does not increase its norm: `B(u, v)` has norm at most
that of the functional `b(u, v, ·)` on `H¹(E, E)`. -/
theorem norm_convectiveFormL_apply_apply_le_norm :
    ‖convectiveFormL hd u v‖ ≤
      ‖TauCeti.convectiveForm E hd (subtypeₗᵢ E 2 volume u) (subtypeₗᵢ E 2 volume v)‖ := by
  rw [convectiveFormL_apply_apply]
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (opNorm_nonneg _)
    (subtypeₗᵢ E 2 volume).norm_toContinuousLinearMap_le)

/-- **Antisymmetry of the convective term**: `B(u, v) w = -B(u, w) v`. -/
theorem convectiveFormL_apply_apply_eq_neg :
    convectiveFormL hd u v w = -convectiveFormL hd u w v :=
  convectiveForm_apply_eq_neg_of_isSolenoidalOn hd _ _
    (mem_solenoidalW1pSubmodule_iff_isSolenoidalOn.1 u.subtypeₗᵢ_mem)

/-- **Cancellation of the convective term**: `B(u, v) v = ∫ ⟪(u · ∇) v, v⟫ = 0`. -/
@[simp]
theorem convectiveFormL_apply_apply_self : convectiveFormL hd u v v = 0 :=
  convectiveForm_apply_self_eq_zero_of_isSolenoidalOn hd _
    (mem_solenoidalW1pSubmodule_iff_isSolenoidalOn.1 u.subtypeₗᵢ_mem)

/-- **The bound on the convective term on `H¹_σ`**, in dimension `d ∈ {2, 3, 4}`:
`|B(u, v) w| ≤ C² ‖u‖₂ ^ (1 - d / 4) ‖∇u‖₂ ^ (d / 4) ‖∇v‖₂ ‖w‖₂ ^ (1 - d / 4) ‖∇w‖₂ ^ (d / 4)`
with `C = TauCeti.ladyzhenskayaConst d`, which is `1` for `d = 2`. Here `‖∇u‖₂` is the `L²` norm
of the pointwise operator norm of `∇u`, which is at most its Hilbert–Schmidt norm. -/
theorem norm_convectiveFormL_apply_apply_apply_le :
    ‖convectiveFormL hd u v w‖ ≤ ladyzhenskayaConst (finrank ℝ E) ^ 2 *
      (‖toLpL E 2 volume u‖ ^ (1 - finrank ℝ E / 4 : ℝ) *
        ‖weakFDerivL E 2 volume u‖ ^ (finrank ℝ E / 4 : ℝ)) *
      ‖weakFDerivL E 2 volume v‖ *
      (‖toLpL E 2 volume w‖ ^ (1 - finrank ℝ E / 4 : ℝ) *
        ‖weakFDerivL E 2 volume w‖ ^ (finrank ℝ E / 4 : ℝ)) := by
  simp only [← Submodule.norm_coe, coe_toLpL_apply, WeakDerivStep.norm_topBaseL, weakFDerivL_apply,
    WeakDerivStep.norm_topWeakFDerivL, convectiveFormL_apply_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  exact norm_convectiveForm_apply_le_mul_rpow hd _ _ _

/-- **The bound on the convective term on `H¹_σ` in the plane**: in dimension two,
`|B(u, v) w| ≤ √(‖u‖₂ ‖∇u‖₂) ‖∇v‖₂ √(‖w‖₂ ‖∇w‖₂)`, the case `d = 2` of
`TauCeti.SolenoidalW1p.norm_convectiveFormL_apply_apply_apply_le`, where the Ladyzhenskaya constant
is `1`. In particular `|B(u, v) u| ≤ ‖u‖₂ ‖∇u‖₂ ‖∇v‖₂`. -/
theorem norm_convectiveFormL_apply_apply_apply_le_of_finrank_eq_two (h2 : finrank ℝ E = 2) :
    ‖convectiveFormL hd u v w‖ ≤ √(‖toLpL E 2 volume u‖ * ‖weakFDerivL E 2 volume u‖) *
      ‖weakFDerivL E 2 volume v‖ * √(‖toLpL E 2 volume w‖ * ‖weakFDerivL E 2 volume w‖) := by
  have h := norm_convectiveFormL_apply_apply_apply_le hd u v w
  have e₁ : (1 - finrank ℝ E / 4 : ℝ) = 1 / 2 := by rw [h2]; norm_num
  have e₂ : (finrank ℝ E / 4 : ℝ) = 1 / 2 := by rw [h2]; norm_num
  have e₃ : ladyzhenskayaConst (finrank ℝ E) = 1 := by rw [h2, ladyzhenskayaConst_two]
  rw [e₁, e₂, e₃, NNReal.coe_one, one_pow, one_mul, ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at h
  simpa only [Real.sqrt_eq_rpow] using h

/-- **The bound on the convective term in `(H¹_σ)*`**, in dimension `d ∈ {2, 3, 4}`:
`‖B(u, u)‖ ≤ C² ‖u‖₂ ^ (2 - d / 2) ‖∇u‖₂ ^ (d / 2)` with `C = TauCeti.ladyzhenskayaConst d`. The
bound is `‖u‖₂ ‖∇u‖₂` for `d = 2` and `C² ‖u‖₂ ^ (1 / 2) ‖∇u‖₂ ^ (3 / 2)` for `d = 3`. -/
theorem norm_convectiveFormL_apply_self_le :
    ‖convectiveFormL hd u u‖ ≤ ladyzhenskayaConst (finrank ℝ E) ^ 2 *
      ‖toLpL E 2 volume u‖ ^ (2 - finrank ℝ E / 2 : ℝ) *
      ‖weakFDerivL E 2 volume u‖ ^ (finrank ℝ E / 2 : ℝ) := by
  have h := norm_convectiveForm_self_le_of_isSolenoidalOn hd
    (mem_solenoidalW1pSubmodule_iff_isSolenoidalOn.1 u.subtypeₗᵢ_mem)
  rw [← Submodule.norm_coe, coe_toLpL_apply, WeakDerivStep.norm_topBaseL, weakFDerivL_apply,
    WeakDerivStep.norm_topWeakFDerivL]
  exact (norm_convectiveFormL_apply_apply_le_norm hd u u).trans h

/-- **The convective term in the dual of `H¹_σ`**: `‖B(u, v)‖ ≤ ‖u‖₄ ‖v‖₄`. -/
theorem norm_convectiveFormL_apply_apply_le :
    ‖convectiveFormL hd u v‖ ≤
      ‖WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume u)‖ *
        ‖WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume v)‖ :=
  (norm_convectiveFormL_apply_apply_le_norm hd u v).trans
    (norm_convectiveForm_le_of_isSolenoidalOn hd _ (u.isSolenoidalOn))

/-- **The quadratic convective term in dimension two**: `‖B(u, u)‖ ≤ ‖u‖₂ ‖∇u‖₂`. -/
theorem norm_convectiveFormL_apply_self_le_of_finrank_eq_two (hE : finrank ℝ E = 2) :
    ‖convectiveFormL (by rw [hE]; norm_num) u u‖ ≤
      ‖toLpL E 2 volume u‖ * ‖weakFDerivL E 2 volume u‖ := by
  have h := norm_convectiveFormL_apply_self_le (by rw [hE]; norm_num) u
  simp only [hE, ladyzhenskayaConst_two] at h
  norm_num [-norm_prev_subtypeₗᵢ, -norm_weakFDeriv_subtypeₗᵢ] at h ⊢
  exact h

/-- **The quadratic convective term in dimension three**:
`‖B(u, u)‖ ≤ C² ‖u‖₂ ^ (1 / 2) ‖∇u‖₂ ^ (3 / 2)` with the absolute constant
`C = TauCeti.ladyzhenskayaConst 3`. -/
theorem norm_convectiveFormL_apply_self_le_of_finrank_eq_three (hE : finrank ℝ E = 3) :
    ‖convectiveFormL (by rw [hE]; norm_num) u u‖ ≤
      ladyzhenskayaConst 3 ^ 2 * ‖toLpL E 2 volume u‖ ^ (1 / 2 : ℝ) *
        ‖weakFDerivL E 2 volume u‖ ^ (3 / 2 : ℝ) := by
  have h := norm_convectiveFormL_apply_self_le (by rw [hE]; norm_num) u
  simp only [hE] at h
  norm_num [-norm_prev_subtypeₗᵢ, -norm_weakFDeriv_subtypeₗᵢ] at h ⊢
  exact h

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {u v : α → SolenoidalW1p E 2 (volume : Measure E)}

/-- **The convective term in time**: for families `u(t)` and `v(t)` in `H¹_σ(E)`,
`‖B(u, v)‖_{L^{4/d}((H¹_σ)*)} ≤ ‖u‖_{L^{8/d}(L⁴)} ‖v‖_{L^{8/d}(L⁴)}`. The theorem
`TauCeti.WeakDerivStep.eLpNorm_toLpFourL_comp_le` bounds the two factors by the energy norms. -/
theorem eLpNorm_convectiveFormL_comp_le (hu : AEStronglyMeasurable u ν)
    (hv : AEStronglyMeasurable v ν) :
    eLpNorm (fun t ↦ convectiveFormL hd (u t) (v t)) (4 / finrank ℝ E) ν ≤
      eLpNorm (fun t ↦ WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume (u t)))
          (8 / finrank ℝ E) ν *
        eLpNorm (fun t ↦ WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume (v t)))
          (8 / finrank ℝ E) ν := by
  -- Instance search for the normed structure of these dual spaces times out, so it is given here.
  let _ : NormedAddCommGroup (StrongDual ℝ (SolenoidalW1p E 2 volume)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (StrongDual ℝ (WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))))) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (StrongDual ℝ (SolenoidalW1p E 2 volume)) :=
    ContinuousLinearMap.toNormedSpace
  have hm : AEStronglyMeasurable (fun t ↦ convectiveFormL hd (u t) (v t)) ν :=
    ContinuousLinearMap.aestronglyMeasurable_comp₂ (𝕜 := ℝ) (convectiveFormL hd) hu hv
  have hι := (subtypeₗᵢ E 2 volume).continuous
  exact (eLpNorm_mono hm fun t ↦ norm_convectiveFormL_apply_apply_le_norm hd (u t) (v t)).trans
    (TauCeti.eLpNorm_convectiveForm_comp_le hd (hι.comp_aestronglyMeasurable hu)
      (hι.comp_aestronglyMeasurable hv) (.of_forall fun t ↦ (u t).isSolenoidalOn))

/-- **The convective term of a field in the energy class** in dimension `d ∈ {2, 3, 4}`: if `u(t)`
and `v(t)` are families in `H¹_σ(E)` that lie in `L^∞(L²)`, with gradients in `L²(L²)`, then
`B(u, v)` lies in `L^{4/d}((H¹_σ)*)`. The exponent is `2` for `d = 2` and `4 / 3` for `d = 3`. -/
theorem memLp_convectiveFormL_comp
    (hu2 : MemLp (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))) ∞ ν)
    (hU : MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) 2 ν)
    (hv2 : MemLp (fun t ↦ (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E))) ∞ ν)
    (hV : MemLp (fun t ↦ weakFDerivL E 2 volume (v t)) 2 ν) :
    MemLp (fun t ↦ convectiveFormL hd (u t) (v t)) (4 / finrank ℝ E) ν := by
  have hu := (aestronglyMeasurable_toLpL_comp_iff (p := 2) ENNReal.ofNat_ne_top).1
    hu2.aestronglyMeasurable
  have hv := (aestronglyMeasurable_toLpL_comp_iff (p := 2) ENNReal.ofNat_ne_top).1
    hv2.aestronglyMeasurable
  have hι := (subtypeₗᵢ E 2 (volume : Measure E)).continuous
  -- Instance search for the normed structure of this dual space times out, so it is given here.
  let _ : NormedAddCommGroup (StrongDual ℝ (WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))))) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (StrongDual ℝ (WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))))) :=
    ContinuousLinearMap.toNormedSpace
  have h := memLp_convectiveForm_comp hd (F := E) (hι.comp_aestronglyMeasurable hu)
    (hι.comp_aestronglyMeasurable hv)
    (.of_forall fun t ↦ mem_solenoidalW1pSubmodule_iff_isSolenoidalOn.1 (u t).subtypeₗᵢ_mem)
    (memLp_prev_subtypeₗᵢ_comp hu hu2) (memLp_weakFDeriv_subtypeₗᵢ_comp hu hU)
    (memLp_prev_subtypeₗᵢ_comp hv hv2) (memLp_weakFDeriv_subtypeₗᵢ_comp hv hV)
  refine ((precomp ℝ (subtypeₗᵢ E 2 volume).toContinuousLinearMap).comp_memLp' h).ae_eq
    (.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply, precomp_apply]
  exact (convectiveFormL_apply_apply hd (u t) (v t)).symm

end SolenoidalW1p

end TauCeti
