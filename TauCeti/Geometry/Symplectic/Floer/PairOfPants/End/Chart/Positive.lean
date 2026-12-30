/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Shift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Function.Floor

/-!
# Positive cylindrical end charts of the pair of pants

On the input ends `0`, `1` the end coordinate `s` tends to `+∞`, on the output end `∞` to `-∞`.
The positive end chart `φ'_q(s, t) = φ_q(±s, ±t)` (`TauCeti.Floer.positiveEndChart q`), with the
sign of the end, reads every end as a positive end; it is again holomorphic, orientation
preserving and `1`-periodic in `t`. Where a perturbation is `H_q(t) dt` on the end `q`, it pulls
back along `φ'_q` to `H'_q(t) dt` for the Hamiltonian `H'_q(t, x) = ±H_q(±t, x)`
(`TauCeti.Floer.positiveEndHamiltonian`), so that results about positive Floer half-cylinders
apply to all three ends.

## Main definitions

* `TauCeti.Floer.positiveEndChart q`: the end chart of `q` read as a positive end.
* `TauCeti.Floer.positiveEndHamiltonian H q`: the end Hamiltonian in the positive end chart.

## Main results

* `TauCeti.Floer.isComplexLinearMap_fderiv_positiveEndChart`,
  `TauCeti.Floer.det_fderiv_positiveEndChart_pos`,
  `TauCeti.Floer.surjective_fderiv_positiveEndChart`, `TauCeti.Floer.injOn_positiveEndChart`,
  `TauCeti.Floer.positiveEndChart_add_one`: the positive end chart is holomorphic, orientation
  preserving with onto derivative, injective on every band `ℝ × [t₀, t₀ + 1)` and `1`-periodic in
  `t`, so loops read far out in it have period one
  (`TauCeti.Floer.periodic_of_forall_positiveEndChart_eq`,
  `TauCeti.Floer.periodic_apply_of_forall_positiveEndChart_add_eq`), as smooth as the data they are
  read off (`TauCeti.Floer.contDiff_uncurry_of_forall_positiveEndChart_eq`). In particular end
  structures `J_e(t, x)` read off almost complex structures `J(z, x)` are as smooth as `J`, and
  tamed by `ω`, or compatible with it, on `ℝ × B` if `J` is on `S × B`
  (`TauCeti.Floer.contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq`,
  `TauCeti.Floer.forall_apply_of_forall_positiveEndChart_eq`). The same holds for data read with
  the time `±t` of the end, `J(φ'_q(s, t)) = J_q(±t)`, which are the data in the end chart `φ_q`
  (`TauCeti.Floer.periodic_of_forall_positiveEndChart_eq_endSign_mul`,
  `TauCeti.Floer.contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq_endSign_mul`,
  `TauCeti.Floer.forall_apply_of_forall_positiveEndChart_eq_endSign_mul`).
* `TauCeti.Floer.positiveEndChart_eq_realChart`: the positive end chart is the real chart of
  `w ↦ φ_q(ε_q w)`, where `ε_q` is the sign of the end.
* `TauCeti.Floer.equivRealProdCLM_symm_positiveEndChart_ne_endCenter`,
  `TauCeti.Floer.equivRealProdCLM_symm_positiveEndChart_ne_zero`: the positive end chart avoids
  the center of the end, so on the ends `0` and `∞` it lands in `ℂ ∖ {0}`.
* `TauCeti.Floer.positiveEndChart_endSign_mul_endCoord`,
  `TauCeti.Floer.exists_endCoord_positiveEndChart`: the signed end coordinates `(±Re ζ_q, ±Im ζ_q)`
  invert the positive end chart, up to an integer shift of the angular coordinate.
* `TauCeti.Floer.le_fst_positiveEndCoord_of_norm_sub_endCenter_le`,
  `TauCeti.Floer.norm_sub_endCenter_lt_of_lt_fst_positiveEndCoord`: on an input end, the height
  `s ≥ r` is reached on the punctured disc of radius `exp (-2πr) / 2` about the center, and the
  points beyond the height `r` lie in that disc.
* `TauCeti.Floer.positiveEndChart_positiveEndCoord`,
  `TauCeti.Floer.exists_positiveEndCoord_positiveEndChart`,
  `TauCeti.Floer.fst_positiveEndCoord_positiveEndChart`,
  `TauCeti.Floer.endSign_mul_re_endCoord_positiveEndChart`: the positive end coordinates invert
  the positive end chart, up to an integer shift of `t`.
* `TauCeti.Floer.endBandCoord`, `TauCeti.Floer.positiveEndChart_endBandCoord`,
  `TauCeti.Floer.endBandCoord_positiveEndChart`,
  `TauCeti.Floer.image_positiveEndChart_univ_prod_Ico`: the band coordinates, the positive end
  coordinates with `t` reduced to `[0, 1)`, invert the positive end chart on the band
  `ℝ × [0, 1)`, whose image is the plane with the center of the end removed.
* `TauCeti.Floer.positiveEndChartScale`, `TauCeti.Floer.sq_positiveEndChartScale`,
  `TauCeti.Floer.sq_positiveEndChartScale_eq_sq_add_sq`: the derivative of the positive end chart
  at `ζ` is a rotation followed by multiplication by the conformal scale `2π |φ'_q(ζ) - c_q|`,
  whose square is the Jacobian; in particular it vanishes nowhere
  (`TauCeti.Floer.fderiv_positiveEndChart_ne_zero`).
* `TauCeti.Floer.exists_localInverse_positiveEndChart`: a local inverse of the positive end chart,
  with derivative bounded by the reciprocal of the conformal scale.
* `TauCeti.Floer.norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter`,
  `TauCeti.Floer.norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter_of_ne_inf`: the distance
  `|φ'_q(s, t) - c_q| = |b_q| exp (∓2πs)` to the center of the end, which on a finite end is the
  radius `r_q(s)` of the circle `s_q = s`.
* `TauCeti.Floer.norm_equivRealProdCLM_symm_sub_endCenter_of_ne_inf`: the same distance in terms of
  the positive end coordinates: a point other than the center of a finite end, at height `s` on that
  end, is at distance `r_q(s)` from the center.
* `TauCeti.Floer.tendsto_equivRealProdCLM_symm_positiveEndChart_of_ne_inf`,
  `TauCeti.Floer.tendsto_norm_equivRealProdCLM_symm_positiveEndChart_inf`: far out on an end,
  uniformly in `t`, the point `φ'_q(s, t)` tends to the center of a finite end, and to infinity on
  the output end.
* `TauCeti.Floer.fderiv_positiveEndChart_add_fst`, `TauCeti.Floer.positiveEndChartScale_add_fst`,
  `TauCeti.Floer.positiveEndChartScale_inv_smul_fderiv_positiveEndChart_eq_of_snd_eq`: translating
  `ζ` by `L` along the end multiplies both `dφ'_q(ζ)` and the conformal scale by `e^{-2π (±L)}`, so
  the rotation `r⁻¹ dφ'_q(ζ)` depends only on `t`.
* `TauCeti.Floer.subset_preimage_truncation_union_iUnion_image_positiveEndChart`: `S` is covered
  by the truncation `S_T` and the images of the bands `(T, ∞) × [0, 1)` under the three positive
  end charts.
* `TauCeti.Floer.comp_positiveEndChart_eventuallyEq_zero_of_le`,
  `TauCeti.Floer.exists_forall_comp_positiveEndChart_eventuallyEq_zero`: a function vanishes in the
  positive end chart beyond a bound of the height on its support, so beyond some height when its
  support is compact and avoids the center of the end.
* `TauCeti.Floer.perturbationPullback_positiveEndChart_stdComplexLineReal_of_le`,
  `TauCeti.Floer.perturbationPullback_positiveEndChart_stdComplexLineImag_of_le`,
  `TauCeti.Floer.perturbationPullback_positiveEndChart_of_le`: where a
  perturbation is `H_q(t) dt` on the end `q`, its pullback along the positive end chart is
  `H'_q(t) dt`.
* `TauCeti.Floer.contMDiff_comp_positiveEndChart`: a map `Cⁿ` on `S × M` is `Cⁿ` read in the
  positive end chart at a fixed height.
* `TauCeti.Floer.contMDiff_uncurry_positiveEndHamiltonian_of_contMDiffAt`: where a perturbation
  `Cⁿ` on `S × M` is `H_q(t) dt` on the end `q`, the end Hamiltonian `H'_q` is `Cⁿ`.
* `TauCeti.Floer.perturbation_positiveEndChart_eq_mul_of_le`,
  `TauCeti.Floer.differentiableAt_perturbation_positiveEndChart`: there, at a point of the end,
  each component of the perturbation is a constant multiple of `H_q(t₀)`, so it is differentiable
  in the target point when `H_q(t₀)` is.
* `TauCeti.Floer.contDiffAt_uncurry_perturbation`: a perturbation is as regular on `S` as its two
  components in the global coordinate.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Chapter 4, on the
  cylindrical end coordinates of a punctured Riemann surface.
-/

public section

open Set Real Function MeasureTheory Manifold TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti

namespace Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Puncture → ℝ → V → ℝ}

/-- The end chart of `q` read as a positive end: `(s, t) ↦ φ_q(±s, ±t)`, with the sign `±` of the
end, so that `s → ∞` along every end. It is the end chart `TauCeti.Floer.endChart q` on the input
ends, and `(s, t) ↦ φ_∞(-s, -t)` on the output end. -/
noncomputable def positiveEndChart (q : Puncture) (z : ℝ × ℝ) : ℝ × ℝ :=
  endChart q (q.endSign • z)

theorem positiveEndChart_apply (q : Puncture) (z : ℝ × ℝ) :
    positiveEndChart q z = endChart q (q.endSign • z) := (rfl)

theorem positiveEndChart_mk (q : Puncture) (s t : ℝ) :
    positiveEndChart q (s, t) = endChart q (q.endSign * s, q.endSign * t) := by
  simp [positiveEndChart_apply]

/-- On the output end, the positive end chart is `(s, t) ↦ φ_∞(-s, -t)`. -/
theorem positiveEndChart_inf (s t : ℝ) : positiveEndChart .inf (s, t) = endChart .inf (-s, -t) := by
  rw [positiveEndChart_mk, endSign_inf, neg_one_mul, neg_one_mul]

/-- On an input end, the positive end chart is the end chart `φ_q`. -/
theorem positiveEndChart_of_endSign_eq_one {q : Puncture} (h : q.endSign = 1) :
    positiveEndChart q = endChart q :=
  funext fun z ↦ by rw [positiveEndChart_apply, h, one_smul]

/-- The end chart at `(±s, t)` is the positive end chart at `(s, ±t)`. -/
theorem endChart_eq_positiveEndChart (q : Puncture) (s t : ℝ) :
    endChart q (q.endSign * s, t) = positiveEndChart q (s, q.endSign * t) := by
  rw [positiveEndChart_mk, ← mul_assoc, endSign_mul_self, one_mul]

/-- The positive end chart of `q` is the real chart of `w ↦ φ_q(ε_q w)`, for the sign `ε_q`. -/
theorem positiveEndChart_eq_realChart (q : Puncture) : positiveEndChart q =
    TauCeti.Complex.realChart fun w ↦ q.cylindricalEndLift ((q.endSign : ℂ) * w) := by
  funext z
  rw [positiveEndChart_apply, endChart_eq_realChart, TauCeti.Complex.realChart_apply,
    TauCeti.Complex.realChart_apply, map_smul, Complex.real_smul]

/-- The end loop `t ↦ u(φ_q(±s, t))` is the loop of `u ∘ φ'_q` at the height `s`, read with the
time `±t` of the end. -/
theorem comp_endChart_eq_comp_positiveEndChart {α : Type*} (u : ℝ × ℝ → α) (q : Puncture)
    (s : ℝ) :
    (fun t ↦ u (endChart q (q.endSign * s, t))) =
      (fun t ↦ (u ∘ positiveEndChart q) (s, t)) ∘ fun t ↦ q.endSign * t :=
  funext fun t ↦ by simp only [comp_apply, endChart_eq_positiveEndChart]

/-- A family which is `J_q(t, u)` along the end `q` beyond `T₀` is `J_q(±t, u)` in the positive end
chart. -/
theorem eq_comp_positiveEndChart {α β : Type*} {u : ℝ × ℝ → α} {J : ℝ × ℝ → β}
    {Jq : ℝ → α → β} {q : Puncture} {T₀ : ℝ}
    (hJ : ∀ s t, T₀ ≤ s →
      J (endChart q (q.endSign * s, t)) = Jq t (u (endChart q (q.endSign * s, t))))
    {z : ℝ × ℝ} (hz : T₀ ≤ z.1) :
    J (positiveEndChart q z) = Jq (q.endSign * z.2) ((u ∘ positiveEndChart q) z) := by
  obtain ⟨s, t⟩ := z
  simp only [comp_apply, positiveEndChart_mk]
  exact hJ s _ hz

/-- A family which is `J_q(±t)` in the positive end chart beyond `T₀` is `J_q(t)` along the end `q`
beyond `T₀`, read in the end chart `φ_q(±s, t)`. -/
theorem apply_endChart_eq_of_positiveEndChart {β : Type*} {J : ℝ × ℝ → β} {Jq : ℝ → β}
    {q : Puncture} {T₀ : ℝ}
    (hJ : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq (q.endSign * ζ.2)) {s : ℝ}
    (hs : T₀ ≤ s) (t : ℝ) : J (endChart q (q.endSign * s, t)) = Jq t := by
  rw [endChart_eq_positiveEndChart, hJ _ hs, endSign_mul_endSign_mul]

/-- If the end loops `t ↦ u(φ_q(±s, t))` converge uniformly to `y`, then the loops of `u ∘ φ'_q`
converge uniformly to `t ↦ y(±t)`. -/
theorem tendstoUniformly_comp_positiveEndChart {α : Type*} [UniformSpace α] {u : ℝ × ℝ → α}
    {q : Puncture} {y : ℝ → α} {l : Filter ℝ}
    (h : TendstoUniformly (fun s t ↦ u (endChart q (q.endSign * s, t))) y l) :
    TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart q) (s, t)) (fun t ↦ y (q.endSign * t))
      l := by
  have hloop (s : ℝ) : (fun t ↦ (u ∘ positiveEndChart q) (s, t)) =
      (fun t ↦ u (endChart q (q.endSign * s, t))) ∘ fun t ↦ q.endSign * t := by
    rw [comp_endChart_eq_comp_positiveEndChart]
    funext t
    simp only [comp_apply, endSign_mul_endSign_mul]
  rw [funext hloop]
  exact h.comp _

/-- The positive end chart is `1`-periodic in the angular coordinate. -/
theorem positiveEndChart_add_one (q : Puncture) (s t : ℝ) :
    positiveEndChart q (s, t + 1) = positiveEndChart q (s, t) := by
  rw [positiveEndChart_mk, positiveEndChart_mk]
  rcases q.endSign_eq_one_or_eq_neg_one with h | h <;> simp only [h, one_mul, neg_one_mul]
  · exact endChart_add_one q s t
  · rw [← endChart_add_one q (-s) (-(t + 1)), neg_add, neg_add_cancel_right]

/-- A loop `J_t` of structures which far out on the end `q` are the values of `J` in the positive
end chart, `J(φ'_q(s, t)) = J_t` for `s ≥ R`, has period one, as the end chart does. -/
theorem periodic_of_forall_positiveEndChart_eq {α : Type*} {J : ℝ × ℝ → α} {Je : ℝ → α}
    (q : Puncture) {R : ℝ} (hJ : ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2) :
    Periodic Je 1 := fun t ↦ by
  rw [← hJ (R, t + 1) le_rfl, ← hJ (R, t) le_rfl, positiveEndChart_add_one]

/-- A loop `J_t` of structures which far out on the end `q` are the values of `J` in the positive
end chart translated by `v`, `J(φ'_q(s, t) + v) = J_t` for `s ≥ R`, has period one, and so has the
loop `J_t(x(t))` along a loop `x` of period one. -/
theorem periodic_apply_of_forall_positiveEndChart_add_eq {α β : Type*} {J : ℝ × ℝ → α → β}
    {Je : ℝ → α → β} (q : Puncture) (v : ℝ × ℝ) {R : ℝ}
    (hJ : ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → J (positiveEndChart q ζ + v) = Je ζ.2) {x : ℝ → α}
    (hx : Periodic x 1) : Periodic (fun t ↦ Je t (x t)) 1 := fun t ↦ by
  have h := hJ (R, t + 1) le_rfl
  rw [positiveEndChart_add_one, hJ (R, t) le_rfl] at h
  simp only [hx t, ← h]

/-- The derivative of the positive end chart is the derivative of the end chart at the reflected
point, composed with the reflection `v ↦ ±v`. -/
theorem hasFDerivAt_positiveEndChart (q : Puncture) (z : ℝ × ℝ) :
    HasFDerivAt (positiveEndChart q)
      ((fderiv ℝ (endChart q) (q.endSign • z)).comp
        (q.endSign • ContinuousLinearMap.id ℝ (ℝ × ℝ))) z :=
  ((contDiff_endChart q 1).differentiable one_ne_zero _).hasFDerivAt.comp z
    ((hasFDerivAt_id z).const_smul q.endSign)

theorem fderiv_positiveEndChart_apply (q : Puncture) (z v : ℝ × ℝ) :
    fderiv ℝ (positiveEndChart q) z v = q.endSign • fderiv ℝ (endChart q) (q.endSign • z) v := by
  simp [(hasFDerivAt_positiveEndChart q z).fderiv]

/-- The end chart is the positive end chart after the reflection `z ↦ ±z`, so a map read in the end
chart has, at `z`, the derivative of the map read in the positive end chart at `±z`, composed with
the reflection. -/
theorem fderiv_comp_endChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : Puncture)
    (u : ℝ × ℝ → E) (z : ℝ × ℝ) :
    fderiv ℝ (u ∘ endChart q) z =
      q.endSign • fderiv ℝ (u ∘ positiveEndChart q) (q.endSign • z) := by
  rw [show u ∘ endChart q = fun z ↦ (u ∘ positiveEndChart q) (q.endSign • z) from
    funext fun z ↦ by simp [positiveEndChart_apply, smul_smul], fderiv_comp_smul]

theorem contDiff_positiveEndChart (q : Puncture) (n : WithTop ℕ∞) :
    ContDiff ℝ n (positiveEndChart q) :=
  (contDiff_endChart q n).comp (contDiff_const_smul q.endSign)

/-- The derivative at `z` of the translate `z ↦ φ'_q(z + c)` of the positive end chart is the
derivative of the positive end chart at `z + c`. -/
theorem hasFDerivAt_positiveEndChart_add (q : Puncture) (c z : ℝ × ℝ) :
    HasFDerivAt (fun z ↦ positiveEndChart q (z + c)) (fderiv ℝ (positiveEndChart q) (z + c)) z :=
  ((contDiff_positiveEndChart q 1).differentiable one_ne_zero _).hasFDerivAt.comp z
    ((hasFDerivAt_id z).add_const c)

/-- The positive end charts are holomorphic. -/
theorem isComplexLinearMap_fderiv_positiveEndChart (q : Puncture) (z : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product ℝ)
      (fderiv ℝ (positiveEndChart q) z : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  have h := (isComplexLinearMap_iff_apply _ _ _).1 (isComplexLinearMap_fderiv_endChart q
    (q.endSign • z))
  refine (isComplexLinearMap_iff_apply _ _ _).2 fun v ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, fderiv_positiveEndChart_apply] at h ⊢
  rw [h, map_smul]

/-- The Jacobian of the positive end chart at `ζ` is `4π² |φ'_q(ζ) - c_q|²`, where `c_q` is the
center of the end, as for the end chart at the reflected point. -/
theorem det_fderiv_positiveEndChart (q : Puncture) (ζ : ℝ × ℝ) :
    (fderiv ℝ (positiveEndChart q) ζ).det =
      4 * π ^ 2 * ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ ^ 2 := by
  have h : fderiv ℝ (positiveEndChart q) ζ = q.endSign • fderiv ℝ (endChart q) (q.endSign • ζ) :=
    ContinuousLinearMap.ext fun v ↦ fderiv_positiveEndChart_apply q ζ v
  rw [h, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    Module.finrank_prod, Module.finrank_self, one_add_one_eq_two, sq, endSign_mul_self, one_mul,
    ← ContinuousLinearMap.det, det_fderiv_endChart, positiveEndChart_apply]

/-- The positive end charts preserve orientation strictly. -/
theorem det_fderiv_positiveEndChart_pos (q : Puncture) (z : ℝ × ℝ) :
    0 < (fderiv ℝ (positiveEndChart q) z).det := by
  rw [det_fderiv_positiveEndChart, positiveEndChart_apply]
  have := sub_ne_zero.2 (equivRealProdCLM_symm_endChart_ne_endCenter q (q.endSign • z))
  positivity

/-- The derivative of the positive end chart is onto, since its determinant is positive. -/
theorem surjective_fderiv_positiveEndChart (q : Puncture) (z : ℝ × ℝ) :
    Surjective (fderiv ℝ (positiveEndChart q) z : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :=
  ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 (det_fderiv_positiveEndChart_pos q z).ne'))).2

/-- The positive end chart of `q` avoids the center of the end. -/
theorem equivRealProdCLM_symm_positiveEndChart_ne_endCenter (q : Puncture) (ζ : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (positiveEndChart q ζ) ≠ q.endCenter :=
  positiveEndChart_apply q ζ ▸ equivRealProdCLM_symm_endChart_ne_endCenter q _

/-- The positive end chart of an end `q ≠ 1` avoids `0`, the center of the end, so it lands in the
plane `ℂ ∖ {0}`. -/
theorem equivRealProdCLM_symm_positiveEndChart_ne_zero {q : Puncture} (hq : q ≠ .one)
    (ζ : ℝ × ℝ) : Complex.equivRealProdCLM.symm (positiveEndChart q ζ) ≠ 0 := by
  have h := equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ
  cases q
  · rwa [Puncture.endCenter_zero] at h
  · exact absurd rfl hq
  · rwa [Puncture.endCenter_inf] at h

/-- The distance from a point of the positive end chart of `q` to the center of the end:
`|φ'_q(s, t) - c_q| = |b_q| exp (∓2πs)`, with the sign of the end. -/
theorem norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter (q : Puncture) (ζ : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ =
      ‖q.endScale‖ * exp (-(2 * π * (q.endSign * ζ.1))) := by
  rw [positiveEndChart_apply, equivRealProdCLM_symm_endChart, norm_cylindricalEndLift_sub_endCenter]
  simp [endRadius_def]

/-- On a finite end, the point `φ'_q(s, t)` lies on the circle `s_q = s` about the center `c_q`:
`|φ'_q(s, t) - c_q| = r_q(s)`. -/
theorem norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter_of_ne_inf {q : Puncture}
    (hq : q ≠ inf) (ζ : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ = q.endRadius ζ.1 := by
  rw [norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter, endSign_eq_one hq, one_mul,
    endRadius_def]

open Filter Topology in
/-- On a finite end `q`, the point `φ'_q(s, t)` tends to the center `c_q` of the end as `s → ∞`,
uniformly in `t`. -/
theorem tendsto_equivRealProdCLM_symm_positiveEndChart_of_ne_inf {q : Puncture} (hq : q ≠ inf) :
    Tendsto (fun ζ ↦ Complex.equivRealProdCLM.symm (positiveEndChart q ζ))
      (comap Prod.fst atTop) (𝓝 q.endCenter) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter, endSign_eq_one hq, one_mul]
  have h : Tendsto (fun s : ℝ ↦ exp (-(2 * π * s))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))
  simpa using (h.comp tendsto_comap).const_mul ‖q.endScale‖

open Filter Topology in
/-- On the output end, the point `φ'_∞(s, t)` tends to infinity as `s → ∞`, uniformly in `t`:
its norm is `2 exp (2πs)`. -/
theorem tendsto_norm_equivRealProdCLM_symm_positiveEndChart_inf :
    Tendsto (fun ζ ↦ ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖)
      (comap Prod.fst atTop) atTop := by
  have h := norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter inf
  simp only [endCenter_inf, sub_zero, endScale_inf, endSign_inf, neg_mul, one_mul, mul_neg,
    neg_neg, Complex.norm_ofNat] at h
  simp_rw [h]
  exact ((tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
    (by positivity : (0 : ℝ) < 2 * π))).comp tendsto_comap).const_mul_atTop two_pos

/-- The **conformal scale** `2π |φ'_q(ζ) - c_q|` of the positive end chart `φ'_q` at `ζ`, where
`c_q` is the center of the end: the derivative of `φ'_q` at `ζ` is a rotation followed by
multiplication by this scale, whose square is the Jacobian (`sq_positiveEndChartScale`). -/
noncomputable def positiveEndChartScale (q : Puncture) (ζ : ℝ × ℝ) : ℝ :=
  2 * π * ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖

theorem positiveEndChartScale_apply (q : Puncture) (ζ : ℝ × ℝ) :
    positiveEndChartScale q ζ =
      2 * π * ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ := (rfl)

theorem positiveEndChartScale_pos (q : Puncture) (ζ : ℝ × ℝ) : 0 < positiveEndChartScale q ζ := by
  have h := sub_ne_zero.2 (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ)
  rw [positiveEndChartScale_apply]
  positivity

/-- The square of the conformal scale of the positive end chart is its Jacobian. -/
theorem sq_positiveEndChartScale (q : Puncture) (ζ : ℝ × ℝ) :
    positiveEndChartScale q ζ ^ 2 = (fderiv ℝ (positiveEndChart q) ζ).det := by
  rw [det_fderiv_positiveEndChart, positiveEndChartScale_apply]
  ring

theorem continuous_positiveEndChartScale (q : Puncture) : Continuous (positiveEndChartScale q) := by
  have := (contDiff_positiveEndChart q 0).continuous
  unfold positiveEndChartScale
  fun_prop

/-- The derivative of the positive end chart is multiplication by a complex number: it sends
`(0, 1)` to the image of `(1, 0)` rotated by a quarter turn. -/
theorem fderiv_positiveEndChart_apply_zero_one (q : Puncture) (ζ : ℝ × ℝ) :
    fderiv ℝ (positiveEndChart q) ζ (0, 1) =
      (-(fderiv ℝ (positiveEndChart q) ζ (1, 0)).2,
        (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1) := by
  have h := (isComplexLinearMap_fderiv_positiveEndChart q ζ).apply_stdComplexLineImag_eq
  rwa [ContinuousLinearMap.coe_coe, stdComplexLineImag_eq, stdComplexLineReal_eq] at h

/-- The square of the conformal scale is the squared norm of the image of `(1, 0)` under the
derivative of the positive end chart. -/
theorem sq_positiveEndChartScale_eq_sq_add_sq (q : Puncture) (ζ : ℝ × ℝ) :
    positiveEndChartScale q ζ ^ 2 =
      (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 ^ 2 +
        (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 ^ 2 := by
  rw [sq_positiveEndChartScale, ContinuousLinearMap.det,
    (isComplexLinearMap_fderiv_positiveEndChart q ζ).det_eq_sq_add_sq, ContinuousLinearMap.coe_coe,
    stdComplexLineReal_eq]

/-- The derivative of the positive end chart vanishes nowhere. -/
theorem fderiv_positiveEndChart_ne_zero (q : Puncture) (ζ : ℝ × ℝ) :
    fderiv ℝ (positiveEndChart q) ζ ≠ 0 := fun h ↦
  (pow_pos (positiveEndChartScale_pos q ζ) 2).ne' <| by
    simpa [h] using sq_positiveEndChartScale_eq_sq_add_sq q ζ

/-- The first coordinate of the image of `(1, 0)` under the derivative of the positive end chart
is at most the conformal scale in absolute value. -/
theorem abs_fst_fderiv_positiveEndChart_le (q : Puncture) (ζ : ℝ × ℝ) :
    |(fderiv ℝ (positiveEndChart q) ζ (1, 0)).1| ≤ positiveEndChartScale q ζ :=
  abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
    (sq_positiveEndChartScale_eq_sq_add_sq q ζ).symm) (positiveEndChartScale_pos q ζ).le

/-- The second coordinate of the image of `(1, 0)` under the derivative of the positive end chart
is at most the conformal scale in absolute value. -/
theorem abs_snd_fderiv_positiveEndChart_le (q : Puncture) (ζ : ℝ × ℝ) :
    |(fderiv ℝ (positiveEndChart q) ζ (1, 0)).2| ≤ positiveEndChartScale q ζ :=
  abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq
    (sq_positiveEndChartScale_eq_sq_add_sq q ζ).symm) (positiveEndChartScale_pos q ζ).le

/-- **A local inverse of the positive end chart.** Near `φ'_q(ζ)` the positive end chart has a right
inverse `ψ` taking the value `ζ` at `φ'_q(ζ)`. It is differentiable there, its derivative `L` is a
right inverse of that of the chart, and the components of the images under `L` of the two coordinate
vectors are at most the reciprocal of the conformal scale in absolute value. -/
theorem exists_localInverse_positiveEndChart (q : Puncture) (ζ : ℝ × ℝ) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, ψ (positiveEndChart q ζ) = ζ ∧
      (∀ᶠ w in nhds (positiveEndChart q ζ), positiveEndChart q (ψ w) = w) ∧
      ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt ψ L (positiveEndChart q ζ) ∧
        (∀ e, fderiv ℝ (positiveEndChart q) ζ (L e) = e) ∧
        ∀ e ∈ ({stdComplexLineReal, stdComplexLineImag} : Set (ℝ × ℝ)),
          |(L e).1| ≤ (positiveEndChartScale q ζ)⁻¹ ∧
            |(L e).2| ≤ (positiveEndChartScale q ζ)⁻¹ := by
  set A := fderiv ℝ (positiveEndChart q) ζ with hA
  set r := positiveEndChartScale q ζ
  have hr : 0 < r := positiveEndChartScale_pos q ζ
  let e := A.toContinuousLinearEquivOfDetNeZero (det_fderiv_positiveEndChart_pos q ζ).ne'
  have hφ : HasStrictFDerivAt (positiveEndChart q) (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) ζ :=
    (contDiff_positiveEndChart q 1).contDiffAt.hasStrictFDerivAt
      ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ).hasFDerivAt one_ne_zero
  have he (v : ℝ × ℝ) : A (e.symm v) = v := e.apply_symm_apply v
  refine ⟨hφ.localInverse _ _ _, hφ.localInverse_apply_image, hφ.eventually_right_inverse,
    e.symm, hφ.to_localInverse.hasFDerivAt, he, fun v hv ↦ ?_⟩
  -- In coordinates, `A (v₁, v₂) = (a v₁ - b v₂, b v₁ + a v₂)` with `a² + b² = r²`.
  have hs := sq_positiveEndChartScale_eq_sq_add_sq q ζ
  have h01 := fderiv_positiveEndChart_apply_zero_one q ζ
  have ha := abs_fst_fderiv_positiveEndChart_le q ζ
  have hb := abs_snd_fderiv_positiveEndChart_le q ζ
  rw [← hA] at hs h01 ha hb
  set c := A (1, 0)
  have h := he v
  set w := e.symm v
  have hw : A w = w.1 • c + w.2 • (-c.2, c.1) := by
    rw [← h01, ← map_smul, ← map_smul, ← map_add]
    simp
  rw [hw] at h
  have h1 : r ^ 2 * w.1 = c.1 * v.1 + c.2 * v.2 := by
    rw [hs, ← h]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have h2 : r ^ 2 * w.2 = c.1 * v.2 - c.2 * v.1 := by
    rw [hs, ← h]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have key {x y : ℝ} (hxy : r ^ 2 * x = y) (hy : |y| ≤ r) : |x| ≤ r⁻¹ := by
    rw [← hxy, abs_mul, abs_of_pos (by positivity)] at hy
    rw [← one_div, le_div_iff₀ hr]
    nlinarith
  rcases hv with rfl | rfl
  · exact ⟨key h1 (by simpa using ha), key h2 (by simpa using hb)⟩
  · exact ⟨key h1 (by simpa using hb), key h2 (by simpa using ha)⟩

/-- The point `±(ζ + (L, 0))` of `ℂ` is the point `±ζ` translated by `±L`. -/
private theorem equivRealProdCLM_symm_endSign_smul_add_fst (q : Puncture) (ζ : ℝ × ℝ) (L : ℝ) :
    Complex.equivRealProdCLM.symm (q.endSign • (ζ + (L, 0))) =
      Complex.equivRealProdCLM.symm (q.endSign • ζ) + ↑(q.endSign * L) := by
  apply Complex.ext <;> simp

/-- Translating the positive end chart of `q` by `L` along the end multiplies its derivative by
`e^{-2π (±L)}`, with the sign `±` of the end. -/
theorem fderiv_positiveEndChart_add_fst (q : Puncture) (ζ : ℝ × ℝ) (L : ℝ) :
    fderiv ℝ (positiveEndChart q) (ζ + (L, 0)) =
      Real.exp (-(2 * π * (q.endSign * L))) • fderiv ℝ (positiveEndChart q) ζ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [smul_apply, fderiv_positiveEndChart_apply, fderiv_positiveEndChart_apply,
    fderiv_endChart_apply, fderiv_endChart_apply, equivRealProdCLM_symm_endSign_smul_add_fst,
    q.deriv_cylindricalEndLift_add_endSign_mul]
  simp only [← Complex.real_smul, smul_mul_assoc, map_smul]
  module

/-- Translating the positive end chart of `q` by `L` along the end multiplies its conformal scale
by `e^{-2π (±L)}`, with the sign `±` of the end. -/
theorem positiveEndChartScale_add_fst (q : Puncture) (ζ : ℝ × ℝ) (L : ℝ) :
    positiveEndChartScale q (ζ + (L, 0)) =
      Real.exp (-(2 * π * (q.endSign * L))) * positiveEndChartScale q ζ := by
  simp only [positiveEndChartScale_apply, positiveEndChart_apply, endChart_apply,
    ContinuousLinearEquiv.symm_apply_apply, equivRealProdCLM_symm_endSign_smul_add_fst,
    q.cylindricalEndLift_add_endSign_mul, q.endShift_apply, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  ring

/-- **The rotation of the positive end chart depends only on the angular coordinate.** The
derivative of `φ'_q` at `ζ`, divided by the conformal scale, is a rotation that does not change
when `ζ` moves along the end. -/
theorem positiveEndChartScale_inv_smul_fderiv_positiveEndChart_eq_of_snd_eq (q : Puncture)
    {ζ ζ' : ℝ × ℝ} (h : ζ.2 = ζ'.2) :
    (positiveEndChartScale q ζ)⁻¹ • fderiv ℝ (positiveEndChart q) ζ =
      (positiveEndChartScale q ζ')⁻¹ • fderiv ℝ (positiveEndChart q) ζ' := by
  have hζ' : ζ' = ζ + (ζ'.1 - ζ.1, 0) := Prod.ext (by simp) (by simp [h])
  rw [hζ', fderiv_positiveEndChart_add_fst, positiveEndChartScale_add_fst, smul_smul]
  congr 1
  field_simp

/-- The positive end chart sends the part `s > 0` of the end into `S`. -/
theorem positiveEndChart_mem_thricePuncturedSphereReal {q : Puncture} {z : ℝ × ℝ}
    (hz : 0 < z.1) : positiveEndChart q z ∈ thricePuncturedSphereReal :=
  endChart_mem_thricePuncturedSphereReal (by simpa [← mul_assoc] using hz.le)

open Filter in
/-- **Bounded sets are translated into the end.** If `σ_i → ∞`, then for all `i` eventually the
positive end chart sends the points `ζ + (σ_i, 0)`, for `ζ` in a bounded subset `D` of the plane,
into `S`. -/
theorem eventually_forall_positiveEndChart_add_mem {ι : Type*} {l : Filter ι} (q : Puncture)
    {D : Set (ℝ × ℝ)} (hD : Bornology.IsBounded D) {σ : ι → ℝ} (hσ : Tendsto σ l atTop) :
    ∀ᶠ i in l, ∀ ζ ∈ D, positiveEndChart q (ζ + (σ i, 0)) ∈ thricePuncturedSphereReal := by
  obtain ⟨a, ha⟩ := hD.exists_norm_le
  filter_upwards [hσ.eventually_gt_atTop a] with i hi ζ hζ
  refine positiveEndChart_mem_thricePuncturedSphereReal ?_
  have h := (abs_le.1 ((norm_fst_le ζ).trans (ha ζ hζ))).1
  simp only [Prod.fst_add]
  linarith

/-- A map `Cⁿ` on `S` is `Cⁿ` at the points `φ'_q(ζ)` of the end `q` with `ζ.1 > 0`. -/
theorem contDiffAt_positiveEndChart_of_contDiffOn {n : WithTop ℕ∞} {u : ℝ × ℝ → V} {q : Puncture}
    {ζ : ℝ × ℝ} (hu : ContDiffOn ℝ n u thricePuncturedSphereReal) (hζ : 0 < ζ.1) :
    ContDiffAt ℝ n u (positiveEndChart q ζ) :=
  hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
    (positiveEndChart_mem_thricePuncturedSphereReal hζ))

/-- A map `Cⁿ` on `S`, read in the positive end chart `φ'_q` of an end `q`, is `Cⁿ` on the part
`s > 0` of the end. -/
theorem _root_.ContDiffOn.comp_positiveEndChart {n : WithTop ℕ∞} {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ n u thricePuncturedSphereReal) (q : Puncture) :
    ContDiffOn ℝ n (u ∘ positiveEndChart q) (Ioi 0 ×ˢ univ) :=
  hu.comp (contDiff_positiveEndChart q n).contDiffOn
    fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal hζ.1

/-- **End data read off data regular on `S` are as regular.** If `J(z, y)` is `Cⁿ` jointly in
`(z, y)` on `S × E`, and beyond the height `T₀` its readings in the positive end chart of the end
`q` are the end data `J_e(t)`, `J(φ'_q(s, t)) = J_e(t)` for `s ≥ T₀`, then `J_e` is `Cⁿ` jointly in
`(t, y)`. -/
theorem contDiff_uncurry_of_forall_positiveEndChart_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {J : ℝ × ℝ → E → F}
    {Je : ℝ → E → F} {q : Puncture} {T₀ : ℝ} {n : WithTop ℕ∞}
    (hJ : ContDiffOn ℝ n (uncurry J) (thricePuncturedSphereReal ×ˢ univ))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2) :
    ContDiff ℝ n (uncurry Je) :=
  contDiff_uncurry_of_comp_eq hJ ((contDiff_positiveEndChart q n).comp
    (contDiff_const.prodMk contDiff_id))
    (fun t ↦ positiveEndChart_mem_thricePuncturedSphereReal (z := (max T₀ 1, t))
      (zero_lt_one.trans_le (le_max_right _ _)))
    fun t ↦ hJeq (max T₀ 1, t) (le_max_left _ _)

/-- **End structures read off smooth structures are as smooth.** If the almost complex structures
`J(z, x)` are `Cⁿ` jointly in `(z, x)` on `S × V`, and beyond `T₀` their readings in the positive
end chart `φ'_q` are `J_e(t, x)`, then `J_e` is `Cⁿ` jointly in `(t, x)`. This is
`TauCeti.Floer.contDiff_uncurry_of_forall_positiveEndChart_eq` for almost complex structures. -/
theorem contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq [FiniteDimensional ℝ V]
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {q : Puncture} {T₀ : ℝ} {n : WithTop ℕ∞}
    (hJ : ContDiffOn ℝ n (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2) :
    ContDiff ℝ n (fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) :=
  contDiff_uncurry_of_forall_positiveEndChart_eq
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (Je := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) hJ
    fun ζ hζ ↦ congrArg (fun A y ↦ (A y).toLinearMap.toContinuousLinearMap) (hJeq ζ hζ)

/-- **End structures inherit the properties of the structures they are read off.** If the
structures `J(z, x)` have a property `P` for `z ∈ S` and `x ∈ B`, and beyond `T₀` their readings in
the positive end chart `φ'_q` are `J_e(t, x)`, then `J_e(t, x)` has the property `P` for every `t`
and every `x ∈ B`. -/
theorem forall_apply_of_forall_positiveEndChart_eq {X Y : Type*} {J : ℝ × ℝ → X → Y}
    {Je : ℝ → X → Y} {B : Set X} {q : Puncture} (P : Y → Prop)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, P (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2) :
    ∀ t, ∀ x ∈ B, P (Je t x) := fun t x hx ↦ by
  have h := hJ _ (positiveEndChart_mem_thricePuncturedSphereReal (q := q) (z := (max T₀ 1, t))
    (zero_lt_one.trans_le (le_max_right _ _))) x hx
  rwa [hJeq (max T₀ 1, t) (le_max_left _ _)] at h

/-- The positive end chart inverts the signed end coordinates `(±Re ζ_q, ±Im ζ_q)` at every point
`z` other than the center of the end `q`. -/
theorem positiveEndChart_endSign_mul_endCoord {q : Puncture} {z : ℝ × ℝ}
    (hw : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    positiveEndChart q (q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re,
      q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).im) = z := by
  rw [positiveEndChart_mk, endSign_mul_endSign_mul, endSign_mul_endSign_mul, endChart_mk,
    Complex.re_add_im, q.cylindricalEndLift_endCoord hw, ContinuousLinearEquiv.apply_symm_apply]

/-- The signed end coordinates of the image of `y` under the positive end chart are `y`, up to an
integer shift of the angular coordinate. -/
theorem exists_endCoord_positiveEndChart (q : Puncture) (y : ℝ × ℝ) :
    ∃ k : ℤ,
      q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm (positiveEndChart q y))).re = y.1 ∧
      q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm (positiveEndChart q y))).im =
        y.2 + k := by
  obtain ⟨s, t⟩ := y
  obtain ⟨k, hk⟩ :=
    q.exists_endCoord_cylindricalEndLift (↑(q.endSign * s) + ↑(q.endSign * t) * Complex.I)
  rw [positiveEndChart_mk, endChart_mk, ContinuousLinearEquiv.symm_apply_apply, hk]
  rcases q.endSign_eq_one_or_eq_neg_one with h | h
  exacts [⟨k, by simp [h]⟩, ⟨-k, by simp [h, add_comm]⟩]

/-- The positive end chart is an open map. -/
theorem isOpenMap_positiveEndChart (q : Puncture) : IsOpenMap (positiveEndChart q) := by
  convert ((Complex.equivRealProdCLM.toHomeomorph.isOpenMap.comp
    q.isOpenMap_cylindricalEndLift).comp Complex.equivRealProdCLM.symm.toHomeomorph.isOpenMap).comp
      (Homeomorph.smulOfNeZero _ q.endSign_ne_zero).isOpenMap using 1
  funext z
  simp [positiveEndChart_apply, endChart_apply]

/-- The positive end chart is injective on every band `ℝ × [t₀, t₀ + 1)` of angular width one. -/
theorem injOn_positiveEndChart (q : Puncture) (t₀ : ℝ) :
    InjOn (positiveEndChart q) (univ ×ˢ Ico t₀ (t₀ + 1)) := by
  intro a ha b hb hab
  -- The reflection `v ↦ ±v` keeps the angular coordinates within distance one of each other, so
  -- both reflected points lie in the band of width one starting at the smaller of them.
  obtain ⟨hab₁, hab₂⟩ := abs_sub_lt_iff.1 (show |q.endSign * a.2 - q.endSign * b.2| < 1 by
    rw [← mul_sub, abs_mul, abs_endSign, one_mul, abs_sub_lt_iff]
    constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2])
  refine smul_right_injective _ q.endSign_ne_zero (injOn_endChart_univ_prod_Ico q
    (min (q.endSign * a.2) (q.endSign * b.2)) ⟨mem_univ _, ?_, ?_⟩ ⟨mem_univ _, ?_, ?_⟩ hab) <;>
    simp only [Prod.smul_snd, smul_eq_mul] <;>
    rcases min_cases (q.endSign * a.2) (q.endSign * b.2) with h | h <;> linarith [h.1, h.2]

/-! ### Heights of the input ends near their centers -/

/-- On the punctured disc `0 < ‖w - c_q‖ ≤ exp (-2πr) / 2` about the center of an input end `q`,
the height of that end is at least `r`. -/
theorem le_fst_positiveEndCoord_of_norm_sub_endCenter_le {q : Puncture} (hq : q ≠ inf) {r : ℝ}
    {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter)
    (h : ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ≤ exp (-(2 * π * r)) / 2) :
    r ≤ (positiveEndCoord q z).1 := by
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul]
  exact le_re_endCoord_of_norm_sub_endCenter_le hq hz h

/-- Beyond the height `r` of an input end `q`, a point lies in the open disc
`‖w - c_q‖ < exp (-2πr) / 2` about its center. -/
theorem norm_sub_endCenter_lt_of_lt_fst_positiveEndCoord {q : Puncture} (hq : q ≠ inf) {r : ℝ}
    {z : ℝ × ℝ} (h : r < (positiveEndCoord q z).1) :
    ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ < exp (-(2 * π * r)) / 2 := by
  by_cases hz : Complex.equivRealProdCLM.symm z = q.endCenter
  · rw [hz, sub_self, norm_zero]
    positivity
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at h
  exact not_le.1 fun h' ↦ h.not_ge ((re_endCoord_le_iff hq hz).2 h')

/-! ### The positive end coordinates invert the positive end chart -/

/-- Away from the center of the end, the positive end chart inverts the positive end coordinates. -/
theorem positiveEndChart_positiveEndCoord (q : Puncture) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    positiveEndChart q (positiveEndCoord q z) = z := by
  rw [positiveEndChart_apply, positiveEndCoord_apply, smul_smul, endSign_mul_self, one_smul,
    endChart_apply, ContinuousLinearEquiv.symm_apply_apply, q.cylindricalEndLift_endCoord hz,
    ContinuousLinearEquiv.apply_symm_apply]

/-- On a finite end `q`, a point other than the center `c_q` of the end lies on the circle of its
height `s`, the longitudinal positive end coordinate: its distance from `c_q` is `r_q(s)`. -/
theorem norm_equivRealProdCLM_symm_sub_endCenter_of_ne_inf {q : Puncture} (hq : q ≠ inf)
    {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ = q.endRadius (positiveEndCoord q z).1 := by
  rw [← norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter_of_ne_inf hq,
    positiveEndChart_positiveEndCoord q hz]

/-- Beyond a positive height of an end, the positive end chart inverts the end coordinates. -/
theorem positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord {q : Puncture} {z : ℝ × ℝ}
    (hz : 0 < (positiveEndCoord q z).1) : positiveEndChart q (positiveEndCoord q z) = z :=
  positiveEndChart_positiveEndCoord q
    (q.ne_endCenter_of_endSign_mul_re_endCoord_pos (by rwa [← fst_positiveEndCoord]))

/-- A point beyond a positive height of an end lies on the pair of pants `S`. -/
theorem mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord {q : Puncture} {z : ℝ × ℝ}
    (hz : 0 < (positiveEndCoord q z).1) : z ∈ thricePuncturedSphereReal :=
  positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord hz ▸
    positiveEndChart_mem_thricePuncturedSphereReal hz

/-- The positive end coordinates recover a point of the cylinder from its image under the positive
end chart, up to an integer shift of the angular coordinate. -/
theorem exists_positiveEndCoord_positiveEndChart (q : Puncture) (ζ : ℝ × ℝ) :
    ∃ k : ℤ, positiveEndCoord q (positiveEndChart q ζ) = ζ + (0, (k : ℝ)) := by
  obtain ⟨k, hk⟩ :=
    q.exists_endCoord_cylindricalEndLift (Complex.equivRealProdCLM.symm (q.endSign • ζ))
  -- The shift `k i` of the end coordinate becomes the shift `±k` of the positive coordinates.
  have h : positiveEndCoord q (positiveEndChart q ζ) = ζ + (0, q.endSign * k) := by
    rw [positiveEndCoord_apply, positiveEndChart_apply, equivRealProdCLM_symm_endChart, hk]
    ext <;> simp [Complex.equivRealProdCLM_symm_apply, mul_add, ← mul_assoc]
  rcases q.endSign_eq_one_or_eq_neg_one with hσ | hσ
  · exact ⟨k, by rw [h, hσ, one_mul]⟩
  · exact ⟨-k, by rw [h, hσ]; push_cast; ring_nf⟩

/-- The positive end coordinates recover the longitudinal coordinate of a point of the cylinder
from its image under the positive end chart. -/
@[simp]
theorem fst_positiveEndCoord_positiveEndChart (q : Puncture) (ζ : ℝ × ℝ) :
    (positiveEndCoord q (positiveEndChart q ζ)).1 = ζ.1 := by
  obtain ⟨k, hk⟩ := exists_positiveEndCoord_positiveEndChart q ζ
  simp [hk]

/-- A point of the part `s > 0` of an end `p` lies in `S`, at a nonpositive height of every other
end `q`. -/
theorem positiveEndChart_mem_and_fst_positiveEndCoord_nonpos {p q : Puncture} (hpq : p ≠ q)
    {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    positiveEndChart p ζ ∈ thricePuncturedSphereReal ∧
      (positiveEndCoord q (positiveEndChart p ζ)).1 ≤ 0 :=
  ⟨positiveEndChart_mem_thricePuncturedSphereReal hζ,
    fst_positiveEndCoord_nonpos_of_ne hpq (by rwa [fst_positiveEndCoord_positiveEndChart])⟩

/-- The signed longitudinal coordinate `±Re ζ_q` of the end `q` at the point `φ'_q(ζ)` is
`ζ.1`. -/
@[simp]
theorem endSign_mul_re_endCoord_positiveEndChart (q : Puncture) (ζ : ℝ × ℝ) :
    q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm (positiveEndChart q ζ))).re = ζ.1 := by
  rw [← fst_positiveEndCoord, fst_positiveEndCoord_positiveEndChart]

/-- A map of period one in the angular coordinate, read in the positive end coordinates of an end
and then in its positive end chart, is the map itself. -/
theorem comp_positiveEndCoord_positiveEndChart {α : Type*} {ξ : ℝ × ℝ → α}
    (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) (q : Puncture) :
    (ξ ∘ positiveEndCoord q) ∘ positiveEndChart q = ξ := by
  funext ζ
  obtain ⟨k, hk⟩ := exists_positiveEndCoord_positiveEndChart q ζ
  rw [comp_apply, comp_apply, hk]
  simpa using (periodic_zero_prodMk_iff.2 hξp).zsmul k ζ

/-- The **band coordinates** of a point `z` in the positive end chart of `q`: its positive end
coordinates `(s, t)` (`TauCeti.Floer.positiveEndCoord`) with the angular coordinate reduced to
`[0, 1)`. Away from the center of the end they invert the positive end chart on the band
`ℝ × [0, 1)` (`positiveEndChart_endBandCoord`, `endBandCoord_positiveEndChart`). -/
noncomputable def endBandCoord (q : Puncture) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2)

theorem endBandCoord_apply (q : Puncture) (z : ℝ × ℝ) :
    endBandCoord q z = ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2) := (rfl)

/-- The band coordinates lie in the band `ℝ × [0, 1)`. -/
theorem endBandCoord_mem (q : Puncture) (z : ℝ × ℝ) :
    endBandCoord q z ∈ (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1 :=
  ⟨mem_univ _, Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- The band coordinates are measurable. -/
theorem measurable_endBandCoord (q : Puncture) : Measurable (endBandCoord q) := by
  rw [funext (endBandCoord_apply q)]
  exact (measurable_positiveEndCoord q).fst.prodMk
    (measurable_fract.comp (measurable_positiveEndCoord q).snd)

/-- A map of period one in the angular coordinate takes the same value at the positive end
coordinates and at the band coordinates of a point. -/
theorem apply_positiveEndCoord_eq_apply_endBandCoord {α : Type*} {ξ : ℝ × ℝ → α}
    (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) (q : Puncture) (z : ℝ × ℝ) :
    ξ (positiveEndCoord q z) = ξ (endBandCoord q z) := by
  rw [endBandCoord_apply, Periodic.apply_fract (f := fun t ↦ ξ (_, t)) (hξp _), Prod.mk.eta]

/-- Away from the center of the end, the positive end chart inverts the band coordinates. -/
theorem positiveEndChart_endBandCoord (q : Puncture) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    positiveEndChart q (endBandCoord q z) = z := by
  rw [← apply_positiveEndCoord_eq_apply_endBandCoord (positiveEndChart_add_one q),
    positiveEndChart_positiveEndCoord q hz]

/-- The band coordinates invert the positive end chart on the band `ℝ × [0, 1)`. -/
theorem endBandCoord_positiveEndChart (q : Puncture) {ζ : ℝ × ℝ} (hζ : ζ.2 ∈ Ico (0 : ℝ) 1) :
    endBandCoord q (positiveEndChart q ζ) = ζ := by
  obtain ⟨k, hk⟩ := exists_positiveEndCoord_positiveEndChart q ζ
  rw [endBandCoord_apply, hk]
  ext
  · simp
  · simp [Int.fract_eq_self.2 hζ]

/-- The image of the band `ℝ × [0, 1)` under the positive end chart is the plane with the center
of the end removed. -/
theorem image_positiveEndChart_univ_prod_Ico (q : Puncture) :
    positiveEndChart q '' ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1) =
      {z | Complex.equivRealProdCLM.symm z ≠ q.endCenter} := Set.ext fun z ↦
  ⟨fun ⟨ζ, _, hζ⟩ ↦ hζ ▸ equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ,
    fun hz ↦ ⟨_, endBandCoord_mem q z, positiveEndChart_endBandCoord q hz⟩⟩

/-- Every point of `S` lies in the truncation `S_T` or, for some end `q`, in the image under the
positive end chart `φ'_q` of the band `(T, ∞) × [0, 1)`. -/
theorem subset_preimage_truncation_union_iUnion_image_positiveEndChart (T : ℝ) :
    thricePuncturedSphereReal ⊆ Complex.equivRealProdCLM.symm ⁻¹' truncation T ∪
      ⋃ q, positiveEndChart q '' (Ioi T ×ˢ Ico 0 1) := by
  refine fun z hz ↦ (mem_union _ _ _).2 <| or_iff_not_imp_left.2 fun hzT ↦ ?_
  obtain ⟨q, hq⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzT
  set ζ := positiveEndCoord q z
  -- Move the angular coordinate into `[0, 1)` by an integer shift.
  have hper : Periodic (fun t ↦ positiveEndChart q (ζ.1, t)) 1 := positiveEndChart_add_one q ζ.1
  have h := hper.sub_int_mul_eq (x := ζ.2) ⌊ζ.2⌋
  rw [mul_one, ← Int.fract] at h
  refine mem_iUnion.2 ⟨q, (ζ.1, Int.fract ζ.2), ⟨hq, Int.fract_nonneg _, Int.fract_lt_one _⟩,
    h.trans ?_⟩
  exact positiveEndChart_positiveEndCoord q
    (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)

/-- A function vanishes in the positive end chart of `q` beyond a height bound on its support. -/
theorem comp_positiveEndChart_eventuallyEq_zero_of_le {M : Type*} [Zero M] {f : ℝ × ℝ → M}
    {q : Puncture} {N : ℝ} (hN : ∀ z ∈ tsupport f, (positiveEndCoord q z).1 ≤ N) {ζ : ℝ × ℝ}
    (hζ : N < ζ.1) : f ∘ positiveEndChart q =ᶠ[nhds ζ] 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ] with ζ' hζ'
  refine image_eq_zero_of_notMem_tsupport (f := f) fun h ↦ absurd hζ' (not_lt.2 ?_)
  simpa only [fst_positiveEndCoord_positiveEndChart] using hN _ h

/-- A function vanishing on `S` beyond the height `R` of the end `q` vanishes, in the positive end
chart of `q`, near every point `ζ` with `ζ.1 > max R 0`. -/
theorem comp_positiveEndChart_eventuallyEq_zero_of_max_lt {M : Type*} [Zero M] {f : ℝ × ℝ → M}
    {q : Puncture} {R : ℝ}
    (hf : ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 → f z = 0) {ζ : ℝ × ℝ}
    (hζ : max R 0 < ζ.1) : f ∘ positiveEndChart q =ᶠ[nhds ζ] 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ] with ξ hξ
  exact hf _ (positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right R 0).trans_lt hξ))
    (by rw [fst_positiveEndCoord_positiveEndChart]; exact (le_max_left R 0).trans hξ.le)

/-- A function with compact support avoiding the center of the end `q`, for instance with compact
support in `S`, vanishes, in the positive end chart of `q`, near every point beyond some height. -/
theorem exists_forall_comp_positiveEndChart_eventuallyEq_zero {M : Type*} [Zero M]
    {f : ℝ × ℝ → M} {q : Puncture} (hfc : HasCompactSupport f)
    (hf : ∀ z ∈ tsupport f, Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ∃ N, ∀ ζ : ℝ × ℝ, N < ζ.1 → f ∘ positiveEndChart q =ᶠ[nhds ζ] 0 := by
  -- The longitudinal positive end coordinate is bounded on the support of `f`.
  obtain ⟨N, hN⟩ := hfc.isCompact.exists_bound_of_continuousOn fun z hz ↦
    (continuousAt_fst_positiveEndCoord q (hf z hz)).continuousWithinAt
  exact ⟨N, fun _ ↦ comp_positiveEndChart_eventuallyEq_zero_of_le fun z hz ↦
    (Real.le_norm_self _).trans (hN z hz)⟩

/-- The Hamiltonian of the end `q` in its positive end chart: `H'_q(t, x) = ±H_q(±t, x)` with the
sign of the end. It is `H_q` on the input ends and `(t, x) ↦ -H_∞(-t, x)` on the output end. -/
noncomputable def positiveEndHamiltonian {X : Type*} (H : Puncture → ℝ → X → ℝ) (q : Puncture)
    (t : ℝ) (x : X) : ℝ := q.endSign * H q (q.endSign * t) x

theorem positiveEndHamiltonian_apply {X : Type*} (H : Puncture → ℝ → X → ℝ) (q : Puncture)
    (t : ℝ) (x : X) : positiveEndHamiltonian H q t x = q.endSign * H q (q.endSign * t) x := (rfl)

/-- The end Hamiltonian at the end `q` only depends on the Hamiltonian `H_q` of that end. -/
theorem positiveEndHamiltonian_congr {X : Type*} {G H : Puncture → ℝ → X → ℝ} {q : Puncture}
    (h : G q = H q) : positiveEndHamiltonian G q = positiveEndHamiltonian H q :=
  funext₂ fun t x ↦ by rw [positiveEndHamiltonian_apply, positiveEndHamiltonian_apply, h]

/-- The end Hamiltonian of Hamiltonians chosen end by end from `H` on `s` and from `G` elsewhere is
chosen in the same way. -/
theorem positiveEndHamiltonian_piecewise {X : Type*} (s : Finset Puncture)
    (H G : Puncture → ℝ → X → ℝ) (p : Puncture) :
    positiveEndHamiltonian (s.piecewise H G) p =
      s.piecewise (positiveEndHamiltonian H) (positiveEndHamiltonian G) p := by
  by_cases hp : p ∈ s
  · rw [Finset.piecewise_eq_of_mem _ _ _ hp,
      positiveEndHamiltonian_congr (Finset.piecewise_eq_of_mem _ _ _ hp)]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hp,
      positiveEndHamiltonian_congr (Finset.piecewise_eq_of_notMem _ _ _ hp)]

/-- On an input end, the end Hamiltonian in the positive end chart is `H_q`. -/
theorem positiveEndHamiltonian_of_endSign_eq_one {X : Type*} (H : Puncture → ℝ → X → ℝ)
    {q : Puncture} (h : q.endSign = 1) : positiveEndHamiltonian H q = H q :=
  funext₂ fun t x ↦ by simp only [positiveEndHamiltonian_apply, h, one_mul]

/-- On the output end, the end Hamiltonian in the positive end chart is the reversed Hamiltonian
`(t, x) ↦ -H_q(-t, x)`. -/
theorem positiveEndHamiltonian_of_endSign_eq_neg_one {X : Type*} (H : Puncture → ℝ → X → ℝ)
    {q : Puncture} (h : q.endSign = -1) : positiveEndHamiltonian H q = fun t x ↦ -H q (-t) x :=
  funext₂ fun t x ↦ by simp only [positiveEndHamiltonian_apply, h, neg_one_mul]

/-- On the output end, the end Hamiltonian of the Hamiltonians whose only nonzero one is the output
Hamiltonian `G` is the reversed Hamiltonian `(t, x) ↦ -G(-t, x)`: the case of
`positiveEndHamiltonian_of_endSign_eq_neg_one`. -/
@[simp]
theorem positiveEndHamiltonian_single_inf {X : Type*} (G : ℝ → X → ℝ) :
    positiveEndHamiltonian (Pi.single (M := fun _ : Puncture ↦ ℝ → X → ℝ) inf G) inf =
      fun t x ↦ -G (-t) x := by
  rw [positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf, Pi.single_eq_same]

/-- Passing to the positive end chart twice gives back the end Hamiltonian:
`(H'_q)'(t, x) = ±(±H_q(±(±t), x)) = H_q(t, x)`. -/
@[simp]
theorem positiveEndHamiltonian_positiveEndHamiltonian {X : Type*} (H : Puncture → ℝ → X → ℝ)
    (q : Puncture) : positiveEndHamiltonian (positiveEndHamiltonian H) q = H q :=
  funext₂ fun t x ↦ by simp only [positiveEndHamiltonian_apply, endSign_mul_endSign_mul]

theorem periodic_positiveEndHamiltonian {X : Type*} {H : Puncture → ℝ → X → ℝ} {q : Puncture}
    (hH : Periodic (H q) 1) : Periodic (positiveEndHamiltonian H q) 1 := by
  refine fun t ↦ funext fun x ↦ ?_
  rcases q.endSign_eq_one_or_eq_neg_one with h | h <;>
    simp only [positiveEndHamiltonian_apply, h, mul_add, mul_one, one_mul, neg_one_mul,
      ← sub_eq_add_neg, hH.sub_eq, hH _]

theorem contDiff_uncurry_positiveEndHamiltonian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Puncture → ℝ → E → ℝ} {q : Puncture} {n : WithTop ℕ∞}
    (hH : ContDiff ℝ n (uncurry (H q))) : ContDiff ℝ n (uncurry (positiveEndHamiltonian H q)) :=
  contDiff_const.mul (hH.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))

/-- The Hamiltonian `(s, t) ↦ H'_q(t)` of the end datum, constant in `s`, is `Cⁿ` when `H_q` is. -/
theorem contDiff_uncurry_positiveEndHamiltonian_snd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Puncture → ℝ → E → ℝ} {q : Puncture} {n : WithTop ℕ∞}
    (hH : ContDiff ℝ n (uncurry (H q))) :
    ContDiff ℝ n (uncurry fun p : ℝ × ℝ ↦ positiveEndHamiltonian H q p.2) :=
  (contDiff_uncurry_positiveEndHamiltonian hH).comp (contDiff_fst.snd.prodMk contDiff_snd)

/-- The positive end Hamiltonian of a `Cⁿ` end Hamiltonian on a manifold is `Cⁿ`. -/
theorem contMDiff_uncurry_positiveEndHamiltonian {E G M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M]
    [ChartedSpace G M] {H : Puncture → ℝ → M → ℝ} {q : Puncture} {n : WithTop ℕ∞}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (uncurry (H q))) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (uncurry (positiveEndHamiltonian H q)) :=
  contMDiff_uncurry_const_mul_comp_const_mul q.endSign hH

/-- A `1`-periodic loop read with the time `±t` of an end is `1`-periodic. -/
theorem periodic_comp_endSign_mul {α : Type*} {q : Puncture} {x : ℝ → α} (hx : Periodic x 1) :
    Periodic (fun t ↦ x (q.endSign * t)) 1 := by
  have h := hx.const_mul q.endSign
  rw [inv_endSign, mul_one] at h
  rcases q.endSign_eq_one_or_eq_neg_one with hσ | hσ
  · simpa only [hσ] using h
  · simpa only [hσ, neg_neg] using h.neg

/-- A loop `J_t` of structures whose values `J_{±t}`, with the sign of the end `q`, are far out on
the end those of `J` in the positive end chart, has period one. This is
`TauCeti.Floer.periodic_of_forall_positiveEndChart_eq` for data read in the end chart `φ_q`. -/
theorem periodic_of_forall_positiveEndChart_eq_endSign_mul {α : Type*} {J : ℝ × ℝ → α} {Je : ℝ → α}
    (q : Puncture) {R : ℝ}
    (hJ : ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → J (positiveEndChart q ζ) = Je (q.endSign * ζ.2)) :
    Periodic Je 1 := by
  simpa only [endSign_mul_endSign_mul] using periodic_comp_endSign_mul (q := q)
    (periodic_of_forall_positiveEndChart_eq (Je := fun t ↦ Je (q.endSign * t)) q hJ)

/-- If the almost complex structures `J(z, x)` are `Cⁿ` jointly in `(z, x)` on `S × V`, and beyond
`T₀` their readings in the positive end chart `φ'_q` are `J_e(±t, x)`, with the sign of the end,
then `J_e` is `Cⁿ` jointly in `(t, x)`. This is
`TauCeti.Floer.contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq` for data read in the
end chart `φ_q`. -/
theorem contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq_endSign_mul
    [FiniteDimensional ℝ V] {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V} {q : Puncture} {T₀ : ℝ} {n : WithTop ℕ∞}
    (hJ : ContDiffOn ℝ n (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Je (q.endSign * ζ.2)) :
    ContDiff ℝ n (fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) := by
  have h := (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq
    (Je := fun t ↦ Je (q.endSign * t)) hJ hJeq).comp
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd :
        ContDiff ℝ n fun p : ℝ × V ↦ (q.endSign * p.1, p.2))
  simpa only [endSign_mul_endSign_mul, Function.comp_def] using h

/-- If the structures `J(z, x)` have a property `P` for `z ∈ S` and `x ∈ B`, and beyond `T₀` their
readings in the positive end chart `φ'_q` are `J_e(±t, x)`, with the sign of the end, then
`J_e(t, x)` has the property `P` for every `t` and every `x ∈ B`. This is
`TauCeti.Floer.forall_apply_of_forall_positiveEndChart_eq` for data read in the end chart `φ_q`. -/
theorem forall_apply_of_forall_positiveEndChart_eq_endSign_mul {X Y : Type*} {J : ℝ × ℝ → X → Y}
    {Je : ℝ → X → Y} {B : Set X} {q : Puncture} {T₀ : ℝ} (P : Y → Prop)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, P (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Je (q.endSign * ζ.2)) (t : ℝ) :
    ∀ x ∈ B, P (Je t x) := by
  simpa only [endSign_mul_endSign_mul] using forall_apply_of_forall_positiveEndChart_eq
    (Je := fun t ↦ Je (q.endSign * t)) P hJ hJeq (q.endSign * t)

/-- The pullback of a perturbation along the positive end chart is the pullback along the end
chart at the reflected point, multiplied by the sign of the end. -/
theorem perturbationPullback_positiveEndChart {X : Type*} {K : ℂ → X → ℂ →L[ℝ] ℝ} (q : Puncture)
    (v ζ : ℝ × ℝ) (x : X) :
    perturbationPullback (positiveEndChart q)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v ζ x =
      q.endSign * perturbationPullback (endChart q)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v (q.endSign • ζ) x := by
  simp only [perturbationPullback_apply, fderiv_positiveEndChart_apply, positiveEndChart_apply,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Where `K = H_q(t) dt` on the end `q`, its pullback along the positive end chart sends `∂_s`
to `0`. -/
theorem perturbationPullback_positiveEndChart_stdComplexLineReal_of_le {X : Type*}
    {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → X → ℝ} {T₀ : ℝ} {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (x : X) :
    perturbationPullback (positiveEndChart q)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineReal ζ x =
      0 := by
  rw [perturbationPullback_positiveEndChart,
    perturbationPullback_endChart_stdComplexLineReal_of_le hKH (by simpa [← mul_assoc] using hζ),
    mul_zero]

/-- Where `K = H_q(t) dt` on the end `q`, its pullback along the positive end chart sends `∂_t`
to the end Hamiltonian `H'_q(t)` of the positive end. -/
theorem perturbationPullback_positiveEndChart_stdComplexLineImag_of_le {X : Type*}
    {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → X → ℝ} {T₀ : ℝ} {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (x : X) :
    perturbationPullback (positiveEndChart q)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineImag ζ x =
      positiveEndHamiltonian H q ζ.2 x := by
  rw [perturbationPullback_positiveEndChart,
    perturbationPullback_endChart_stdComplexLineImag_of_le hKH hH
      (by simpa [← mul_assoc] using hζ), positiveEndHamiltonian_apply, Prod.smul_snd, smul_eq_mul]

/-- A map `Cⁿ` at the points of `S × M` is `Cⁿ` read in the positive end chart at a fixed positive
height `s`: `(t, x) ↦ f(φ'_q(s, t), x)` is `Cⁿ` on `ℝ × M`. -/
theorem contMDiff_comp_positiveEndChart {E G M EN GN N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M]
    [ChartedSpace G M] [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace GN]
    {IN : ModelWithCorners ℝ EN GN} [TopologicalSpace N] [ChartedSpace GN N] {n : WithTop ℕ∞}
    {f : (ℝ × ℝ) × M → N}
    (hf : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) IN n f (z, x))
    (q : Puncture) {s : ℝ} (hs : 0 < s) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) IN n fun p : ℝ × M ↦ f (positiveEndChart q (s, p.1), p.2) :=
  fun p ↦ (hf _ (positiveEndChart_mem_thricePuncturedSphereReal (z := (s, p.1)) hs) p.2).comp p
    (((((contDiff_positiveEndChart q n).comp (contDiff_const.prodMk contDiff_id)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd) p)

/-- **The end Hamiltonian is as regular as the perturbation.** Where `K = H_q(t) dt` on the end `q`
and the components of `K` are `Cⁿ` on `S × M`, the end Hamiltonian `H'_q(t, x)` of the positive
end is `Cⁿ` on `ℝ × M`: it is the pullback of `K` to `∂_t` at a fixed height of the end. -/
theorem contMDiff_uncurry_positiveEndHamiltonian_of_contMDiffAt {E G M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
    [TopologicalSpace M] [ChartedSpace G M] {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ}
    {T₀ : ℝ} {q : Puncture} {n : WithTop ℕ∞}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1)
    (hK : ∀ v : ℂ, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
        (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, x)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) n (uncurry (positiveEndHamiltonian H q)) := by
  have hs : 0 < max T₀ 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) n
      fun p : ℝ × M ↦ fderiv ℝ (positiveEndChart q) (max T₀ 1, p.1) stdComplexLineImag :=
    ((((contDiff_positiveEndChart q (n + 1)).fderiv_right le_rfl).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const).contMDiff.comp contMDiff_fst
  refine (((contDiff_fst.contMDiff.comp hv).mul (contMDiff_comp_positiveEndChart (hK 1) q hs)).add
    ((contDiff_snd.contMDiff.comp hv).mul
      (contMDiff_comp_positiveEndChart (hK Complex.I) q hs))).congr fun p ↦ ?_
  rw [uncurry_apply_pair, ← perturbationPullback_positiveEndChart_stdComplexLineImag_of_le hKH hH
    (ζ := (max T₀ 1, p.1)) (le_max_left _ _), perturbationPullback_apply]
  simp only [Pi.add_apply, Pi.mul_apply, comp_apply]

/-- Where `K = H_q(t) dt` on the end `q`, its pullback along the positive end chart is
`H'_q(t) dt`: it sends a vector `w` to the multiple of the end Hamiltonian `H'_q(t)` of the positive
end by the second component of `w`. -/
theorem perturbationPullback_positiveEndChart_of_le {X : Type*}
    {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → X → ℝ} {T₀ : ℝ} {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (w : ℝ × ℝ) (x : X) :
    perturbationPullback (positiveEndChart q)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w ζ x =
      positiveEndHamiltonian H q ζ.2 x * w.2 := by
  have hs := perturbationPullback_positiveEndChart_stdComplexLineReal_of_le hKH hζ x
  have ht := perturbationPullback_positiveEndChart_stdComplexLineImag_of_le hKH hH hζ x
  rw [perturbationPullback_apply, stdComplexLineReal_eq] at hs
  rw [perturbationPullback_apply, stdComplexLineImag_eq] at ht
  have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by simp
  rw [perturbationPullback_apply, hw, map_add, map_smul, map_smul, ← ht]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination w.1 * hs

/-- Where `K = H_q(t) dt` on the end `q`, each component of `K` at the point `φ'_q(ζ)` of the end is
a constant multiple of the end Hamiltonian `H_q(t₀)`, for the end coordinate `t₀` of the point. -/
theorem perturbation_positiveEndChart_eq_mul_of_le {X : Type*}
    {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → X → ℝ} {T₀ : ℝ} {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (x : X) (v : ℂ) :
    K (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x v =
      q.endAngularForm (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) v *
        H q (q.endCoord (Complex.equivRealProdCLM.symm (positiveEndChart q ζ))).im x := by
  rw [hKH _ x (by simpa [positiveEndChart_apply, re_endCoord_endChart, ← mul_assoc] using hζ),
    smul_apply, smul_eq_mul, mul_comm]

/-- Where `K = H_q(t) dt` on the end `q` and the Hamiltonians `H_q(t)` are differentiable, the
components of `K` at the point `φ'_q(ζ)` of the end are differentiable in the target point. -/
theorem differentiableAt_perturbation_positiveEndChart {K : ℂ → V → ℂ →L[ℝ] ℝ} {T₀ : ℝ}
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hHd : ∀ t, Differentiable ℝ (H q t)) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (v : ℂ)
    (y : V) :
    DifferentiableAt ℝ (fun x ↦ K (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x v)
      y := by
  simp only [perturbation_positiveEndChart_eq_mul_of_le hKH hζ]
  exact ((hHd _) y).const_mul _

/-- If the components `K(z)(1)` and `K(z)(i)` of a perturbation in the global coordinate are `Cⁿ`
jointly on `S × X`, then so is `K(z)(v)` for every vector `v`, at the points over `S`. -/
theorem contDiffAt_uncurry_perturbation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : ℂ → X → ℂ →L[ℝ] ℝ} {n : WithTop ℕ∞}
    (hKs : ContDiffOn ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ)) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) (x : X)
    (v : ℂ) :
    ContDiffAt ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x) := by
  have hn : thricePuncturedSphereReal ×ˢ univ ∈ nhds (z, x) :=
    (isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds ⟨hz, mem_univ x⟩
  have hv : (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) = fun p ↦
      v.re • (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1) p +
        v.im • (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) p :=
    funext fun p ↦
      (K (Complex.equivRealProdCLM.symm p.1) p.2).apply_eq_re_smul_one_add_im_smul_I v
  rw [hv]
  exact ((hKs.contDiffAt hn).const_smul _).add ((hKt.contDiffAt hn).const_smul _)

/-- **End Hamiltonians read off a perturbation regular on `S` are as regular.** If `K` is
`H_q(t) dt` beyond `T₀` on the end `q`, with `H_q` of period one in `t`, and the two components of
`K` are `Cⁿ` jointly on `S × X`, then `H_q` is `Cⁿ` jointly in `(t, x)`. -/
theorem contDiff_uncurry_of_forall_eq_smul_endAngularForm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → X → ℝ} {T₀ : ℝ} {q : Puncture}
    {n : WithTop ℕ∞}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1)
    (hKs : ContDiffOn ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ)) :
    ContDiff ℝ n (uncurry (H q)) := by
  -- Far out on the end, `H'_q(t)` is the `dt` component of the pullback of `K` along `φ'_q`, at
  -- the height `max T₀ 1`, where the chart lands in `S`.
  have hH' : ContDiff ℝ n (uncurry (positiveEndHamiltonian H q)) :=
    contDiff_uncurry_of_perturbationPullback_eq (s₀ := max T₀ 1) (contDiff_positiveEndChart q _)
      (fun _ ↦ positiveEndChart_mem_thricePuncturedSphereReal
        (zero_lt_one.trans_le (le_max_right _ _))) hKs hKt fun t ↦
        funext (perturbationPullback_positiveEndChart_stdComplexLineImag_of_le hKH hH
          (ζ := (max T₀ 1, t)) (le_max_left _ _))
  -- Passing to the positive end chart twice gives back `H_q`.
  simpa using contDiff_uncurry_positiveEndHamiltonian (H := positiveEndHamiltonian H) hH'

/-- **Positive end Hamiltonians read off a perturbation regular on `S` are as regular.** If `K` is
`H_q(t) dt` beyond `T₀` on the end `q`, with `H_q` of period one in `t`, and the two components of
`K` are `Cⁿ` jointly on `S × X`, then `H'_q` is `Cⁿ` jointly in `(t, x)`. -/
theorem contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → X → ℝ}
    {T₀ : ℝ} {q : Puncture} {n : WithTop ℕ∞}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1)
    (hKs : ContDiffOn ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ)) :
    ContDiff ℝ n (uncurry (positiveEndHamiltonian H q)) :=
  contDiff_uncurry_positiveEndHamiltonian
    (contDiff_uncurry_of_forall_eq_smul_endAngularForm hKH hH hKs hKt)

/-- **End Hamiltonians read off data that are the pair-of-pants perturbation on an end.** If the
components `K_s` and `K_t` are `Cⁿ` jointly on `S × X`, and beyond the height `R₁` of the end `q`
they are those of the pair-of-pants perturbation of `H`, with `H_q` of period one in `t`, then `H_q`
is `Cⁿ` jointly in `(t, x)`. -/
theorem contDiff_uncurry_of_forall_eq_pairOfPantsPerturbation {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ks Kt : ℝ × ℝ → X → ℝ} {H : Puncture → ℝ → X → ℝ} {R₁ : ℝ} {q : Puncture}
    {n : WithTop ℕ∞}
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hH : Periodic (H q) 1)
    (hKs : ContDiffOn ℝ n (uncurry Ks) (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ n (uncurry Kt) (thricePuncturedSphereReal ×ˢ univ)) :
    ContDiff ℝ n (uncurry (H q)) := by
  have hS (t : ℝ) : positiveEndChart q (max R₁ 2, t) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (two_pos.trans_le (le_max_right _ _))
  have hH' : ContDiff ℝ n (uncurry (positiveEndHamiltonian H q)) := by
    refine contDiff_uncurry_of_perturbationPullback_eq (s₀ := max R₁ 2)
      (contDiff_positiveEndChart q _) hS hKs hKt (v := stdComplexLineImag) fun t ↦ funext fun x ↦ ?_
    obtain ⟨hs, ht⟩ := hK _ (hS t)
      (by rw [fst_positiveEndCoord_positiveEndChart]; exact le_max_left _ _)
    rw [← perturbationPullback_positiveEndChart_stdComplexLineImag_of_le
      (fun w y hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm (H := H) hw y) hH
      (ζ := (max R₁ 2, t)) (le_max_right _ _) x]
    simp only [perturbationPullback_apply, hs, ht]
  simpa using contDiff_uncurry_positiveEndHamiltonian (H := positiveEndHamiltonian H) hH'

end Floer

end TauCeti
