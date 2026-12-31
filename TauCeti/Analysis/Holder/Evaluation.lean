/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.ContinuousMap.CompactFamily
public import TauCeti.Analysis.Holder.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Evaluating a family of Hölder functions at a moving point

Let `s` be a subset of a real normed space `V`, let `Ψ : P → C^{0,α}(s, Y)` be a family of bounded
`α`-Hölder functions (`TauCeti.HolderSpace`) depending on a parameter `p` in a real normed space
`P`, and let `u p w = Ψ p w` for `w ∈ s`. Evaluation at a fixed point is a continuous linear map,
so for each fixed `w` the map `p ↦ u p w` is as regular as `Ψ`. This file shows how regular the
map `(p, w) ↦ u p w` is jointly. For `α > 0` the evaluations depend Hölder continuously on the
point in the operator norm (`TauCeti.HolderSpace.holderWith_evalCLM`), and this is the only input
to the differentiability statements beyond the regularity of `Ψ` and of the slices `u p`.

* **Continuity.** If `Ψ` is continuous on `t`, then `(p, w) ↦ u p w` is continuous on `t ×ˢ s`
  (`TauCeti.HolderSpace.continuousOn_uncurry_of_apply_eq`), for any exponent; this needs only a
  topology on the parameter space and a metric on `V`.
* **Differentiability.** If `Ψ` has derivative `Ψ'` at `p` and the slice `u p` has derivative `D`
  at a point `w` of the interior of `s`, then `(p, w) ↦ u p w` has derivative
  `(h, k) ↦ (Ψ' h)(w) + D k` at `(p, w)`
  (`TauCeti.HolderSpace.hasFDerivAt_uncurry_of_apply_eq`). The only term not controlled by the
  two partial derivatives is `(Ψ' h)(w + k) - (Ψ' h)(w)`, of norm at most `‖Ψ'‖ ‖h‖ ‖k‖^α`, which
  is `o(‖(h, k)‖)` because `α > 0`.
* **Continuous differentiability.** If `Ψ` is `C¹` at `p` and the slices are differentiable near
  `(p, w)` with derivatives depending continuously on `(p, w)`, then `(p, w) ↦ u p w` is `C¹` at
  `(p, w)` (`TauCeti.HolderSpace.contDiffAt_one_uncurry_of_apply_eq`). When the derivatives of
  the slices are themselves the values of a continuous family of Hölder functions, their joint
  continuity is the continuity statement above.

* **Regularity on compact sets.** If `Ψ` is `C^n`, then `u` is a `C^n` family uniformly on compact
  subsets of `s` (`TauCeti.HolderSpace.contDiffOnCompacts_of_apply_eq`), for any exponent. This is
  the form in which higher joint regularity can be deduced from an equation for the slices.

The differentiability statements need `α > 0`: for `α = 0` the space contains every bounded
continuous function, and evaluations at distinct points are not close in the operator norm, however
close the points are.

Families of solutions of elliptic equations, such as pseudoholomorphic discs, are produced by the
implicit function theorem as smooth families of Hölder fields. The evaluation theorems above turn
any such family into a jointly continuously differentiable map of the parameter and the point, with
no equation needed. For solutions of an elliptic equation, `contDiffOnCompacts_of_apply_eq` gives
families that are `C^n` uniformly on compact sets, and for pseudoholomorphic discs
`TauCeti.contDiffOn_uncurry_of_fderiv_apply_I_eq` turns these into jointly `C^n` maps.
-/

public section

noncomputable section

open Asymptotics Filter Function Set
open scoped ContDiff NNReal Topology

namespace TauCeti

namespace HolderSpace

/-- **Joint continuity of a continuous family of Hölder functions.** If `Ψ` is continuous on `t`
and `u p w = Ψ p w` for `p ∈ t` and `w ∈ s`, then `(p, w) ↦ u p w` is continuous on `t ×ˢ s`.
This needs no positivity of the exponent: it is the joint continuity of evaluation on bounded
continuous functions. -/
theorem continuousOn_uncurry_of_apply_eq {α : ℝ≥0} {P V Y : Type*} [TopologicalSpace P]
    [MetricSpace V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Set V} {u : P → V → Y}
    {Ψ : P → HolderSpace α s Y} {t : Set P}
    (hΨ : ContinuousOn Ψ t) (hu : ∀ p ∈ t, ∀ w (hw : w ∈ s), u p w = Ψ p ⟨w, hw⟩) :
    ContinuousOn (uncurry u) (t ×ˢ s) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (t ×ˢ s).domRestrict (uncurry u) =
      fun x ↦ toBoundedContinuousFunctionCLM (Ψ x.val.1) ⟨x.val.2, x.property.2⟩ :=
    funext fun x ↦ (hu _ x.property.1 _ x.property.2).trans <| by
      rw [toBoundedContinuousFunctionCLM_apply, toBoundedContinuousFunction_apply]
  rw [h]
  exact (toBoundedContinuousFunctionCLM.continuous.comp
    (hΨ.comp_continuous (continuous_fst.comp continuous_subtypeVal)
      fun x : ↥(t ×ˢ s) ↦ x.property.1)).eval
    ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)

/-- **Smooth families of Hölder functions on compact sets.** If `Ψ` is `C^n` on `t` and
`u p w = Ψ p w` for `p ∈ t` and `w ∈ s`, then `u` is a `C^n` family on `t`, uniformly on compact
subsets of `s`. -/
theorem contDiffOnCompacts_of_apply_eq {α : ℝ≥0} {P V Y : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [MetricSpace V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Set V}
    {u : P → V → Y} {n : ℕ∞ω} {Ψ : P → HolderSpace α s Y} {t : Set P}
    (hΨ : ContDiffOn ℝ n Ψ t) (hu : ∀ p ∈ t, ∀ w (hw : w ∈ s), u p w = Ψ p ⟨w, hw⟩) :
    ContDiffOnCompacts ℝ n u t s := by
  refine contDiffOnCompacts_iff.2 fun K hK ↦ ?_
  let L : HolderSpace α s Y →L[ℝ] C(K, Y) :=
    ((ContinuousMap.linearIsometryBoundedOfCompact K Y
      ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (BoundedContinuousFunction.compContinuousCLM Y ℝ
          ⟨fun z : K ↦ (⟨z, hK z.property⟩ : s), by fun_prop⟩)).comp
      toBoundedContinuousFunctionCLM
  refine ⟨fun p ↦ L (Ψ p), hΨ.continuousLinearMap_comp L, fun p hp z ↦ ?_⟩
  simp [L, hu p hp z (hK z.property)]

variable {α : ℝ≥0} {P V Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {s : Set V} {u : P → V → Y}

/-- **Joint differentiability of a differentiable family of Hölder functions.** Let `Ψ` have
derivative `Ψ'` at `p`, let `u q w = Ψ q w` for `q` near `p` and `w ∈ s`, and let the slice `u p`
have derivative `D` at a point `w` with `s ∈ 𝓝 w`. Then `(q, v) ↦ u q v` has derivative
`(h, k) ↦ (Ψ' h)(w) + D k` at `(p, w)`. -/
theorem hasFDerivAt_uncurry_of_apply_eq (hα : 0 < α) {Ψ : P → HolderSpace α s Y}
    {Ψ' : P →L[ℝ] HolderSpace α s Y} {D : V →L[ℝ] Y} {p : P} {w : V} (hw : s ∈ 𝓝 w)
    (hΨ : HasFDerivAt Ψ Ψ' p) (hu : ∀ᶠ q in 𝓝 p, ∀ v (hv : v ∈ s), u q v = Ψ q ⟨v, hv⟩)
    (hD : HasFDerivAt (u p) D w) :
    HasFDerivAt (uncurry u) ((evalCLM ⟨w, mem_of_mem_nhds hw⟩ ∘L Ψ').coprod D) (p, w) := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  -- The cross term `‖Ψ'‖ ‖v - w‖^α` tends to zero.
  have hcross : Tendsto (fun x : P × V ↦ ‖Ψ'‖ * ‖x.2 - w‖ ^ (α : ℝ)) (𝓝 (p, w)) (𝓝 0) := by
    have h : Tendsto (fun x : P × V ↦ ‖x.2 - w‖) (𝓝 (p, w)) (𝓝 0) := by
      simpa using ((continuous_snd.sub (continuous_const (y := w))).norm.tendsto (p, w))
    simpa [Real.zero_rpow (NNReal.coe_pos.2 hα).ne'] using
      (h.rpow_const (Or.inr (NNReal.coe_nonneg α))).const_mul ‖Ψ'‖
  have hc3 : 0 < c / 3 := by positivity
  filter_upwards [(continuous_fst.tendsto (p, w)).eventually hu,
    (continuous_fst.tendsto (p, w)).eventually (isLittleO_iff.1 hΨ.isLittleO hc3),
    (continuous_snd.tendsto (p, w)).eventually (isLittleO_iff.1 hD.isLittleO hc3),
    (continuous_snd.tendsto (p, w)).eventually hw,
    hcross.eventually (ge_mem_nhds hc3)] with x hux hΨx hDx hsx hcx
  obtain ⟨q, v⟩ := x
  have hpw : w ∈ s := mem_of_mem_nhds hw
  have hup := hu.self_of_nhds
  set a : s := ⟨v, hsx⟩
  set b : s := ⟨w, hpw⟩
  set Δ : HolderSpace α s Y →L[ℝ] Y := evalCLM a - evalCLM b
  -- Split the remainder into the remainders of `Ψ` and of `u p` and the cross term.
  have hsplit :
      uncurry u (q, v) - uncurry u (p, w) - ((evalCLM b ∘L Ψ').coprod D) ((q, v) - (p, w)) =
      evalCLM a (Ψ q - Ψ p - Ψ' (q - p)) + Δ (Ψ' (q - p)) + (u p v - u p w - D (v - w)) := by
    simp only [Δ, uncurry_apply_pair, Prod.mk_sub_mk, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply, map_sub, evalCLM_apply,
      hux v hsx, hup v hsx, hup w hpw, a, b]
    abel
  -- The cross term is at most `‖Ψ'‖ ‖v - w‖^α ‖q - p‖`.
  have hcr : ‖Δ (Ψ' (q - p))‖ ≤ ‖Ψ'‖ * ‖v - w‖ ^ (α : ℝ) * ‖q - p‖ := by
    have hev : ‖Δ‖ ≤ ‖v - w‖ ^ (α : ℝ) := by
      simpa [Δ, ← dist_eq_norm, Subtype.dist_eq, a, b] using
        (holderWith_evalCLM (α := α) (X := s) (Y := Y)).dist_le a b
    calc _ ≤ ‖v - w‖ ^ (α : ℝ) * (‖Ψ'‖ * ‖q - p‖) :=
          (Δ.le_opNorm _).trans (mul_le_mul hev (Ψ'.le_opNorm _) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hq : ‖q - p‖ ≤ ‖(q, v) - (p, w)‖ := by simp
  have hv : ‖v - w‖ ≤ ‖(q, v) - (p, w)‖ := by simp
  rw [hsplit]
  calc _ ≤ ‖evalCLM a (Ψ q - Ψ p - Ψ' (q - p))‖ + ‖Δ (Ψ' (q - p))‖ +
        ‖u p v - u p w - D (v - w)‖ := norm_add₃_le
    _ ≤ c / 3 * ‖q - p‖ + c / 3 * ‖q - p‖ + c / 3 * ‖v - w‖ := by
        gcongr
        · exact ((evalCLM a).le_of_opNorm_le (norm_evalCLM_le_one _) _).trans
            ((one_mul _).trans_le hΨx)
        · exact hcr.trans (mul_le_mul_of_nonneg_right hcx (norm_nonneg _))
    _ ≤ c * ‖(q, v) - (p, w)‖ := by nlinarith

/-- **`C¹` dependence of a `C¹` family of Hölder functions on the parameter and the point.** Let
`Ψ` be `C¹` at `p`, let `u q v = Ψ q v` for `q` near `p` and `v ∈ s`, and let `s ∈ 𝓝 w`. If near
`(p, w)` the slices `u q` have derivatives `D q v` at `v`, depending continuously on `(q, v)`, then
`(q, v) ↦ u q v` is `C¹` at `(p, w)`. -/
theorem contDiffAt_one_uncurry_of_apply_eq (hα : 0 < α) {Ψ : P → HolderSpace α s Y}
    {D : P → V → V →L[ℝ] Y} {p : P} {w : V} (hw : s ∈ 𝓝 w) (hΨ : ContDiffAt ℝ 1 Ψ p)
    (hu : ∀ᶠ q in 𝓝 p, ∀ v (hv : v ∈ s), u q v = Ψ q ⟨v, hv⟩)
    (hD : ∀ᶠ x in 𝓝 (p, w), HasFDerivAt (u x.1) (D x.1 x.2) x.2)
    (hDc : ∀ᶠ x in 𝓝 (p, w), ContinuousAt (uncurry D) x) :
    ContDiffAt ℝ 1 (uncurry u) (p, w) := by
  obtain ⟨Ψ', t, ht, hΨ'c, hΨ'⟩ := contDiffAt_one_iff.1 hΨ
  obtain ⟨t', ht't, ht'o, hpt'⟩ := mem_nhds_iff.1 (inter_mem ht hu)
  set N := t' ×ˢ interior s ∩ {x | HasFDerivAt (u x.1) (D x.1 x.2) x.2 ∧
    ContinuousAt (uncurry D) x}
  have hN : N ∈ 𝓝 (p, w) := inter_mem ((ht'o.prod isOpen_interior).mem_nhds
    ⟨hpt', mem_interior_iff_mem_nhds.2 hw⟩) (hD.and hDc)
  -- Near a point of `t'`, the slice `q ↦ u q v` is evaluation at `v` composed with `Ψ`.
  have hslice : ∀ x (hx : x ∈ t' ×ˢ interior s), HasFDerivAt (fun q ↦ u q x.2)
      (evalCLM ⟨x.2, interior_subset hx.2⟩ ∘L Ψ' x.1) x.1 := fun x hx ↦
    ((evalCLM _).hasFDerivAt.comp x.1 (hΨ' x.1 (ht't hx.1).1)).congr_of_eventuallyEq
      (Filter.mem_of_superset (ht'o.mem_nhds hx.1) fun q hq ↦
        ((ht't hq).2 x.2 (interior_subset hx.2)).trans (evalCLM_apply _ _).symm)
  have hcont :
      ContinuousOn (fun x : P × V ↦ fderiv ℝ (fun q ↦ u q x.2) x.1) (t' ×ˢ interior s) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (t' ×ˢ interior s).domRestrict (fun x : P × V ↦ fderiv ℝ (fun q ↦ u q x.2) x.1) =
        fun x ↦ evalCLM ⟨x.val.2, interior_subset x.property.2⟩ ∘L Ψ' x.val.1 :=
      funext fun x ↦ (hslice x.val x.property).fderiv
    rw [h]
    exact ((continuous_evalCLM hα).comp
      ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)).clm_comp
      (hΨ'c.comp_continuous (continuous_fst.comp continuous_subtypeVal) fun x ↦
        (ht't x.property.1).1)
  refine contDiffAt_one_iff.2
    ⟨fun x ↦ (fderiv ℝ (fun q ↦ u q x.2) x.1).coprod (D x.1 x.2), N, hN, ?_, fun x hx ↦ ?_⟩
  · simp_rw [← ContinuousLinearMap.comp_fst_add_comp_snd]
    exact ((hcont.mono inter_subset_left).clm_comp continuousOn_const).add
      ((continuousOn_of_forall_continuousAt fun x (hx : x ∈ N) ↦ hx.2.2).clm_comp
        continuousOn_const)
  · dsimp only
    rw [(hslice x hx.1).fderiv]
    exact hasFDerivAt_uncurry_of_apply_eq hα (mem_interior_iff_mem_nhds.1 hx.1.2)
      (hΨ' x.1 (ht't hx.1.1).1)
      (Filter.mem_of_superset (ht'o.mem_nhds hx.1.1) fun q hq ↦ (ht't hq).2) hx.2.1

end HolderSpace

end TauCeti
