/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.Exactness
public import TauCeti.Dynamics.Billiard.ConvexTable.Smooth
public import TauCeti.Dynamics.TwistMap.Exact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The billiard lift of a convex table is exact

Let `γ` be a convex table of class `C^k`, `k ≥ 2`, of perimeter `ℓ`, with billiard lift
`F(s, δ) = (s₁, δ₁)` (`TauCeti.ConvexTable.billiardLift`) and chord length
`L(s, s₁) = |γ(s₁) − γ(s)|` (`TauCeti.ConvexTable.chordLength`). Along the graph of the lift
`dL = cos δ₁ ds₁ − cos δ ds` (`TauCeti.ConvexTable.hasFDerivAt_chordLength_billiardLift`). In the
language of exact maps of an open strip (`TauCeti.IsExactForPrimitive`) this says:

* `TauCeti.ConvexTable.isExactForPrimitive_billiardLift`: in the coordinates `(s, δ)` the lift is
  exact for the primitive `λ = −cos δ ds` of the area form `sin δ ds ∧ dδ`, with the `ℓ`-periodic
  `C¹` function `S = −L ∘ (s, F₁)`;
* `TauCeti.ConvexTable.isExactForPrimitive_billiardLift_negCos`: in the coordinates `(s, y)`,
  `y = −cos δ`, the lift is exact for `λ = y ds`, the convention of exact symplectic twist maps,
  with generator `−L`: `F*(y ds) − y ds = −d(L ∘ (s, F₁))`.

These are the exactness statements of MathematicalBilliards §§3.2 and 4.3 for `k ≥ 2`.

## References

* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 2.
-/

public section

noncomputable section

open Function Set

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- If the table is `C²`, the billiard lift is differentiable at every state of the open strip. -/
theorem differentiableAt_billiardLift (hk : 2 ≤ k) {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Ioo 0 Real.pi) :
    DifferentiableAt ℝ T.billiardLift p :=
  ((T.contDiffOn_billiardLift (n := 1)
    (by rw [one_add_one_eq_two]; exact WithTop.coe_le_coe.2 hk)).differentiableOn
      one_ne_zero).differentiableAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp)

/-- **The billiard lift is exact in the coordinates `(s, δ)`.** If the table is `C²`, the lift
is exact on the strip `ℝ × (0, π)` for the primitive `λ = −cos δ ds`: `F*λ − λ = dS` with the
`ℓ`-periodic `C¹` function `S(s, δ) = −L(s, F₁(s, δ))`. -/
theorem isExactForPrimitive_billiardLift (hk : 2 ≤ k) :
    IsExactForPrimitive ℓ (Ioo 0 Real.pi) T.billiardLift fun p => -Real.cos p.2 := by
  set Q : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, (T.billiardLift p).1)
  have hQ : MapsTo Q (univ ×ˢ Ioo 0 Real.pi) {q : ℝ × ℝ | q.2 ∈ Ioo q.1 (q.1 + ℓ)} :=
    fun p hp => T.billiardLift_fst_mem_Ioo hp.2
  have hF : ContDiffOn ℝ 1 T.billiardLift (univ ×ˢ Ioo 0 Real.pi) :=
    T.contDiffOn_billiardLift (by rw [one_add_one_eq_two]; exact WithTop.coe_le_coe.2 hk)
  have hL : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => T.chordLength q.1 q.2)
      {q : ℝ × ℝ | q.2 ∈ Ioo q.1 (q.1 + ℓ)} :=
    T.contDiffOn_chordLength.of_le (by exact_mod_cast T.one_le)
  refine isExactForPrimitive_iff.2 ⟨fun p => -T.chordLength p.1 (T.billiardLift p).1,
    (hL.comp (contDiffOn_fst.prodMk (contDiff_fst.comp_contDiffOn hF)) hQ).neg,
    fun x δ hδ => ?_, fun p hp => ?_⟩
  · simp only
    rw [T.billiardLift_add_period hδ, chordLength_add_period]
  -- The chain rule through `Q(s, δ) = (s, F₁(s, δ))` and `dL = cos δ₁ ds₁ − cos δ ds`.
  obtain ⟨s, δ⟩ := p
  have hDF := (T.differentiableAt_billiardLift hk hp).hasFDerivAt
  have hDQ : HasFDerivAt Q ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ T.billiardLift (s, δ)))) (s, δ) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ hDF)
  have h := ((T.hasFDerivAt_chordLength_billiardLift (s := s) hp.2).comp (s, δ) hDQ).neg
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.snd_comp_prod, ContinuousLinearMap.fst_comp_prod, neg_sub, sub_apply,
    smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, ContinuousLinearMap.comp_apply, neg_mul,
    sub_neg_eq_add]
  ring

/-- **The billiard lift is exact in the coordinates `(s, y)`, `y = −cos δ`.** If the table is
`C²`, the lift read through `(s, δ) ↦ (s, −cos δ)`, that is
`(s, y) ↦ (s₁, −cos δ₁)` with `(s₁, δ₁) = F(s, arccos(−y))`, is exact on the strip `ℝ × (−1, 1)`
for the primitive `λ = y ds`: `F*(y ds) − y ds = −d(L ∘ (s, F₁))`, so its generator in the
convention of exact symplectic twist maps is `−L`. -/
theorem isExactForPrimitive_billiardLift_negCos (hk : 2 ≤ k) :
    IsExactForPrimitive ℓ (Ioo (-1) 1)
      ((fun p : ℝ × ℝ => (p.1, -Real.cos p.2)) ∘ T.billiardLift ∘
        fun q : ℝ × ℝ => (q.1, Real.arccos (-q.2))) fun q => q.2 := by
  have hψ : ∀ q ∈ univ ×ˢ Ioo (-1 : ℝ) 1,
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Real.arccos (-q.2)) q := fun q hq =>
    (Real.contDiffAt_arccos (by linarith [hq.2.2]) (by linarith [hq.2.1])).comp q
      contDiff_snd.neg.contDiffAt
  refine (T.isExactForPrimitive_billiardLift hk).comp_fiber T.mapsTo_billiardLift
    (fun p hp => T.differentiableAt_billiardLift hk hp)
    (fun p _ => (Real.differentiable_cos.comp differentiable_snd).neg p)
    (fun q hq => (hψ q hq).contDiffWithinAt) (fun q hq => (hψ q hq).differentiableAt one_ne_zero)
    (fun x y hy => ⟨Real.arccos_pos.2 (by linarith [hy.1]),
      Real.arccos_lt_pi.2 (by linarith [hy.2])⟩)
    (fun x y hy => ?_) (fun _ _ _ => rfl) (fun _ _ => rfl)
  simp [Real.cos_arccos (by linarith [hy.2] : (-1 : ℝ) ≤ -y) (by linarith [hy.1])]

end ConvexTable

end TauCeti
