/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.F1.Contiguous

/-!
# Joint holomorphy of the principal branch of Appell's regularized `F₁`

`Complex.differentiableOn_regularizedAppellF1` gives holomorphy in all four parameters
and both variables on `ℂ⁴ × appellDomain1`, including at the poles of `Γ(c)`. The pointwise
form is `Complex.analyticAt_regularizedAppellF1`, and `AnalyticAt.regularizedAppellF1` composes
it with analytic maps. For fixed `(x, y) ∈ appellDomain1`, one can therefore apply the identity
theorem in the parameters.

The shifts `Complex.regularizedAppellF1_shift_a` and
`Complex.regularizedAppellF1_shift_c_sub_a` from `Appell.F1.Contiguous` reduce joint
analyticity to the strip `0 < Re a < Re c` by `Complex.appellF1_shift_induction_on`.
There `Complex.analyticOnNhd_appellF1EulerIntegral_joint` supplies joint analyticity.
The same shifts work on a neighborhood of each point because the inequalities are strict.

## References

* K. Matsumoto, Appell and Lauricella hypergeometric functions, Chapter 3 of
  *Encyclopedia of Special Functions: The Askey–Bateman Project*, Vol. II, 2020,
  Theorem 3.4.1 (Euler integral) and Remark 3.8.3 (contiguous relations).
-/

public section

open Filter Set
open scoped Topology

namespace Complex

attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-- The principal branch of `𝐅₁` is analytic jointly in the parameters and variables at
every point with `(x, y) ∈ appellDomain1`. -/
theorem analyticAt_regularizedAppellF1 {p : (Fin 4 → ℂ) × (ℂ × ℂ)} (hp : p.2 ∈ appellDomain1) :
    AnalyticAt ℂ (fun q : (Fin 4 → ℂ) × (ℂ × ℂ) =>
      regularizedAppellF1 (q.1 0) (q.1 1) (q.1 2) (q.1 3) q.2.1 q.2.2) p := by
  -- Induct on the values at p, allowing the parameter maps to vary after each shift.
  suffices ∀ {a₀ b₀ b₀' c₀ : ℂ} {a b b' c : (Fin 4 → ℂ) × (ℂ × ℂ) → ℂ},
      a p = a₀ → b p = b₀ → b' p = b₀' → c p = c₀ →
      AnalyticAt ℂ a p → AnalyticAt ℂ b p → AnalyticAt ℂ b' p → AnalyticAt ℂ c p →
      AnalyticAt ℂ (fun q => regularizedAppellF1 (a q) (b q) (b' q) (c q) q.2.1 q.2.2) p by
    have h (i : Fin 4) : AnalyticAt ℂ (fun q => q.1 i) p := analyticAt_pi_iff.1 analyticAt_fst i
    exact this rfl rfl rfl rfl (h 0) (h 1) (h 2) (h 3)
  intro a₀ b₀ b₀' c₀
  induction a₀, b₀, b₀', c₀ using appellF1_shift_induction_on <;>
    rintro a b b' c rfl rfl rfl rfl ha hb hb' hc
  case strip hpos hlt =>
    -- The strict inequalities persist near p, where the branch equals the integral.
    refine (AnalyticAt.fun_comp (f := fun q => (![a q, b q, b' q, c q], q.2))
      (analyticOnNhd_appellF1EulerIntegral_joint _ (by
        refine ⟨?_, ?_, hp⟩ <;> simp [hpos, hlt])) ?_).congr ?_
    · refine AnalyticAt.prod (analyticAt_pi_iff.2 fun i => ?_) analyticAt_snd
      fin_cases i <;> simp [ha, hb, hb', hc]
    filter_upwards [continuousAt_const.eventually_lt ha.continuousAt.re hpos,
      ha.continuousAt.re.eventually_lt hc.continuousAt.re hlt,
      (isOpen_appellDomain1.preimage continuous_snd).mem_nhds hp] with q h₁ h₂ hq
    simpa using (regularizedAppellF1_eq_eulerIntegral (b := b q) (b' := b' q) hq h₁ h₂).symm
  -- In both shifts, `fun_prop` uses h₀, h₁, h₂ and `rfl` proves their value equations at p.
  case shift_a _ h₀ h₁ h₂ =>
    rw [funext fun q => regularizedAppellF1_shift_a (a q) (b q) (b' q) (c q) q.2.1 q.2.2]
    fun_prop (disch := rfl)
  case shift_c_sub_a _ _ h₀ h₁ h₂ =>
    rw [funext fun q => regularizedAppellF1_shift_c_sub_a (a q) (b q) (b' q) (c q) q.2.1 q.2.2]
    fun_prop (disch := rfl)

/-- Joint holomorphy of the principal regularized Appell function `𝐅₁` in all four parameters
and both variables on `ℂ⁴ × appellDomain1`. -/
theorem differentiableOn_regularizedAppellF1 :
    DifferentiableOn ℂ
      (fun p : (Fin 4 → ℂ) × (ℂ × ℂ) =>
        regularizedAppellF1 (p.1 0) (p.1 1) (p.1 2) (p.1 3) p.2.1 p.2.2)
      (univ ×ˢ appellDomain1) :=
  fun _ hp => (analyticAt_regularizedAppellF1 hp.2).differentiableWithinAt

/-- `𝐅₁` composed with six analytic maps is analytic wherever the two variable maps take a value
in `appellDomain1`. -/
theorem _root_.AnalyticAt.regularizedAppellF1 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {a b b' c x y : E → ℂ} {p : E} (ha : AnalyticAt ℂ a p)
    (hb : AnalyticAt ℂ b p) (hb' : AnalyticAt ℂ b' p) (hc : AnalyticAt ℂ c p)
    (hx : AnalyticAt ℂ x p) (hy : AnalyticAt ℂ y p) (hp : (x p, y p) ∈ appellDomain1) :
    AnalyticAt ℂ (fun q => regularizedAppellF1 (a q) (b q) (b' q) (c q) (x q) (y q)) p := by
  have hg : AnalyticAt ℂ (fun q => ((![a q, b q, b' q, c q] : Fin 4 → ℂ), (x q, y q))) p := by
    refine AnalyticAt.prod (analyticAt_pi_iff.2 fun i => ?_) (hx.prod hy)
    fin_cases i <;> simp [ha, hb, hb', hc]
  simpa [Function.comp_def] using (analyticAt_regularizedAppellF1 hp).comp hg

-- Extracted from Complex.regularizedAppellF1_transform_16_16_8 in F1/Transformation.lean.
/-- An entire function of `(a, c)` agreeing with the regularized Euler integral on
`0 < Re a < Re c` agrees with the principal regularized Appell function everywhere. -/
theorem regularizedAppellF1_eq_of_eq_eulerIntegral (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellDomain1) {G : ℂ × ℂ → ℂ} (hG : AnalyticOnNhd ℂ G univ)
    (heq : ∀ p : ℂ × ℂ, 0 < p.1.re → p.1.re < p.2.re →
      appellF1EulerIntegral p.1 b b' p.2 x y = G p) :
    regularizedAppellF1 a b b' c x y = G (a, c) := by
  have hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => regularizedAppellF1 p.1 b b' p.2 x y) univ :=
    fun _ _ => analyticAt_fst.regularizedAppellF1 analyticAt_const analyticAt_const analyticAt_snd
      analyticAt_const analyticAt_const h
  have hpos : ∀ᶠ p : ℂ × ℂ in 𝓝 (1, 2), 0 < p.1.re ∧ p.1.re < p.2.re := by
    apply ((isOpen_lt continuous_const (continuous_re.comp continuous_fst)).inter
      (isOpen_lt (continuous_re.comp continuous_fst) (continuous_re.comp continuous_snd))).mem_nhds
    norm_num
  exact congrFun (hF.eq_of_eventuallyEq hG (hpos.mono fun p hp =>
    (regularizedAppellF1_eq_eulerIntegral h hp.1 hp.2).trans (heq p hp.1 hp.2))) (a, c)

end Complex
