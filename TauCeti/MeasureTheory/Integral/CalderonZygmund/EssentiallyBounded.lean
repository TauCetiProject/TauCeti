/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Operator
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.CalderonZygmund.BoundedMeanOscillation
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Calderón–Zygmund operators on essentially bounded functions

A Calderón–Zygmund operator `T` is a bounded operator on `L²`, so `T f` is defined only for
`f ∈ L²`. This file extends `T` to every essentially bounded `f`, as a function of bounded mean
oscillation determined up to an additive constant, which is the `L^∞ → BMO` endpoint of the
Calderón–Zygmund theory.

The extension is described ball by ball. On the ball `B(c, ρ / 2)`, split `f` into its part on the
enlarged ball `B(c, ρ)`, which is in `L²`, and its part off `B(c, ρ)`. The first is mapped by `T`.
The kernel integral `∫_{B(c, ρ)ᶜ} K x y f(y) dy` of the second need not converge, since `K x y`
decays only like `dist x y ^ (-n)`, but its increments in `x` do: the smoothness estimate makes
`∫_{B(c, ρ)ᶜ} (K x y - K c y) f(y) dy` converge for `x ∈ B(c, ρ / 2)`, with norm at most
`B ‖f‖_∞`, where `B` is the bound of Hörmander's condition. So `g` **represents `T f` modulo
constants** (`TauCeti.IsApplyModConst`) when on every such ball

`g x = T (1_{B(c, ρ)} f) x + ∫_{B(c, ρ)ᶜ} (K x y - K c y) f(y) dy + a`

almost everywhere, for a constant `a` depending on the ball. The main results:

* **Existence.** Every essentially bounded `f` has such a representative
  (`TauCeti.HasStandardKernel.exists_isApplyModConst`). The descriptions on two balls differ by a
  constant on their common part, because the kernel integrals they add combine into one integral
  independent of `x`. So the descriptions on the balls `B(0, k / 2)` glue together.
* **Uniqueness.** Two representatives differ by a constant almost everywhere
  (`TauCeti.IsApplyModConst.exists_ae_eq_add_const`). Conversely, adding a constant to a
  representative, or changing it or `f` on a null set, gives a representative
  (`TauCeti.IsApplyModConst.add_const`, `TauCeti.IsApplyModConst.congr_ae`,
  `TauCeti.IsApplyModConst.congr_ae_left`).
* **Linearity.** Representatives of `T f₁` and `T f₂` add up to one of `T (f₁ + f₂)`, scaling
  `f` and a representative of `T f` by `z` gives one of `T (z • f)`, and `0` represents `T 0`
  (`TauCeti.IsApplyModConst.add`, `TauCeti.IsApplyModConst.smul`,
  `TauCeti.isApplyModConst_zero`).
* **Consistency.** For `f ∈ L²` the function `T f` itself is a representative
  (`TauCeti.HasStandardKernel.isApplyModConst_apply`): the extension agrees with `T` up to a
  constant wherever both are defined.
* **The `L^∞ → BMO` bound.** Every representative has bounded mean oscillation, with
  `‖g‖_{BMO} ≤ 2 (2^{n/2} ‖T‖ + B) ‖f‖_∞` (`TauCeti.IsApplyModConst.bmoSeminorm_le`,
  `TauCeti.IsApplyModConst.memBMO`). On `B(c, r)`, the part of `f` on `B(c, 2r)` contributes at
  most `2^{n/2} ‖T‖ ‖f‖_∞` on average by the `L²` bound, and the kernel integral of the rest is at
  most `B ‖f‖_∞` by Hörmander's condition in the first variable
  (`TauCeti.HasStandardKernel.setLIntegral_enorm_sub_left_le`). In particular, for `f ∈ L²` that is
  also essentially bounded, `T f` has bounded mean oscillation
  (`TauCeti.HasStandardKernel.bmoSeminorm_le`, `TauCeti.HasStandardKernel.memBMO`). When
  `‖T‖ ≤ A` and the kernel constant is `C A`, the bound reads `‖g‖_{BMO} ≤ D A ‖f‖_∞` with `D`
  depending only on `C`, `δ` and `V` (`TauCeti.exists_bmoSeminorm_le_mul_of_isApplyModConst`).

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Chapter IV, §4.1.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 250, Springer,
  2014, Section 4.1.3 (Calderón–Zygmund operators acting on bounded functions: the definition of
  `T` on `L^∞` and the `L^∞ → BMO` bound).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal

namespace TauCeti

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A function `g` **represents `T f` modulo constants**, for an operator `T` on `L²` with kernel
`K` and a function `f` that need not be square integrable, when on every ball `B(c, ρ / 2)`

`g x = T (1_{B(c, ρ)} f) x + ∫_{B(c, ρ)ᶜ} (K x y - K c y) f(y) dy + a`

for almost every `x`, with a constant `a` depending on the ball. Here `1_{B(c, ρ)} f` is any
element of `L²` almost everywhere equal to the restriction of `f` to `B(c, ρ)`.

For a Calderón–Zygmund operator and an essentially bounded `f`, such a `g` exists
(`TauCeti.HasStandardKernel.exists_isApplyModConst`), it is unique up to an additive constant
(`TauCeti.IsApplyModConst.exists_ae_eq_add_const`, `TauCeti.IsApplyModConst.add_const`), it has
bounded mean oscillation (`TauCeti.IsApplyModConst.bmoSeminorm_le`), and for `f ∈ L²` the function
`T f` is one (`TauCeti.HasStandardKernel.isApplyModConst_apply`). -/
def IsApplyModConst (T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
    (K : V → V → ℂ) (f g : V → F) : Prop :=
  ∀ (c : V) (ρ : ℝ) (f' : Lp F 2 (volume : Measure V)), f' =ᵐ[volume] (ball c ρ).indicator f →
    ∃ a : F, ∀ᵐ x ∂volume.restrict (ball c (ρ / 2)),
      g x = T f' x + (∫ y in (ball c ρ)ᶜ, (K x y - K c y) • f y) + a

variable {T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)} {K : V → V → ℂ}
  {C : ℝ≥0} {δ : ℝ} {f g : V → F}

/-- The defining property of `TauCeti.IsApplyModConst`, ball by ball. -/
theorem isApplyModConst_iff : IsApplyModConst T K f g ↔
    ∀ (c : V) (ρ : ℝ) (f' : Lp F 2 (volume : Measure V)), f' =ᵐ[volume] (ball c ρ).indicator f →
      ∃ a : F, ∀ᵐ x ∂volume.restrict (ball c (ρ / 2)),
        g x = T f' x + (∫ y in (ball c ρ)ᶜ, (K x y - K c y) • f y) + a :=
  Iff.rfl

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Off `B(c, ρ)` the points are farther than `2 dist x c` from `c`, for `x ∈ B(c, ρ / 2)`: the
complement of the ball lies in the region of Hörmander's condition for `x` and `c`. -/
private theorem compl_ball_subset {x c : V} {ρ : ℝ} (hx : x ∈ ball c (ρ / 2)) :
    (ball c ρ)ᶜ ⊆ {y | 2 * dist x c < dist y c} := fun y hy ↦ by
  rw [mem_ball] at hx
  simp only [mem_compl_iff, mem_ball, not_lt] at hy
  rw [mem_ofPred]
  linarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Neither `x` nor `x'` lies in the region `dist y x' > 2 dist x x'` of Hörmander's condition. -/
private theorem notMem_of_subset_setOf_two_mul_dist_lt {x x' : V} {s : Set V}
    (hsub : s ⊆ {y | 2 * dist x x' < dist y x'}) : x ∉ s ∧ x' ∉ s := by
  have hd := dist_nonneg (x := x) (y := x')
  refine ⟨fun hxs ↦ ?_, fun hxs ↦ ?_⟩
  · have : 2 * dist x x' < dist x x' := hsub hxs
    linarith
  · have : 2 * dist x x' < dist x' x' := hsub hxs
    rw [dist_self] at this
    linarith

namespace HasStandardKernel

/-- The kernel differences `K x y - K x' y`, against `f`, have integral at most `B ‖f‖_∞` over
every measurable set in the region `dist y x' > 2 dist x x'` of Hörmander's condition, with the
bound `B` of `TauCeti.HasStandardKernel.setLIntegral_enorm_sub_left_le`. -/
private theorem setLIntegral_enorm_sub_smul_le (h : HasStandardKernel T K C δ)
    (hf : AEStronglyMeasurable f volume) {x x' : V} {s : Set V} (hs : MeasurableSet s)
    (hsub : s ⊆ {y | 2 * dist x x' < dist y x'}) :
    ∫⁻ y in s, ‖(K x y - K x' y) • f y‖ₑ ≤
      C * volume (ball (0 : V) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1)) * eLpNorm f ∞ volume := by
  obtain ⟨hx, hx'⟩ := notMem_of_subset_setOf_two_mul_dist_lt hsub
  have hK : AEStronglyMeasurable (fun y ↦ K x y - K x' y) (volume.restrict s) :=
    ((h.continuousOn_of_notMem hx).sub (h.continuousOn_of_notMem hx')).aestronglyMeasurable hs
  -- Hölder's inequality for the exponents `1` and `∞`, then Hörmander's condition.
  calc ∫⁻ y in s, ‖(K x y - K x' y) • f y‖ₑ
      = eLpNorm ((fun y ↦ K x y - K x' y) • f) 1 (volume.restrict s) :=
        (eLpNorm_one_eq_lintegral_eNorm (hK.smul hf.restrict)).symm
    _ ≤ eLpNorm (fun y ↦ K x y - K x' y) 1 (volume.restrict s) *
          eLpNorm f ∞ (volume.restrict s) :=
        eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top (φ := fun y ↦ K x y - K x' y) 1 hf.restrict
    _ ≤ _ := by
        rw [eLpNorm_one_eq_lintegral_eNorm hK]
        gcongr
        · exact (lintegral_mono_set hsub).trans (h.setLIntegral_enorm_sub_left_le x x')
        · exact Measure.restrict_le_self

/-- The kernel differences `K x y - K x' y` are integrable against an essentially bounded function
over every measurable set in the region `dist y x' > 2 dist x x'` of Hörmander's condition. -/
private theorem integrableOn_sub_smul (h : HasStandardKernel T K C δ) (hf : MemLp f ∞ volume)
    {x x' : V} {s : Set V} (hs : MeasurableSet s) (hsub : s ⊆ {y | 2 * dist x x' < dist y x'}) :
    IntegrableOn (fun y ↦ (K x y - K x' y) • f y) s := by
  obtain ⟨hx, hx'⟩ := notMem_of_subset_setOf_two_mul_dist_lt hsub
  refine ⟨(((h.continuousOn_of_notMem hx).sub (h.continuousOn_of_notMem hx')).aestronglyMeasurable
    hs).smul hf.aestronglyMeasurable.restrict, ?_⟩
  exact (h.setLIntegral_enorm_sub_smul_le hf.aestronglyMeasurable hs hsub).trans_lt
    (ENNReal.mul_lt_top (coe_mul_volume_ball_mul_ofReal_ne_top V C δ).lt_top hf.eLpNorm_lt_top)

/-- **The kernel integral off a ball is bounded.** For `x ∈ B(c, ρ / 2)`,
`‖∫_{B(c, ρ)ᶜ} (K x y - K c y) f(y) dy‖ ≤ B ‖f‖_∞`, with the bound `B` of Hörmander's condition. -/
private theorem enorm_setIntegral_sub_smul_le (h : HasStandardKernel T K C δ)
    (hf : AEStronglyMeasurable f volume) {c x : V} {ρ : ℝ} (hx : x ∈ ball c (ρ / 2)) :
    ‖∫ y in (ball c ρ)ᶜ, (K x y - K c y) • f y‖ₑ ≤
      C * volume (ball (0 : V) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1)) * eLpNorm f ∞ volume :=
  (eNorm_integral_le_lintegral_eNorm _).trans
    (h.setLIntegral_enorm_sub_smul_le hf measurableSet_ball.compl (compl_ball_subset hx))

/-- The kernel integral `x ↦ ∫_{B(c, ρ)ᶜ} (K x y - K c y) f(y) dy` is almost everywhere strongly
measurable on `B(c, ρ / 2)`: on `B(c, ρ / 2) × B(c, ρ)ᶜ` the integrand is continuous in `(x, y)`
times `f y`. -/
private theorem aestronglyMeasurable_setIntegral_sub_smul (h : HasStandardKernel T K C δ)
    (hf : AEStronglyMeasurable f volume) (c : V) (ρ : ℝ) :
    AEStronglyMeasurable (fun x ↦ ∫ y in (ball c ρ)ᶜ, (K x y - K c y) • f y)
      (volume.restrict (ball c (ρ / 2))) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [ball_eq_empty.2 (show ρ / 2 ≤ 0 by linarith), Measure.restrict_empty]
    exact aestronglyMeasurable_zero_measure _
  have hS : MeasurableSet (ball c (ρ / 2) ×ˢ (ball c ρ)ᶜ) :=
    measurableSet_ball.prod measurableSet_ball.compl
  -- On `B(c, ρ / 2) × B(c, ρ)ᶜ` the points are off the diagonal and `y ≠ c`.
  have hcont : ContinuousOn (fun q : V × V ↦ K q.1 q.2 - K c q.2)
      (ball c (ρ / 2) ×ˢ (ball c ρ)ᶜ) := by
    refine ContinuousOn.sub (h.continuousOn_uncurry.mono fun q hq heq ↦ ?_)
      ((h.continuousOn_of_notMem (not_not.2 (mem_ball_self hρ))).comp continuousOn_snd
        fun q hq ↦ hq.2)
    have := compl_ball_subset hq.1 hq.2
    rw [mem_ofPred, ← heq] at this
    linarith [dist_nonneg (x := q.1) (y := c)]
  have hF : AEStronglyMeasurable (fun q : V × V ↦ (K q.1 q.2 - K c q.2) • f q.2)
      ((volume.restrict (ball c (ρ / 2))).prod (volume.restrict (ball c ρ)ᶜ)) := by
    rw [Measure.prod_restrict]
    exact (hcont.aestronglyMeasurable hS).smul (hf.comp_snd (μ := volume)).restrict
  exact hF.integral_prod_right'

/-- **The descriptions on two balls differ by a constant.** Let `f₁`, `f₂ ∈ L²` be the
restrictions of an essentially bounded `f` to `B(p, ρ)` and `B(p', ρ')`. Then on
`B(p, ρ / 2) ∩ B(p', ρ' / 2)` the functions

`T f₁ x + ∫_{B(p, ρ)ᶜ} (K x y - K p y) f(y) dy` and
`T f₂ x + ∫_{B(p', ρ')ᶜ} (K x y - K p' y) f(y) dy`

differ by a constant almost everywhere. On `B(p, ρ) ∩ B(p', ρ')` the difference `f₁ - f₂`
vanishes, so `T (f₁ - f₂)` is given by the kernel there, and the three kernel integrals combine
into the integral of `1_{B(p', ρ')ᶜ} K p' y f(y) - 1_{B(p, ρ)ᶜ} K p y f(y)`, independent of `x`. -/
private theorem exists_ae_sub_eq (h : HasStandardKernel T K C δ) (hf : MemLp f ∞ volume)
    {p p' : V} {ρ ρ' : ℝ} {f₁ f₂ : Lp F 2 (volume : Measure V)}
    (hf₁ : f₁ =ᵐ[volume] (ball p ρ).indicator f) (hf₂ : f₂ =ᵐ[volume] (ball p' ρ').indicator f) :
    ∃ a : F, ∀ᵐ x, x ∈ ball p (ρ / 2) → x ∈ ball p' (ρ' / 2) →
      (T f₁ x + ∫ y in (ball p ρ)ᶜ, (K x y - K p y) • f y) -
        (T f₂ x + ∫ y in (ball p' ρ')ᶜ, (K x y - K p' y) • f y) = a := by
  refine ⟨∫ y, ((ball p' ρ')ᶜ.indicator (fun y ↦ K p' y • f y) y -
    (ball p ρ)ᶜ.indicator (fun y ↦ K p y • f y) y), ?_⟩
  have hU : IsOpen (ball p ρ ∩ ball p' ρ') := isOpen_ball.inter isOpen_ball
  have hd : ⇑(f₁ - f₂) =ᵐ[volume]
      fun y ↦ (ball p ρ).indicator f y - (ball p' ρ').indicator f y := by
    filter_upwards [Lp.coeFn_sub f₁ f₂, hf₁, hf₂] with y h0 h1 h2
    rw [h0, Pi.sub_apply, h1, h2]
  have hvan : ∀ᵐ y, y ∈ ball p ρ ∩ ball p' ρ' → (f₁ - f₂) y = 0 := by
    filter_upwards [hd] with y hy hyU
    rw [hy, indicator_of_mem hyU.1, indicator_of_mem hyU.2, sub_self]
  filter_upwards [h.ae_apply_eq_integral_of_isOpen (f₁ - f₂) hU hvan, Lp.coeFn_map_sub T f₁ f₂]
    with x hx hTx hxp hxp'
  have hxU : x ∈ ball p ρ ∩ ball p' ρ' :=
    ⟨ball_subset_ball (by linarith [mem_ball.1 hxp, dist_nonneg (x := x) (y := p)]) hxp,
      ball_subset_ball (by linarith [mem_ball.1 hxp', dist_nonneg (x := x) (y := p')]) hxp'⟩
  have hA := h.integrable_smul_of_isOpen hU hvan hxU
  have hB := (h.integrableOn_sub_smul hf measurableSet_ball.compl
    (compl_ball_subset hxp)).integrable_indicator measurableSet_ball.compl
  have hC := (h.integrableOn_sub_smul hf measurableSet_ball.compl
    (compl_ball_subset hxp')).integrable_indicator measurableSet_ball.compl
  rw [← integral_indicator measurableSet_ball.compl, ← integral_indicator measurableSet_ball.compl]
  calc _ = T (f₁ - f₂) x + ((∫ y, (ball p ρ)ᶜ.indicator (fun y ↦ (K x y - K p y) • f y) y) -
        ∫ y, (ball p' ρ')ᶜ.indicator (fun y ↦ (K x y - K p' y) • f y) y) := by
        rw [hTx, Pi.sub_apply]
        abel
    _ = ∫ y, (K x y • (f₁ - f₂) y + (ball p ρ)ᶜ.indicator (fun y ↦ (K x y - K p y) • f y) y -
        (ball p' ρ')ᶜ.indicator (fun y ↦ (K x y - K p' y) • f y) y) := by
        rw [hx hxU, integral_sub ?_ hC, integral_add hA hB, add_sub_assoc]
        exact hA.add hB
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [hd] with y hy
        rw [hy]
        by_cases hyB : y ∈ ball p ρ <;> by_cases hyB' : y ∈ ball p' ρ'
        · simp [hyB, hyB']
        · simp [hyB, hyB', sub_smul]
        · -- Off `B(p, ρ)` and on `B(p', ρ')`, both sides are `-K p y • f y`.
          simp only [indicator_of_notMem hyB, indicator_of_mem hyB',
            indicator_of_mem (mem_compl hyB), indicator_of_notMem (notMem_compl_iff.2 hyB')]
          module
        · simp [hyB, hyB', sub_smul]

/-- **Calderón–Zygmund operators extend to essentially bounded functions.** If `T` has a standard
kernel `K`, then every essentially bounded `f` has a function `g` representing `T f` modulo
constants. It has bounded mean oscillation (`TauCeti.IsApplyModConst.bmoSeminorm_le`) and is unique
up to an additive constant (`TauCeti.IsApplyModConst.exists_ae_eq_add_const`). -/
theorem exists_isApplyModConst (h : HasStandardKernel T K C δ) (hf : MemLp f ∞ volume) :
    ∃ g : V → F, IsApplyModConst T K f g := by
  have hf₀ (ρ : ℝ) : MemLp ((ball (0 : V) ρ).indicator f) 2 volume :=
    memLp_indicator_of_memLp_top hf measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne 2
  set f' : ℝ → Lp F 2 (volume : Measure V) := fun ρ ↦ (hf₀ ρ).toLp
  have hf' (ρ : ℝ) : f' ρ =ᵐ[volume] (ball (0 : V) ρ).indicator f := (hf₀ ρ).coeFn_toLp
  -- The descriptions on `B(0, (k + 1) / 2)` and `B(0, k / 2)` differ by a constant `a k` on the
  -- smaller ball. Subtracting `a 0 + ⋯ + a (k - 1)` makes the `k`-th agree with all later ones.
  choose a ha using fun k : ℕ ↦ h.exists_ae_sub_eq hf (hf' ((k + 1 : ℕ) : ℝ)) (hf' (k : ℝ))
  obtain ⟨G, hG⟩ : ∃ G : ℕ → V → F, ∀ k x, G k x = T (f' k) x +
      (∫ y in (ball (0 : V) k)ᶜ, (K x y - K 0 y) • f y) - ∑ j ∈ Finset.range k, a j :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hGG : ∀ᵐ x, ∀ j k : ℕ, j ≤ k → x ∈ ball (0 : V) (j / 2) → G j x = G k x := by
    filter_upwards [ae_all_iff.2 ha] with x hx j k hjk hxj
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k hjk ih =>
      have hxk : x ∈ ball (0 : V) (k / 2) :=
        ball_subset_ball (by gcongr) hxj
      have hxk' : x ∈ ball (0 : V) (((k + 1 : ℕ) : ℝ) / 2) :=
        ball_subset_ball (by gcongr; exact_mod_cast k.le_succ) hxk
      rw [ih, hG, hG, Finset.sum_range_succ, ← hx k hxk' hxk]
      abel
  -- At `x`, use the description on a ball `B(0, N / 2)` containing `x`.
  refine ⟨fun x ↦ G (⌈2 * ‖x‖⌉₊ + 1) x, fun c ρ f₁ hf₁ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (‖c‖ + |ρ|))
  have hsub : ball c (ρ / 2) ⊆ ball (0 : V) (k / 2) := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' x c, le_abs_self ρ, abs_nonneg ρ]
  obtain ⟨a', ha'⟩ := h.exists_ae_sub_eq hf hf₁ (hf' k)
  refine ⟨-a' - ∑ j ∈ Finset.range k, a j, ?_⟩
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [hGG, ha'] with x hxG hxa hx
  have hxk := hsub hx
  have hxN : x ∈ ball (0 : V) (((⌈2 * ‖x‖⌉₊ + 1 : ℕ) : ℝ) / 2) := by
    rw [mem_ball_zero_iff]
    push_cast
    linarith [Nat.le_ceil (2 * ‖x‖)]
  have hGN : G (⌈2 * ‖x‖⌉₊ + 1) x = G k x := by
    rcases le_total (⌈2 * ‖x‖⌉₊ + 1) k with hNk | hkN
    · exact hxG _ k hNk hxN
    · exact (hxG k _ hkN hxk).symm
  rw [hGN, hG, ← hxa hx hxk]
  abel

/-- **Consistency with `T` on `L²`.** For `f ∈ L²`, the function `T f` represents `T f` modulo
constants: on `B(c, ρ / 2)` it is `T (1_{B(c, ρ)} f) + ∫_{B(c, ρ)ᶜ} (K x y - K c y) f(y) dy` plus
the constant `∫_{B(c, ρ)ᶜ} K c y f(y) dy`. So the extension of `T` to essentially bounded functions
(`TauCeti.HasStandardKernel.exists_isApplyModConst`) agrees with `T` up to a constant on
`L² ∩ L^∞` (`TauCeti.IsApplyModConst.exists_ae_eq_add_const`). -/
theorem isApplyModConst_apply (h : HasStandardKernel T K C δ) (f : Lp F 2 (volume : Measure V)) :
    IsApplyModConst T K f (T f) := by
  intro c ρ f₁ hf₁
  refine ⟨∫ y in (ball c ρ)ᶜ, K c y • f y, ?_⟩
  have hd : ⇑(f - f₁) =ᵐ[volume] (ball c ρ)ᶜ.indicator f := by
    filter_upwards [Lp.coeFn_sub f f₁, hf₁] with y h0 h1
    rw [h0, Pi.sub_apply, h1]
    by_cases hy : y ∈ ball c ρ <;> simp [hy]
  have hvan : ∀ᵐ y, y ∈ ball c ρ → (f - f₁) y = 0 := by
    filter_upwards [hd] with y hy hyB
    rw [hy, indicator_of_notMem (not_not.2 hyB)]
  have hsmul (z : V) : (fun y ↦ K z y • (f - f₁) y) =ᵐ[volume]
      (ball c ρ)ᶜ.indicator (fun y ↦ K z y • f y) := by
    filter_upwards [hd] with y hy
    rw [hy]
    by_cases hy' : y ∈ ball c ρ <;> simp [hy']
  -- Off `B(c, ρ)`, the kernel integrals at points of `B(c, ρ)` converge.
  have hint : ∀ z ∈ ball c ρ, IntegrableOn (fun y ↦ K z y • f y) (ball c ρ)ᶜ := fun z hz ↦ by
    rw [← integrable_indicator_iff measurableSet_ball.compl]
    exact (h.integrable_smul_of_isOpen isOpen_ball hvan hz).congr (hsmul z)
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [h.ae_apply_eq_integral_of_isOpen (f - f₁) isOpen_ball hvan,
    Lp.coeFn_map_sub T f f₁] with x hx hTx hxB
  have hρ : 0 < ρ := by linarith [mem_ball.1 hxB, dist_nonneg (x := x) (y := c)]
  have hxρ : x ∈ ball c ρ := ball_subset_ball (by linarith) hxB
  calc T f x = T f₁ x + T (f - f₁) x := by
        rw [hTx, Pi.sub_apply]
        abel
    _ = T f₁ x + ∫ y in (ball c ρ)ᶜ, K x y • f y := by
        rw [hx hxρ, integral_congr_ae (hsmul x), integral_indicator measurableSet_ball.compl]
    _ = _ := by
        simp_rw [sub_smul]
        rw [integral_sub (hint x hxρ) (hint c (mem_ball_self hρ))]
        abel

end HasStandardKernel

/-- The zero function represents `T 0 = 0` modulo constants. -/
theorem isApplyModConst_zero : IsApplyModConst T K 0 0 := fun c ρ f' hf' ↦ by
  rw [show f' = 0 from Lp.eq_zero_iff_ae_eq_zero.2 (by simpa using hf'), map_zero]
  exact ⟨0, ae_of_all _ fun x ↦ by simp⟩

namespace IsApplyModConst

/-- Adding a constant to a function representing `T f` modulo constants gives another one. -/
theorem add_const (hg : IsApplyModConst T K f g) (b : F) :
    IsApplyModConst T K f fun x ↦ g x + b := fun c ρ f' hf' ↦ by
  obtain ⟨a, ha⟩ := hg c ρ f' hf'
  refine ⟨a + b, ?_⟩
  filter_upwards [ha] with x hx
  rw [hx, add_assoc]

/-- A function almost everywhere equal to one representing `T f` modulo constants represents
`T f` modulo constants. -/
theorem congr_ae {g' : V → F} (hg : IsApplyModConst T K f g) (hgg' : g =ᵐ[volume] g') :
    IsApplyModConst T K f g' := fun c ρ f' hf' ↦ by
  obtain ⟨a, ha⟩ := hg c ρ f' hf'
  refine ⟨a, ?_⟩
  filter_upwards [ha, ae_restrict_of_ae hgg'] with x hx hx'
  rw [← hx', hx]

/-- A function representing `T f` modulo constants represents `T f₂` modulo constants, for every
`f₂` almost everywhere equal to `f`. -/
theorem congr_ae_left {f₂ : V → F} (hg : IsApplyModConst T K f g) (hff₂ : f =ᵐ[volume] f₂) :
    IsApplyModConst T K f₂ g := fun c ρ f' hf' ↦ by
  have hind : (ball c ρ).indicator f =ᵐ[volume] (ball c ρ).indicator f₂ := by
    filter_upwards [hff₂] with y hy
    by_cases hy' : y ∈ ball c ρ <;> simp [hy', hy]
  obtain ⟨a, ha⟩ := hg c ρ f' (hf'.trans hind.symm)
  refine ⟨a, ?_⟩
  filter_upwards [ha] with x hx
  have hint : (fun y ↦ (K x y - K c y) • f y) =ᵐ[volume.restrict (ball c ρ)ᶜ]
      fun y ↦ (K x y - K c y) • f₂ y :=
    ae_restrict_of_ae (hff₂.mono fun y hy ↦ by simp only [hy])
  rw [hx, integral_congr_ae hint]

/-- **Linearity.** Scaling `f` and a function representing `T f` modulo constants by `z` gives a
function representing `T (z • f)` modulo constants. -/
theorem smul (hg : IsApplyModConst T K f g) (z : ℂ) : IsApplyModConst T K (z • f) (z • g) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simpa only [zero_smul] using isApplyModConst_zero
  intro c ρ f' hf'
  -- `f'` is `z` times the restriction `z⁻¹ • f'` of `f`, so `T f' = z • T (z⁻¹ • f')`.
  have hf'' : z⁻¹ • f' =ᵐ[volume] (ball c ρ).indicator f := by
    filter_upwards [Lp.coeFn_smul z⁻¹ f', hf'] with y h1 h2
    rw [h1, Pi.smul_apply, h2]
    by_cases hy : y ∈ ball c ρ <;> simp [hy, hz]
  have hT : T f' = z • T (z⁻¹ • f') := by rw [← map_smul, smul_inv_smul₀ hz]
  obtain ⟨a, ha⟩ := hg c ρ _ hf''
  refine ⟨z • a, ?_⟩
  filter_upwards [ha, ae_restrict_of_ae (Lp.coeFn_smul z (T (z⁻¹ • f')))] with x hx hTx
  simp_rw [hT, hTx, Pi.smul_apply, hx, smul_comm _ z]
  rw [integral_smul, smul_add, smul_add]

/-- **Linearity.** Adding functions representing `T f₁` and `T f₂` modulo constants gives a
function representing `T (f₁ + f₂)` modulo constants, for a Calderón–Zygmund operator `T` and
essentially bounded `f₁` and `f₂`. -/
theorem add {f₁ f₂ g₁ g₂ : V → F} (hg₁ : IsApplyModConst T K f₁ g₁)
    (hg₂ : IsApplyModConst T K f₂ g₂) (h : HasStandardKernel T K C δ) (hf₁ : MemLp f₁ ∞ volume)
    (hf₂ : MemLp f₂ ∞ volume) : IsApplyModConst T K (f₁ + f₂) (g₁ + g₂) := fun c ρ f' hf' ↦ by
  have hm₁ := memLp_indicator_of_memLp_top hf₁ measurableSet_ball.nullMeasurableSet
    (measure_ball_lt_top (x := c) (r := ρ)).ne 2
  have hm₂ := memLp_indicator_of_memLp_top hf₂ measurableSet_ball.nullMeasurableSet
    (measure_ball_lt_top (x := c) (r := ρ)).ne 2
  -- The restriction of `f₁ + f₂` is the sum of the restrictions of `f₁` and `f₂`.
  have hf'' : f' = hm₁.toLp + hm₂.toLp := by
    refine Lp.ext ?_
    filter_upwards [hf', Lp.coeFn_add hm₁.toLp hm₂.toLp, hm₁.coeFn_toLp, hm₂.coeFn_toLp]
      with y h0 h1 h2 h3
    rw [h0, h1, Pi.add_apply, h2, h3]
    by_cases hy : y ∈ ball c ρ <;> simp [hy]
  obtain ⟨a₁, ha₁⟩ := hg₁ c ρ _ hm₁.coeFn_toLp
  obtain ⟨a₂, ha₂⟩ := hg₂ c ρ _ hm₂.coeFn_toLp
  refine ⟨a₁ + a₂, ?_⟩
  filter_upwards [ha₁, ha₂, ae_restrict_of_ae (Lp.coeFn_add (T hm₁.toLp) (T hm₂.toLp)),
    ae_restrict_mem measurableSet_ball] with x hx₁ hx₂ hT hx
  simp only [hf'', map_add, hT, Pi.add_apply, hx₁, hx₂, smul_add]
  rw [integral_add (h.integrableOn_sub_smul hf₁ measurableSet_ball.compl (compl_ball_subset hx))
    (h.integrableOn_sub_smul hf₂ measurableSet_ball.compl (compl_ball_subset hx))]
  abel

/-- **Uniqueness up to a constant.** Two functions representing `T f` modulo constants differ by a
constant almost everywhere, provided `f` is square integrable on every ball about `0`, so that
its restrictions to balls are in `L²`. -/
theorem exists_ae_eq_add_const {g₁ g₂ : V → F}
    (hf : ∀ R, MemLp f 2 (volume.restrict (ball (0 : V) R)))
    (h₁ : IsApplyModConst T K f g₁) (h₂ : IsApplyModConst T K f g₂) :
    ∃ b : F, ∀ᵐ x, g₁ x = g₂ x + b := by
  -- On each ball `B(0, k + 1)` both are the same description plus a constant.
  have hb (k : ℕ) : ∃ b : F, ∀ᵐ x, x ∈ ball (0 : V) (k + 1) → g₁ x = g₂ x + b := by
    obtain ⟨f', hf'⟩ : ∃ f' : Lp F 2 (volume : Measure V),
        f' =ᵐ[volume] (ball (0 : V) (2 * (k + 1))).indicator f :=
      ⟨_, ((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2
        (hf _)).coeFn_toLp⟩
    obtain ⟨a₁, ha₁⟩ := h₁ 0 _ f' hf'
    obtain ⟨a₂, ha₂⟩ := h₂ 0 _ f' hf'
    rw [mul_div_cancel_left₀ _ two_ne_zero] at ha₁ ha₂
    refine ⟨a₁ - a₂, (ae_restrict_iff' measurableSet_ball).1 ?_⟩
    filter_upwards [ha₁, ha₂] with x h1 h2
    rw [h1, h2]
    abel
  choose b hb using hb
  -- The constants agree, since the balls all contain `B(0, 1)`, which has positive measure.
  have hb0 (k : ℕ) : b k = b 0 := by
    have : (ae (volume.restrict (ball (0 : V) 1))).NeBot :=
      ae_restrict_neBot.2 (measure_ball_pos volume 0 one_pos).ne'
    obtain ⟨x, hxk, hx0, hxB⟩ := ((ae_restrict_of_ae (hb k)).and
      ((ae_restrict_of_ae (hb 0)).and
        (ae_restrict_mem (measurableSet_ball (x := (0 : V)) (ε := 1))))).exists
    refine add_left_cancel ((hxk (ball_subset_ball ?_ hxB)).symm.trans (hx0 (by simpa using hxB)))
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨b 0, ?_⟩
  filter_upwards [ae_all_iff.2 hb] with x hx
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  rw [hx k (mem_ball_zero_iff.2 (by linarith)), hb0 k]

/-- On `B(c, r)`, a function representing `T f` modulo constants is `T (1_{B(c, 2r)} f)` plus the
kernel integral off `B(c, 2r)`, up to a constant. -/
private theorem exists_ae_eq_on_ball (hg : IsApplyModConst T K f g) (hf : MemLp f ∞ volume)
    (c : V) (r : ℝ) :
    ∃ f' : Lp F 2 (volume : Measure V), f' =ᵐ[volume] (ball c (2 * r)).indicator f ∧
      ∃ a : F, ∀ᵐ x ∂volume.restrict (ball c r),
        g x = T f' x + (∫ y in (ball c (2 * r))ᶜ, (K x y - K c y) • f y) + a := by
  have hf' := (memLp_indicator_of_memLp_top hf measurableSet_ball.nullMeasurableSet
    (measure_ball_lt_top (x := c) (r := 2 * r)).ne 2).coeFn_toLp
  obtain ⟨a, ha⟩ := hg c (2 * r) _ hf'
  rw [mul_div_cancel_left₀ r two_ne_zero] at ha
  exact ⟨_, hf', a, ha⟩

/-- A function representing `T f` modulo constants, for a Calderón–Zygmund operator `T` and an
essentially bounded `f`, is integrable on every ball. -/
theorem integrableOn_ball (hg : IsApplyModConst T K f g) (h : HasStandardKernel T K C δ)
    (hf : MemLp f ∞ volume) (c : V) (r : ℝ) : IntegrableOn g (ball c r) := by
  obtain ⟨f', -, a, ha⟩ := hg.exists_ae_eq_on_ball hf c r
  have hr : 2 * r / 2 = r := mul_div_cancel_left₀ r two_ne_zero
  have : IsFiniteMeasure (volume.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  -- The kernel integral is measurable and bounded on `B(c, r)`.
  have htail : Integrable (fun x ↦ ∫ y in (ball c (2 * r))ᶜ, (K x y - K c y) • f y)
      (volume.restrict (ball c r)) := by
    have hm := h.aestronglyMeasurable_setIntegral_sub_smul hf.aestronglyMeasurable c (2 * r)
    rw [hr] at hm
    refine ⟨hm, (lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
        h.enorm_setIntegral_sub_smul_le hf.aestronglyMeasurable (hr.symm ▸ hx))).trans_lt ?_⟩
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (HasStandardKernel.coe_mul_volume_ball_mul_ofReal_ne_top V C δ).lt_top
      hf.eLpNorm_lt_top) (by simp [measure_ball_lt_top])
  exact ((((Lp.memLp (T f')).restrict _).integrable one_le_two).add htail).add
    (integrable_const a) |>.congr (ha.mono fun x hx ↦ hx.symm)

variable [CompleteSpace F] in
/-- **Calderón–Zygmund operators map `L^∞` to BMO.** If `T` has the standard kernel `K` with
constant `C` and exponent `δ`, then every function `g` representing `T f` modulo constants, for
an essentially bounded `f` on the `n`-dimensional space `V`, satisfies

`‖g‖_{BMO} ≤ 2 (2^{n/2} ‖T‖ + B) ‖f‖_∞`, where `B = C |B(0, 1)| 2ⁿ / (2^δ - 1)`,

as an inequality in `ℝ≥0∞`. -/
theorem bmoSeminorm_le (hg : IsApplyModConst T K f g) (h : HasStandardKernel T K C δ)
    (hf : MemLp f ∞ volume) :
    bmoSeminorm g volume ≤
      2 * ((2 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T‖ₑ +
        C * volume (ball (0 : V) 1) *
          ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))) * eLpNorm f ∞ volume := by
  refine TauCeti.bmoSeminorm_le fun c r ↦ ?_
  -- On `B(c, r)`, `g` is `T (1_{B(c, 2r)} f)` plus the kernel integral off `B(c, 2r)`, up to `a`,
  -- and the kernel integral is at most `B ‖f‖_∞` by Hörmander's condition in the first variable.
  obtain ⟨f', hf', a, ha⟩ := hg.exists_ae_eq_on_ball hf c r
  refine T.setLAverage_enorm_sub_setAverage_le_of_enorm_sub_apply_sub_le (a := a) hf'
    (Measure.addHaar_ball_two_mul volume c r).le (hg.integrableOn_ball h hf c r) ?_
  have hcancel (u v w : F) : u + v + w - u - w = v := by abel
  filter_upwards [ha, ae_restrict_mem measurableSet_ball] with x hx hxB
  rw [hx, hcancel]
  exact h.enorm_setIntegral_sub_smul_le hf.aestronglyMeasurable
    (by rwa [mul_div_cancel_left₀ r two_ne_zero])

variable [CompleteSpace F] in
/-- **Calderón–Zygmund operators map `L^∞` to BMO.** A function representing `T f` modulo
constants, for a Calderón–Zygmund operator `T` and an essentially bounded `f`, has bounded mean
oscillation. Its BMO seminorm is bounded by `TauCeti.IsApplyModConst.bmoSeminorm_le`. -/
theorem memBMO (hg : IsApplyModConst T K f g) (h : HasStandardKernel T K C δ)
    (hf : MemLp f ∞ volume) : MemBMO g volume :=
  memBMO_iff.2 ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, hg.integrableOn_ball h hf x 1⟩,
    (hg.bmoSeminorm_le h hf).trans_lt <| ENNReal.mul_lt_top (ENNReal.mul_lt_top
      ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2
        ⟨ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp)) eNorm_lt_top,
          (HasStandardKernel.coe_mul_volume_ball_mul_ofReal_ne_top V C δ).lt_top⟩))
      hf.eLpNorm_lt_top⟩

end IsApplyModConst

variable [CompleteSpace F] in
/-- **Calderón–Zygmund operators map `L^∞` to BMO, linearly in the constants.** Given `C` and `δ`,
there is a constant `D` with the following property. Let `T` be an operator with `‖T‖ ≤ A` and a
standard kernel `K` with constant `C A` and exponent `δ`, let `f` be essentially bounded, and let
`g` represent `T f` modulo constants. Then `‖g‖_{BMO} ≤ D A ‖f‖_∞`. -/
theorem exists_bmoSeminorm_le_mul_of_isApplyModConst (C : ℝ≥0) (δ : ℝ) :
    ∃ D : ℝ≥0, ∀ (T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
      (K : V → V → ℂ) {A : ℝ≥0}, ‖T‖ ≤ A → HasStandardKernel T K (C * A) δ →
      ∀ {f g : V → F}, MemLp f ∞ volume → IsApplyModConst T K f g →
        bmoSeminorm g volume ≤ D * A * eLpNorm f ∞ volume := by
  set D : ℝ≥0∞ := 2 * ((2 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) +
    C * volume (ball (0 : V) 1) * ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1)))
  have hD : D ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
      HasStandardKernel.coe_mul_volume_ball_mul_ofReal_ne_top V C δ⟩)
  refine ⟨D.toNNReal, fun T K {A} hTA hTK {f g} hf hg ↦ ?_⟩
  have hT : ‖T‖ₑ ≤ A := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hTA
  refine (hg.bmoSeminorm_le hTK hf).trans ?_
  rw [ENNReal.coe_toNNReal hD, ENNReal.coe_mul]
  gcongr ?_ * _
  calc _ ≤ 2 * ((2 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * A + C * A * volume (ball (0 : V) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))) := by gcongr
    _ = D * A := by simp only [D]; ring

namespace HasStandardKernel

variable [CompleteSpace F]

/-- **Calderón–Zygmund operators map `L^∞` to BMO**, on `L²`. If `T` has the standard kernel `K`
with constant `C` and exponent `δ`, then for every `f ∈ L²` on the `n`-dimensional space `V`,

`‖T f‖_{BMO} ≤ 2 (2^{n/2} ‖T‖ + B) ‖f‖_∞`, where `B = C |B(0, 1)| 2ⁿ / (2^δ - 1)`,

as an inequality in `ℝ≥0∞`. This is `TauCeti.IsApplyModConst.bmoSeminorm_le` for the
representative `T f` (`TauCeti.HasStandardKernel.isApplyModConst_apply`). -/
theorem bmoSeminorm_le (h : HasStandardKernel T K C δ) (f : Lp F 2 (volume : Measure V)) :
    bmoSeminorm (T f) volume ≤
      2 * ((2 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T‖ₑ +
        C * volume (ball (0 : V) 1) *
          ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))) * eLpNorm f ∞ volume := by
  rcases ne_or_eq (eLpNorm f ∞ volume) ∞ with hf | hf
  · exact (h.isApplyModConst_apply f).bmoSeminorm_le h
      ((memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 hf.lt_top)
  -- For `f ∉ L^∞` the bound is `∞`, unless `T = 0`, when `T f = 0`.
  rcases eq_or_ne ‖T‖ₑ 0 with hT | hT
  · rw [eNorm_eq_nnNorm, ENNReal.coe_eq_zero] at hT
    rw [(nnNorm_eq_zero (a := T)).1 hT, zero_apply,
      bmoSeminorm_congr_ae (Lp.coeFn_zero ..), bmoSeminorm_zero]
    exact zero_le
  · rw [hf, ENNReal.mul_top (by simp [hT])]
    exact le_top

/-- **Calderón–Zygmund operators map `L^∞` to BMO**: if `f ∈ L²` is also essentially bounded,
then `T f` has bounded mean oscillation. Its BMO seminorm is bounded by
`TauCeti.HasStandardKernel.bmoSeminorm_le`. -/
theorem memBMO (h : HasStandardKernel T K C δ) {f : Lp F 2 (volume : Measure V)}
    (hf : eLpNorm f ∞ volume ≠ ∞) : MemBMO (T f) volume :=
  (h.isApplyModConst_apply f).memBMO h
    ((memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 hf.lt_top)

end HasStandardKernel

end TauCeti
