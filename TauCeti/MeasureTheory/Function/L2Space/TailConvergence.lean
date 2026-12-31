/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.TendstoExpTail
public import TauCeti.MeasureTheory.Function.L2Space.HalfLineTranslate
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Convergence of the translates of functions with a common exponential tail

Let real functions `F n` on the line converge to `f` with a common exponential tail
(`TauCeti.TendstoExpTail`). This file proves that the curves `t ↦ F n (· + t)` of their translates
in `L²(0, ∞)`, `TauCeti.tailTranslate (F n)`, converge to that of `f` in the same sense. Hence the
kernels `(x, y) ↦ ∫₀^∞ F n (x + t) G n (y + t) dt` built from two such families converge jointly in
the index and the points. The Airy kernel is a limit of this form.

## Main results

* `TauCeti.TendstoExpTail.tailTranslate`: the curves of translates in `L²(0, ∞)` converge with a
  common exponential tail of the same rate.
* `TauCeti.TendstoExpTail.tendsto_inner`: the inner products of the translates of two families
  converge jointly in the index and the two points.
-/

public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace TauCeti.TendstoExpTail

variable {ι : Type*} {l : Filter ι} {a b : ℝ} {F G : ι → ℝ → ℝ} {f g : ℝ → ℝ}

/-- **Convergence with an exponential tail passes to the translates in `L²(0, ∞)`**: if real
functions `F n → f` converge with common tails `C e^{-at}`, `0 < a`, then the curves
`t ↦ F n (· + t)` in `L²(0, ∞)` converge to `t ↦ f(· + t)` with common tails of the same rate. -/
protected theorem tailTranslate (ha : 0 < a) (h : TendstoExpTail a F f l) :
    TendstoExpTail a (fun n ↦ tailTranslate (F n)) (tailTranslate f) l where
  superexponentialDecay n := (h.superexponentialDecay n).tailTranslate
  tendsto t := by
    obtain ⟨l', _, hle, h'⟩ := h.exists_isCountablyGenerated
    obtain ⟨C, hC⟩ := h'.exists_eventually_norm_comp_add_sub_le t
    have hlim := tendsto_tailTranslate_of_norm_le_mul_exp ha (.of_forall fun p : ι × ℝ ↦
      ((h.superexponentialDecay p.1).comp_add_const _).continuous.aestronglyMeasurable)
      (hC.mono fun p hp ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hp x (le_of_lt hx))
      (.of_forall (h'.tendsto_comp_add_sub t))
    refine (hlim.mono_left (prod_mono_left _ hle)).congr fun p ↦ ?_
    rw [tailTranslate_comp_add_const, add_sub_cancel]
  exists_norm_le s := by
    obtain ⟨C, hC⟩ := h.exists_norm_le s
    exact ⟨C / √(2 * a), hC.mono fun n hn t ht ↦ norm_tailTranslate_le_of_norm_le_mul_exp ha
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hn x (ht.trans (le_of_lt hx)))⟩

/-- **Convergence of the inner products of translates.** If `F n → f` and `G n → g` with common
exponential tails, then `⟪F n (· + x'), G n (· + y')⟫` in `L²(0, ∞)`, the integral
`∫₀^∞ F n (t + x') G n (t + y') dt`, tends to `⟪f(· + x), g(· + y)⟫` as `n → l` and
`(x', y') → (x, y)`. -/
theorem tendsto_inner (ha : 0 < a) (hb : 0 < b) (hF : TendstoExpTail a F f l)
    (hG : TendstoExpTail b G g l) (x y : ℝ) :
    Tendsto (fun p : ι × (ℝ × ℝ) ↦
      ⟪TauCeti.tailTranslate (F p.1) p.2.1, TauCeti.tailTranslate (G p.1) p.2.2⟫)
      (l ×ˢ 𝓝 (x, y)) (𝓝 ⟪TauCeti.tailTranslate f x, TauCeti.tailTranslate g y⟫) :=
  ((hF.tailTranslate ha).tendsto_fst x y).inner ((hG.tailTranslate hb).tendsto_snd x y)

end TauCeti.TendstoExpTail
