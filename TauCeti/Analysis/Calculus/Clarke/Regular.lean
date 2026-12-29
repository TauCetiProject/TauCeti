/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import TauCeti.Analysis.Calculus.Clarke.Calculus
public import TauCeti.Analysis.Calculus.Clarke.SmoothConvex
import Mathlib.Analysis.Convex.Continuous

/-!
# Regular functions in the sense of Clarke

A real function `f` on a real normed space is *regular* at `x` (in the sense of Clarke) when it is
Lipschitz near `x` and, in every direction `v`, its one-sided directional derivative
`lim_{t ↓ 0} (f (x + t • v) - f x) / t` exists and equals Clarke's generalized directional
derivative `f°(x; v)` (F. Clarke, *Functional Analysis, Calculus of Variations and Optimal
Control*, GTM 264, Springer 2013, Definition 10.12, p. 199). For a regular function the upper
limit defining `f°(x; v)` is attained along the base point `y = x`.

Strictly differentiable functions, in particular continuously differentiable ones, are regular, and
so are convex functions continuous at `x`; on the other hand `-‖·‖` is not regular at `0`, since its
one-sided derivative in a direction `v ≠ 0` is `-‖v‖` while its generalized directional derivative
is `‖v‖`. Regularity is what turns the inclusion of the sum rule into an equality: for `f` and `g`
regular at `x`, `(f + g)°(x; ·) = f°(x; ·) + g°(x; ·)`, the sum `f + g` is regular at `x`, and
`∂(f + g)(x) = ∂f(x) + ∂g(x)` (Clarke, Theorem 10.13, p. 200).

## Main definitions

* `TauCeti.ClarkeRegularAt f x`: `f` is regular at `x` in the sense of Clarke.

## Main results

* `HasStrictFDerivAt.clarkeRegularAt`, `ContDiffAt.clarkeRegularAt`: strictly differentiable and
  continuously differentiable functions are regular.
* `ConvexOn.clarkeRegularAt`: a convex function continuous at `x` is regular at `x`.
* `TauCeti.not_clarkeRegularAt_neg_norm`, `TauCeti.not_clarkeRegularAt_neg_abs`: `-‖·‖` is not
  regular at `0` in a nontrivial space; in particular `-|·|` is not regular at `0` on `ℝ`.
* `TauCeti.ClarkeRegularAt.clarkeDirDeriv_add`, `TauCeti.ClarkeRegularAt.add`,
  `TauCeti.ClarkeRegularAt.clarkeSubdiff_add`: for `f` and `g` regular at `x`, Clarke's derivative
  of `f + g` is the sum of theirs, `f + g` is regular, and equality holds in the sum rule.
-/

public section

noncomputable section

open Filter Topology Set
open scoped NNReal Pointwise

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E}

/-- A real function `f` is *regular* at `x` in the sense of Clarke (Clarke, Definition 10.12,
p. 199) when it is Lipschitz near `x` and, in every direction `v`, the one-sided difference
quotients `(f (x + t • v) - f x) / t` converge, as `t ↓ 0`, to Clarke's generalized directional
derivative `f°(x; v)`. -/
@[mk_iff]
structure ClarkeRegularAt (f : E → ℝ) (x : E) : Prop where
  /-- A regular function is Lipschitz near the point. -/
  lipschitz : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U
  /-- The one-sided directional derivatives exist and equal Clarke's directional derivatives. -/
  tendsto_slope : ∀ v, Tendsto (fun t : ℝ => (((f (x + t • v) - f x) / t : ℝ) : EReal))
    (𝓝[>] 0) (𝓝 (clarkeDirDeriv f x v))

/-- For `f` regular at `x`, the one-sided difference quotients converge in `ℝ` to the real number
`f°(x; v)`. -/
theorem ClarkeRegularAt.tendsto_slope_toReal (hf : ClarkeRegularAt f x) (v : E) :
    Tendsto (fun t : ℝ => (f (x + t • v) - f x) / t) (𝓝[>] 0)
      (𝓝 (clarkeDirDeriv f x v).toReal) := by
  obtain ⟨K, U, hU, hfU⟩ := hf.lipschitz
  rw [← EReal.tendsto_coe, coe_toReal_clarkeDirDeriv hU hfU]
  exact hf.tendsto_slope v

/-- For `f` and `g` regular at `x`, the one-sided difference quotients of `f + g` converge to
`f°(x; v) + g°(x; v)`. -/
private theorem ClarkeRegularAt.tendsto_slope_add (hf : ClarkeRegularAt f x)
    (hg : ClarkeRegularAt g x) (v : E) :
    Tendsto (fun t : ℝ => ((((f + g) (x + t • v) - (f + g) x) / t : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (((clarkeDirDeriv f x v).toReal + (clarkeDirDeriv g x v).toReal : ℝ) : EReal)) := by
  refine EReal.tendsto_coe.2 (((hf.tendsto_slope_toReal v).add
    (hg.tendsto_slope_toReal v)).congr fun t => ?_)
  simp only [Pi.add_apply]
  ring

/-- For `f` and `g` regular at `x`, Clarke's derivative of `f + g` is the sum of theirs:
`(f + g)°(x; v) = f°(x; v) + g°(x; v)`. -/
theorem ClarkeRegularAt.clarkeDirDeriv_add (hf : ClarkeRegularAt f x) (hg : ClarkeRegularAt g x)
    (v : E) : clarkeDirDeriv (f + g) x v = clarkeDirDeriv f x v + clarkeDirDeriv g x v := by
  obtain ⟨Kf, Uf, hUf, hfU⟩ := hf.lipschitz
  obtain ⟨Kg, Ug, hUg, hgU⟩ := hg.lipschitz
  have hsum := hf.tendsto_slope_add hg v
  rw [EReal.coe_add, coe_toReal_clarkeDirDeriv hUf hfU v, coe_toReal_clarkeDirDeriv hUg hgU v]
    at hsum
  exact le_antisymm (clarkeDirDeriv_add_le_add hUf hfU g v) (le_clarkeDirDeriv_of_tendsto hsum)

/-- For `f` and `g` regular at `x`, the sum `f + g` is regular at `x` (Clarke, Theorem 10.13,
p. 200). -/
theorem ClarkeRegularAt.add (hf : ClarkeRegularAt f x) (hg : ClarkeRegularAt g x) :
    ClarkeRegularAt (f + g) x := by
  obtain ⟨Kf, Uf, hUf, hfU⟩ := hf.lipschitz
  obtain ⟨Kg, Ug, hUg, hgU⟩ := hg.lipschitz
  refine ⟨⟨Kf + Kg, Uf ∩ Ug, inter_mem hUf hUg,
    (hfU.mono inter_subset_left).add (hgU.mono inter_subset_right)⟩, fun v => ?_⟩
  have hsum := hf.tendsto_slope_add hg v
  rwa [EReal.coe_add, coe_toReal_clarkeDirDeriv hUf hfU v, coe_toReal_clarkeDirDeriv hUg hgU v,
    ← hf.clarkeDirDeriv_add hg] at hsum

/-- **Equality in the sum rule** (Clarke, Theorem 10.13, p. 200): for `f` and `g` regular at `x`,
`∂(f + g)(x) = ∂f(x) + ∂g(x)`. -/
theorem ClarkeRegularAt.clarkeSubdiff_add (hf : ClarkeRegularAt f x)
    (hg : ClarkeRegularAt g x) :
    clarkeSubdiff (f + g) x = clarkeSubdiff f x + clarkeSubdiff g x := by
  refine (clarkeSubdiff_add_subset hf.lipschitz hg.lipschitz).antisymm ?_
  intro ζ hζ v
  obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, rfl⟩ := Set.mem_add.1 hζ
  rw [hf.clarkeDirDeriv_add hg, add_apply, EReal.coe_add]
  exact add_le_add (hζ₁ v) (hζ₂ v)

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

/-- A function strictly differentiable at `x` is regular at `x` (Clarke, p. 199, for continuously
differentiable functions). -/
theorem _root_.HasStrictFDerivAt.clarkeRegularAt {f' : StrongDual ℝ E}
    (hf : HasStrictFDerivAt f f' x) : ClarkeRegularAt f x := by
  refine ⟨hf.exists_lipschitzOnWith, fun v => ?_⟩
  rw [hf.clarkeDirDeriv_eq]
  refine (continuous_coe_real_ereal.tendsto _).comp ?_
  exact (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.congr fun t => by
    rw [smul_eq_mul, div_eq_inv_mul]

/-- A function continuously differentiable near `x` is regular at `x` (Clarke, p. 199). -/
theorem _root_.ContDiffAt.clarkeRegularAt {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x)
    (hn : n ≠ 0) : ClarkeRegularAt f x :=
  (hf.hasStrictFDerivAt_fderiv hn).clarkeRegularAt

/-- A convex function continuous at `x` is regular at `x` (Clarke, p. 199). -/
theorem _root_.ConvexOn.clarkeRegularAt (hf : ConvexOn ℝ univ f) (hc : ContinuousAt f x) :
    ClarkeRegularAt f x := by
  refine ⟨?_, fun v => ?_⟩
  · have hl : LocallyLipschitzOn univ f :=
      ((hf.continuousOn_tfae isOpen_univ univ_nonempty).out 3 1).1
        (⟨x, mem_univ x, hc⟩ : ∃ x₀ ∈ univ, ContinuousAt f x₀)
    simpa only [nhdsWithin_univ] using hl (mem_univ x)
  · rw [hf.clarkeDirDeriv_eq_dirDeriv hc]
    exact hf.tendsto_slope_dirDeriv x v

/-- In a nontrivial normed space, `-‖·‖` is not regular at `0`: its one-sided derivative in a
direction `v ≠ 0` is `-‖v‖`, while its generalized directional derivative there is at least
`‖v‖`. -/
theorem not_clarkeRegularAt_neg_norm [Nontrivial E] :
    ¬ ClarkeRegularAt (fun y : E => -‖y‖) 0 := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  -- The one-sided quotients of `-‖·‖` at `0` in the direction `v` are constant, equal to `-‖v‖`.
  have hneg : Tendsto (fun t : ℝ => (((-‖(0 : E) + t • v‖ - -‖(0 : E)‖) / t : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 ((-‖v‖ : ℝ) : EReal)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, norm_zero, neg_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht.le]
    congr 1
    field_simp
  -- Those of `‖·‖` at `0` in the direction `-v` are constant, equal to `‖v‖`.
  have hpos : Tendsto (fun t : ℝ => (((‖(0 : E) + t • -v‖ - ‖(0 : E)‖) / t : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 ((‖v‖ : ℝ) : EReal)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, norm_zero, sub_zero, norm_smul, norm_neg, Real.norm_of_nonneg ht.le]
    congr 1
    field_simp
  have hle : ((‖v‖ : ℝ) : EReal) ≤ clarkeDirDeriv (fun y : E => -‖y‖) 0 v := by
    have hfun : (fun y : E => -‖y‖) = -fun y : E => ‖y‖ := by ext; simp
    rw [hfun, clarkeDirDeriv_neg]
    exact le_clarkeDirDeriv_of_tendsto hpos
  have heq := tendsto_nhds_unique hneg (h.tendsto_slope v)
  rw [← heq, EReal.coe_le_coe_iff] at hle
  linarith [norm_pos_iff.2 hv]

/-- `-|·|` is not regular at `0` (Clarke, p. 199). -/
theorem not_clarkeRegularAt_neg_abs : ¬ ClarkeRegularAt (fun y : ℝ => -|y|) 0 := by
  simpa only [Real.norm_eq_abs] using not_clarkeRegularAt_neg_norm (E := ℝ)

end Normed

end TauCeti
