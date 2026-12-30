/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output

/-!
# The ends of the pair of pants with the output end recentred

In some families of Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, such as the input-exchange
family (`TauCeti.Floer.exchangePerturbation`), the data on the two input ends stay in place, while
on the output end they are cylindrical in the end chart recentred at a real number `a` depending on
the parameter. This file treats the three ends of such data together: the offset
`TauCeti.Floer.endOffset a q` of the end `q` is the translation `(a, 0)` for the output end and `0`
for the input ends, and the end `q` is read in the chart `ζ ↦ φ'_q(ζ) + endOffset a q`, for the
positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`).

## Main results

* `TauCeti.Floer.positiveEndChart_add_endOffset_mem`: these charts map the points of height
  `s > T` into `S`, if `T ≥ 0` and `|a| ≤ 1 + T`.
* `TauCeti.Floer.lt_fst_positiveEndCoord_of_add_one_lt_sub_endOffset`: for `|a| ≤ 1`, a point beyond
  the height `T + 1` of such a chart lies beyond the height `T` of the end in its usual position.
* `TauCeti.Floer.eq_smul_endAngularForm_of_add_endOffset`,
  `TauCeti.Floer.eq_of_endChart_add_endOffset`: perturbations and end structures which are
  cylindrical on the input ends and on the recentred output end are cylindrical on every end moved
  by its offset.
-/

public section

open Complex Filter Topology TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

/-- The offset of the end `q` in a family whose output end is recentred at `a ∈ ℝ`: the translation
`(a, 0)` on the output end, and `0` on the two input ends. -/
def endOffset (a : ℝ) (q : Puncture) : ℝ × ℝ := if q = .inf then (a, 0) else 0

@[simp]
theorem endOffset_inf (a : ℝ) : endOffset a .inf = (a, 0) := by simp [endOffset]

@[simp]
theorem endOffset_of_ne {a : ℝ} {q : Puncture} (hq : q ≠ .inf) : endOffset a q = 0 := by
  simp [endOffset, hq]

@[simp]
theorem endOffset_zero (q : Puncture) : endOffset 0 q = 0 := by
  unfold endOffset
  split_ifs <;> rfl

/-- The offsets of an end converge along converging centres. -/
theorem tendsto_endOffset {ι : Type*} {l : Filter ι} {c : ι → ℝ} {c₀ : ℝ} (hc : Tendsto c l (𝓝 c₀))
    (q : Puncture) : Tendsto (fun k ↦ endOffset (c k) q) l (𝓝 (endOffset c₀ q)) := by
  by_cases hq : q = .inf
  · subst hq
    simpa only [endOffset_inf] using hc.prodMk_nhds tendsto_const_nhds
  · simpa only [endOffset_of_ne hq] using tendsto_const_nhds

/-- Beyond the height `T ≥ |a| - 1` on the end `q`, `T ≥ 0`, the positive end chart moved by the
offset of `q` for the output end recentred at `a` maps into `S`. -/
theorem positiveEndChart_add_endOffset_mem {T a : ℝ} (hT : 0 ≤ T) (ha : |a| ≤ 1 + T)
    (q : Puncture) {ζ : ℝ × ℝ} (hζ : T < ζ.1) :
    positiveEndChart q ζ + endOffset a q ∈ thricePuncturedSphereReal := by
  by_cases hq : q = .inf
  · subst hq
    -- The point has norm at least `2 e^{2πs} - |a| > 1`.
    have hn := norm_sub_norm_le (equivRealProdCLM.symm (positiveEndChart .inf ζ)) (-(a : ℂ))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      norm_equivRealProdCLM_symm_positiveEndChart_inf ζ.1 ζ.2] at hn
    have hexp := Real.add_one_le_exp (2 * Real.pi * ζ.1)
    have h1 : 1 < ‖equivRealProdCLM.symm (positiveEndChart .inf ζ) + a‖ := by
      nlinarith [Real.two_le_pi]
    rw [endOffset_inf, mem_thricePuncturedSphereReal_iff,
      TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero]
    exact ⟨fun h ↦ by norm_num [h] at h1, fun h ↦ by norm_num [h] at h1⟩
  · rw [endOffset_of_ne hq, add_zero]
    exact positiveEndChart_mem_thricePuncturedSphereReal (hT.trans_lt hζ)

/-- Beyond the height `T + 1` of the end `q` moved by its offset, for the output end recentred at
`a` with `|a| ≤ 1`, a point lies beyond the height `T ≥ 0` of the end `q`. -/
theorem lt_fst_positiveEndCoord_of_add_one_lt_sub_endOffset {T a : ℝ} (hT : 0 ≤ T) (ha : |a| ≤ 1)
    {q : Puncture} {z : ℝ × ℝ} (hz : T + 1 < (positiveEndCoord q (z - endOffset a q)).1) :
    T < (positiveEndCoord q z).1 := by
  by_cases hq : q = .inf
  · subst hq
    rw [endOffset_inf] at hz
    exact lt_fst_positiveEndCoord_inf_of_add_one_lt ha hT hz
  · rw [endOffset_of_ne hq, sub_zero] at hz
    linarith

/-- A perturbation which is `H_q(t) dt` beyond `T₀` on the input ends `q`, and on the output end
recentred at `a`, is `H_q(t) dt` beyond `T₀` on every end `q` moved by its offset. -/
theorem eq_smul_endAngularForm_of_add_endOffset {M : Type*} {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {H : Puncture → ℝ → M → ℝ} {a T₀ : ℝ}
    (hKH : ∀ q, q ≠ .inf → ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKH' : ∀ w x, T₀ ≤ -(Puncture.inf.endCoord w).re →
      K (w + a) x = H .inf (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w)
    (q : Puncture) (w : ℂ) (x : M) (hw : T₀ ≤ q.endSign * (q.endCoord w).re) :
    K (w + equivRealProdCLM.symm (endOffset a q)) x =
      H q (q.endCoord w).im x • q.endAngularForm w := by
  by_cases hq : q = .inf
  · subst hq
    have hsymm : equivRealProdCLM.symm ((a, 0) : ℝ × ℝ) = (a : ℂ) := by
      apply Complex.ext <;> simp
    rw [endOffset_inf, hsymm]
    exact hKH' w x (by simpa using hw)
  · rw [endOffset_of_ne hq, map_zero, add_zero]
    exact hKH q hq w x hw

/-- Structures which are `J_q(t)` beyond `T₀` in the end charts of the input ends `q`, and in that
of the output end recentred at `a`, are `J_q(t)` beyond `T₀` in the end chart of every end `q` moved
by its offset. -/
theorem eq_of_endChart_add_endOffset {X : Type*} {β : X → Type*} {J : ℝ × ℝ → (x : X) → β x}
    {Jq : Puncture → ℝ → (x : X) → β x} {a T₀ : ℝ}
    (hJe : ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t) + (a, 0)) x = Jq .inf t x)
    (q : Puncture) (s t : ℝ) (x : X) (hs : T₀ ≤ s) :
    J (endChart q (q.endSign * s, t) + endOffset a q) x = Jq q t x := by
  by_cases hq : q = .inf
  · subst hq
    rw [endOffset_inf, Puncture.endSign_inf, neg_one_mul]
    exact hJe' s t x hs
  · rw [endOffset_of_ne hq, add_zero]
    exact hJe q hq s t x hs

end TauCeti.Floer
