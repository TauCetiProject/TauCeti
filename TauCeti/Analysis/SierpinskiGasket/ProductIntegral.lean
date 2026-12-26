/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Measure
public import TauCeti.Analysis.SierpinskiGasket.OscillationDecay
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals of products of harmonic functions on the Sierpiński gasket

Let `μ` be the self-similar probability measure with weights `1/3` on the gasket `K`, and let `g`
and `h` be continuous on `K` and follow the `(2/5, 2/5, 1/5)` rule, with corner values `c` and `d`.
Then

`∫ g h dμ = (3 ∑ᵢ cᵢ dᵢ + 4 (∑ᵢ cᵢ) (∑ᵢ dᵢ)) / 45`

(`FollowsRule.integral_mul_eq`). So the `L²(μ)` inner product of two harmonic functions is an
explicit bilinear form in their corner values. With `h = 1` the formula says that the integral of
`g` is the mean of its corner values.

Both sides are the averages of the corresponding quantities for the restrictions of `g` and `h` to
the cells of level `m`: for the integral this is the invariance of `μ`, and for the right-hand side
it is an identity for the rule matrices. The coefficients of the products `cᵢ dⱼ` on the right are
positive with sum `1`, and `g` and `h` oscillate by at most a constant times `(3/5)^m` on a cell of
level `m`, so the two sides differ by at most a constant times `(3/5)^m`.

If only the restrictions of `g` and `h` to the cells of level `m` follow the rule, the integral is
the average over these cells of the same expression in the corner values on the cell
(`integral_mul_eq_of_comp_wordMap`). Products of two piecewise harmonic functions are of this
kind, in particular those of the tent functions of level `m` with a piecewise harmonic right-hand
side `φ`, whose integrals are the right-hand sides of the level-`m` systems for `Δf = φ`.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Example 8.2, for the measure and the rule matrices.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  pp. 1200–1201.
-/

public section

open Finset Filter Matrix MeasureTheory

namespace TauCeti.SierpinskiGasket

variable {K : Set Plane} {g h : Plane → ℝ}

/-- On the points of the gasket in the cell `F_w(K)`, a function that is continuous on the gasket
and follows the rule differs from its value at a corner of the cell by at most `(3/5)^|w|` times
its oscillation on the corners. -/
private theorem FollowsRule.abs_wordMap_sub_wordMap_corner_le (hK : sierpinskiIFS.IsAttractor K)
    (hg : FollowsRule g) (hgc : ContinuousOn g K) (w : List (Fin 3)) (i : Fin 3) {x : Plane}
    (hx : x ∈ K) :
    |g (sierpinskiIFS.wordMap w x) - g (sierpinskiIFS.wordMap w (corner i))| ≤ (3 / 5) ^ w.length *
      (univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner)) := by
  have hc : ContinuousOn (fun y ↦ g (sierpinskiIFS.wordMap w y)) K :=
    hgc.comp (sierpinskiIFS.lipschitzWith_wordMap w).continuous.continuousOn
      (sierpinskiIFS.mapsTo_wordMap hK.mapsTo w)
  have hV : Set.MapsTo (fun y ↦ g (sierpinskiIFS.wordMap w y)) vertexSet
      (Metric.closedBall (g (sierpinskiIFS.wordMap w (corner i))) ((3 / 5) ^ w.length *
        (univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner)))) :=
    fun y hy ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hg.abs_wordMap_sub_wordMap_le w hy
        (vertices_subset_vertexSet 0 (corner_mem_vertices 0 i))
  rw [← closure_vertexSet hK] at hc hx
  have := hV.closure_of_continuousOn hc hx
  rwa [Metric.isClosed_closedBall.closure_eq, Metric.mem_closedBall, Real.dist_eq] at this

/-- The value at the corner values `a` and `b` of the bilinear form that gives the integral of the
product of two functions following the rule. -/
private noncomputable def massForm (a b : Fin 3 → ℝ) : ℝ :=
  (3 * ∑ i, a i * b i + 4 * (∑ i, a i) * ∑ i, b i) / 45

/-- The form is the average of its values at the corner values on the three cells of level `1`. -/
private theorem sum_massForm_ruleMatrix (a b : Fin 3 → ℝ) :
    ∑ i, massForm (ruleMatrix i *ᵥ a) (ruleMatrix i *ᵥ b) = 3 * massForm a b := by
  simp only [massForm, ruleMatrix_mulVec_apply, Fin.sum_univ_three]
  simp
  ring

/-- The form is the average of its values at the corner values on the cells of level `m`. -/
private theorem FollowsRule.sum_massForm_comp_wordMap (hg : FollowsRule g) (hh : FollowsRule h)
    (m : ℕ) :
    ∑ w : Fin m → Fin 3, massForm (g ∘ sierpinskiIFS.wordMap (List.ofFn w) ∘ corner)
      (h ∘ sierpinskiIFS.wordMap (List.ofFn w) ∘ corner) =
        3 ^ m * massForm (g ∘ corner) (h ∘ corner) := by
  induction m generalizing g h with
  | zero => simp
  | succ m ih =>
    have key (i : Fin 3) := ih (hg.comp_cellMap i) (hh.comp_cellMap i)
    rw [Fintype.sum_piFinSucc]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, IFS.wordMap_cons,
      sierpinskiIFS_apply, Function.comp_assoc] at key ⊢
    simp only [key, ← mul_sum]
    simp only [hg.comp_cellMap_comp_corner, hh.comp_cellMap_comp_corner, sum_massForm_ruleMatrix]
    ring

/-- A product within `ε` of each product `aᵢ bⱼ` is within `ε` of the form at `a` and `b`, since the
coefficients of the form are positive with sum `1`. -/
private theorem abs_sub_massForm_le {a b : Fin 3 → ℝ} {t ε : ℝ}
    (hab : ∀ i j, |t - a i * b j| ≤ ε) : |t - massForm a b| ≤ ε := by
  simp only [abs_le, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true] at hab
  simp only [massForm, Fin.sum_univ_three, abs_le]
  simp at hab
  constructor <;> linarith

variable {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- The product of two functions continuous on the gasket is integrable. -/
private theorem integrable_mul (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hgc : ContinuousOn g K)
    (hhc : ContinuousOn h K) : Integrable (fun x ↦ g x * h x) μ :=
  integrable_of_continuousOn_of_measure_compl_eq_zero hK.isCompact
    ((prob_compl_eq_zero_iff hK.isCompact.isClosed.measurableSet).2 (hK.measure_eq_one hμ))
    (hgc.mul hhc)

/-- For functions following the rule, the integral of the product of their restrictions to a cell of
level `m` differs from the form at their corner values on the cell by at most a constant times
`(3/5)^m`. -/
private theorem FollowsRule.exists_abs_integral_wordMap_sub_massForm_le
    (hK : sierpinskiIFS.IsAttractor K) (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ)
    (hg : FollowsRule g) (hh : FollowsRule h) (hgc : ContinuousOn g K) (hhc : ContinuousOn h K) :
    ∃ C, ∀ w : List (Fin 3),
      |∫ x, g (sierpinskiIFS.wordMap w x) * h (sierpinskiIFS.wordMap w x) ∂μ -
        massForm (g ∘ sierpinskiIFS.wordMap w ∘ corner) (h ∘ sierpinskiIFS.wordMap w ∘ corner)| ≤
          (3 / 5) ^ w.length * C := by
  have hμK : μ Kᶜ = 0 :=
    (prob_compl_eq_zero_iff hK.isCompact.isClosed.measurableSet).2 (hK.measure_eq_one hμ)
  obtain ⟨M, hM⟩ := hK.isCompact.exists_bound_of_continuousOn hgc
  obtain ⟨N, hN⟩ := hK.isCompact.exists_bound_of_continuousOn hhc
  set D := univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner)
  set E := univ.sup' univ_nonempty (h ∘ corner) - univ.inf' univ_nonempty (h ∘ corner)
  refine ⟨M * E + N * D, fun w ↦ ?_⟩
  have hw := sierpinskiIFS.mapsTo_wordMap hK.mapsTo w
  have hwc := (sierpinskiIFS.lipschitzWith_wordMap w).continuous.continuousOn (s := K)
  have hint : Integrable
      (fun x ↦ g (sierpinskiIFS.wordMap w x) * h (sierpinskiIFS.wordMap w x)) μ :=
    integrable_mul hK hμ (hgc.comp hwc hw) (hhc.comp hwc hw)
  have hconst (c : ℝ) : ∫ _, c ∂μ = c := by simp
  rw [← hconst (massForm _ _), ← integral_sub hint (integrable_const _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_measure_compl_eq_zero hμK fun x hx ↦ ?_).trans_eq
    (by rw [probReal_univ, mul_one])
  refine abs_sub_massForm_le fun i j ↦ ?_
  set a := g (sierpinskiIFS.wordMap w x)
  set b := h (sierpinskiIFS.wordMap w x)
  set c := g (sierpinskiIFS.wordMap w (corner i))
  set d := h (sierpinskiIFS.wordMap w (corner j))
  have hac : |a - c| ≤ (3 / 5) ^ w.length * D :=
    hg.abs_wordMap_sub_wordMap_corner_le hK hgc w i hx
  have hbd : |b - d| ≤ (3 / 5) ^ w.length * E :=
    hh.abs_wordMap_sub_wordMap_corner_le hK hhc w j hx
  have ha : |a| ≤ M := hM _ (hw hx)
  have hd : |d| ≤ N := hN _ (hw (corner_mem_of_isAttractor hK j))
  calc |a * b - c * d| = |a * (b - d) + d * (a - c)| := by ring_nf
    _ ≤ |a| * |b - d| + |d| * |a - c| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ M * ((3 / 5) ^ w.length * E) + N * ((3 / 5) ^ w.length * D) :=
        add_le_add (mul_le_mul ha hbd (abs_nonneg _) ((abs_nonneg a).trans ha))
          (mul_le_mul hd hac (abs_nonneg _) ((abs_nonneg d).trans hd))
    _ = (3 / 5) ^ w.length * (M * E + N * D) := by ring

/-- **The integral of a product of harmonic functions.** If `g` and `h` are continuous on the
gasket and follow the `(2/5, 2/5, 1/5)` rule, the integral of `g h` against the self-similar
probability measure with weights `1/3` is `(3 ∑ᵢ cᵢ dᵢ + 4 (∑ᵢ cᵢ) (∑ᵢ dᵢ)) / 45`, where `c` and
`d` are the corner values of `g` and `h`. -/
theorem FollowsRule.integral_mul_eq (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hg : FollowsRule g)
    (hh : FollowsRule h) (hgc : ContinuousOn g K) (hhc : ContinuousOn h K) :
    ∫ x, g x * h x ∂μ = (3 * ∑ i, g (corner i) * h (corner i) +
      4 * (∑ i, g (corner i)) * ∑ i, h (corner i)) / 45 := by
  obtain ⟨C, hC⟩ := hg.exists_abs_integral_wordMap_sub_massForm_le hK hμ hh hgc hhc
  have key (m : ℕ) :
      |∫ x, g x * h x ∂μ - massForm (g ∘ corner) (h ∘ corner)| ≤ (3 / 5) ^ m * C := by
    have h3 : (0 : ℝ) < 3 ^ m := by positivity
    have hm : massForm (g ∘ corner) (h ∘ corner) = (3 ^ m : ℝ)⁻¹ * ∑ w : Fin m → Fin 3,
        massForm (g ∘ sierpinskiIFS.wordMap (List.ofFn w) ∘ corner)
          (h ∘ sierpinskiIFS.wordMap (List.ofFn w) ∘ corner) := by
      rw [hg.sum_massForm_comp_wordMap hh, inv_mul_cancel_left₀ h3.ne']
    rw [integral_eq_inv_three_pow_smul_sum hμ m (integrable_mul hK hμ hgc hhc), hm,
      smul_eq_mul, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 h3),
      inv_mul_le_iff₀ h3]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((3 / 5) ^ m * C)
      fun w _ ↦ ?_).trans_eq (by simp))
    simpa using hC (List.ofFn w)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 5)
    (by norm_num)).mul_const C
  rw [zero_mul] at hlim
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hlim key))

/-- **The integral of a product of piecewise harmonic functions.** If `g` and `h` are continuous on
the gasket and their restrictions to every cell of level `m` follow the `(2/5, 2/5, 1/5)` rule, the
integral of `g h` against the self-similar probability measure with weights `1/3` is the average
over the cells of level `m` of `(3 ∑ᵢ cᵢ dᵢ + 4 (∑ᵢ cᵢ) (∑ᵢ dᵢ)) / 45`, where `c` and `d` are the
values of `g` and `h` at the corners of the cell. -/
theorem integral_mul_eq_of_comp_wordMap (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (m : ℕ)
    (hg : ∀ w : Fin m → Fin 3, FollowsRule (g ∘ sierpinskiIFS.wordMap (List.ofFn w)))
    (hh : ∀ w : Fin m → Fin 3, FollowsRule (h ∘ sierpinskiIFS.wordMap (List.ofFn w)))
    (hgc : ContinuousOn g K) (hhc : ContinuousOn h K) :
    ∫ x, g x * h x ∂μ = (3 ^ m : ℝ)⁻¹ * ∑ w : Fin m → Fin 3,
      (3 * ∑ i, g (sierpinskiIFS.wordMap (List.ofFn w) (corner i)) *
          h (sierpinskiIFS.wordMap (List.ofFn w) (corner i)) +
        4 * (∑ i, g (sierpinskiIFS.wordMap (List.ofFn w) (corner i))) *
          ∑ i, h (sierpinskiIFS.wordMap (List.ofFn w) (corner i))) / 45 := by
  rw [integral_eq_inv_three_pow_smul_sum hμ m (integrable_mul hK hμ hgc hhc), smul_eq_mul]
  congr 1
  refine sum_congr rfl fun w _ ↦ ?_
  have hw := sierpinskiIFS.mapsTo_wordMap hK.mapsTo (List.ofFn w)
  have hwc := (sierpinskiIFS.lipschitzWith_wordMap (List.ofFn w)).continuous.continuousOn (s := K)
  exact (hg w).integral_mul_eq hK hμ (hh w) (hgc.comp hwc hw) (hhc.comp hwc hw)

end TauCeti.SierpinskiGasket
