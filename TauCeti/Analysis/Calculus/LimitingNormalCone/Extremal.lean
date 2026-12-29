/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Calculus.LimitingNormalCone
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# The extremal principle for limiting normal cones

Let `C` and `D` be subsets of a finite-dimensional real normed space that are closed near a common
point `x`. If arbitrarily small translations of `C` have no common point with `D` in a fixed
neighbourhood of `x`, then some nonzero functional `v` is a limiting normal to `C` at `x` while `-v`
is a limiting normal to `D` at `x`. For convex sets this is a separation theorem; here no convexity
is assumed.

The proof minimizes, for a small translation `a` and a Euclidean norm on the space,
`‖c - a - d‖ + ‖c - x‖² + ‖d - x‖²` over `c ∈ C` and `d ∈ D` near `x`. The minimum is at most `‖a‖`,
so the minimizers tend to `x` with `a`, and `c - a ≠ d` there by assumption. The function is
therefore differentiable at a minimizer, and minimality in each variable gives regular normals to
`C` at `c` and to `D` at `d` that are, up to terms tending to `0`, opposite unit vectors. A limit
point of these unit vectors is the required normal.

## Main results

* `IsLocalMinOn.neg_mem_regularNormalCone`: at a local minimum on `C`, the negative of the
  derivative is a regular normal to `C`.
* `TauCeti.exists_ne_zero_mem_limitingNormalCone_of_extremal`: the extremal principle.

## References

* B. S. Mordukhovich, *Variational Analysis and Generalized Differentiation I*, Grundlehren der
  mathematischen Wissenschaften 330, Springer, 2006, Definition 2.1, p. 172, and Theorem 2.8,
  p. 178.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften 317, Springer, 1998, Proposition 9.69(c), p. 414.
-/

public section

open Filter Set Topology

/-- **Fermat's rule on a set.** If `f` has a local minimum on `C` at `x ∈ C` and is differentiable
there within `C`, the negative of its derivative is a regular normal to `C` at `x`. -/
theorem IsLocalMinOn.neg_mem_regularNormalCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {x : E} {f : E → ℝ} {f' : StrongDual ℝ E} (h : IsLocalMinOn f C x)
    (hf : HasFDerivWithinAt f f' C x) (hx : x ∈ C) : -f' ∈ TauCeti.regularNormalCone C x := by
  refine TauCeti.mem_regularNormalCone_iff.2 ⟨hx, fun ε hε ↦ ?_⟩
  filter_upwards [h, hf.isLittleO.bound hε] with y hy hbound
  rw [Real.norm_eq_abs, abs_le] at hbound
  rw [neg_apply]
  linarith [hbound.2]

namespace TauCeti

section Euclidean

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- Away from its zeros, the derivative of `z ↦ ‖T (z - b)‖ + ‖T (z - x)‖ ^ 2`. -/
private theorem hasFDerivAt_norm_add_norm_sq (T : E →L[ℝ] F) {b x z : E} (h : T (z - b) ≠ 0) :
    HasFDerivAt (fun z ↦ ‖T (z - b)‖ + ‖T (z - x)‖ ^ 2)
      ((innerSL ℝ (‖T (z - b)‖⁻¹ • T (z - b) + (2 : ℝ) • T (z - x))).comp T) z := by
  have hsub (y : E) : HasFDerivAt (fun z ↦ T (z - y)) T z :=
    T.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
  have h₁ := (hsub b).norm_sq.sqrt (by simpa using h)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h₁
  refine (h₁.add (hsub x).norm_sq).congr_fderiv ?_
  ext y
  simp
  ring

/-- One step of the extremal principle: regular normals at points near `x` whose main parts are
opposite unit vectors. Here `T` compares the norm of `E` with a Euclidean norm. -/
private theorem exists_mem_regularNormalCone_of_disjoint (T : E →L[ℝ] F)
    (hT : Function.Injective T) {B C D : Set E} {x a : E} {δ : ℝ} (hδ : 0 < δ) (hxC : x ∈ C)
    (hxD : x ∈ D) (hB : {z | ‖T (z - x)‖ < δ} ⊆ B) (hCB : IsCompact (C ∩ B))
    (hDB : IsCompact (D ∩ B)) (hsep : ∀ c ∈ C, c - a ∈ D → c - a ∉ B) (ha : ‖T a‖ < δ ^ 2) :
    ∃ c ∈ C, ∃ d ∈ D, ∃ e : F, ‖e‖ = 1 ∧ ‖T (c - x)‖ < δ ∧ ‖T (d - x)‖ < δ ∧
      -(innerSL ℝ (e + (2 : ℝ) • T (c - x))).comp T ∈ regularNormalCone C c ∧
      -(innerSL ℝ (-e + (2 : ℝ) • T (d - x))).comp T ∈ regularNormalCone D d := by
  have hxB : x ∈ B := hB (by simpa using hδ)
  obtain ⟨⟨c, d⟩, ⟨⟨hc, hcB⟩, hd, hdB⟩, hmin⟩ := (hCB.prod hDB).exists_isMinOn
    ⟨(x, x), ⟨hxC, hxB⟩, hxD, hxB⟩
    (f := fun p ↦ ‖T (p.1 - (a + p.2))‖ + ‖T (p.1 - x)‖ ^ 2 + ‖T (p.2 - x)‖ ^ 2) (by fun_prop)
  replace hmin (c' d' : E) (hc' : c' ∈ C ∩ B) (hd' : d' ∈ D ∩ B) :
      ‖T (c - (a + d))‖ + ‖T (c - x)‖ ^ 2 + ‖T (d - x)‖ ^ 2 ≤
        ‖T (c' - (a + d'))‖ + ‖T (c' - x)‖ ^ 2 + ‖T (d' - x)‖ ^ 2 :=
    isMinOn_iff.1 hmin (c', d') ⟨hc', hd'⟩
  -- The value at `(x, x)` is `‖T a‖`, so the minimizers are close to `x`.
  have hval := hmin x x ⟨hxC, hxB⟩ ⟨hxD, hxB⟩
  simp only [sub_add_cancel_right, map_neg, norm_neg, sub_self, map_zero, norm_zero] at hval
  have hcδ : ‖T (c - x)‖ < δ := lt_of_pow_lt_pow_left₀ 2 hδ.le <| by
    nlinarith [norm_nonneg (T (c - (a + d))), sq_nonneg ‖T (d - x)‖]
  have hdδ : ‖T (d - x)‖ < δ := lt_of_pow_lt_pow_left₀ 2 hδ.le <| by
    nlinarith [norm_nonneg (T (c - (a + d))), sq_nonneg ‖T (c - x)‖]
  have hnear {z : E} (hz : ‖T (z - x)‖ < δ) : ∀ᶠ y in 𝓝 z, y ∈ B :=
    mem_of_superset ((isOpen_lt (f := fun y ↦ ‖T (y - x)‖) (by fun_prop)
      continuous_const).mem_nhds hz) hB
  have hne : T (c - (a + d)) ≠ 0 := by
    rw [Ne, map_eq_zero_iff T hT, sub_eq_zero]
    rintro rfl
    exact hsep _ hc (by simpa using hd) (by simpa using hdB)
  have hne' : T (d - (c - a)) ≠ 0 := by
    rwa [← neg_sub, map_neg, neg_ne_zero, sub_sub]
  refine ⟨c, hc, d, hd, ‖T (c - (a + d))‖⁻¹ • T (c - (a + d)), norm_smul_inv_norm hne, hcδ, hdδ,
    ?_, ?_⟩
  · refine IsLocalMinOn.neg_mem_regularNormalCone ?_
      (hasFDerivAt_norm_add_norm_sq T hne).hasFDerivWithinAt hc
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hnear hcδ)] with y hy hyB
    linarith [hmin y d ⟨hy, hyB⟩ ⟨hd, hdB⟩]
  · have hflip (y : E) : T (y - (c - a)) = -T (c - (a + y)) := by
      rw [← map_neg]
      congr 1
      abel
    have h := IsLocalMinOn.neg_mem_regularNormalCone (C := D) ?_
      (hasFDerivAt_norm_add_norm_sq (x := x) T hne').hasFDerivWithinAt hd
    · simpa only [hflip, norm_neg, smul_neg] using h
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hnear hdδ)] with y hy hyB
      simp only [hflip, norm_neg]
      linarith [hmin c y ⟨hc, hcB⟩ ⟨hy, hyB⟩]

end Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The extremal principle.** Let `C` and `D` be sets in a finite-dimensional space, closed near
a common point `x`. If there are arbitrarily small `a` for which `C - a` and `D` have no common
point in the neighbourhood `U` of `x`, then some `v ≠ 0` is a limiting normal to `C` at `x` with
`-v` a limiting normal to `D` at `x`. The translations are given as values `a k` tending to `0`
along a filter; it is enough that the condition holds for frequently many `k`. -/
theorem exists_ne_zero_mem_limitingNormalCone_of_extremal {ι : Type*} {l : Filter ι} {C D : Set E}
    {x : E} (hC : ∃ V ∈ 𝓝 x, IsClosed (C ∩ V)) (hD : ∃ V ∈ 𝓝 x, IsClosed (D ∩ V))
    (hx : x ∈ C ∩ D) {U : Set E} (hU : U ∈ 𝓝 x) {a : ι → E} (ha : Tendsto a l (𝓝 0))
    (hsep : ∃ᶠ k in l, (fun c ↦ c - a k) '' C ∩ D ∩ U = ∅) :
    ∃ v ≠ 0, v ∈ limitingNormalCone C x ∧ -v ∈ limitingNormalCone D x := by
  obtain ⟨V, hV, hCV⟩ := hC
  obtain ⟨V', hV', hDV⟩ := hD
  obtain ⟨r, hr, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (inter_mem hV hV') hU)
  have hcomp {S V : Set E} (hS : IsClosed (S ∩ V)) (hBV : Metric.closedBall x r ⊆ V) :
      IsCompact (S ∩ Metric.closedBall x r) := by
    rw [← inter_eq_right.2 hBV, ← inter_assoc]
    exact (isCompact_closedBall x r).inter_left hS
  let T := (toEuclidean : E ≃L[ℝ] _)
  obtain ⟨δ, hδ, hδB⟩ : ∃ δ > 0, {z | ‖T (z - x)‖ < δ} ⊆ Metric.closedBall x r := by
    have h : Tendsto (fun w ↦ T.symm w + x) (𝓝 0) (𝓝 x) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 (h (Metric.closedBall_mem_nhds x hr))
    exact ⟨δ, hδ, fun z hz ↦ by simpa using h (mem_ball_zero_iff.2 hz)⟩
  have hTa : Tendsto (fun k ↦ ‖T (a k)‖) l (𝓝 0) := by
    simpa using ((T.continuous.tendsto 0).comp ha).norm
  -- Apply the previous lemma with `δ / (n + 1)` in place of `δ`.
  have hpos (n : ℕ) : 0 < δ / (n + 1) := by positivity
  choose k hk hak using fun n ↦
    (hsep.and_eventually (hTa.eventually_lt_const (pow_pos (hpos n) 2))).exists
  choose c hc d hd e he hcx hdx hNc hNd using fun n ↦
    exists_mem_regularNormalCone_of_disjoint T.toContinuousLinearMap T.injective (hpos n) hx.1 hx.2
      (Subset.trans (fun z hz ↦ hz.trans_le (div_le_self hδ.le (by simp))) hδB)
      (hcomp hCV fun z hz ↦ (hB hz).1.1) (hcomp hDV fun z hz ↦ (hB hz).1.2)
      (fun c hc hcD hcB ↦ (hk n).subset ⟨⟨⟨c, hc, rfl⟩, hcD⟩, (hB hcB).2⟩) (hak n)
  have hlim {u : ℕ → E} (hu : ∀ n : ℕ, ‖T (u n - x)‖ < δ / (n + 1)) :
      Tendsto (fun n ↦ T (u n - x)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (hu n).le) <| by
      simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  have hlim' {u : ℕ → E} (hu : Tendsto (fun n ↦ T (u n - x)) atTop (𝓝 0)) :
      Tendsto u atTop (𝓝 x) := by
    simpa using ((T.symm.continuous.tendsto 0).comp hu).add_const x
  -- The unit vectors `e n` have a limit point `e₀`, again a unit vector.
  obtain ⟨e₀, he₀, φ, hφ, hφe⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ _) 1).tendsto_subseq
    fun n ↦ mem_sphere_zero_iff_norm.2 (he n)
  have hc₀ := (hlim hcx).comp hφ.tendsto_atTop
  have hd₀ := (hlim hdx).comp hφ.tendsto_atTop
  have hcont : Continuous fun w ↦ -(innerSL ℝ w).comp T.toContinuousLinearMap := by fun_prop
  refine ⟨-(innerSL ℝ e₀).comp T.toContinuousLinearMap, fun h ↦ ?_,
    mem_limitingNormalCone_iff.2 ⟨hx.1, c ∘ φ, _, fun n ↦ ⟨hc _, hNc _⟩, hlim' hc₀, ?_⟩,
    mem_limitingNormalCone_iff.2 ⟨hx.2, d ∘ φ, _, fun n ↦ ⟨hd _, hNd _⟩, hlim' hd₀, ?_⟩⟩
  · have h₀ := DFunLike.congr_fun h (T.symm e₀)
    simp [mem_sphere_zero_iff_norm.1 he₀] at h₀
  · exact (hcont.tendsto' _ _ (by simp)).comp (hφe.add (hc₀.const_smul (2 : ℝ)))
  · exact (hcont.tendsto' _ _ (by simp)).comp (hφe.neg.add (hd₀.const_smul (2 : ℝ)))

end TauCeti
