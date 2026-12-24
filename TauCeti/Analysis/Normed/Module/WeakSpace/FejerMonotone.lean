/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.OfCoercive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Operator.Coercive
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Fejér monotonicity in the metric of a coercive bilinear form

Let `B` be a bounded coercive bilinear form on a real normed space `F`, so that
`α * ‖v‖ * ‖v‖ ≤ B v v` for some `α > 0`. The quadratic form `v ↦ B v v` is then a squared
distance `B (x - c) (x - c)` comparable with `‖x - c‖ ^ 2`; the form `B` need not be symmetric. A
sequence `x` is *Fejér monotone with respect to a set `C` in the metric of `B`* if
`B (x (n + 1) - c) (x (n + 1) - c) ≤ B (x n - c) (x n - c)` for every `c ∈ C` and every `n`.

The weak convergence principle for Fejér monotone sequences in a Hilbert space,
`TauCeti.exists_weakTendsto_of_fejer`, holds in such a metric: if `F` is complete, `C` is nonempty
and every weak sequential cluster point of `x` lies in `C`, then `x` converges weakly to a point of
`C`. No inner product is needed. A coercive form makes a Banach space reflexive
(`ContinuousLinearMap.surjective_inclusionInDoubleDual_of_coercive`), so bounded sequences have
weakly convergent subsequences, and the form separates weak cluster points.

Metrics of this kind are needed for primal–dual splitting methods. The iterates of the primal–dual
hybrid gradient method of Chambolle and Pock on a product `X × Y` are Fejér monotone with respect to
the saddle points in the metric `‖a‖² / τ + ‖b‖² / σ - 2 ⟪b, K a⟫`, coercive when
`τ σ ‖K‖² < 1`, and not in the product norm. The second ingredient of such convergence proofs is
that the steps go to zero: if at every step the squared distance to a point `c` drops by at least
the squared length of the step, both measured by `B`, then the squared norms of the steps are
summable (`IsCoercive.summable_norm_sub_sq_of_add_le`), so the steps tend to zero.

## Main results

* `TauCeti.eq_of_tendsto_toWeakSpace_of_tendsto_bilin_sub`: two weak cluster points `z₁`, `z₂` of a
  family such that the squared distances `B (x i - z₁) (x i - z₁)` and `B (x i - z₂) (x i - z₂)`
  converge coincide, when `B v v = 0` only for `v = 0`.
* `IsCoercive.exists_tendsto_toWeakSpace_of_tendsto_bilin_sub`: in a Banach space with a coercive
  form `B`, a sequence whose squared `B`-distances to the points of a nonempty set `C` converge,
  and whose weak sequential cluster points lie in `C`, converges weakly to a point of `C`.
* `IsCoercive.exists_weakTendsto_of_fejer`: Fejér monotone sequences in the metric of a coercive
  form converge weakly.
* `IsCoercive.summable_norm_sub_sq_of_add_le`, `IsCoercive.tendsto_sub_nhds_zero_of_add_le`: the
  steps of a sequence whose squared `B`-distance to a point drops by the squared `B`-length of
  each step have summable squared norms, and tend to zero.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017: Lemma 2.47, p. 38, and
  Theorem 5.5, p. 92, the case of the Hilbert norm.
* A. Chambolle and T. Pock, An introduction to continuous optimization for imaging,
  *Acta Numerica* 25 (2016), 161–319: the metric (5.7), p. 213, and the proof of Theorem 5.1,
  pp. 213–214.
* P. L. Combettes and B. C. Vu, Variable metric quasi-Fejér monotonicity, *Nonlinear Anal.* 78
  (2013), 17–31, for Fejér monotonicity in the metric of a positive operator on a Hilbert space.
-/

public section

open Filter Set Topology NormedSpace

namespace TauCeti

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] {B : F →L[ℝ] F →L[ℝ] ℝ}

/-- Let `B` be a bounded bilinear form whose quadratic form `v ↦ B v v` vanishes only at `0`. If a
family `x` converges weakly to `z₁` along a filter `l₁` and to `z₂` along a filter `l₂`, where `l₁`
and `l₂` are nontrivial and finer than `l`, and if the squared `B`-distances
`B (x i - z₁) (x i - z₁)` and `B (x i - z₂) (x i - z₂)` converge along `l`, then `z₁ = z₂`. The
form need not be symmetric. -/
theorem eq_of_tendsto_toWeakSpace_of_tendsto_bilin_sub (hB : ∀ w, B w w = 0 → w = 0) {ι : Type*}
    {l l₁ l₂ : Filter ι} [l₁.NeBot] [l₂.NeBot] (hl₁ : l₁ ≤ l) (hl₂ : l₂ ≤ l) {x : ι → F}
    {z₁ z₂ : F} {a₁ a₂ : ℝ}
    (hx₁ : Tendsto (fun i ↦ toWeakSpace ℝ F (x i)) l₁ (𝓝 (toWeakSpace ℝ F z₁)))
    (hx₂ : Tendsto (fun i ↦ toWeakSpace ℝ F (x i)) l₂ (𝓝 (toWeakSpace ℝ F z₂)))
    (hz₁ : Tendsto (fun i ↦ B (x i - z₁) (x i - z₁)) l (𝓝 a₁))
    (hz₂ : Tendsto (fun i ↦ B (x i - z₂) (x i - z₂)) l (𝓝 a₂)) :
    z₁ = z₂ := by
  -- The functional `S y = B y w + B w y`, with `w = z₁ - z₂`, is an affine combination of the two
  -- squared distances, so it converges along `l`, and its limits along `l₁` and `l₂` agree.
  set w := z₁ - z₂
  let S : F →L[ℝ] ℝ := B.flip w + B w
  have hS (y : F) : S y = B (y - z₂) (y - z₂) - B (y - z₁) (y - z₁) + B z₁ z₁ - B z₂ z₂ := by
    simp only [S, w, add_apply, ContinuousLinearMap.flip_apply, map_sub,
      sub_apply]
    ring
  have hlim : Tendsto (fun i ↦ S (x i)) l (𝓝 (a₂ - a₁ + B z₁ z₁ - B z₂ z₂)) := by
    simp only [hS]
    exact ((hz₂.sub hz₁).add_const _).sub_const _
  have h₁ := tendsto_nhds_unique (tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hx₁ S)
    (hlim.mono_left hl₁)
  have h₂ := tendsto_nhds_unique (tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hx₂ S)
    (hlim.mono_left hl₂)
  -- Hence `2 B w w = S w = S z₁ - S z₂ = 0`.
  refine sub_eq_zero.1 (hB w ?_)
  have hSw : S w = B w w + B w w := by
    simp only [S, add_apply, ContinuousLinearMap.flip_apply]
  have : S w = 0 := by rw [map_sub, h₁, h₂, sub_self]
  linarith

end TauCeti

namespace IsCoercive

open TauCeti

section Seminormed

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] {B : F →L[ℝ] F →L[ℝ] ℝ}

/-- **Steps of a sequence approaching a point in the metric of a coercive form.** Let `B` be a
coercive bilinear form. If at every step the squared `B`-distance from `x n` to a point `c` drops
by at least the squared `B`-length of the step,
`B (x (n + 1) - c) (x (n + 1) - c) + B (x (n + 1) - x n) (x (n + 1) - x n) ≤ B (x n - c) (x n - c)`,
then the squared norms of the steps `x (n + 1) - x n` are summable. -/
theorem summable_norm_sub_sq_of_add_le (hB : IsCoercive B) {x : ℕ → F} {c : F}
    (h : ∀ n, B (x (n + 1) - c) (x (n + 1) - c) + B (x (n + 1) - x n) (x (n + 1) - x n) ≤
      B (x n - c) (x n - c)) :
    Summable fun n ↦ ‖x (n + 1) - x n‖ ^ 2 := by
  have hnn := hB.apply_self_nonneg
  obtain ⟨α, hα, hcoer⟩ := hB
  -- Telescoping bounds the partial sums of the squared `B`-lengths of the steps.
  set d : ℕ → ℝ := fun n ↦ B (x n - c) (x n - c)
  have hsum : Summable fun n ↦ B (x (n + 1) - x n) (x (n + 1) - x n) :=
    summable_of_sum_range_le (c := d 0) (fun n ↦ hnn _) fun N ↦
      calc ∑ k ∈ Finset.range N, B (x (k + 1) - x k) (x (k + 1) - x k)
          ≤ ∑ k ∈ Finset.range N, (d k - d (k + 1)) :=
            Finset.sum_le_sum fun k _ ↦ by linarith [h k]
        _ = d 0 - d N := Finset.sum_range_sub' d N
        _ ≤ d 0 := sub_le_self _ (hnn _)
  refine (hsum.div_const α).of_nonneg_of_le (fun n ↦ sq_nonneg _) fun n ↦ ?_
  rw [le_div_iff₀ hα, sq, mul_comm, ← mul_assoc]
  exact hcoer _

/-- Under the hypothesis of `IsCoercive.summable_norm_sub_sq_of_add_le`, the steps
`x (n + 1) - x n` tend to zero. -/
theorem tendsto_sub_nhds_zero_of_add_le (hB : IsCoercive B) {x : ℕ → F} {c : F}
    (h : ∀ n, B (x (n + 1) - c) (x (n + 1) - c) + B (x (n + 1) - x n) (x (n + 1) - x n) ≤
      B (x n - c) (x n - c)) :
    Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using (hB.summable_norm_sub_sq_of_add_le h).tendsto_atTop_zero.sqrt

end Seminormed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {B : F →L[ℝ] F →L[ℝ] ℝ}

/-- Let `B` be a coercive bilinear form on a real Banach space, `x` a sequence and `C` a nonempty
set such that the squared `B`-distance `B (x n - c) (x n - c)` converges for every `c ∈ C`. If
every weak sequential cluster point of `x` lies in `C`, then `x` converges weakly to a point of
`C`. The form need not be symmetric. -/
theorem exists_tendsto_toWeakSpace_of_tendsto_bilin_sub (hB : IsCoercive B) {C : Set F}
    (hC : C.Nonempty) {x : ℕ → F}
    (hconv : ∀ c ∈ C, ∃ a : ℝ, Tendsto (fun n ↦ B (x n - c) (x n - c)) atTop (𝓝 a))
    (hclu : ∀ (φ : ℕ → ℕ) (z : F), StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace ℝ F (x (φ n))) atTop (𝓝 (toWeakSpace ℝ F z)) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun n ↦ toWeakSpace ℝ F (x n)) atTop (𝓝 (toWeakSpace ℝ F z)) := by
  have hanis (w : F) (hw : B w w = 0) : w = 0 := by
    by_contra h
    exact (hB.apply_self_pos h).ne' hw
  obtain ⟨α, hα, hcoer⟩ := hB
  -- The form makes `F` reflexive.
  have hsurj : Function.Surjective (inclusionInDoubleDual ℝ F) :=
    ContinuousLinearMap.surjective_inclusionInDoubleDual_of_coercive B hα fun v ↦ by
      rw [sq, ← mul_assoc]
      exact hcoer v
  -- The sequence is bounded, since its squared `B`-distance to a point of `C` converges.
  obtain ⟨c, hc⟩ := hC
  obtain ⟨a, ha⟩ := hconv c hc
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ ha)
  have hbdd : Bornology.IsBounded (range x) := by
    refine isBounded_iff_forall_norm_le.2 ⟨1 + R / α + ‖c‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hBn : B (x n - c) (x n - c) ≤ R := (le_abs_self _).trans (hR _ ⟨n, rfl⟩)
    have hsq : ‖x n - c‖ ^ 2 ≤ R / α := by
      rw [le_div_iff₀ hα]
      nlinarith [hcoer (x n - c)]
    nlinarith [norm_le_norm_sub_add (x n) c, sq_nonneg (‖x n - c‖ - 1), norm_nonneg (x n - c)]
  obtain ⟨z, φ, hφ, hz⟩ := tendsto_subseq_toWeakSpace_of_isBounded hsurj hbdd
  have hzC : z ∈ C := hclu φ z hφ hz
  refine ⟨z, hzC, tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  -- Every subsequence has a further subsequence converging weakly, and its limit is `z`, since
  -- the squared `B`-distances to both limits converge.
  obtain ⟨χ, -, hχ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨z', ψ, hψ, hz'⟩ := tendsto_subseq_toWeakSpace_of_isBounded hsurj
    (hbdd.subset (range_comp_subset_range (ns ∘ χ) x))
  obtain ⟨a₁, ha₁⟩ := hconv z' (hclu (ns ∘ χ ∘ ψ) z' (hχ.comp hψ) hz')
  obtain ⟨a₂, ha₂⟩ := hconv z hzC
  have heq : z' = z := eq_of_tendsto_toWeakSpace_of_tendsto_bilin_sub hanis
    (l₁ := map (ns ∘ χ ∘ ψ) atTop) (l₂ := map φ atTop) (hχ.comp hψ).tendsto_atTop
    hφ.tendsto_atTop (tendsto_map'_iff.2 hz') (tendsto_map'_iff.2 hz) ha₁ ha₂
  exact ⟨χ ∘ ψ, heq ▸ hz'⟩

/-- **Fejér monotone sequences converge weakly, in the metric of a coercive form.** Let `B` be a
coercive bilinear form on a real Banach space and `x` a sequence that is Fejér monotone with
respect to a nonempty set `C` in the metric of `B`:
`B (x (n + 1) - c) (x (n + 1) - c) ≤ B (x n - c) (x n - c)` for all `c ∈ C` and all `n`. If every
weak sequential cluster point of `x` lies in `C`, then `x` converges weakly to a point of `C`. -/
theorem exists_weakTendsto_of_fejer (hB : IsCoercive B) {C : Set F} (hC : C.Nonempty)
    {x : ℕ → F} (hfej : ∀ c ∈ C, ∀ n, B (x (n + 1) - c) (x (n + 1) - c) ≤ B (x n - c) (x n - c))
    (hclu : ∀ (φ : ℕ → ℕ) (z : F), StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace ℝ F (x (φ n))) atTop (𝓝 (toWeakSpace ℝ F z)) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun n ↦ toWeakSpace ℝ F (x n)) atTop (𝓝 (toWeakSpace ℝ F z)) :=
  hB.exists_tendsto_toWeakSpace_of_tendsto_bilin_sub hC (fun c hc ↦ ⟨_, tendsto_atTop_ciInf
    (antitone_nat_of_succ_le (hfej c hc)) ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ (hB.apply_self_nonneg _)⟩⟩) hclu

end IsCoercive
