/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import TauCeti.MeasureTheory.Function.Lp.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Normed.Module.RCLike.Basic

/-!
# Finite sums with bounded coefficients

Let `v` be a family of vectors in a real or complex normed space such that every subsum
`∑ i ∈ u, v i` over a subset `u` of a finite set `s` has norm at most `S`. Then bounded
coefficients change the norm of `∑ i ∈ s, a i • v i` by a bounded factor:

* `TauCeti.norm_sum_ofReal_smul_le_of_nonneg`: real coefficients in `[0, t]` give `t * S`;
* `TauCeti.norm_sum_ofReal_smul_le_two_mul`: real coefficients of absolute value at most `t`
  give `2 * t * S`;
* `TauCeti.norm_sum_smul_le_four_mul`: scalar coefficients of norm at most `t` give `4 * t * S`.

`TauCeti.norm_sum_smul_le_of_forall_norm_eq_one` extends a bound of `S` for every unimodular
combination over a finite set to coefficients of norm at most `t`, for `0 ≤ t`,
with bound `t * S`. The companion
`TauCeti.eLpNorm_sum_smul_le_of_forall_norm_eq_one` transfers a common phase bound to
unit-disk coefficients for finite families of functions on an arbitrary measure space,
when `1 ≤ p`.

Conversely, if every `±1`-signed combination `∑ i ∈ s, ε i • v i` has norm at most `S`, then any
subsum over `u ⊆ s` has norm at most `(‖∑ i ∈ s, v i‖ + S) / 2`
(`TauCeti.norm_sum_subset_le_of_forall_abs_eq_one`), real coefficients of absolute value at most
`t` give `t * S` without losing a factor of `2`
(`TauCeti.norm_sum_ofReal_smul_le_of_forall_abs_eq_one`), and scalar coefficients of norm at most
`t` give `2 * t * S` (`TauCeti.norm_sum_smul_le_two_mul_of_forall_abs_eq_one`). For a sequence
indexed by `ℕ`, a uniform bound `S` on `±1`-signed combinations along initial segments
`Finset.range N` gives the same bounds `t * S` and `2 * t * S` over arbitrary finite sets
(`TauCeti.norm_sum_ofReal_smul_le_of_forall_range_abs_eq_one` and
`TauCeti.norm_sum_smul_le_two_mul_of_forall_range_abs_eq_one`). If partial sums along initial
segments are dominated by later ones, `‖∑ i ∈ range m, a i • v i‖ ≤ B * ‖∑ i ∈ range n, a i • v i‖`
for `m ≤ n` (as in a basic sequence with basis constant at most `B`), then each term is controlled
by every later partial sum: `‖a m • v m‖ ≤ 2 * B * ‖∑ i ∈ range n, a i • v i‖` for `m < n`
(`TauCeti.norm_smul_le_two_mul_mul_norm_sum_range`).

For a family `x` all of whose finite subsums have norm at most `C`, these estimates hold over
every finite set, with the following consequences:

* `TauCeti.sum_norm_apply_le_of_forall_norm_sum_le` and
  `TauCeti.summable_norm_apply_of_forall_norm_sum_le`: every continuous linear functional `f` is
  absolutely summable along `x`, with absolute sums at most `4 * C * ‖f‖`; over a single finite
  set `s`, only the subsums over subsets of `s` need to be bounded. The phase rotation behind
  this is `TauCeti.sum_norm_apply_le_of_forall_norm_sum_smul_le`, which bounds
  `∑ i ∈ s, ‖f (x i)‖` by `‖f‖` times any bound on the combinations of `x` over `s` with
  coefficients of norm at most one;
* `TauCeti.cauchySeq_finset_smul_of_forall_norm_sum_le` and
  `TauCeti.summable_smul_of_forall_norm_sum_le`: for coefficients `a` tending to zero along the
  cofinite filter, the series `∑ i, a i • x i` is unconditionally Cauchy, and so converges
  unconditionally in a complete space;
* `TauCeti.norm_tsum_smul_le_of_forall_norm_sum_le`: for coefficients of norm at most `M`, the
  sum `∑' i, a i • x i` has norm at most `4 * C * M`, also without completeness.

The first estimate peels off the smallest coefficient, which multiplies the full sum; other
estimates split coefficients into positive and negative parts or into real and imaginary parts
(`TauCeti.norm_sum_smul_le_norm_sum_re_add_norm_sum_im`). The unimodular-to-disk bound
`TauCeti.norm_sum_smul_le_of_forall_norm_eq_one` uses the convex hull of products of spheres;
the real `±1` case reduces to it. These are the
estimates by which the coordinate projections and signed multipliers of an unconditional basis
control its bounded coordinate multipliers.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Section 3.1.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {v : ι → E} {s : Finset ι} {S t : ℝ}

/-- A bound of `S` for every unimodular combination over a finite set gives a bound of `t * S`
for combinations with coefficients of norm at most `t`, for `0 ≤ t`. -/
theorem norm_sum_smul_le_of_forall_norm_eq_one
    (hS : ∀ c : ι → 𝕜, (∀ i, ‖c i‖ = 1) → ‖∑ i ∈ s, c i • v i‖ ≤ S) (ht : 0 ≤ t)
    {a : ι → 𝕜} (ha : ∀ i ∈ s, ‖a i‖ ≤ t) : ‖∑ i ∈ s, a i • v i‖ ≤ t * S := by
  classical
  by_cases ht0 : t = 0
  · subst t
    have haz (i : ι) (hi : i ∈ s) : a i = 0 :=
      norm_eq_zero.mp (le_antisymm (ha i hi) (norm_nonneg _))
    have hsum : ∑ i ∈ s, a i • v i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [haz i hi, zero_smul]
    simp [hsum]
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  let T : (s → 𝕜) →ₗ[𝕜] E := ∑ i : s, (LinearMap.proj i).smulRight (v i)
  have hTa (c : s → 𝕜) : T c = ∑ i : s, c i • v i := by simp [T]
  have hconv : Convex ℝ ((T.restrictScalars ℝ) ⁻¹' Metric.closedBall 0 (t * S)) :=
    (convex_closedBall (0 : E) (t * S)).linear_preimage (T.restrictScalars ℝ)
  have ha' : (fun i : s ↦ a i) ∈
      convexHull ℝ (Set.univ.pi (fun _ : s ↦ Metric.sphere (0 : 𝕜) t)) := by
    rw [convexHull_pi]
    simpa [convexHull_sphere_eq_closedBall, Set.mem_pi, mem_closedBall_zero_iff] using
      (fun i : s ↦ ha i i.property)
  have hsub : Set.univ.pi (fun _ : s ↦ Metric.sphere (0 : 𝕜) t) ⊆
      (T.restrictScalars ℝ) ⁻¹' Metric.closedBall 0 (t * S) := by
    intro c hc
    let b : ι → 𝕜 := fun i ↦ if hi : i ∈ s then (t : 𝕜)⁻¹ * c ⟨i, hi⟩ else 1
    have hb (i : ι) : ‖b i‖ = 1 := by
      dsimp only [b]
      split_ifs with hi
      · have hc' : ‖c ⟨i, hi⟩‖ = t := by simpa using Set.mem_univ_pi.mp hc ⟨i, hi⟩
        simp [norm_mul, norm_inv, abs_of_nonneg ht, hc', ht0]
      · simp
    have heq : T c = (t : 𝕜) • ∑ i ∈ s, b i • v i := by
      rw [hTa, Finset.smul_sum, ← Finset.sum_attach s]
      apply Finset.sum_congr rfl
      intro i _
      simp [b, smul_smul, ht0]
    simpa only [Set.mem_preimage, LinearMap.restrictScalars_apply,
      mem_closedBall_zero_iff, heq, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht] using
      mul_le_mul_of_nonneg_left (hS b hb) ht
  simpa [Set.mem_preimage, LinearMap.restrictScalars_apply,
    mem_closedBall_zero_iff, hTa, Finset.sum_attach s (fun i ↦ a i • v i)] using
    convexHull_min hsub hconv ha'

/-- On any measure space, a common `eLpNorm` bound for the unimodular combinations of a
finite family of functions also bounds its combinations with coefficients in the closed
unit disk, when `1 ≤ p`. The fibre may be seminormed. -/
theorem eLpNorm_sum_smul_le_of_forall_norm_eq_one {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ι → α → E}
    {S : ℝ≥0∞}
    (hS : ∀ c : ι → 𝕜, (∀ i, ‖c i‖ = 1) →
      MeasureTheory.eLpNorm (fun x ↦ ∑ i ∈ s, c i • f i x) p μ ≤ S)
    {a : ι → 𝕜} (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) :
    MeasureTheory.eLpNorm (fun x ↦ ∑ i ∈ s, a i • f i x) p μ ≤ S := by
  classical
  by_cases htop : S = ∞
  · simp [htop]
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hm (c : ι → 𝕜) (hc : ∀ i, ‖c i‖ = 1) :
      MeasureTheory.MemLp (fun x ↦ ∑ i ∈ s, c i • f i x) p μ :=
    (hS c hc).trans_lt (lt_top_iff_ne_top.mpr htop)
  have hf (i : s) : MeasureTheory.MemLp (f i) p μ := by
    -- Flipping just the selected sign isolates twice that term in the difference of phase sums.
    have h := ((hm (fun _ ↦ 1) (by simp)).add
      ((hm (fun j ↦ if j = i then -1 else 1)
        (by intro j; split_ifs <;> simp)).const_smul' (-1 : 𝕜))).const_smul'
        ((2 : 𝕜)⁻¹)
    convert h using 1
    funext x
    simp only [Pi.smul_apply, Pi.add_apply, Finset.smul_sum, smul_smul,
      ← Finset.sum_add_distrib, ← add_smul]
    norm_num [mul_ite, add_ite, ite_smul, i.property]
  let Q := SeparationQuotient.mkCLM 𝕜 E
  have hf' (i : s) : MeasureTheory.MemLp (Q ∘ f i) p μ :=
    (hf i).congr_eNorm (Q.continuous.comp_aestronglyMeasurable (hf i).aestronglyMeasurable)
      (.of_forall fun x ↦ by simp [← ofReal_norm, Q])
  let v (i : s) := (hf' i).toLp (Q ∘ f i)
  have hsum (b : s → 𝕜) : ‖∑ i, b i • v i‖ₑ =
      MeasureTheory.eLpNorm (fun x ↦ ∑ i : s, b i • f i x) p μ := by
    rw [MeasureTheory.Lp.eNorm_def,
      MeasureTheory.eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_finsetSum_smul_toLp hf' b)]
    have hm : MeasureTheory.AEStronglyMeasurable (fun x ↦ ∑ i : s, b i • f i x) μ := by
      simpa only [Finset.sum_fn, Pi.smul_def] using
        Finset.aestronglyMeasurable_sum Finset.univ
          (fun i _ ↦ (hf i).aestronglyMeasurable.const_smul (b i))
    simp only [Function.comp_apply, ← map_smul, ← map_sum]
    apply MeasureTheory.eLpNorm_congr_eNorm_ae
      (Q.continuous.comp_aestronglyMeasurable hm) hm
    exact .of_forall fun x ↦ by
      simp only [← ofReal_norm, Q, SeparationQuotient.mkCLM_apply, SeparationQuotient.norm_mk]
  have key (b : s → 𝕜) :
      MeasureTheory.eLpNorm (fun x ↦ ∑ i : s, b i • f i x) p μ ≤ S ↔
        ‖∑ i, b i • v i‖ ≤ (S.toNNReal : ℝ) := by
    rw [← hsum, ← ENNReal.coe_toNNReal htop, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    exact NNReal.coe_le_coe.symm
  have hphase (b : s → 𝕜) (hb : ∀ i, ‖b i‖ = 1) :
      MeasureTheory.eLpNorm (fun x ↦ ∑ i : s, b i • f i x) p μ ≤ S := by
    let c (i : ι) : 𝕜 := if hi : i ∈ s then b ⟨i, hi⟩ else 1
    have hc : ∀ i, ‖c i‖ = 1 := by intro i; dsimp [c]; split_ifs <;> simp [hb]
    simpa only [← Finset.sum_coe_sort s, c, Finset.coe_mem, dite_true] using hS c hc
  simpa only [fun x : α ↦ Finset.sum_coe_sort s (fun i ↦ a i • f i x)] using
    (key (fun i ↦ a i)).mpr (by
      simpa using norm_sum_smul_le_of_forall_norm_eq_one (s := Finset.univ)
        (fun b hb ↦ (key b).mp (hphase b hb)) zero_le_one (fun i _ ↦ ha i i.property))

/-- If every subsum of `v` over a subset of `s` has norm at most `S`, then a combination of the
`v i` with real coefficients in `[0, t]` has norm at most `t * S`. -/
theorem norm_sum_ofReal_smul_le_of_nonneg (hS : ∀ u ⊆ s, ‖∑ i ∈ u, v i‖ ≤ S) (ht : 0 ≤ t)
    {a : ι → ℝ} (ha₀ : ∀ i ∈ s, 0 ≤ a i) (ha : ∀ i ∈ s, a i ≤ t) :
    ‖∑ i ∈ s, (a i : 𝕜) • v i‖ ≤ t * S := by
  classical
  induction s using Finset.strongInduction generalizing a t with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using mul_nonneg ht (by simpa using hS ∅ (Finset.empty_subset _))
  -- Peel off the smallest coefficient `a j`, which multiplies the full sum; the remaining
  -- coefficients lie in `[0, t - a j]` and are supported on `s.erase j`.
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image a hs
  have hsplit : ∑ i ∈ s, (a i : 𝕜) • v i =
      (a j : 𝕜) • ∑ i ∈ s, v i + ∑ i ∈ s.erase j, ((a i - a j : ℝ) : 𝕜) • v i := by
    rw [Finset.sum_erase _ (by simp), Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.ofReal_sub, sub_smul, add_sub_cancel]
  have hrest := ih (s.erase j) (Finset.erase_ssubset hj)
    (fun u hu ↦ hS u (hu.trans (Finset.erase_subset _ _))) (sub_nonneg.2 (ha j hj))
    (fun i hi ↦ sub_nonneg.2 (hmin i (Finset.mem_of_mem_erase hi)))
    (fun i hi ↦ sub_le_sub_right (ha i (Finset.mem_of_mem_erase hi)) _)
  calc
    ‖∑ i ∈ s, (a i : 𝕜) • v i‖ ≤ a j * S + (t - a j) * S := by
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ hrest)
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (ha₀ j hj)]
      exact mul_le_mul_of_nonneg_left (hS s subset_rfl) (ha₀ j hj)
    _ = t * S := by ring

/-- If every subsum of `v` over a subset of `s` has norm at most `S`, then a combination of the
`v i` with real coefficients of absolute value at most `t` has norm at most `2 * t * S`. -/
theorem norm_sum_ofReal_smul_le_two_mul (hS : ∀ u ⊆ s, ‖∑ i ∈ u, v i‖ ≤ S) (ht : 0 ≤ t)
    {a : ι → ℝ} (ha : ∀ i ∈ s, |a i| ≤ t) :
    ‖∑ i ∈ s, (a i : 𝕜) • v i‖ ≤ 2 * t * S := by
  -- Split each coefficient into its positive and negative parts, both in `[0, t]`.
  have hpos (i : ι) (hi : i ∈ s) : (a i)⁺ ≤ t :=
    (le_add_of_nonneg_right (negPart_nonneg (a i))).trans ((posPart_add_negPart _).trans_le
      (ha i hi))
  have hneg (i : ι) (hi : i ∈ s) : (a i)⁻ ≤ t :=
    (le_add_of_nonneg_left (posPart_nonneg (a i))).trans ((posPart_add_negPart _).trans_le
      (ha i hi))
  have hsplit : ∑ i ∈ s, (a i : 𝕜) • v i =
      ∑ i ∈ s, (((a i)⁺ : ℝ) : 𝕜) • v i - ∑ i ∈ s, (((a i)⁻ : ℝ) : 𝕜) • v i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, ← RCLike.ofReal_sub, posPart_sub_negPart]
  calc
    ‖∑ i ∈ s, (a i : 𝕜) • v i‖ ≤ t * S + t * S := by
      rw [hsplit]
      exact (norm_sub_le _ _).trans (add_le_add
        (norm_sum_ofReal_smul_le_of_nonneg hS ht (fun i _ ↦ posPart_nonneg _) hpos)
        (norm_sum_ofReal_smul_le_of_nonneg hS ht (fun i _ ↦ negPart_nonneg _) hneg))
    _ = 2 * t * S := by ring

/-- If every subsum of `v` over a subset of `s` has norm at most `S`, then a combination of the
`v i` with scalar coefficients of norm at most `t` has norm at most `4 * t * S`. -/
theorem norm_sum_smul_le_four_mul (hS : ∀ u ⊆ s, ‖∑ i ∈ u, v i‖ ≤ S) (ht : 0 ≤ t)
    {a : ι → 𝕜} (ha : ∀ i ∈ s, ‖a i‖ ≤ t) :
    ‖∑ i ∈ s, a i • v i‖ ≤ 4 * t * S :=
  calc
    ‖∑ i ∈ s, a i • v i‖ ≤ 2 * t * S + 2 * t * S :=
      norm_sum_smul_le_norm_sum_re_add_norm_sum_im.trans (add_le_add
        (norm_sum_ofReal_smul_le_two_mul hS ht fun i hi ↦
          (RCLike.abs_re_le_norm _).trans (ha i hi))
        (norm_sum_ofReal_smul_le_two_mul hS ht fun i hi ↦
          (RCLike.abs_im_le_norm _).trans (ha i hi)))
    _ = 4 * t * S := by ring

/-- If every signed combination `∑ i ∈ s, ε i • v i` with `|ε i| = 1` has norm at most `S`, then
every combination of the `v i` over `s` with real coefficients of absolute value at most `t` has
norm at most `t * S`. -/
theorem norm_sum_ofReal_smul_le_of_forall_abs_eq_one
    (hS : ∀ ε : ι → ℝ, (∀ i, |ε i| = 1) → ‖∑ i ∈ s, (ε i : 𝕜) • v i‖ ≤ S) (ht : 0 ≤ t)
    {a : ι → ℝ} (ha : ∀ i ∈ s, |a i| ≤ t) :
    ‖∑ i ∈ s, (a i : 𝕜) • v i‖ ≤ t * S := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  simpa only [← RCLike.real_smul_eq_coe_smul (K := 𝕜)] using
    norm_sum_smul_le_of_forall_norm_eq_one (𝕜 := ℝ)
      (by simpa only [Real.norm_eq_abs, RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hS)
      ht (by simpa only [Real.norm_eq_abs] using ha)

/-- If every signed combination `∑ i ∈ s, ε i • v i` with `|ε i| = 1` has norm at most `S`, then
every combination of the `v i` over `s` with scalar coefficients of norm at most `t` has norm at
most `2 * t * S`. -/
theorem norm_sum_smul_le_two_mul_of_forall_abs_eq_one
    (hS : ∀ ε : ι → ℝ, (∀ i, |ε i| = 1) → ‖∑ i ∈ s, (ε i : 𝕜) • v i‖ ≤ S) (ht : 0 ≤ t)
    {a : ι → 𝕜} (ha : ∀ i ∈ s, ‖a i‖ ≤ t) :
    ‖∑ i ∈ s, a i • v i‖ ≤ 2 * t * S :=
  calc
    ‖∑ i ∈ s, a i • v i‖ ≤ t * S + t * S :=
      norm_sum_smul_le_norm_sum_re_add_norm_sum_im.trans (add_le_add
        (norm_sum_ofReal_smul_le_of_forall_abs_eq_one hS ht fun i hi ↦
          (RCLike.abs_re_le_norm _).trans (ha i hi))
        (norm_sum_ofReal_smul_le_of_forall_abs_eq_one hS ht fun i hi ↦
          (RCLike.abs_im_le_norm _).trans (ha i hi)))
    _ = 2 * t * S := by ring

/-- If every `±1`-signed combination `∑ i ∈ s, ε i • v i` with `|ε i| = 1` has norm at most `S`,
then any subsum over `u ⊆ s` has norm at most `(‖∑ i ∈ s, v i‖ + S) / 2`. -/
theorem norm_sum_subset_le_of_forall_abs_eq_one {u : Finset ι} (hu : u ⊆ s)
    (hS : ∀ ε : ι → ℝ, (∀ i, |ε i| = 1) → ‖∑ i ∈ s, (ε i : 𝕜) • v i‖ ≤ S) :
    ‖∑ i ∈ u, v i‖ ≤ (‖∑ i ∈ s, v i‖ + S) / 2 := by
  classical
  -- Averaging the full sum and the signed combination `+1` on `u`, `-1` on `s \ u` isolates `u`.
  let ε : ι → ℝ := fun i ↦ if i ∈ u then 1 else -1
  have hε (i : ι) : |ε i| = 1 := by dsimp only [ε]; split_ifs <;> norm_num
  have h2 : ∑ i ∈ s, v i + ∑ i ∈ s, (ε i : 𝕜) • v i = (2 : 𝕜) • ∑ i ∈ u, v i := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_subset hu fun i _ hi ↦ by simp [ε, hi]]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [ε, hi, ← one_add_one_eq_two, add_smul]
  have hnorm2 : ‖(2 : 𝕜) • ∑ i ∈ u, v i‖ = 2 * ‖∑ i ∈ u, v i‖ := by
    rw [norm_smul, RCLike.norm_ofNat]
  have hle : 2 * ‖∑ i ∈ u, v i‖ ≤ ‖∑ i ∈ s, v i‖ + S := by
    calc 2 * ‖∑ i ∈ u, v i‖ = ‖∑ i ∈ s, v i + ∑ i ∈ s, (ε i : 𝕜) • v i‖ := by
          rw [h2, hnorm2]
      _ ≤ ‖∑ i ∈ s, v i‖ + ‖∑ i ∈ s, (ε i : 𝕜) • v i‖ := norm_add_le _ _
      _ ≤ ‖∑ i ∈ s, v i‖ + S := add_le_add_right (hS ε hε) _
  linarith

section InitialSegments

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {v : ℕ → E} {S t : ℝ}

/-- If every `±1`-signed combination of `v` along an initial segment `Finset.range N` has norm at
most `S`, then every combination of `v` over an arbitrary finite set `A` with real coefficients of
absolute value at most `t` has norm at most `t * S`. -/
theorem norm_sum_ofReal_smul_le_of_forall_range_abs_eq_one
    (hS : ∀ (N : ℕ) (ε : ℕ → ℝ), (∀ n, |ε n| = 1) →
      ‖∑ n ∈ Finset.range N, (ε n : 𝕜) • v n‖ ≤ S)
    (A : Finset ℕ) (ht : 0 ≤ t) {a : ℕ → ℝ} (ha : ∀ n ∈ A, |a n| ≤ t) :
    ‖∑ n ∈ A, (a n : 𝕜) • v n‖ ≤ t * S := by
  classical
  -- Embed `A` in `Finset.range (A.sup id).succ` and extend `a` by `0` outside `A`.
  let N := (A.sup id).succ
  let a' : ℕ → ℝ := fun n ↦ if n ∈ A then a n else 0
  have heq : ∑ n ∈ A, (a n : 𝕜) • v n = ∑ n ∈ Finset.range N, (a' n : 𝕜) • v n := by
    rw [← Finset.sum_subset (Finset.subset_range_sup_succ A)]
    · exact Finset.sum_congr rfl fun n hn ↦ by simp [a', hn]
    · intro n _ hn
      simp [a', hn]
  rw [heq]
  refine norm_sum_ofReal_smul_le_of_forall_abs_eq_one (hS N) ht fun n _ ↦ ?_
  dsimp only [a']
  split_ifs with hn
  · exact ha n hn
  · simpa using ht

/-- If every `±1`-signed combination of `v` along an initial segment `Finset.range N` has norm at
most `S`, then every combination of `v` over an arbitrary finite set `A` with scalar coefficients
of norm at most `t` has norm at most `2 * t * S`. -/
theorem norm_sum_smul_le_two_mul_of_forall_range_abs_eq_one
    (hS : ∀ (N : ℕ) (ε : ℕ → ℝ), (∀ n, |ε n| = 1) →
      ‖∑ n ∈ Finset.range N, (ε n : 𝕜) • v n‖ ≤ S)
    (A : Finset ℕ) (ht : 0 ≤ t) {a : ℕ → 𝕜} (ha : ∀ n ∈ A, ‖a n‖ ≤ t) :
    ‖∑ n ∈ A, a n • v n‖ ≤ 2 * t * S :=
  norm_sum_smul_le_two_mul_of_forall_abs_eq_one
    (fun ε hε ↦ by
      simpa using norm_sum_ofReal_smul_le_of_forall_range_abs_eq_one hS A zero_le_one
        fun n _ ↦ (hε n).le)
    ht ha

end InitialSegments

section PartialSums

open Finset

/-- In a basic sequence with basis constant at most `B`, each term of a combination is controlled
by every later partial sum: if `‖∑ i ∈ range m, a i • v i‖ ≤ B * ‖∑ i ∈ range n, a i • v i‖`
whenever `m ≤ n`, then `‖a m • v m‖ ≤ 2 * B * ‖∑ i ∈ range n, a i • v i‖` whenever `m < n`. -/
theorem norm_smul_le_two_mul_mul_norm_sum_range {R V : Type*} [Semiring R]
    [SeminormedAddCommGroup V] [Module R V] {v : ℕ → V} {a : ℕ → R} {B : ℝ}
    (hbasic : ∀ {m n : ℕ}, m ≤ n → ‖∑ i ∈ range m, a i • v i‖ ≤ B * ‖∑ i ∈ range n, a i • v i‖)
    {m n : ℕ} (hmn : m < n) : ‖a m • v m‖ ≤ 2 * B * ‖∑ i ∈ range n, a i • v i‖ :=
  calc ‖a m • v m‖ = ‖∑ i ∈ range (m + 1), a i • v i - ∑ i ∈ range m, a i • v i‖ := by
        rw [sum_range_succ_sub_sum]
    _ ≤ ‖∑ i ∈ range (m + 1), a i • v i‖ + ‖∑ i ∈ range m, a i • v i‖ := norm_sub_le _ _
    _ ≤ B * ‖∑ i ∈ range n, a i • v i‖ + B * ‖∑ i ∈ range n, a i • v i‖ :=
        add_le_add (hbasic hmn) (hbasic hmn.le)
    _ = 2 * B * ‖∑ i ∈ range n, a i • v i‖ := by ring

end PartialSums

section FiniteSubsums

open Filter Topology

/-- If every combination `∑ i ∈ s, c i • x i` with coefficients of norm at most one has norm at most
`C`, then the values of a continuous linear functional `f` along `x` satisfy
`∑ i ∈ s, ‖f (x i)‖ ≤ ‖f‖ * C`. -/
theorem sum_norm_apply_le_of_forall_norm_sum_smul_le {x : ι → E} {s : Finset ι} {C : ℝ}
    (hx : ∀ c : ι → 𝕜, (∀ i, ‖c i‖ ≤ 1) → ‖∑ i ∈ s, c i • x i‖ ≤ C) (f : StrongDual 𝕜 E) :
    ∑ i ∈ s, ‖f (x i)‖ ≤ ‖f‖ * C := by
  -- Rotate each value `f (x i)` onto the nonnegative real axis.
  choose c hc hfc using fun i ↦ RCLike.exists_norm_eq_mul_self (f (x i))
  calc ∑ i ∈ s, ‖f (x i)‖ = RCLike.re (f (∑ i ∈ s, c i • x i)) := by
        simp only [map_sum, map_smul, smul_eq_mul, ← hfc, RCLike.ofReal_re]
    _ ≤ ‖f (∑ i ∈ s, c i • x i)‖ := RCLike.re_le_norm _
    _ ≤ ‖f‖ * ‖∑ i ∈ s, c i • x i‖ := f.le_opNorm _
    _ ≤ ‖f‖ * C := by gcongr; exact hx c fun i ↦ (hc i).le

/-- If every subsum of `x` over a subset of `s` has norm at most `C`, then the values of a
continuous linear functional `f` along `x` satisfy `∑ i ∈ s, ‖f (x i)‖ ≤ 4 * C * ‖f‖`. -/
theorem sum_norm_apply_le_of_forall_norm_sum_le {x : ι → E} {s : Finset ι} {C : ℝ}
    (hx : ∀ u ⊆ s, ‖∑ i ∈ u, x i‖ ≤ C) (f : StrongDual 𝕜 E) :
    ∑ i ∈ s, ‖f (x i)‖ ≤ 4 * C * ‖f‖ :=
  (sum_norm_apply_le_of_forall_norm_sum_smul_le (fun _ hc ↦
    norm_sum_smul_le_four_mul hx zero_le_one fun i _ ↦ hc i) f).trans_eq (by ring)

/-- A family with uniformly bounded finite subsums is absolutely summable against every continuous
linear functional. -/
theorem summable_norm_apply_of_forall_norm_sum_le {x : ι → E} {C : ℝ}
    (hx : ∀ s : Finset ι, ‖∑ i ∈ s, x i‖ ≤ C) (f : StrongDual 𝕜 E) :
    Summable fun i ↦ ‖f (x i)‖ :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) fun _ ↦
    sum_norm_apply_le_of_forall_norm_sum_le (fun u _ ↦ hx u) f

/-- If the finite subsums of `x` are bounded, then the series `∑ i, a i • x i` with coefficients
tending to zero along the cofinite filter is unconditionally Cauchy: its finite partial sums form a
Cauchy net. No completeness is needed. -/
theorem cauchySeq_finset_smul_of_forall_norm_sum_le {x : ι → E} {C : ℝ}
    (hx : ∀ s : Finset ι, ‖∑ i ∈ s, x i‖ ≤ C) {a : ι → 𝕜} (ha : Tendsto a cofinite (𝓝 0)) :
    CauchySeq fun s : Finset ι ↦ ∑ i ∈ s, a i • x i := by
  classical
  have hC : 0 ≤ C := by simpa using hx ∅
  refine cauchySeq_finset_iff_vanishing_norm.2 fun δ hδ ↦ ?_
  -- Only finitely many coefficients exceed `η`; the remaining terms have small sums.
  set η := δ / (4 * C + 1) with hη
  have hη0 : 0 < η := by positivity
  have hfin : {i | ¬‖a i‖ ≤ η}.Finite := eventually_cofinite.1 <|
    (tendsto_zero_iff_norm_tendsto_zero.1 ha).eventually (eventually_le_nhds hη0)
  refine ⟨hfin.toFinset, fun t ht ↦ ?_⟩
  have hat (i : ι) (hi : i ∈ t) : ‖a i‖ ≤ η :=
    not_not.1 fun h ↦ Finset.disjoint_left.1 ht hi (hfin.mem_toFinset.2 h)
  calc ‖∑ i ∈ t, a i • x i‖ ≤ 4 * η * C := norm_sum_smul_le_four_mul (fun u _ ↦ hx u) hη0.le hat
    _ = δ * (4 * C / (4 * C + 1)) := by rw [hη]; field_simp
    _ < δ * 1 := by gcongr; exact (div_lt_one (by positivity)).2 (lt_add_one _)
    _ = δ := mul_one δ

/-- If the finite subsums of `x` are bounded, then the series `∑ i, a i • x i` with coefficients
tending to zero along the cofinite filter converges unconditionally in a complete space. -/
theorem summable_smul_of_forall_norm_sum_le [CompleteSpace E] {x : ι → E} {C : ℝ}
    (hx : ∀ s : Finset ι, ‖∑ i ∈ s, x i‖ ≤ C) {a : ι → 𝕜} (ha : Tendsto a cofinite (𝓝 0)) :
    Summable fun i ↦ a i • x i :=
  summable_iff_cauchySeq_finset.2 (cauchySeq_finset_smul_of_forall_norm_sum_le hx ha)

/-- If the finite subsums of `x` have norm at most `C` and the coefficients `a i` have norm at most
`M`, then `‖∑' i, a i • x i‖ ≤ 4 * C * M`. No completeness is needed, since a series that does not
converge has sum zero. -/
theorem norm_tsum_smul_le_of_forall_norm_sum_le {x : ι → E} {C M : ℝ}
    (hx : ∀ s : Finset ι, ‖∑ i ∈ s, x i‖ ≤ C) {a : ι → 𝕜} (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M) :
    ‖∑' i, a i • x i‖ ≤ 4 * C * M := by
  by_cases hs : Summable fun i ↦ a i • x i
  · exact le_of_tendsto' hs.hasSum.norm fun s ↦
      (norm_sum_smul_le_four_mul (fun u _ ↦ hx u) hM fun i _ ↦ ha i).trans_eq (by ring)
  · have hC : 0 ≤ C := by simpa using hx ∅
    rw [tsum_eq_zero_of_not_summable hs, norm_zero]
    positivity

end FiniteSubsums

end TauCeti
