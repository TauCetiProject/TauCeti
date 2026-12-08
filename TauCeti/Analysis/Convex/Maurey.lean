/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Normed.Module.Convex

/-!
# Maurey's lemma

Let `G` be a set of points of norm at most `b` in a real inner product space. Maurey's lemma says
that a point `f` of the convex hull of `G` is approximated at the rate `1 / k` in squared norm by
averages of `k` points of `G`: for every `k ≥ 1` there are `g 0, …, g (k - 1)` in `G`,
repetitions allowed, with `‖f - (1 / k) ∑ i, g i‖ ^ 2 ≤ (b ^ 2 - ‖f‖ ^ 2) / k`. For `f` in the
closure of the convex hull the same holds with any constant `c > b ^ 2 - ‖f‖ ^ 2` in place of
`b ^ 2 - ‖f‖ ^ 2`.

The proof is the sampling argument, written without probability. Write `f = ∑ i, w i • z i` as a
finite convex combination of points of `G`. For any vector `u`, the mean of `‖u + (f - z i)‖ ^ 2`
under the weights `w` is `‖u‖ ^ 2 + V` with the variance `V = ∑ i, w i * ‖z i‖ ^ 2 - ‖f‖ ^ 2`,
so some index `i` has `‖u + (f - z i)‖ ^ 2 ≤ ‖u‖ ^ 2 + V`. Choosing the points one at a time in
this way, with `u = k • f - (g 0 + ⋯ + g (k - 1))`, gives `‖k • f - ∑ i, g i‖ ^ 2 ≤ k * V` by
induction on `k`; this greedy choice replaces the average over all `k`-tuples of indices.

## Main results

* `TauCeti.sum_mul_norm_add_sub_sq`: the variance identity
  `∑ i, w i * ‖u + (f - z i)‖ ^ 2 = ‖u‖ ^ 2 + (∑ i, w i * ‖z i‖ ^ 2 - ‖f‖ ^ 2)`.
* `TauCeti.exists_norm_nsmul_sub_sum_sq_le`, `TauCeti.exists_norm_sub_inv_smul_sum_sq_le`:
  Maurey's lemma for a finite convex combination, with the variance in place of
  `b ^ 2 - ‖f‖ ^ 2`, in sum form and for the average.
* `TauCeti.maurey_convexHull`: Maurey's lemma for the convex hull.
* `TauCeti.maurey_closure_convexHull`: Maurey's lemma for the closed convex hull.

## References

* M. Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27, Lemma 3.1, p. 20
  (for a random variable with values in `G`; attributed there to Maurey through Pisier).
* G. Pisier, Remarques sur un résultat non publié de B. Maurey, *Séminaire d'analyse
  fonctionnelle* 1980–1981.
* A. R. Barron, Universal approximation bounds for superpositions of a sigmoidal function, *IEEE
  Trans. Inform. Theory* 39 (1993), for the closed convex hull.
-/

public section

open Finset
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Sampling

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {z : ι → E} {f : E}

/-- **The variance identity behind Maurey's lemma.** For weights `w` of sum `1`, points `z i` with
barycentre `f = ∑ i, w i • z i`, and any vector `u`, the mean of `‖u + (f - z i)‖ ^ 2` under `w`
is `‖u‖ ^ 2 + (∑ i, w i * ‖z i‖ ^ 2 - ‖f‖ ^ 2)`: the cross term averages to zero. -/
theorem sum_mul_norm_add_sub_sq (hw : ∑ i, w i = 1) (hf : ∑ i, w i • z i = f) (u : E) :
    ∑ i, w i * ‖u + (f - z i)‖ ^ 2 = ‖u‖ ^ 2 + (∑ i, w i * ‖z i‖ ^ 2 - ‖f‖ ^ 2) := by
  have h (v : E) : ∑ i, w i * ⟪v, z i⟫ = ⟪v, f⟫ := by
    simp_rw [← hf, inner_sum, inner_smul_right]
  have hterm (i : ι) : w i * ‖u + (f - z i)‖ ^ 2 =
      w i * (‖u‖ ^ 2 + 2 * ⟪u, f⟫ + ‖f‖ ^ 2) - 2 * (w i * ⟪u, z i⟫) -
        2 * (w i * ⟪f, z i⟫) + w i * ‖z i‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, inner_sub_right]
    ring
  simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hw, h,
    real_inner_self_eq_norm_sq]
  ring

/-- For nonnegative weights `w` of sum `1` and real numbers `a i`, some `a i` is at most the mean
`∑ i, w i * a i`. -/
private theorem exists_le_sum_mul (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) (a : ι → ℝ) :
    ∃ i, a i ≤ ∑ j, w j * a j := by
  have hpos : 0 < ∑ i, w i := by
    rw [hw]
    exact one_pos
  have h := inf_le_centerMass (f := a) (fun i _ ↦ hw₀ i) hpos
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' (nonempty_of_sum_ne_zero hpos.ne') a
  rw [hi, centerMass_eq_of_sum_1 _ _ hw] at h
  exact ⟨i, h⟩

/-- **Maurey's sampling lemma, sum form.** For nonnegative weights `w` of sum `1` and points
`z i` with barycentre `f = ∑ i, w i • z i`, for every `k` there are indices `j 0, …, j (k - 1)`,
repetitions allowed, with
`‖k • f - ∑ l, z (j l)‖ ^ 2 ≤ k * (∑ i, w i * ‖z i‖ ^ 2 - ‖f‖ ^ 2)`. -/
theorem exists_norm_nsmul_sub_sum_sq_le (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hf : ∑ i, w i • z i = f) (k : ℕ) :
    ∃ j : Fin k → ι,
      ‖k • f - ∑ l, z (j l)‖ ^ 2 ≤ k * (∑ i, w i * ‖z i‖ ^ 2 - ‖f‖ ^ 2) := by
  induction k with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨i, hi⟩ := exists_le_sum_mul hw₀ hw fun i ↦ ‖(k • f - ∑ l, z (j l)) + (f - z i)‖ ^ 2
    rw [sum_mul_norm_add_sub_sq hw hf] at hi
    refine ⟨Fin.cons i j, ?_⟩
    have hsum : (k + 1) • f - ∑ l, z (Fin.cons (α := fun _ ↦ ι) i j l) =
        (k • f - ∑ l, z (j l)) + (f - z i) := by
      rw [Fin.sum_univ_succ, succ_nsmul]
      simp only [Fin.cons_zero, Fin.cons_succ]
      abel
    rw [hsum, Nat.cast_succ, add_one_mul]
    exact hi.trans (add_le_add_left hj _)

/-- **Maurey's sampling lemma for a finite convex combination.** For nonnegative weights `w` of
sum `1` and points `z i` with barycentre `f = ∑ i, w i • z i`, for every `k ≥ 1` there are indices
`j 0, …, j (k - 1)`, repetitions allowed, whose average of the `z (j l)` is within the variance
`∑ i, w i * ‖z i‖ ^ 2 - ‖f‖ ^ 2` over `k` of `f` in squared norm. -/
theorem exists_norm_sub_inv_smul_sum_sq_le (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hf : ∑ i, w i • z i = f) {k : ℕ} (hk : 0 < k) :
    ∃ j : Fin k → ι,
      ‖f - (k : ℝ)⁻¹ • ∑ l, z (j l)‖ ^ 2 ≤ (∑ i, w i * ‖z i‖ ^ 2 - ‖f‖ ^ 2) / k := by
  obtain ⟨j, hj⟩ := exists_norm_nsmul_sub_sum_sq_le hw₀ hw hf k
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine ⟨j, ?_⟩
  have h : f - (k : ℝ)⁻¹ • ∑ l, z (j l) = (k : ℝ)⁻¹ • (k • f - ∑ l, z (j l)) := by
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hk'.ne']
  rw [h, norm_smul, mul_pow, norm_inv, Real.norm_natCast, le_div_iff₀ hk']
  calc (k : ℝ)⁻¹ ^ 2 * ‖k • f - ∑ l, z (j l)‖ ^ 2 * k
      ≤ (k : ℝ)⁻¹ ^ 2 * (k * (∑ i, w i * ‖z i‖ ^ 2 - ‖f‖ ^ 2)) * k := by gcongr
    _ = ∑ i, w i * ‖z i‖ ^ 2 - ‖f‖ ^ 2 := by field_simp

end Sampling

variable {G : Set E} {b : ℝ} {f : E} {k : ℕ}

/-- **Maurey's lemma.** Let `G` be a set of points of norm at most `b` in a real inner product
space and `f` a point of its convex hull. For every `k ≥ 1` there are `g 0, …, g (k - 1)` in `G`,
repetitions allowed, with `‖f - (1 / k) ∑ i, g i‖ ^ 2 ≤ (b ^ 2 - ‖f‖ ^ 2) / k`. -/
theorem maurey_convexHull (hG : ∀ g ∈ G, ‖g‖ ≤ b) (hf : f ∈ convexHull ℝ G) (hk : 0 < k) :
    ∃ g : Fin k → E, (∀ i, g i ∈ G) ∧
      ‖f - (k : ℝ)⁻¹ • ∑ i, g i‖ ^ 2 ≤ (b ^ 2 - ‖f‖ ^ 2) / k := by
  obtain ⟨ι, _, w, z, hw₀, hw, hz, hf⟩ := mem_convexHull_iff_exists_fintype.1 hf
  obtain ⟨j, hj⟩ := exists_norm_sub_inv_smul_sum_sq_le hw₀ hw hf hk
  refine ⟨fun l ↦ z (j l), fun l ↦ hz (j l), hj.trans ?_⟩
  gcongr
  calc ∑ i, w i * ‖z i‖ ^ 2 ≤ ∑ i, w i * b ^ 2 :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hG _ (hz i)) 2) (hw₀ i)
    _ = b ^ 2 := by rw [← sum_mul, hw, one_mul]

/-- **Maurey's lemma for the closed convex hull.** Let `G` be a set of points of norm at most `b`
in a real inner product space and `f` a point of the closure of its convex hull. For every
`k ≥ 1` and every `c > b ^ 2 - ‖f‖ ^ 2` there are `g 0, …, g (k - 1)` in `G`, repetitions
allowed, with `‖f - (1 / k) ∑ i, g i‖ ^ 2 ≤ c / k`. -/
theorem maurey_closure_convexHull (hG : ∀ g ∈ G, ‖g‖ ≤ b) (hf : f ∈ closure (convexHull ℝ G))
    (hk : 0 < k) {c : ℝ} (hc : b ^ 2 - ‖f‖ ^ 2 < c) :
    ∃ g : Fin k → E, (∀ i, g i ∈ G) ∧ ‖f - (k : ℝ)⁻¹ • ∑ i, g i‖ ^ 2 ≤ c / k := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hfn : ‖f‖ ≤ b := by
    simpa using (ContinuousLinearMap.id ℝ E).norm_le_of_mem_closure_convexHull
      (fun g hg ↦ by simpa using hG g hg) hf
  have hfb : 0 ≤ (b ^ 2 - ‖f‖ ^ 2) / k :=
    div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hfn 2)) hk'.le
  -- The bound obtained from a point `h` of the hull is continuous in `h`, and at `h = f` it is
  -- `(b ^ 2 - ‖f‖ ^ 2) / k < c / k`.
  have hcont : Continuous fun h : E ↦ (‖f - h‖ + √((b ^ 2 - ‖h‖ ^ 2) / k)) ^ 2 := by fun_prop
  obtain ⟨h, hlt, hh⟩ := mem_closure_iff.1 hf _ (hcont.isOpen_preimage _ (isOpen_Iio (a := c / k)))
    (by
      rw [Set.mem_preimage, Set.mem_Iio, sub_self, norm_zero, zero_add, Real.sq_sqrt hfb]
      exact div_lt_div_of_pos_right hc hk')
  have hlt' : (‖f - h‖ + √((b ^ 2 - ‖h‖ ^ 2) / k)) ^ 2 < c / k :=
    Set.mem_Iio.1 (Set.mem_preimage.1 hlt)
  obtain ⟨g, hg, hgh⟩ := maurey_convexHull hG hh hk
  refine ⟨g, hg, le_trans ?_ hlt'.le⟩
  gcongr
  calc ‖f - (k : ℝ)⁻¹ • ∑ i, g i‖
      ≤ ‖f - h‖ + ‖h - (k : ℝ)⁻¹ • ∑ i, g i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖f - h‖ + √((b ^ 2 - ‖h‖ ^ 2) / k) := by
      gcongr
      exact (le_abs_self _).trans (Real.abs_le_sqrt hgh)

end TauCeti
