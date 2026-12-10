/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Sequential order continuity of the dual norm

If bounded disjoint positive sequences in a Banach lattice are weakly null,
then decreasing weak-star null sequences of positive functionals are norm null.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Theorem 2.7.
* P. van den Bosch, the corresponding Apache-2.0 Lean formalization.
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Lattice/Theorem27.lean>
-/

public section

open Filter Topology Finset Set

namespace TauCeti

variable (E : Type*) [NormedAddCommGroup E] [Lattice E] [NormedSpace ℝ E]

/-- Every decreasing weak-star null sequence of positive functionals is norm null.
The order on functionals is tested on nonnegative elements of the domain. -/
def HasSequentiallyOrderContinuousDualNorm : Prop :=
  ∀ f : ℕ → StrongDual ℝ E, (∀ n, Monotone (f n)) →
    (∀ n x, 0 ≤ x → f (n + 1) x ≤ f n x) →
    (∀ x, 0 ≤ x → Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
    Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 0)

variable {E} [IsOrderedAddMonoid E] [HasSolidNorm E] [PosSMulMono ℝ E]

omit [IsOrderedAddMonoid E] [HasSolidNorm E] [PosSMulMono ℝ E] in
private theorem abs_apply_le_apply_abs {f : StrongDual ℝ E} (hf : Monotone f) (x : E) :
    |f x| ≤ f |x| :=
  abs_le.2 ⟨neg_le.1 (by simpa only [map_neg] using hf (neg_le_abs x)), hf (le_abs_self x)⟩

omit [PosSMulMono ℝ E] in
private theorem norm_le_of_positive_le {f g : StrongDual ℝ E} (hf : Monotone f)
    (hfg : ∀ x, 0 ≤ x → f x ≤ g x) : ‖f‖ ≤ ‖g‖ := by
  refine f.opNorm_le_bound (norm_nonneg g) fun x ↦ ?_
  rw [Real.norm_eq_abs]
  exact ((abs_apply_le_apply_abs hf x).trans
    ((hfg _ (abs_nonneg x)).trans (le_abs_self _))).trans
      (by simpa only [norm_abs_eq_norm, Real.norm_eq_abs] using g.le_opNorm |x|)

omit [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] [PosSMulMono ℝ E] in
private theorem norm_le_of_unit_ball (f : StrongDual ℝ E) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x : E, ‖x‖ ≤ 1 → |f x| ≤ M) : ‖f‖ ≤ M := by
  refine f.opNorm_le_bound hM fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hb := h (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne'])
  rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_nonneg hnx.le, inv_mul_le_iff₀ hnx] at hb
  simpa only [Real.norm_eq_abs, mul_comm M] using hb

omit [HasSolidNorm E] in
private theorem cross_sub_posPart_inf_eq_zero {a b : E} (hb : 0 ≤ b) {c d : ℝ} (hc : 0 ≤ c)
    (hcd : 1 ≤ c * d) : (b - c • a)⁺ ⊓ (a - d • b)⁺ = 0 := by
  set r := (b - c • a) ⊓ (a - d • b)
  have hpq : r ≤ 0 := by
    have h1 : r + c • r ≤ (b - c • a) + c • (a - d • b) :=
      add_le_add inf_le_left (smul_le_smul_of_nonneg_left inf_le_right hc)
    have h2 : (b - c • a) + c • (a - d • b) = (1 - c * d) • b := by
      rw [smul_sub, smul_smul, sub_smul, one_smul]; abel
    have h3 : (1 - c * d) • b ≤ 0 := by
      have := smul_le_smul_of_nonneg_right (show 1 - c * d ≤ 0 by linarith) hb
      rwa [zero_smul] at this
    have h4 : (1 + c) • r ≤ 0 := by rw [add_smul, one_smul]; exact h1.trans (h2 ▸ h3)
    have h5 := smul_le_smul_of_nonneg_left h4 (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ 1 + c))
    rwa [smul_smul, inv_mul_cancel₀ (by linarith), one_smul, smul_zero] at h5
  let : DistribLattice E := AddCommGroup.toDistribLattice E
  rw [posPart_def, posPart_def, ← sup_inf_right]
  exact sup_eq_right.2 hpq

omit [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] [PosSMulMono ℝ E] in
private theorem exists_small_weighted_partial_sum (f : ℕ → StrongDual ℝ E)
    (hlimall : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) (X : ℕ → E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ → ℕ, ∀ k, (4 : ℝ) ^ k * f (N k) (∑ i ∈ range k, X (N i)) < δ := by
  have hnext (c : ℝ) (T : E) : ∃ n, c * f n T < δ := by
    have hc : c * 0 < δ := by simpa only [mul_zero] using hδ
    exact (((hlimall T).const_mul c).eventually (gt_mem_nhds hc)).exists
  choose nx hnx using hnext
  set st : ℕ → ℕ × E := fun k =>
    Nat.rec (0, 0) (fun k s => (nx ((4 : ℝ) ^ (k + 1)) (s.2 + X s.1), s.2 + X s.1)) k
  have hst : ∀ k, st (k + 1) =
      (nx ((4 : ℝ) ^ (k + 1)) ((st k).2 + X (st k).1), (st k).2 + X (st k).1) :=
    fun k => rfl
  set N : ℕ → ℕ := fun k => (st k).1
  set T : ℕ → E := fun k => (st k).2
  set x : ℕ → E := fun k => X (N k)
  have hT : ∀ k, T k = ∑ i ∈ range k, x i := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (st (k + 1)).2 = _
      rw [hst, sum_range_succ, ← ih]
  have hsmall : ∀ k, (4 : ℝ) ^ k * f (N k) (T k) < δ := by
    intro k
    cases k with
    | zero =>
      change (4 : ℝ) ^ 0 * f (st 0).1 (st 0).2 < δ
      have h0 : (st 0).2 = 0 := rfl
      rwa [h0, map_zero, mul_zero]
    | succ k =>
      change (4 : ℝ) ^ (k + 1) * f (st (k + 1)).1 (st (k + 1)).2 < δ
      rw [hst]; exact hnx _ _
  exact ⟨N, fun k ↦ hT k ▸ hsmall k⟩

omit [HasSolidNorm E] in
private theorem disjoint_truncations (x : ℕ → E) (hx0 : ∀ k, 0 ≤ x k)
    {w : E} (hw0 : 0 ≤ w) (hwx : ∀ j, (1 / 2 : ℝ) ^ j • x j ≤ w)
    {i j : ℕ} (hij : i < j) :
    (x i - (4 : ℝ) ^ i • (∑ k ∈ range i, x k) - (1 / 2 : ℝ) ^ i • w)⁺ ⊓
      (x j - (4 : ℝ) ^ j • (∑ k ∈ range j, x k) - (1 / 2 : ℝ) ^ j • w)⁺ = 0 := by
  let T (k : ℕ) := ∑ i ∈ range k, x i
  have hT0 (k : ℕ) : 0 ≤ T k := sum_nonneg fun i _ ↦ hx0 i
  let y (k : ℕ) := (x k - (4 : ℝ) ^ k • T k - (1 / 2 : ℝ) ^ k • w)⁺
  have hy0 (k : ℕ) : 0 ≤ y k := posPart_nonneg _
  change y i ⊓ y j = 0
  have hxT : x i ≤ T j := by
    exact single_le_sum (fun l _ ↦ hx0 l) (mem_range.2 hij)
  have hb : y j ≤ (x j - (4 : ℝ) ^ j • x i)⁺ := by
    refine posPart_mono ?_
    have h1 := smul_le_smul_of_nonneg_left hxT (by positivity : (0 : ℝ) ≤ 4 ^ j)
    have h2 := smul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ j) hw0
    calc x j - (4 : ℝ) ^ j • T j - (1 / 2 : ℝ) ^ j • w ≤ x j - (4 : ℝ) ^ j • x i - 0 := by
          gcongr
      _ = x j - (4 : ℝ) ^ j • x i := by abel
  have ha : y i ≤ (x i - ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) • x j)⁺ := by
    refine posPart_mono ?_
    have h1 := smul_nonneg (by positivity : (0 : ℝ) ≤ 4 ^ i) (hT0 i)
    have h2 := smul_le_smul_of_nonneg_left (hwx j) (by positivity : (0 : ℝ) ≤ (1 / 2) ^ i)
    rw [smul_smul] at h2
    calc x i - (4 : ℝ) ^ i • T i - (1 / 2 : ℝ) ^ i • w
        ≤ x i - 0 - ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) • x j := by gcongr
      _ = _ := by abel
  have hcd : 1 ≤ (4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) := by
    have h1 : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hij.le
    have h2 : (4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) = 1 := by
      rw [← mul_pow, ← mul_pow]; norm_num
    calc (1 : ℝ) = (4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) := h2.symm
      _ ≤ _ := by gcongr
  have hz := cross_sub_posPart_inf_eq_zero (a := x i) (hx0 j) (by positivity) hcd
  refine le_antisymm ?_ (le_inf (hy0 i) (hy0 j))
  rw [← hz, inf_comm]
  exact inf_le_inf hb ha

private theorem exists_disjoint_truncations [CompleteSpace E] (x : ℕ → E)
    (hx0 : ∀ k, 0 ≤ x k) (hX1 : ∀ k, ‖x k‖ ≤ 1) :
    ∃ w : E, 0 ≤ w ∧ ∃ y : ℕ → E,
      (∀ k, 0 ≤ y k) ∧ (∀ k, ‖y k‖ ≤ 1) ∧ Pairwise (fun i j ↦ y i ⊓ y j = 0) ∧
      ∀ k, x k - (4 : ℝ) ^ k • (∑ i ∈ range k, x i) - (1 / 2 : ℝ) ^ k • w ≤ y k := by
  have hsum : Summable fun i => (1 / 2 : ℝ) ^ i • x i := by
    refine Summable.of_norm_bounded summable_geometric_two fun i => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (1 / 2 : ℝ) ^ i * ‖x i‖ ≤ (1 / 2 : ℝ) ^ i * 1 := by gcongr; exact hX1 _
      _ = (1 / 2) ^ i := mul_one _
  set w := ∑' i, (1 / 2 : ℝ) ^ i • x i
  have hterm0 : ∀ i, 0 ≤ (1 / 2 : ℝ) ^ i • x i := fun i =>
    smul_nonneg (by positivity) (hx0 i)
  have hw0 : 0 ≤ w := tsum_nonneg hterm0
  have hwx : ∀ j, (1 / 2 : ℝ) ^ j • x j ≤ w := fun j => hsum.le_tsum j fun i _ => hterm0 i
  let T (k : ℕ) := ∑ i ∈ range k, x i
  have hT0 (k : ℕ) : 0 ≤ T k := sum_nonneg fun i _ ↦ hx0 i
  set y : ℕ → E := fun k => (x k - (4 : ℝ) ^ k • T k - (1 / 2 : ℝ) ^ k • w)⁺
  have hy0 : ∀ k, 0 ≤ y k := fun k => posPart_nonneg _
  have hyx : ∀ k, y k ≤ x k := by
    intro k
    rw [← posPart_of_nonneg (hx0 k)]
    refine posPart_mono ?_
    have h1 := smul_nonneg (by positivity : (0 : ℝ) ≤ 4 ^ k) (hT0 k)
    have h2 := smul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ k) hw0
    calc x k - (4 : ℝ) ^ k • T k - (1 / 2 : ℝ) ^ k • w ≤ x k - 0 - 0 := by gcongr
      _ = x k := by abel
  have hyn (k : ℕ) : ‖y k‖ ≤ 1 := by
    have hb : |y k| ≤ |x k| := by
      rw [abs_of_nonneg (hy0 k), abs_of_nonneg (hx0 k)]
      exact hyx k
    exact (norm_le_norm_of_abs_le_abs hb).trans (hX1 _)
  refine ⟨w, hw0, y, hy0, hyn, ?_, fun _ ↦ le_posPart _⟩
  intro i j hij
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact disjoint_truncations x hx0 hw0 hwx h
  · rw [inf_comm]
    exact disjoint_truncations x hx0 hw0 hwx h

omit [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] [PosSMulMono ℝ E] in
private theorem exists_pos_lt_of_norm_not_tendsto_zero {f : ℕ → StrongDual ℝ E}
    (hanti : Antitone fun n ↦ ‖f n‖) (hcon : ¬Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 0)) :
    ∃ ε > 0, ∀ n, ε < ‖f n‖ := by
  have hbdd : BddBelow (range fun n ↦ ‖f n‖) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
  have hconv := tendsto_atTop_ciInf hanti hbdd
  let L := ⨅ n, ‖f n‖
  have hL0 : 0 ≤ L := le_ciInf fun n ↦ norm_nonneg _
  rcases hL0.eq_or_lt with h | h
  · exact absurd (h ▸ hconv) hcon
  · exact ⟨L / 2, half_pos h, fun n ↦ (half_lt_self h).trans_le (ciInf_le hbdd n)⟩

/-- **Theorem 2.7, (ii) ⇒ (i).** Weak nullity of norm-bounded disjoint positive sequences
implies sequential order continuity of the dual norm. -/
theorem hasSequentiallyOrderContinuousDualNorm_of_disjointWeaklyNull [CompleteSpace E]
    (hW : ∀ (u : ℕ → E), (∀ n, 0 ≤ u n) → (∀ n, ‖u n‖ ≤ 1) →
      Pairwise (fun i j ↦ u i ⊓ u j = 0) →
      ∀ φ : StrongDual ℝ E, Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0)) :
    HasSequentiallyOrderContinuousDualNorm E := by
  rw [HasSequentiallyOrderContinuousDualNorm]
  intro f hpos hdec hlim
  have hlimall (x : E) : Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
    have h := (hlim x⁺ (posPart_nonneg x)).sub (hlim x⁻ (negPart_nonneg x))
    simpa only [← map_sub, posPart_sub_negPart, sub_zero] using h
  have hanti : Antitone fun n => ‖f n‖ := antitone_nat_of_succ_le fun n =>
    norm_le_of_positive_le (hpos (n + 1)) (hdec n)
  have hdom : ∀ {N M : ℕ}, N ≤ M → ∀ x, 0 ≤ x → f M x ≤ f N x := by
    intro N M hNM x hx
    induction hNM with
    | refl => exact le_rfl
    | step _ ih => exact (hdec _ x hx).trans ih
  by_contra hcon
  obtain ⟨ε, hε, hεle⟩ := exists_pos_lt_of_norm_not_tendsto_zero hanti hcon
  -- norming positive elements
  have hX : ∀ n, ∃ x : E, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ ε < f n x := by
    intro n
    by_contra h; push Not at h
    have : ‖f n‖ ≤ ε := norm_le_of_unit_ball (f n) hε.le fun z hz ↦
      (abs_apply_le_apply_abs (hpos n) z).trans
        (h |z| (abs_nonneg z) (by rwa [norm_abs_eq_norm]))
    linarith [hεle n]
  choose X hX0 hX1 hXf using hX
  obtain ⟨N, hsmall⟩ := exists_small_weighted_partial_sum f hlimall X (by positivity : 0 < ε / 4)
  let x (k : ℕ) := X (N k)
  let T (k : ℕ) := ∑ i ∈ range k, x i
  obtain ⟨w, hw0, y, hy0, hyn, hydis, hclip⟩ :=
    exists_disjoint_truncations x (fun k ↦ hX0 (N k)) (fun k ↦ hX1 (N k))
  have hW0 := hW y hy0 hyn hydis (f 0)
  have hgeom : Tendsto (fun k => (1 / 2 : ℝ) ^ k * f 0 w) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (f 0 w)
  obtain ⟨k, hk1, hk2⟩ := ((hW0.eventually (gt_mem_nhds (half_pos hε))).and
    (hgeom.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))).exists
  have hlow : f (N k) (x k) - (4 : ℝ) ^ k * f (N k) (T k) - (1 / 2 : ℝ) ^ k * f 0 w ≤
      f (N k) (y k) := by
    have h1 := (hpos (N k)) (hclip k)
    rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (hdom (Nat.zero_le (N k)) w hw0)
      (by positivity : (0 : ℝ) ≤ (1 / 2) ^ k)
    linarith
  have h3 := hdom (Nat.zero_le (N k)) (y k) (hy0 k)
  have h4 := hXf (N k)
  have h5 := hsmall k
  linarith only [hk1, hk2, hlow, h3, h4, h5]

end TauCeti
