/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.PositiveLinearMap
public import TauCeti.Algebra.Order.Module.Disjoint
import TauCeti.Topology.Order.PositiveSequence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Order continuity of the dual norm

If bounded disjoint positive sequences in a Banach lattice are weakly null,
then decreasing weak-star null sequences of positive functionals are norm null. This implies
norm convergence to zero for any decreasing net of positive functionals with infimum zero.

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

/-- The positive-cone formulation of sequential order continuity of the dual norm. -/
theorem hasSequentiallyOrderContinuousDualNorm_def :
    HasSequentiallyOrderContinuousDualNorm E ↔
      (∀ f : ℕ → StrongDual ℝ E, (∀ n, Monotone (f n)) →
    (∀ n x, 0 ≤ x → f (n + 1) x ≤ f n x) →
    (∀ x, 0 ≤ x → Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
    Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 0)) := Iff.rfl

variable {E} [IsOrderedAddMonoid E] [HasSolidNorm E] [PosSMulMono ℝ E]

omit [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] [PosSMulMono ℝ E] in
private theorem exists_indices_forall_weighted_apply_sum_lt (f : ℕ → StrongDual ℝ E)
    (hlimall : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) (X : ℕ → E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ → ℕ, ∀ k, (4 : ℝ) ^ k * f (N k) (∑ i ∈ range k, X (N i)) < δ := by
  have hnext (c : ℝ) (T : E) : ∃ n, c * f n T < δ := by
    have hc : c * 0 < δ := by simpa only [mul_zero] using hδ
    exact (((hlimall T).const_mul c).eventually (gt_mem_nhds hc)).exists
  choose nx hnx using hnext
  let st : ℕ → ℕ × E := fun k =>
    Nat.rec (0, 0) (fun k s => (nx ((4 : ℝ) ^ (k + 1)) (s.2 + X s.1), s.2 + X s.1)) k
  let N (k : ℕ) := (st k).1
  let T (k : ℕ) := (st k).2
  have hT_zero : T 0 = 0 := rfl
  have hT_succ (k : ℕ) : T (k + 1) = T k + X (N k) := rfl
  have hN_succ (k : ℕ) : N (k + 1) = nx ((4 : ℝ) ^ (k + 1)) (T (k + 1)) := rfl
  have hT : ∀ k, T k = ∑ i ∈ range k, X (N i) := by
    intro k
    induction k with
    | zero => rw [hT_zero, range_zero, sum_empty]
    | succ k ih => rw [hT_succ, ih, sum_range_succ]
  have hsmall : ∀ k, (4 : ℝ) ^ k * f (N k) (T k) < δ := by
    intro k
    cases k with
    | zero => rwa [hT_zero, map_zero, mul_zero]
    | succ k =>
      rw [hN_succ]
      exact hnx _ _
  exact ⟨N, fun k ↦ hT k ▸ hsmall k⟩

omit [IsOrderedAddMonoid E] [HasSolidNorm E] [PosSMulMono ℝ E] in
private noncomputable def truncation (x : ℕ → E) (w : E) (k : ℕ) : E :=
  (x k - (4 : ℝ) ^ k • (∑ i ∈ range k, x i) - (1 / 2 : ℝ) ^ k • w)⁺

omit [HasSolidNorm E] in
private theorem truncation_le (x : ℕ → E) (w : E) (k : ℕ) {a b : E}
    (ha : a ≤ ∑ i ∈ range k, x i) (hb : b ≤ w) :
    truncation x w k ≤ (x k - (4 : ℝ) ^ k • a - (1 / 2 : ℝ) ^ k • b)⁺ := by
  unfold truncation
  apply posPart_mono
  gcongr

omit [NormedSpace ℝ E] [HasSolidNorm E] [PosSMulMono ℝ E] in
private theorem partial_sum_nonneg (x : ℕ → E) (hx0 : ∀ k, 0 ≤ x k) (k : ℕ) :
    0 ≤ ∑ i ∈ range k, x i :=
  sum_nonneg fun i _ ↦ hx0 i

omit [HasSolidNorm E] in
private theorem disjoint_truncations (x : ℕ → E) (hx0 : ∀ k, 0 ≤ x k)
    {w : E} (hw0 : 0 ≤ w) (hwx : ∀ j, (1 / 2 : ℝ) ^ j • x j ≤ w)
    {i j : ℕ} (hij : i < j) : truncation x w i ⊓ truncation x w j = 0 := by
  have hb : truncation x w j ≤ (x j - (4 : ℝ) ^ j • x i)⁺ := by
    simpa only [smul_zero, sub_zero] using truncation_le x w j
      (single_le_sum (fun l _ ↦ hx0 l) (mem_range.2 hij)) hw0
  have ha : truncation x w i ≤ (x i - ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) • x j)⁺ := by
    simpa only [smul_zero, sub_zero, smul_smul] using
      truncation_le x w i (partial_sum_nonneg x hx0 i) (hwx j)
  have hcd : 1 ≤ (4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) := by
    have h1 : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hij.le
    have h2 : (4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) = 1 := by
      rw [← mul_pow, ← mul_pow]; norm_num
    calc (1 : ℝ) = (4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) := h2.symm
      _ ≤ _ := by gcongr
  have hz := cross_sub_posPart_inf_eq_zero (a := x i) (hx0 j) (by positivity) hcd
  refine le_antisymm ?_ (le_inf (posPart_nonneg _) (posPart_nonneg _))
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
  let y := truncation x w
  have hy0 : ∀ k, 0 ≤ y k := fun k => posPart_nonneg _
  have hyx (k : ℕ) : y k ≤ x k := by
    simpa only [smul_zero, sub_zero, posPart_of_nonneg (hx0 k)] using
      truncation_le x w k (partial_sum_nonneg x hx0 k) hw0
  have hyn (k : ℕ) : ‖y k‖ ≤ 1 := by
    have hb : |y k| ≤ |x k| := by
      rw [abs_of_nonneg (hy0 k), abs_of_nonneg (hx0 k)]
      exact hyx k
    exact (norm_le_norm_of_abs_le_abs hb).trans (hX1 _)
  refine ⟨w, hw0, y, hy0, hyn, ?_, fun _ ↦ le_posPart _⟩
  have : Std.Symm (fun i j => y i ⊓ y j = 0) :=
    ⟨fun i j h => by rw [inf_comm]; exact h⟩
  exact Pairwise.of_lt fun _ _ h => disjoint_truncations x hx0 hw0 hwx h

/-- **Theorem 2.7, (ii) ⇒ (i).** Weak nullity of norm-bounded disjoint positive sequences
implies sequential order continuity of the dual norm. -/
theorem hasSequentiallyOrderContinuousDualNorm_of_disjointWeaklyNull [CompleteSpace E]
    (hW : ∀ (u : ℕ → E), (∀ n, 0 ≤ u n) → (∀ n, ‖u n‖ ≤ 1) →
      Pairwise (fun i j ↦ u i ⊓ u j = 0) →
      ∀ φ : StrongDual ℝ E, Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0)) :
    HasSequentiallyOrderContinuousDualNorm E := by
  apply (hasSequentiallyOrderContinuousDualNorm_def E).2
  intro f hpos hdec hlim
  have hlimall (x : E) : Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
    have h := (hlim x⁺ (posPart_nonneg x)).sub (hlim x⁻ (negPart_nonneg x))
    simpa only [← map_sub, posPart_sub_negPart, sub_zero] using h
  have hanti : Antitone fun n => ‖f n‖ := antitone_nat_of_succ_le fun n =>
    StrongDual.norm_le_of_positive_le (hpos (n + 1)) (hdec n)
  have hdom : ∀ {N M : ℕ}, N ≤ M → ∀ x, 0 ≤ x → f M x ≤ f N x := by
    intro N M hNM x hx
    exact (antitone_nat_of_succ_le (f := fun n ↦ f n x) fun n ↦ hdec n x hx) hNM
  by_contra hcon
  obtain ⟨ε, hε, hεle⟩ := exists_pos_lt_of_not_tendsto_zero (fun _ ↦ norm_nonneg _) hanti hcon
  -- norming positive elements
  have hX : ∀ n, ∃ x : E, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ ε < f n x := by
    intro n
    obtain ⟨z, hz, hzf⟩ := (f n).exists_lt_apply_of_lt_opNorm (hεle n)
    rw [Real.norm_eq_abs] at hzf
    exact ⟨|z|, abs_nonneg _, (norm_abs_eq_norm z).le.trans hz.le,
      hzf.trans_le (StrongDual.abs_apply_le_apply_abs (hpos n) z)⟩
  choose X hX0 hX1 hXf using hX
  obtain ⟨N, hsmall⟩ :=
    exists_indices_forall_weighted_apply_sum_lt f hlimall X (by positivity : 0 < ε / 4)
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

omit [PosSMulMono ℝ E] in
private theorem tendsto_sub_succ_norm_of_orderContinuousSequence [CompleteSpace E]
    (hseq : HasSequentiallyOrderContinuousDualNorm E) (f : ℕ → StrongDual ℝ E)
    (hpos : ∀ n, Monotone (f n)) (hanti : ∀ x, 0 ≤ x → Antitone (fun n => f n x)) :
    Tendsto (fun n => ‖f n - f (n + 1)‖) atTop (𝓝 0) := by
  let a (x : E) := ⨅ n, f n x
  have ha (x : E) (hx : 0 ≤ x) : Tendsto (fun n => f n x) atTop (𝓝 (a x)) :=
    tendsto_atTop_ciInf (hanti x hx) ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact (monotone_iff_map_nonneg (f n)).1 (hpos n) x hx⟩
  let b (x : E) := a x⁺ - a x⁻
  have hb (x : E) : Tendsto (fun n => f n x) atTop (𝓝 (b x)) := by
    simpa only [b, ← map_sub, posPart_sub_negPart] using
      (ha x⁺ (posPart_nonneg x)).sub (ha x⁻ (negPart_nonneg x))
  let g : StrongDual ℝ E := continuousLinearMapOfTendsto f (tendsto_pi_nhds.2 hb)
  have hg (x : E) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := hb x
  have hle (n : ℕ) (x : E) (hx : 0 ≤ x) : g x ≤ f n x :=
    (hanti x hx).le_of_tendsto (hg x) n
  have hnorm := ((hasSequentiallyOrderContinuousDualNorm_def E).1 hseq)
    (fun n => f n - g) (fun n => (monotone_iff_map_nonneg _).2 fun x hx => by
      rw [sub_apply, sub_nonneg]
      exact hle n x hx) (fun n x hx => by
      simp only [sub_apply]
      exact sub_le_sub_right (hanti x hx (Nat.le_succ n)) _) (fun x _ => by
      simpa only [sub_apply, sub_self] using (hg x).sub (tendsto_const_nhds (x := g x)))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hnorm
  refine StrongDual.norm_le_of_positive_le ((monotone_iff_map_nonneg _).2 fun x hx => ?_)
    (fun x hx => ?_)
  · rw [sub_apply, sub_nonneg]
    exact hanti x hx (Nat.le_succ n)
  · simp only [sub_apply]
    exact sub_le_sub_left (hle (n + 1) x hx) _

omit [PosSMulMono ℝ E] in
private theorem exists_small_dual_tail_of_orderContinuousSequence [CompleteSpace E]
    (hseq : HasSequentiallyOrderContinuousDualNorm E)
    {ι : Type*} [Preorder ι] [Nonempty ι] (f : ι → StrongDual ℝ E)
    (hpos : ∀ i, Monotone (f i)) (hanti : ∀ x, 0 ≤ x → Antitone (fun i => f i x))
    {ε : ℝ} (hε : 0 < ε) : ∃ i, ∀ j, i ≤ j → ‖f i - f j‖ < ε := by
  classical
  by_contra! h
  choose next hnext hlarge using h
  let i (n : ℕ) : ι := Nat.rec (Classical.choice ‹Nonempty ι›) (fun _ j => next j) n
  have hi : Monotone i := monotone_nat_of_le_succ (fun n => hnext (i n))
  have hlim := tendsto_sub_succ_norm_of_orderContinuousSequence hseq (f ∘ i)
    (fun n => hpos (i n)) (fun x hx => (hanti x hx).comp_monotone hi)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (hlarge (i n))) hn

omit [PosSMulMono ℝ E] in
/-- Sequential order continuity of the dual norm implies order continuity for decreasing nets.
The hypothesis on lower bounds expresses that zero is the infimum in the dual order. -/
theorem tendsto_norm_zero_of_dual_orderContinuousSequence [CompleteSpace E]
    (hseq : HasSequentiallyOrderContinuousDualNorm E)
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (f : ι → StrongDual ℝ E)
    (hpos : ∀ i, Monotone (f i)) (hanti : ∀ x, 0 ≤ x → Antitone (fun i => f i x))
    (hinf : ∀ g : StrongDual ℝ E, Monotone g → (∀ i x, 0 ≤ x → g x ≤ f i x) → g = 0) :
    Tendsto (fun i => ‖f i‖) atTop (𝓝 0) := by
  have hc : Cauchy (Filter.map f atTop) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨i, hi⟩ := exists_small_dual_tail_of_orderContinuousSequence hseq f hpos hanti
      (half_pos hε)
    refine ⟨f '' Ici i, mem_map.2 ((eventually_ge_atTop i).mono fun _ hj => ⟨_, hj, rfl⟩), ?_⟩
    rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩
    have hj' : dist (f j) (f i) < ε / 2 := by rw [dist_comm, dist_eq_norm]; exact hi j hj
    have hk' : dist (f i) (f k) < ε / 2 := by rw [dist_eq_norm]; exact hi k hk
    exact (dist_triangle _ (f i) _).trans_lt (by linarith)
  obtain ⟨g, hg⟩ := CompleteSpace.complete hc
  have hEval (x : E) : Tendsto (fun i => f i x) atTop (𝓝 (g x)) :=
    ((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto g).comp hg
  have hgpos : Monotone g := (monotone_iff_map_nonneg g).2 fun x hx =>
    ge_of_tendsto' (hEval x) fun i => (monotone_iff_map_nonneg (f i)).1 (hpos i) x hx
  have hgle (i : ι) (x : E) (hx : 0 ≤ x) : g x ≤ f i x :=
    (hanti x hx).le_of_tendsto (hEval x) i
  have hlim : Tendsto f atTop (𝓝 g) := hg
  simpa [hinf g hgpos hgle] using hlim.norm


/-- Weak nullity of norm-bounded disjoint positive sequences implies order continuity of the
dual norm for decreasing nets. -/
theorem tendsto_norm_zero_of_disjointWeaklyNull [CompleteSpace E]
    (hW : ∀ (u : ℕ → E), (∀ n, 0 ≤ u n) → (∀ n, ‖u n‖ ≤ 1) →
      Pairwise (fun i j ↦ u i ⊓ u j = 0) →
      ∀ φ : StrongDual ℝ E, Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0))
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (f : ι → StrongDual ℝ E)
    (hpos : ∀ i, Monotone (f i)) (hanti : ∀ x, 0 ≤ x → Antitone (fun i => f i x))
    (hinf : ∀ g : StrongDual ℝ E, Monotone g → (∀ i x, 0 ≤ x → g x ≤ f i x) → g = 0) :
    Tendsto (fun i => ‖f i‖) atTop (𝓝 0) :=
  tendsto_norm_zero_of_dual_orderContinuousSequence
    (hasSequentiallyOrderContinuousDualNorm_of_disjointWeaklyNull hW) f hpos hanti hinf

end TauCeti
