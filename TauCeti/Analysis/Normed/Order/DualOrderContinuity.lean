/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Normed.Order.Lattice.Basic
import TauCeti.Algebra.Order.Module.Disjoint
import TauCeti.Analysis.Normed.Order.PositiveDual
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Order.PointwiseLimit
import TauCeti.Topology.Order.Squeeze
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Order continuity of the dual norm

A Banach lattice has an order continuous dual norm if and only if its norm-bounded pairwise
disjoint sequences are weakly null. Order continuity of the dual norm can be tested on decreasing
sequences of positive functionals that tend to zero pointwise on the positive cone, or on
decreasing nets of positive functionals with infimum zero. Weak nullity can be tested on positive
sequences in the unit ball. Completeness is used only to deduce order continuity from weak nullity,
where it provides the sum of a norm-summable sequence in the domain.

Conversely, let the dual norm be order continuous along sequences, let `f` be a positive functional
and let `u` be a disjoint positive sequence. Cutting `f` down to the disjoint complements of
`u 0`, `u 1`, … in turn gives a decreasing sequence of positive functionals. Its successive
differences tend to zero in norm, and the `n`-th difference agrees with `f` at `u n`.

## Main results

* `TauCeti.hasSequentiallyOrderContinuousDualNorm_iff_hasOrderContinuousDualNorm`: sequences
  suffice to test order continuity of the dual norm.
* `TauCeti.hasSequentiallyOrderContinuousDualNorm_iff_hasWeaklyNullBoundedDisjointPositiveSequences`
  and `TauCeti.hasOrderContinuousDualNorm_iff_hasWeaklyNullBoundedDisjointPositiveSequences`:
  in a Banach lattice, order continuity of the dual norm is equivalent to weak nullity of
  disjoint positive sequences in the unit ball.
* `TauCeti.HasWeaklyNullBoundedDisjointPositiveSequences.tendsto_toWeakSpace_zero`: weak nullity
  for positive sequences in the unit ball implies weak nullity of every norm-bounded disjoint
  sequence.
* `TauCeti.hasOrderContinuousDualNorm_iff_tendsto_toWeakSpace_zero_of_disjoint`: the equivalent
  criterion using all norm-bounded disjoint sequences in a Banach lattice.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Theorem 2.7.
  <https://resolver.tudelft.nl/uuid:fbb37593-56dd-46ce-af07-92689af74d77>
* P. Meyer-Nieberg, *Banach Lattices*, Springer, 1991, Theorem 2.4.14.
* P. van den Bosch, the corresponding Apache-2.0 Lean formalization.
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Lattice/Theorem27.lean>
-/

public section

open Filter Topology Finset Set

namespace TauCeti

universe v

variable (E : Type*) [NormedAddCommGroup E] [Lattice E] [NormedSpace ℝ E]

/-- Every decreasing weak-star null sequence of positive functionals is norm null.
The order on functionals is tested on nonnegative elements of the domain. -/
abbrev HasSequentiallyOrderContinuousDualNorm : Prop :=
  ∀ f : ℕ → StrongDual ℝ E, (∀ n, Monotone (f n)) →
    (∀ n x, 0 ≤ x → f (n + 1) x ≤ f n x) →
    (∀ x, 0 ≤ x → Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
    Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 0)

/-- Every decreasing net of positive functionals with infimum zero is norm null.
The dual order and the infimum are expressed by evaluations on nonnegative vectors. -/
abbrev HasOrderContinuousDualNorm : Prop :=
  ∀ {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (f : ι → StrongDual ℝ E),
    (∀ i, Monotone (f i)) → (∀ x, 0 ≤ x → Antitone (fun i => f i x)) →
    (∀ g : StrongDual ℝ E, Monotone g → (∀ i x, 0 ≤ x → g x ≤ f i x) → g = 0) →
    Tendsto (fun i => ‖f i‖) atTop (𝓝 0)

/-- Every pairwise-disjoint positive sequence from the unit ball is weakly null. -/
abbrev HasWeaklyNullBoundedDisjointPositiveSequences : Prop :=
  ∀ (u : ℕ → E), (∀ n, 0 ≤ u n) → (∀ n, ‖u n‖ ≤ 1) →
    Pairwise (fun i j ↦ u i ⊓ u j = 0) →
    ∀ φ : StrongDual ℝ E, Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0)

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

omit [HasSolidNorm E] in
private theorem disjoint_truncations (x : ℕ → E) (hx0 : ∀ k, 0 ≤ x k)
    {w : E} (hw0 : 0 ≤ w) (hwx : ∀ j, (1 / 2 : ℝ) ^ j • x j ≤ w)
    {i j : ℕ} (hij : i < j) : truncation x w i ⊓ truncation x w j = 0 := by
  have hb : truncation x w j ≤ (x j - (4 : ℝ) ^ j • x i)⁺ := by
    simpa only [smul_zero, sub_zero] using truncation_le x w j
      (single_le_sum (fun l _ ↦ hx0 l) (mem_range.2 hij)) hw0
  have ha : truncation x w i ≤ (x i - ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) • x j)⁺ := by
    simpa only [smul_zero, sub_zero, smul_smul] using
      truncation_le x w i (sum_nonneg fun l _ ↦ hx0 l) (hwx j)
  have hcd : 1 ≤ (4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) := by
    have h1 : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hij.le
    have h2 : (4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) = 1 := by
      rw [← mul_pow, ← mul_pow]; norm_num
    calc (1 : ℝ) = (4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) := h2.symm
      _ ≤ _ := by gcongr
  have hz := posPart_sub_smul_inf_posPart_sub_smul_eq_zero (a := x i) (hx0 j) (by positivity) hcd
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
      truncation_le x w k (sum_nonneg fun l _ ↦ hx0 l) hw0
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
theorem hasSequentiallyOrderContinuousDualNorm_of_hasWeaklyNullBoundedDisjointPositiveSequences
    [CompleteSpace E]
    (hW : HasWeaklyNullBoundedDisjointPositiveSequences E) :
    HasSequentiallyOrderContinuousDualNorm E := by
  intro f hpos hdec hlim
  have hlimall (x : E) : Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
    simpa only [sub_zero] using tendsto_apply_of_tendsto_apply_nonneg
      f (fun _ => 0) hlim x
  have hanti : Antitone fun n => ‖f n‖ := antitone_nat_of_succ_le fun n =>
    (f (n + 1)).opNorm_le_opNorm_of_monotone_of_le_of_nonneg (hpos (n + 1)) (hdec n)
  have hdom : ∀ {N M : ℕ}, N ≤ M → ∀ x, 0 ≤ x → f M x ≤ f N x := by
    intro N M hNM x hx
    exact (antitone_nat_of_succ_le (f := fun n ↦ f n x) fun n ↦ hdec n x hx) hNM
  by_contra hcon
  obtain ⟨c, hc, hfreq⟩ := Filter.exists_gt_frequently_le_of_not_tendsto
    (.of_forall fun _ ↦ norm_nonneg _) hcon
  let ε := c / 2
  have hε : 0 < ε := half_pos hc
  have hεle (n : ℕ) : ε < ‖f n‖ := by
    obtain ⟨m, hm, hnm⟩ := (hfreq.and_eventually (eventually_ge_atTop n)).exists
    exact (half_lt_self hc).trans_le (hm.trans (hanti hnm))
  have hX (n : ℕ) := (f n).exists_nonneg_lt_apply_of_lt_opNorm_of_monotone
    (hpos n) (hεle n)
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
    simp only [map_sub, map_smul, smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (hdom (Nat.zero_le (N k)) w hw0)
      (by positivity : (0 : ℝ) ≤ (1 / 2) ^ k)
    linarith
  have h3 := hdom (Nat.zero_le (N k)) (y k) (hy0 k)
  have h4 := hXf (N k)
  have h5 := hsmall k
  linarith only [hk1, hk2, hlow, h3, h4, h5]

omit [PosSMulMono ℝ E] in
private theorem tendsto_sub_succ_norm_of_hasSequentiallyOrderContinuousDualNorm
    (hseq : HasSequentiallyOrderContinuousDualNorm E) (f : ℕ → StrongDual ℝ E)
    (hpos : ∀ n, Monotone (f n)) (hanti : ∀ x, 0 ≤ x → Antitone (fun n => f n x)) :
    Tendsto (fun n => ‖f n - f (n + 1)‖) atTop (𝓝 0) := by
  let a (x : E) := ⨅ n, f n x
  have ha (x : E) (hx : 0 ≤ x) : Tendsto (fun n => f n x) atTop (𝓝 (a x)) :=
    tendsto_atTop_ciInf (hanti x hx) ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact (monotone_iff_map_nonneg (f n)).1 (hpos n) x hx⟩
  let b (x : E) := a x⁺ - a x⁻
  have hb (x : E) : Tendsto (fun n => f n x) atTop (𝓝 (b x)) :=
    tendsto_apply_of_tendsto_apply_nonneg f a ha x
  let q : E →ₗ[ℝ] ℝ := linearMapOfTendsto b (fun n => (f n).toLinearMap) (tendsto_pi_nhds.2 hb)
  have hq (x : E) : Tendsto (fun n => f n x) atTop (𝓝 (q x)) := by
    simpa only [q, linearMapOfTendsto_apply] using hb x
  have hpq : Monotone q :=
    isClosed_monotone.mem_of_tendsto (tendsto_pi_nhds.2 hq) (.of_forall hpos)
  have hle (n : ℕ) (x : E) (hx : 0 ≤ x) : q x ≤ f n x :=
    (hanti x hx).le_of_tendsto (hq x) n
  have hbound := norm_apply_le_of_monotone_of_le_of_nonneg q hpq (hle 0)
  let g : StrongDual ℝ E := q.mkContinuous ‖f 0‖ hbound
  have hg (x : E) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    simpa only [g, LinearMap.mkContinuous_apply] using hq x
  have hnorm := hseq
    (fun n => f n - g) (fun n => (monotone_iff_map_nonneg _).2 fun x hx => by
      rw [sub_apply, sub_nonneg]
      exact hle n x hx) (fun n x hx => by
      simp only [sub_apply]
      exact sub_le_sub_right (hanti x hx (Nat.le_succ n)) _) (fun x _ => by
      simpa only [sub_apply, sub_self] using (hg x).sub (tendsto_const_nhds (x := g x)))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hnorm
  refine (f n - f (n + 1)).opNorm_le_opNorm_of_monotone_of_le_of_nonneg
    ((monotone_iff_map_nonneg _).2 fun x hx => ?_)
    (fun x hx => ?_)
  · rw [sub_apply, sub_nonneg]
    exact hanti x hx (Nat.le_succ n)
  · simp only [sub_apply]
    exact sub_le_sub_left (hle (n + 1) x hx) _

omit [PosSMulMono ℝ E] in
private theorem exists_small_dual_tail_of_hasSequentiallyOrderContinuousDualNorm
    (hseq : HasSequentiallyOrderContinuousDualNorm E)
    {ι : Type*} [Preorder ι] [Nonempty ι] (f : ι → StrongDual ℝ E)
    (hpos : ∀ i, Monotone (f i)) (hanti : ∀ x, 0 ≤ x → Antitone (fun i => f i x))
    {ε : ℝ} (hε : 0 < ε) : ∃ i, ∀ j, i ≤ j → ‖f i - f j‖ < ε := by
  classical
  by_contra! h
  choose next hnext hlarge using h
  let i (n : ℕ) : ι := Nat.rec (Classical.choice ‹Nonempty ι›) (fun _ j => next j) n
  have hi_succ (n : ℕ) : i (n + 1) = next (i n) := rfl
  have hi : Monotone i := monotone_nat_of_le_succ fun n => by
    rw [hi_succ]
    exact hnext (i n)
  have hlim := tendsto_sub_succ_norm_of_hasSequentiallyOrderContinuousDualNorm hseq (f ∘ i)
    (fun n => hpos (i n)) (fun x hx => (hanti x hx).comp_monotone hi)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (hlarge (i n))) hn

omit [PosSMulMono ℝ E] in
/-- Sequential order continuity of the dual norm implies order continuity for decreasing nets. -/
theorem hasOrderContinuousDualNorm_of_hasSequentiallyOrderContinuousDualNorm
    (hseq : HasSequentiallyOrderContinuousDualNorm E) : HasOrderContinuousDualNorm.{v} E := by
  intro ι _ _ _ f hpos hanti hinf
  have hc : Cauchy (Filter.map f atTop) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨i, hi⟩ :=
      exists_small_dual_tail_of_hasSequentiallyOrderContinuousDualNorm hseq f hpos hanti
        (half_pos hε)
    refine ⟨f '' Ici i, mem_map.2 ((eventually_ge_atTop i).mono fun _ hj => ⟨_, hj, rfl⟩), ?_⟩
    rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩
    have hj' : dist (f j) (f i) < ε / 2 := by rw [dist_comm, dist_eq_norm]; exact hi j hj
    have hk' : dist (f i) (f k) < ε / 2 := by rw [dist_eq_norm]; exact hi k hk
    exact (dist_triangle _ (f i) _).trans_lt (by linarith)
  obtain ⟨g, hg⟩ := CompleteSpace.complete hc
  have hEval (x : E) : Tendsto (fun i => f i x) atTop (𝓝 (g x)) :=
    ((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto g).comp hg
  have hgpos : Monotone g :=
    isClosed_monotone.mem_of_tendsto (tendsto_pi_nhds.2 hEval) (.of_forall hpos)
  have hgle (i : ι) (x : E) (hx : 0 ≤ x) : g x ≤ f i x :=
    (hanti x hx).le_of_tendsto (hEval x) i
  have hlim : Tendsto f atTop (𝓝 g) := hg
  simpa [hinf g hgpos hgle] using hlim.norm

omit [PosSMulMono ℝ E] in
/-- Order continuity of the dual norm along decreasing nets with infimum zero implies order
continuity along decreasing sequences tending to zero on nonnegative vectors. -/
theorem hasSequentiallyOrderContinuousDualNorm_of_hasOrderContinuousDualNorm
    (h : HasOrderContinuousDualNorm.{v} E) : HasSequentiallyOrderContinuousDualNorm E := by
  intro f hpos hdec hlim
  have hanti (x : E) (hx : 0 ≤ x) : Antitone fun n ↦ f n x :=
    antitone_nat_of_succ_le fun n ↦ hdec n x hx
  have hnull := h (fun i : ULift.{v} ℕ ↦ f i.down) (fun i ↦ hpos i.down)
    (fun x hx _ _ hij ↦ hanti x hx hij) fun g hg hgf ↦ norm_le_zero_iff.1 <|
      (g.opNorm_le_opNorm_of_monotone_of_le_of_nonneg (g := 0) hg fun x hx ↦
        ge_of_tendsto' (hlim x hx) fun n ↦ hgf ⟨n⟩ x hx).trans_eq norm_zero
  exact hnull.comp (ULift.orderIso.{v, 0} (α := ℕ)).symm.tendsto_atTop

omit [PosSMulMono ℝ E] in
/-- Order continuity of the dual norm along sequences is equivalent to order continuity along
nets. -/
theorem hasSequentiallyOrderContinuousDualNorm_iff_hasOrderContinuousDualNorm :
    HasSequentiallyOrderContinuousDualNorm E ↔ HasOrderContinuousDualNorm.{v} E :=
  ⟨hasOrderContinuousDualNorm_of_hasSequentiallyOrderContinuousDualNorm,
    hasSequentiallyOrderContinuousDualNorm_of_hasOrderContinuousDualNorm⟩

/-- Weak nullity of norm-bounded disjoint positive sequences implies order continuity of the
dual norm for decreasing nets. -/
theorem hasOrderContinuousDualNorm_of_hasWeaklyNullBoundedDisjointPositiveSequences
    [CompleteSpace E] (hW : HasWeaklyNullBoundedDisjointPositiveSequences E) :
    HasOrderContinuousDualNorm.{v} E :=
  hasOrderContinuousDualNorm_of_hasSequentiallyOrderContinuousDualNorm
    (hasSequentiallyOrderContinuousDualNorm_of_hasWeaklyNullBoundedDisjointPositiveSequences hW)

omit [PosSMulMono ℝ E] in
private theorem tendsto_apply_zero_of_hasSequentiallyOrderContinuousDualNorm
    (hseq : HasSequentiallyOrderContinuousDualNorm E) (f : E →P[ℝ] ℝ) {u : ℕ → E}
    (hu₀ : ∀ n, 0 ≤ u n) (hu₁ : ∀ n, ‖u n‖ ≤ 1) (hu : Pairwise fun i j ↦ u i ⊓ u j = 0) :
    Tendsto (fun n ↦ f (u n)) atTop (𝓝 0) := by
  -- `cut n g` lies below `g`, vanishes at `u n` and agrees with `g` on vectors disjoint from `u n`.
  choose cut hcut_le hcut_zero hcut_eq using fun (n : ℕ) (g : E →P[ℝ] ℝ) ↦
    g.exists_le_apply_eq_zero_and_forall_apply_eq (u n)
  let F (n : ℕ) : E →P[ℝ] ℝ := Nat.rec f cut n
  have hF_succ (n : ℕ) : F (n + 1) = cut n (F n) := rfl
  have hF (n k : ℕ) (hnk : n ≤ k) : F n (u k) = f (u k) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hF_succ, hcut_eq n _ _ (hu (by omega)), ih (by omega)]
  have hdiff := tendsto_sub_succ_norm_of_hasSequentiallyOrderContinuousDualNorm hseq
    (fun n ↦ (F n).toContinuousLinearMap) (fun n ↦ (F n).monotone)
    fun x hx ↦ antitone_nat_of_succ_le fun n ↦ hcut_le n (F n) x hx
  refine squeeze_zero (fun n ↦ f.map_nonneg (hu₀ n)) (fun n ↦ ?_) hdiff
  calc f (u n) = ((F n).toContinuousLinearMap - (F (n + 1)).toContinuousLinearMap) (u n) := by
        simp [hF_succ, hcut_zero, hF n n le_rfl]
    _ ≤ ‖(F n).toContinuousLinearMap - (F (n + 1)).toContinuousLinearMap‖ :=
        (Real.le_norm_self _).trans (ContinuousLinearMap.unit_le_opNorm _ _ (hu₁ n))

omit [PosSMulMono ℝ E] in
/-- If the dual norm is order continuous along sequences, then every pairwise disjoint sequence of
nonnegative vectors in the unit ball is weakly null. -/
theorem hasWeaklyNullBoundedDisjointPositiveSequences_of_hasSequentiallyOrderContinuousDualNorm
    (hseq : HasSequentiallyOrderContinuousDualNorm E) :
    HasWeaklyNullBoundedDisjointPositiveSequences E := by
  intro u hu₀ hu₁ hu φ
  obtain ⟨g, h, rfl⟩ := StrongDual.exists_eq_sub_positive φ
  simpa using
    (tendsto_apply_zero_of_hasSequentiallyOrderContinuousDualNorm hseq g hu₀ hu₁ hu).sub
      (tendsto_apply_zero_of_hasSequentiallyOrderContinuousDualNorm hseq h hu₀ hu₁ hu)

/-- The dual norm of a Banach lattice is order continuous along sequences if and only if every
pairwise disjoint sequence of nonnegative vectors in the unit ball is weakly null. -/
theorem hasSequentiallyOrderContinuousDualNorm_iff_hasWeaklyNullBoundedDisjointPositiveSequences
    [CompleteSpace E] :
    HasSequentiallyOrderContinuousDualNorm E ↔ HasWeaklyNullBoundedDisjointPositiveSequences E :=
  ⟨hasWeaklyNullBoundedDisjointPositiveSequences_of_hasSequentiallyOrderContinuousDualNorm,
    hasSequentiallyOrderContinuousDualNorm_of_hasWeaklyNullBoundedDisjointPositiveSequences⟩

/-- The dual norm of a Banach lattice is order continuous along nets if and only if every pairwise
disjoint sequence of nonnegative vectors in the unit ball is weakly null. -/
theorem hasOrderContinuousDualNorm_iff_hasWeaklyNullBoundedDisjointPositiveSequences
    [CompleteSpace E] :
    HasOrderContinuousDualNorm.{v} E ↔ HasWeaklyNullBoundedDisjointPositiveSequences E :=
  hasSequentiallyOrderContinuousDualNorm_iff_hasOrderContinuousDualNorm.symm.trans
    hasSequentiallyOrderContinuousDualNorm_iff_hasWeaklyNullBoundedDisjointPositiveSequences

/-- If disjoint positive sequences in the unit ball are weakly null, then so is every norm-bounded
sequence whose terms are pairwise disjoint in absolute value. -/
theorem HasWeaklyNullBoundedDisjointPositiveSequences.tendsto_toWeakSpace_zero
    (hW : HasWeaklyNullBoundedDisjointPositiveSequences E) {u : ℕ → E}
    (hu : Bornology.IsBounded (range u)) (hdis : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := hu.exists_pos_norm_le
  -- A positive sequence dominated by `|u|` rescales to a disjoint sequence in the unit ball.
  have key (v : ℕ → E) (hv₀ : ∀ n, 0 ≤ v n) (hv : ∀ n, v n ≤ |u n|) (φ : StrongDual ℝ E) :
      Tendsto (fun n ↦ φ (v n)) atTop (𝓝 0) := by
    have hnorm (n : ℕ) : ‖C⁻¹ • v n‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hC.le, inv_mul_le_one₀ hC]
      exact ((norm_le_norm_of_le_of_nonneg (hv n) (hv₀ n)).trans_eq (norm_abs_eq_norm _)).trans
        (hbound _ (mem_range_self n))
    have hvdis : Pairwise fun i j ↦ C⁻¹ • v i ⊓ C⁻¹ • v j = 0 := fun i j hij ↦ by
      have h := (OrderIso.smulRight (β := E) (inv_pos.2 hC)).map_inf (v i) (v j)
      simp only [OrderIso.smulRight_apply] at h
      have hv0 : v i ⊓ v j = 0 := le_antisymm
        ((inf_le_inf (hv i) (hv j)).trans_eq (hdis hij)) (le_inf (hv₀ i) (hv₀ j))
      exact h.symm.trans (by rw [hv0, smul_zero])
    simpa [hC.ne'] using
      (hW _ (fun n ↦ smul_nonneg (by positivity) (hv₀ n)) hnorm hvdis φ).const_mul C
  rw [← map_zero (toWeakSpace ℝ E), tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro φ
  have hpos := key (fun n ↦ (u n)⁺) (fun n ↦ posPart_nonneg _)
    (fun n ↦ posPart_add_negPart (u n) ▸ le_add_of_nonneg_right (negPart_nonneg _)) φ
  have hneg := key (fun n ↦ (u n)⁻) (fun n ↦ negPart_nonneg _)
    (fun n ↦ posPart_add_negPart (u n) ▸ le_add_of_nonneg_left (posPart_nonneg _)) φ
  simpa only [← map_sub, posPart_sub_negPart, sub_zero, map_zero] using hpos.sub hneg

/-- Testing positive disjoint sequences in the unit ball suffices to characterize weak
nullity of all norm-bounded disjoint sequences. -/
theorem hasWeaklyNullBoundedDisjointPositiveSequences_iff_tendsto_toWeakSpace_zero :
    HasWeaklyNullBoundedDisjointPositiveSequences E ↔
      ∀ u : ℕ → E, Bornology.IsBounded (range u) → Pairwise (fun i j ↦ |u i| ⊓ |u j| = 0) →
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 0) := by
  refine ⟨fun h _ ↦ h.tendsto_toWeakSpace_zero, ?_⟩
  intro h u hu hn hd φ
  have hb : Bornology.IsBounded (range u) :=
    isBounded_iff_forall_norm_le.2 ⟨1, forall_mem_range.2 hn⟩
  have hw := h u hb fun i j hij ↦ by
    change |u i| ⊓ |u j| = 0
    rw [abs_of_nonneg (hu i), abs_of_nonneg (hu j)]
    exact hd hij
  rw [← map_zero (toWeakSpace ℝ E), tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw
  simpa only [map_zero] using hw φ

/-- A Banach lattice has order-continuous dual norm iff every norm-bounded disjoint
sequence is weakly null. -/
theorem hasOrderContinuousDualNorm_iff_tendsto_toWeakSpace_zero_of_disjoint [CompleteSpace E] :
    HasOrderContinuousDualNorm.{v} E ↔
      ∀ u : ℕ → E, Bornology.IsBounded (range u) → Pairwise (fun i j ↦ |u i| ⊓ |u j| = 0) →
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 0) :=
  hasOrderContinuousDualNorm_iff_hasWeaklyNullBoundedDisjointPositiveSequences.trans
    hasWeaklyNullBoundedDisjointPositiveSequences_iff_tendsto_toWeakSpace_zero

end TauCeti
