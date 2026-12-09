/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.State.AmenableTrace.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Nets and sequences of approximants for amenable traces

The definitions of amenable, quasidiagonal and uniform amenable traces ask for one completely
positive contraction `φ : A → M_k` for each finite set `F ⊆ A` and each `ε > 0`. This file gives
the asymptotic form of these definitions: a net `(φ_i)` of completely positive contractions
`φ_i : A → M_{k(i)}`, indexed along a nontrivial filter, that is asymptotically multiplicative
on all of `A`,

`‖φ_i(ab) - φ_i(a)φ_i(b)‖₂ → 0` (`‖φ_i(ab) - φ_i(a)φ_i(b)‖ → 0` for quasidiagonal traces),

and whose normalized traces converge to `τ`: pointwise, `tr_{k(i)}(φ_i(a)) → τ(a)`, for amenable
and quasidiagonal traces, and in the norm of the dual for uniform amenable traces. This is the
form consumed by asymptotic arguments, such as the generating-set criterion
`TauCeti.tendsto_normalizedTwoNorm_map_mul_sub_of_adjoin`.

For a separable `A` the net may be taken to be a sequence. Apply the definition to the first
`n + 1` terms of a dense sequence `(u_m)` with error `1 / (n + 1)`. The resulting maps are
contractions, so the functions `a ↦ tr(φ_n(a))` are `1`-Lipschitz and the defects
`(a, b) ↦ ‖φ_n(ab) - φ_n(a)φ_n(b)‖₂` share a local modulus of continuity. They form
equicontinuous families, and convergence on the dense set `{u_m}` (or `{(u_p, u_q)}`) extends to
all of `A`.

## Main results

* `PositiveContinuousLinearMap.isAmenableTrace_iff_exists_tendsto`,
  `PositiveContinuousLinearMap.isQuasidiagonalTrace_iff_exists_tendsto` and
  `PositiveContinuousLinearMap.isUniformAmenableTrace_iff_exists_tendsto`: the net forms, with
  the index type of the net in the universe of `A`.
* `PositiveContinuousLinearMap.isAmenableTrace_of_tendsto` and its siblings: the converse
  directions, for a net along any nontrivial filter on an index type in any universe.
* `PositiveContinuousLinearMap.isAmenableTrace_iff_exists_seq_tendsto`,
  `PositiveContinuousLinearMap.isQuasidiagonalTrace_iff_exists_seq_tendsto` and
  `PositiveContinuousLinearMap.isUniformAmenableTrace_iff_exists_seq_tendsto`: for a separable
  C⋆-algebra, the sequence forms.

## References

* N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*,
  Mem. Amer. Math. Soc. 184 (2006), no. 865; arXiv:math/0304009v2, Theorem 3.1.6 (2).
* N. P. Brown, N. Ozawa, *C⋆-algebras and finite-dimensional approximations*, Graduate Studies
  in Mathematics 88, American Mathematical Society, 2008, Chapter 6.
-/

public section

open Filter Set Topology
open TauCeti (ApproxBy)
open scoped CStarAlgebra ComplexOrder

namespace PositiveContinuousLinearMap

open CStarMatrix

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {τ : A →P[ℂ] ℂ}

section Generic

/-! ### Approximation on finite sets versus asymptotic approximation

The three definitions share the shape `∀ F ε, 0 < ε → ApproxBy d R F ε`, for a defect measure `d`
(the normalized 2-norm or the operator norm) and a recovery clause `R`. The lemmas of this section
are stated for that shape. -/

variable {d : ∀ k : ℕ, CStarMatrix (Fin k) (Fin k) ℂ → ℝ}
  {R : Finset A → ℝ → ∀ k : ℕ, (A →CP CStarMatrix (Fin k) (Fin k) ℂ) → Prop}

/-- Approximants for the pairs `(F, 1 / (n + 1))`, indexed by `Finset A × ℕ` with the product
order, form a net along which every requested pair `(F, ε)` is eventually met. -/
private theorem exists_eventually_of_forall_approxBy
    (hR : ∀ ⦃F F' : Finset A⦄ ⦃ε ε' : ℝ⦄ ⦃k : ℕ⦄ ⦃φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ⦄,
      F ⊆ F' → ε' ≤ ε → R F' ε' k φ → R F ε k φ)
    (h : ∀ (F : Finset A) (ε : ℝ), 0 < ε → ApproxBy d R F ε) :
    ∃ (k : Finset A × ℕ → ℕ) (φ : ∀ i, A →CP CStarMatrix (Fin (k i)) (Fin (k i)) ℂ),
      (∀ i a, ‖φ i a‖ ≤ ‖a‖) ∧ ∀ (F : Finset A) (ε : ℝ), 0 < ε → ∀ᶠ i in atTop,
        (∀ a ∈ F, ∀ b ∈ F, d (k i) (φ i (a * b) - φ i a * φ i b) < ε) ∧ R F ε (k i) (φ i) := by
  choose k φ hφ hmul hrec using fun i : Finset A × ℕ =>
    TauCeti.approxBy_iff.1 (h i.1 (1 / ((i.2 : ℝ) + 1)) Nat.one_div_pos_of_nat)
  refine ⟨k, φ, hφ, fun F ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (F, N)] with i hi
  obtain ⟨hF, hn⟩ := Prod.mk_le_mk.1 hi
  have hεn : 1 / ((i.2 : ℝ) + 1) ≤ ε :=
    (Nat.one_div_le_one_div hn).trans hN.le
  exact ⟨fun a ha b hb => (hmul i a (hF ha) b (hF hb)).trans_le hεn, hR hF hεn (hrec i)⟩

/-- A net of contractions along a nontrivial filter that eventually meets every pair `(F, ε)`
supplies an approximant for every such pair. -/
private theorem forall_approxBy_of_eventually {ι : Type*} {l : Filter ι} [l.NeBot] {k : ι → ℕ}
    {φ : ∀ i, A →CP CStarMatrix (Fin (k i)) (Fin (k i)) ℂ} (hφ : ∀ i a, ‖φ i a‖ ≤ ‖a‖)
    (h : ∀ (F : Finset A) (ε : ℝ), 0 < ε → ∀ᶠ i in l,
      (∀ a ∈ F, ∀ b ∈ F, d (k i) (φ i (a * b) - φ i a * φ i b) < ε) ∧ R F ε (k i) (φ i))
    (F : Finset A) (ε : ℝ) (hε : 0 < ε) : ApproxBy d R F ε := by
  obtain ⟨i, hi⟩ := (h F ε hε).exists
  exact TauCeti.approxBy_iff.2 ⟨k i, φ i, hφ i, hi⟩

/-- For a nonnegative defect measure, being eventually below every `ε > 0` on every finite set
of pairs is convergence of the defect to `0` at every pair. -/
private theorem forall_eventually_defect_lt_iff (hd : ∀ k x, 0 ≤ d k x) {ι : Type*}
    {l : Filter ι} {k : ι → ℕ} {φ : ∀ i, A →CP CStarMatrix (Fin (k i)) (Fin (k i)) ℂ} :
    (∀ (F : Finset A) (ε : ℝ), 0 < ε → ∀ᶠ i in l,
      ∀ a ∈ F, ∀ b ∈ F, d (k i) (φ i (a * b) - φ i a * φ i b) < ε) ↔
      ∀ a b, Tendsto (fun i => d (k i) (φ i (a * b) - φ i a * φ i b)) l (𝓝 0) := by
  classical
  refine ⟨fun h a b => tendsto_order.2 ⟨fun c hc => .of_forall fun i => hc.trans_le (hd _ _),
    fun ε hε => ?_⟩, fun h F ε hε => ?_⟩
  · filter_upwards [h {a, b} ε hε] with i hi
    exact hi a (by simp) b (by simp)
  · simp only [eventually_all_finset]
    exact fun a _ b _ => (tendsto_order.1 (h a b)).2 ε hε

/-- If the defects of a net of contractions tend to `0` at the pairs of a dense subset of
`A × A`, they tend to `0` at every pair. The defects at `(a, b)` and at `(a₀, b₀)` differ by at
most `2 (‖a₀‖ ‖b - b₀‖ + ‖a - a₀‖ ‖b‖)`, so they form an equicontinuous family. -/
private theorem tendsto_defect_of_dense (hd : ∀ k, LipschitzWith 1 (d k)) {ι : Type*}
    {l : Filter ι} {k : ι → ℕ} {φ : ∀ i, A →CP CStarMatrix (Fin (k i)) (Fin (k i)) ℂ}
    (hφ : ∀ i a, ‖φ i a‖ ≤ ‖a‖) {s : Set (A × A)} (hs : Dense s)
    (h : ∀ p ∈ s, Tendsto (fun i => d (k i) (φ i (p.1 * p.2) - φ i p.1 * φ i p.2)) l (𝓝 0))
    (a b : A) : Tendsto (fun i => d (k i) (φ i (a * b) - φ i a * φ i b)) l (𝓝 0) := by
  let G : ι → A × A → ℝ := fun i p => d (k i) (φ i (p.1 * p.2) - φ i p.1 * φ i p.2)
  have hG : Equicontinuous G := by
    intro p₀
    refine Metric.equicontinuousAt_of_continuity_modulus
      (fun p => 2 * (‖p₀.1‖ * ‖p.2 - p₀.2‖ + ‖p.1 - p₀.1‖ * ‖p.2‖)) ?_ G
      (.of_forall fun p i => ?_)
    · have hc : Continuous fun p : A × A => 2 * (‖p₀.1‖ * ‖p.2 - p₀.2‖ + ‖p.1 - p₀.1‖ * ‖p.2‖) := by
        fun_prop
      simpa using hc.tendsto p₀
    obtain ⟨a₀, b₀⟩ := p₀
    obtain ⟨a, b⟩ := p
    have hmul : ‖a * b - a₀ * b₀‖ ≤ ‖a₀‖ * ‖b - b₀‖ + ‖a - a₀‖ * ‖b‖ := by
      rw [show a * b - a₀ * b₀ = a₀ * (b - b₀) + (a - a₀) * b by
        simp only [mul_sub, sub_mul]; abel]
      exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have hmap : ‖φ i a * φ i b - φ i a₀ * φ i b₀‖ ≤ ‖a₀‖ * ‖b - b₀‖ + ‖a - a₀‖ * ‖b‖ := by
      rw [show φ i a * φ i b - φ i a₀ * φ i b₀ = φ i a₀ * φ i (b - b₀) + φ i (a - a₀) * φ i b by
        simp only [map_sub, mul_sub, sub_mul]; abel]
      refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
        ((norm_mul_le _ _).trans ?_))
      · exact mul_le_mul (hφ i a₀) (hφ i _) (norm_nonneg _) (norm_nonneg _)
      · exact mul_le_mul (hφ i _) (hφ i b) (norm_nonneg _) (norm_nonneg _)
    calc dist (G i (a₀, b₀)) (G i (a, b))
        ≤ ‖(φ i (a₀ * b₀) - φ i a₀ * φ i b₀) - (φ i (a * b) - φ i a * φ i b)‖ := by
          simpa [G, dist_eq_norm] using (hd (k i)).dist_le_mul
            (φ i (a₀ * b₀) - φ i a₀ * φ i b₀) (φ i (a * b) - φ i a * φ i b)
      _ = ‖φ i (a * b - a₀ * b₀) - (φ i a * φ i b - φ i a₀ * φ i b₀)‖ := by
          rw [← norm_neg, map_sub]; congr 1; abel
      _ ≤ ‖a * b - a₀ * b₀‖ + ‖φ i a * φ i b - φ i a₀ * φ i b₀‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (hφ i _) _)
      _ ≤ 2 * (‖a₀‖ * ‖b - b₀‖ + ‖a - a₀‖ * ‖b‖) := by linarith
  have hcl : closure s ⊆ {p | Tendsto (G · p) l (𝓝 0)} :=
    closure_minimal h (hG.isClosed_setOfPred_tendsto continuous_const)
  exact hcl (hs.closure_eq ▸ mem_univ (a, b))

/-- For a separable `A`, approximants for the pairs `(F_n, 1 / (n + 1))`, where `F_n` holds the
first `n + 1` terms of a dense sequence, form a sequence of contractions whose defects tend to `0`
at every pair. -/
private theorem exists_seq_of_forall_approxBy [DecidableEq A] [TopologicalSpace.SeparableSpace A]
    (hd0 : ∀ k x, 0 ≤ d k x) (hd : ∀ k, LipschitzWith 1 (d k))
    (h : ∀ (F : Finset A) (ε : ℝ), 0 < ε → ApproxBy d R F ε) :
    ∃ (u : ℕ → A) (k : ℕ → ℕ) (φ : ∀ n, A →CP CStarMatrix (Fin (k n)) (Fin (k n)) ℂ),
      DenseRange u ∧ (∀ n a, ‖φ n a‖ ≤ ‖a‖) ∧
      (∀ a b, Tendsto (fun n => d (k n) (φ n (a * b) - φ n a * φ n b)) atTop (𝓝 0)) ∧
      ∀ n, R ((Finset.range (n + 1)).image u) (1 / ((n : ℝ) + 1)) (k n) (φ n) := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq A
  choose k φ hφ hmul hrec using fun n : ℕ =>
    TauCeti.approxBy_iff.1 (h ((Finset.range (n + 1)).image u) (1 / ((n : ℝ) + 1))
      Nat.one_div_pos_of_nat)
  refine ⟨u, k, φ, hu, hφ, tendsto_defect_of_dense hd hφ (hu.prodMap hu) ?_, hrec⟩
  rintro _ ⟨⟨p, q⟩, rfl⟩
  refine squeeze_zero' (.of_forall fun n => hd0 _ _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop (max p q)] with n hn
  have hmem : ∀ m ≤ n, u m ∈ (Finset.range (n + 1)).image u := fun m hm =>
    Finset.mem_image_of_mem u (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  exact (hmul n (u p) (hmem p (le_of_max_le_left hn)) (u q)
    (hmem q (le_of_max_le_right hn))).le

end Generic

section Recovery

/-- Trace recovery on every finite set, eventually along a filter and at every error, is
pointwise convergence of the normalized traces. -/
private theorem forall_eventually_recoverOn_iff {ι : Type*} {l : Filter ι} {k : ι → ℕ}
    {φ : ∀ i, A →CP CStarMatrix (Fin (k i)) (Fin (k i)) ℂ} :
    (∀ (F : Finset A) (ε : ℝ), 0 < ε → ∀ᶠ i in l, τ.RecoverOn F ε (k i) (φ i)) ↔
      ∀ a, Tendsto (fun i => normalizedTrace (φ i a)) l (𝓝 (τ a)) := by
  classical
  simp only [recoverOn_iff, Metric.tendsto_nhds, dist_eq_norm]
  refine ⟨fun h a ε hε => ?_, fun h F ε hε => (eventually_all_finset F).2 fun a _ => h a ε hε⟩
  filter_upwards [h {a} ε hε] with i hi using hi a (Finset.mem_singleton_self a)

/-- Trace recovery on the first `n + 1` terms of a dense sequence with error `1 / (n + 1)` gives
pointwise convergence of the normalized traces on all of `A`: the functions `a ↦ tr(φ_n(a))` are
`1`-Lipschitz, hence equicontinuous. -/
private theorem tendsto_normalizedTrace_of_recoverOn [DecidableEq A] {u : ℕ → A}
    (hu : DenseRange u) {k : ℕ → ℕ} {φ : ∀ n, A →CP CStarMatrix (Fin (k n)) (Fin (k n)) ℂ}
    (hφ : ∀ n a, ‖φ n a‖ ≤ ‖a‖)
    (hrec : ∀ n, τ.RecoverOn ((Finset.range (n + 1)).image u) (1 / ((n : ℝ) + 1)) (k n) (φ n))
    (a : A) : Tendsto (fun n => normalizedTrace (φ n a)) atTop (𝓝 (τ a)) := by
  have hL : ∀ n, LipschitzWith 1 fun a => normalizedTrace (φ n a) := fun n =>
    LipschitzWith.of_dist_le_mul fun a b => by
      simpa [dist_eq_norm, ← map_sub] using (norm_normalizedTrace_le_norm _).trans (hφ n (a - b))
  have hcl : closure (range u) ⊆ {a | Tendsto (fun n => normalizedTrace (φ n a)) atTop (𝓝 (τ a))} :=
    closure_minimal ?_ ((LipschitzWith.uniformEquicontinuous _ 1 hL).equicontinuous
      |>.isClosed_setOfPred_tendsto (map_continuous τ))
  · exact hcl (hu.closure_eq ▸ mem_univ a)
  rintro _ ⟨m, rfl⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (recoverOn_iff.1 (hrec n) (u m)
    (Finset.mem_image_of_mem u (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))).le

end Recovery

section Amenable

/-- **Amenable traces from nets.** If a net of completely positive contractions
`φ_i : A → M_{k(i)}` along a nontrivial filter satisfies `‖φ_i(ab) - φ_i(a)φ_i(b)‖₂ → 0` and
`tr_{k(i)}(φ_i(a)) → τ(a)` for all `a, b ∈ A`, then `τ` is amenable. -/
theorem isAmenableTrace_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {k : ι → ℕ}
    {φ : ∀ i, A →CP CStarMatrix (Fin (k i)) (Fin (k i)) ℂ} (hφ : ∀ i a, ‖φ i a‖ ≤ ‖a‖)
    (hmul : ∀ a b, Tendsto (fun i => normalizedTwoNorm (φ i (a * b) - φ i a * φ i b)) l (𝓝 0))
    (htr : ∀ a, Tendsto (fun i => normalizedTrace (φ i a)) l (𝓝 (τ a))) :
    τ.IsAmenableTrace :=
  isAmenableTrace_iff_approxBy.2 <| forall_approxBy_of_eventually hφ fun F ε hε =>
    ((forall_eventually_defect_lt_iff fun _ => normalizedTwoNorm_nonneg).2 hmul F ε hε).and
      (forall_eventually_recoverOn_iff.2 htr F ε hε)

/-- **Amenable traces as limits of nets.** `τ` is amenable exactly when some net of completely
positive contractions `φ_i : A → M_{k(i)}` along a nontrivial filter satisfies
`‖φ_i(ab) - φ_i(a)φ_i(b)‖₂ → 0` and `tr_{k(i)}(φ_i(a)) → τ(a)` for all `a, b ∈ A`. -/
theorem isAmenableTrace_iff_exists_tendsto : τ.IsAmenableTrace ↔
    ∃ (ι : Type u) (l : Filter ι), l.NeBot ∧ ∃ (k : ι → ℕ)
      (φ : ∀ i, A →CP CStarMatrix (Fin (k i)) (Fin (k i)) ℂ), (∀ i a, ‖φ i a‖ ≤ ‖a‖) ∧
      (∀ a b, Tendsto (fun i => normalizedTwoNorm (φ i (a * b) - φ i a * φ i b)) l (𝓝 0)) ∧
      ∀ a, Tendsto (fun i => normalizedTrace (φ i a)) l (𝓝 (τ a)) := by
  refine ⟨fun h => ?_,
    fun ⟨ι, l, hl, k, φ, hφ, hmul, htr⟩ => isAmenableTrace_of_tendsto hφ hmul htr⟩
  classical
  obtain ⟨k, φ, hφ, hev⟩ := exists_eventually_of_forall_approxBy
    (fun _ _ _ _ _ _ hF hε h => h.mono hF hε) (isAmenableTrace_iff_approxBy.1 h)
  exact ⟨Finset A × ℕ, atTop, inferInstance, k, φ, hφ,
    (forall_eventually_defect_lt_iff fun _ => normalizedTwoNorm_nonneg).1 fun F ε hε =>
      (hev F ε hε).mono fun _ h => h.1,
    forall_eventually_recoverOn_iff.1 fun F ε hε => (hev F ε hε).mono fun _ h => h.2⟩

/-- **Amenable traces of separable algebras as limits of sequences.** If `A` is separable, `τ` is
amenable exactly when some sequence of completely positive contractions `φ_n : A → M_{k(n)}`
satisfies `‖φ_n(ab) - φ_n(a)φ_n(b)‖₂ → 0` and `tr_{k(n)}(φ_n(a)) → τ(a)` for all `a, b ∈ A`. -/
theorem isAmenableTrace_iff_exists_seq_tendsto [TopologicalSpace.SeparableSpace A] :
    τ.IsAmenableTrace ↔ ∃ (k : ℕ → ℕ) (φ : ∀ n, A →CP CStarMatrix (Fin (k n)) (Fin (k n)) ℂ),
      (∀ n a, ‖φ n a‖ ≤ ‖a‖) ∧
      (∀ a b, Tendsto (fun n => normalizedTwoNorm (φ n (a * b) - φ n a * φ n b)) atTop (𝓝 0)) ∧
      ∀ a, Tendsto (fun n => normalizedTrace (φ n a)) atTop (𝓝 (τ a)) := by
  refine ⟨fun h => ?_, fun ⟨k, φ, hφ, hmul, htr⟩ => isAmenableTrace_of_tendsto hφ hmul htr⟩
  classical
  obtain ⟨u, k, φ, hu, hφ, hmul, hrec⟩ := exists_seq_of_forall_approxBy
    (fun _ _ => normalizedTwoNorm_nonneg _) (fun _ => lipschitzWith_normalizedTwoNorm)
    (isAmenableTrace_iff_approxBy.1 h)
  exact ⟨k, φ, hφ, hmul, tendsto_normalizedTrace_of_recoverOn hu hφ hrec⟩

end Amenable

section Quasidiagonal

/-- **Quasidiagonal traces from nets.** If a net of completely positive contractions
`φ_i : A → M_{k(i)}` along a nontrivial filter satisfies `‖φ_i(ab) - φ_i(a)φ_i(b)‖ → 0` in the
operator norm and `tr_{k(i)}(φ_i(a)) → τ(a)` for all `a, b ∈ A`, then `τ` is quasidiagonal. -/
theorem isQuasidiagonalTrace_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {k : ι → ℕ}
    {φ : ∀ i, A →CP CStarMatrix (Fin (k i)) (Fin (k i)) ℂ} (hφ : ∀ i a, ‖φ i a‖ ≤ ‖a‖)
    (hmul : ∀ a b, Tendsto (fun i => ‖φ i (a * b) - φ i a * φ i b‖) l (𝓝 0))
    (htr : ∀ a, Tendsto (fun i => normalizedTrace (φ i a)) l (𝓝 (τ a))) :
    τ.IsQuasidiagonalTrace :=
  isQuasidiagonalTrace_iff_approxBy.2 <| forall_approxBy_of_eventually hφ fun F ε hε =>
    ((forall_eventually_defect_lt_iff fun _ => norm_nonneg).2 hmul F ε hε).and
      (forall_eventually_recoverOn_iff.2 htr F ε hε)

/-- **Quasidiagonal traces as limits of nets.** `τ` is quasidiagonal exactly when some net of
completely positive contractions `φ_i : A → M_{k(i)}` along a nontrivial filter satisfies
`‖φ_i(ab) - φ_i(a)φ_i(b)‖ → 0` in the operator norm and `tr_{k(i)}(φ_i(a)) → τ(a)` for all
`a, b ∈ A`. -/
theorem isQuasidiagonalTrace_iff_exists_tendsto : τ.IsQuasidiagonalTrace ↔
    ∃ (ι : Type u) (l : Filter ι), l.NeBot ∧ ∃ (k : ι → ℕ)
      (φ : ∀ i, A →CP CStarMatrix (Fin (k i)) (Fin (k i)) ℂ), (∀ i a, ‖φ i a‖ ≤ ‖a‖) ∧
      (∀ a b, Tendsto (fun i => ‖φ i (a * b) - φ i a * φ i b‖) l (𝓝 0)) ∧
      ∀ a, Tendsto (fun i => normalizedTrace (φ i a)) l (𝓝 (τ a)) := by
  refine ⟨fun h => ?_,
    fun ⟨ι, l, hl, k, φ, hφ, hmul, htr⟩ => isQuasidiagonalTrace_of_tendsto hφ hmul htr⟩
  classical
  obtain ⟨k, φ, hφ, hev⟩ := exists_eventually_of_forall_approxBy
    (fun _ _ _ _ _ _ hF hε h => h.mono hF hε) (isQuasidiagonalTrace_iff_approxBy.1 h)
  exact ⟨Finset A × ℕ, atTop, inferInstance, k, φ, hφ,
    (forall_eventually_defect_lt_iff fun _ => norm_nonneg).1 fun F ε hε =>
      (hev F ε hε).mono fun _ h => h.1,
    forall_eventually_recoverOn_iff.1 fun F ε hε => (hev F ε hε).mono fun _ h => h.2⟩

/-- **Quasidiagonal traces of separable algebras as limits of sequences.** If `A` is separable,
`τ` is quasidiagonal exactly when some sequence of completely positive contractions
`φ_n : A → M_{k(n)}` satisfies `‖φ_n(ab) - φ_n(a)φ_n(b)‖ → 0` in the operator norm and
`tr_{k(n)}(φ_n(a)) → τ(a)` for all `a, b ∈ A`. -/
theorem isQuasidiagonalTrace_iff_exists_seq_tendsto [TopologicalSpace.SeparableSpace A] :
    τ.IsQuasidiagonalTrace ↔
      ∃ (k : ℕ → ℕ) (φ : ∀ n, A →CP CStarMatrix (Fin (k n)) (Fin (k n)) ℂ),
        (∀ n a, ‖φ n a‖ ≤ ‖a‖) ∧
        (∀ a b, Tendsto (fun n => ‖φ n (a * b) - φ n a * φ n b‖) atTop (𝓝 0)) ∧
        ∀ a, Tendsto (fun n => normalizedTrace (φ n a)) atTop (𝓝 (τ a)) := by
  refine ⟨fun h => ?_, fun ⟨k, φ, hφ, hmul, htr⟩ => isQuasidiagonalTrace_of_tendsto hφ hmul htr⟩
  classical
  obtain ⟨u, k, φ, hu, hφ, hmul, hrec⟩ := exists_seq_of_forall_approxBy
    (fun _ _ => norm_nonneg _) (fun _ => lipschitzWith_one_norm)
    (isQuasidiagonalTrace_iff_approxBy.1 h)
  exact ⟨k, φ, hφ, hmul, tendsto_normalizedTrace_of_recoverOn hu hφ hrec⟩

end Quasidiagonal

section UniformAmenable

/-- **Uniform amenable traces from nets.** If a net of completely positive contractions
`φ_i : A → M_{k(i)}` along a nontrivial filter satisfies `‖φ_i(ab) - φ_i(a)φ_i(b)‖₂ → 0` for all
`a, b ∈ A` and `tr_{k(i)} ∘ φ_i → τ` in the norm of the dual, that is, for every `ε > 0`
eventually `|tr_{k(i)}(φ_i(a)) - τ(a)| ≤ ε‖a‖` for all `a ∈ A`, then `τ` is uniform amenable. -/
theorem isUniformAmenableTrace_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {k : ι → ℕ}
    {φ : ∀ i, A →CP CStarMatrix (Fin (k i)) (Fin (k i)) ℂ} (hφ : ∀ i a, ‖φ i a‖ ≤ ‖a‖)
    (hmul : ∀ a b, Tendsto (fun i => normalizedTwoNorm (φ i (a * b) - φ i a * φ i b)) l (𝓝 0))
    (htr : ∀ ε > 0, ∀ᶠ i in l, ∀ a, ‖normalizedTrace (φ i a) - τ a‖ ≤ ε * ‖a‖) :
    τ.IsUniformAmenableTrace :=
  isUniformAmenableTrace_iff_approxBy.2 <| forall_approxBy_of_eventually hφ fun F ε hε =>
    ((forall_eventually_defect_lt_iff fun _ => normalizedTwoNorm_nonneg).2 hmul F ε hε).and
      ((htr ε hε).mono fun _ h => recoverUniform_iff.2 h)

/-- **Uniform amenable traces as limits of nets.** `τ` is uniform amenable exactly when some net
of completely positive contractions `φ_i : A → M_{k(i)}` along a nontrivial filter satisfies
`‖φ_i(ab) - φ_i(a)φ_i(b)‖₂ → 0` for all `a, b ∈ A` and `tr_{k(i)} ∘ φ_i → τ` in the norm of the
dual. -/
theorem isUniformAmenableTrace_iff_exists_tendsto : τ.IsUniformAmenableTrace ↔
    ∃ (ι : Type u) (l : Filter ι), l.NeBot ∧ ∃ (k : ι → ℕ)
      (φ : ∀ i, A →CP CStarMatrix (Fin (k i)) (Fin (k i)) ℂ), (∀ i a, ‖φ i a‖ ≤ ‖a‖) ∧
      (∀ a b, Tendsto (fun i => normalizedTwoNorm (φ i (a * b) - φ i a * φ i b)) l (𝓝 0)) ∧
      ∀ ε > 0, ∀ᶠ i in l, ∀ a, ‖normalizedTrace (φ i a) - τ a‖ ≤ ε * ‖a‖ := by
  refine ⟨fun h => ?_,
    fun ⟨ι, l, hl, k, φ, hφ, hmul, htr⟩ => isUniformAmenableTrace_of_tendsto hφ hmul htr⟩
  classical
  obtain ⟨k, φ, hφ, hev⟩ := exists_eventually_of_forall_approxBy
    (fun _ _ _ _ _ _ _ hε h => h.mono hε) (isUniformAmenableTrace_iff_approxBy.1 h)
  exact ⟨Finset A × ℕ, atTop, inferInstance, k, φ, hφ,
    (forall_eventually_defect_lt_iff fun _ => normalizedTwoNorm_nonneg).1 fun F ε hε =>
      (hev F ε hε).mono fun _ h => h.1,
    fun ε hε => (hev ∅ ε hε).mono fun _ h => recoverUniform_iff.1 h.2⟩

/-- **Uniform amenable traces of separable algebras as limits of sequences.** If `A` is
separable, `τ` is uniform amenable exactly when some sequence of completely positive contractions
`φ_n : A → M_{k(n)}` satisfies `‖φ_n(ab) - φ_n(a)φ_n(b)‖₂ → 0` for all `a, b ∈ A` and
`tr_{k(n)} ∘ φ_n → τ` in the norm of the dual. -/
theorem isUniformAmenableTrace_iff_exists_seq_tendsto [TopologicalSpace.SeparableSpace A] :
    τ.IsUniformAmenableTrace ↔
      ∃ (k : ℕ → ℕ) (φ : ∀ n, A →CP CStarMatrix (Fin (k n)) (Fin (k n)) ℂ),
        (∀ n a, ‖φ n a‖ ≤ ‖a‖) ∧
        (∀ a b, Tendsto (fun n => normalizedTwoNorm (φ n (a * b) - φ n a * φ n b)) atTop (𝓝 0)) ∧
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ a, ‖normalizedTrace (φ n a) - τ a‖ ≤ ε * ‖a‖ := by
  refine ⟨fun h => ?_,
    fun ⟨k, φ, hφ, hmul, htr⟩ => isUniformAmenableTrace_of_tendsto hφ hmul htr⟩
  classical
  obtain ⟨u, k, φ, -, hφ, hmul, hrec⟩ := exists_seq_of_forall_approxBy
    (fun _ _ => normalizedTwoNorm_nonneg _) (fun _ => lipschitzWith_normalizedTwoNorm)
    (isUniformAmenableTrace_iff_approxBy.1 h)
  refine ⟨k, φ, hφ, hmul, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop N] with n hn
  exact recoverUniform_iff.1 ((hrec n).mono (F := ∅) ((Nat.one_div_le_one_div hn).trans hN.le))

end UniformAmenable

end PositiveContinuousLinearMap
