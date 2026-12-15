/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Convex.Simons
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.James
import TauCeti.Analysis.Normed.Module.WeakDual.SeqCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# James's triangular obstruction to weak compactness

A bounded set `A` in a Banach space which is not relatively weakly compact admits a sequence
`x` in `A` and a sequence `f` in the dual unit ball with `f i (x j) = 0` for `j < i` and
`θ ≤ re (f i (x j))` for `i ≤ j`, for some fixed `θ > 0`. The construction adapts the
Hahn–Banach and Helly argument of
`TauCeti.exists_seq_dual_triangular_of_not_surjective_inclusionInDoubleDual` for the unit ball.
Here the vectors must lie in the prescribed set, so we approximate a weak-star bidual cluster
point rather than interpolate its values exactly.

If all functionals attain their real-part suprema on `A`, **no subsequence** of these
functionals can converge pointwise on `A` to a continuous linear functional. Attainment
itself implies boundedness, by uniform boundedness on the dual. For the contradiction, subtract
the putative limit, which vanishes on the vectors `x j`. The triangular bounds persist, so
Simons's inequality gives a point of `A` where the real parts stay away from zero infinitely
often. This yields James's compactness theorem for norm-separable sets, without separability
of the ambient space (`TauCeti.james_of_isSeparable`).

## References

* R. C. James, *Weakly compact sets*, Trans. Amer. Math. Soc. **113** (1964), 129–140.
* R. E. Megginson, *An Introduction to Banach Space Theory*, §2.9.
* Warren B. Moors and Samuel J. White, *James' weak compactness theorem: an exposition*,
  [arXiv:1705.06406](https://arxiv.org/abs/1705.06406), Theorem 3.9, Parts I–III
  (weak-star approximation, passage to a subsequence and subtraction of the limit).
* Marianne Morillon, *A new proof of James' sup theorem*,
  [arXiv:math/0505176](https://arxiv.org/abs/math/0505176), §2.1, Lemma 1 and Corollary 2
  (Simons's inequality for triangular sequences and the separable case; here we use
  subsequences rather than convex blocks and work on a bounded set rather than the unit ball).
* S. Simons, *A convergence theorem with boundary*, Pacific J. Math. **40** (1972), 703–708.
-/

public section

open Bornology Filter Function Metric NormedSpace RCLike Set TopologicalSpace Topology

/-- A continuous linear functional attains its real-part supremum on any nonempty weakly
compact set, without completeness or convexity. -/
theorem StrongDual.exists_isMaxOn_re_of_isCompact_toWeakSpace
    {𝕜 E : Type*} [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    (f : StrongDual 𝕜 E) {A : Set E} (hne : A.Nonempty) (hA : IsCompact (toWeakSpace 𝕜 E '' A)) :
    ∃ a ∈ A, IsMaxOn (fun b ↦ re (f b)) A a := by
  have hcont : Continuous fun z : WeakSpace 𝕜 E ↦ re (f ((toWeakSpace 𝕜 E).symm z)) :=
    continuous_re.comp (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 E) f)
  obtain ⟨_, ⟨a, ha, rfl⟩, hmax⟩ := hA.exists_isMaxOn (hne.image _) hcont.continuousOn
  exact ⟨a, ha, fun b hb ↦ by simpa using hmax (mem_image_of_mem _ hb)⟩

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {A : Set E}

/-- If every continuous linear functional attains its real-part supremum on a set, then
that set is bounded. The ambient space need not be complete. -/
theorem isBounded_of_forall_exists_isMaxOn_re
    (hmax : ∀ g : StrongDual 𝕜 E, ∃ a ∈ A, IsMaxOn (fun y ↦ re (g y)) A a) : IsBounded A := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := .of_algebraMap_smul fun _ _ ↦ rfl
  refine (NormedSpace.isBounded_iff_forall_dual_isBounded ℝ).2 fun f ↦ ?_
  obtain ⟨x, -, hx⟩ := hmax f.extendRCLike
  obtain ⟨y, -, hy⟩ := hmax (-f).extendRCLike
  refine (isBounded_Icc (f y) (f x)).subset ?_
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨by simpa using hy ha, by simpa using hx ha⟩

/-- **James's triangular construction** for bounded sets. Failure of relative weak compactness
produces a triangular array with a uniform positive lower bound on and above the diagonal.
Neither convexity nor closedness of the set is required. -/
theorem exists_seq_dual_triangular_of_not_isCompact_closure_toWeakSpace [CompleteSpace E]
    (hb : IsBounded A) (hn : ¬ IsCompact (closure (toWeakSpace 𝕜 E '' A))) :
    ∃ (θ : ℝ) (x : ℕ → E) (f : ℕ → StrongDual 𝕜 E), 0 < θ ∧
      (∀ j, x j ∈ A) ∧ (∀ i, ‖f i‖ ≤ 1) ∧
      (∀ i j, i ≤ j → θ ≤ re (f i (x j))) ∧ (∀ i j, j < i → f i (x j) = 0) := by
  classical
  have hb' : IsBounded (toWeakSpace 𝕜 E ⁻¹' (toWeakSpace 𝕜 E '' A)) := by
    rwa [preimage_image_eq _ (toWeakSpace 𝕜 E).injective]
  obtain ⟨φ, hφ, hnot⟩ := not_subset.mp
    (mt (isCompact_closure_weakSpace_of_isBounded 𝕜 E _ hb') hn)
  have hout : WeakDual.toStrongDual φ ∉ range (inclusionInDoubleDual 𝕜 E) := by
    simpa only [← toWeakDual_mem_range_inclusionInDoubleDualWeak_iff,
      WeakDual.toWeakDual_toStrongDual] using hnot
  obtain ⟨d, hd, sep⟩ :=
    exists_pos_forall_finset_exists_dual_of_notMem_range_inclusionInDoubleDual hout
  let θ := d / 2
  let F := {f : StrongDual 𝕜 E // θ < re (φ f)}
  let P (p : E × F) := p.1 ∈ A ∧ ‖p.2.val‖ ≤ 1 ∧ θ < re (p.2.val p.1)
  let r (p q : E × F) := θ < re (p.2.val q.1) ∧ q.2.val p.1 = 0
  have step (s : Finset (E × F)) : ∃ q, P q ∧ ∀ p ∈ s, r p q := by
    obtain ⟨f, hf, hfφ, hf0⟩ := sep (s.image Prod.fst)
    have hft : θ < re (φ f) := by
      change θ < re (φ.toStrongDual f)
      rw [hfφ, ofReal_re]
      exact half_lt_self hd
    let t := insert (⟨f, hft⟩ : F) (s.image Prod.snd)
    let U := ⋂ g ∈ t, {ψ : WeakDual 𝕜 (StrongDual 𝕜 E) | θ < re (ψ g.val)}
    have hU : IsOpen U := isOpen_biInter_finset fun g _ ↦
      isOpen_lt continuous_const (continuous_re.comp (WeakDual.continuous_eval continuous_id g.val))
    have hmem : φ ∈ U := mem_iInter₂.mpr fun g _ ↦ g.property
    obtain ⟨_, hxU, _, ⟨x, hx, rfl⟩, rfl⟩ := mem_closure_iff.mp hφ U hU hmem
    have hx' (g : F) (hg : g ∈ t) : θ < re (g.val x) := by
      simpa [inclusionInDoubleDualWeak_apply, dual_def] using mem_iInter₂.mp hxU g hg
    refine ⟨(x, ⟨f, hft⟩), ⟨hx, hf, hx' _ (Finset.mem_insert_self _ _)⟩, fun p hp ↦ ?_⟩
    exact ⟨hx' p.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)),
      hf0 _ (Finset.mem_image_of_mem _ hp)⟩
  obtain ⟨p, h, hr⟩ := exists_seq_of_forall_finset_exists P r (fun s _ ↦ step s)
  refine ⟨θ, fun j ↦ (p j).1, fun i ↦ (p i).2.val, half_pos hd, fun j ↦ (h j).1,
    fun i ↦ (h i).2.1, fun i j hij ↦ ?_, fun i j hji ↦ (hr j i hji).2⟩
  rcases hij.eq_or_lt with rfl | hij
  · exact (h i).2.2.le
  · exact (hr i j hij).1.le

/-- At a maximizer, a countable convex combination of triangular rows is at least the
common lower bound on and above the diagonal. -/
private theorem le_tsum_of_isMaxOn_triangular {β : Type*} {s : Set β} {x : ℕ → β}
    {f : ℕ → β → ℝ} {M θ : ℝ} (hx : ∀ j, x j ∈ s) (hle : ∀ i j, i ≤ j → θ ≤ f i (x j))
    (hb : ∀ i j, |f i (x j)| ≤ M) {w : ℕ → ℝ} (hw₀ : ∀ i, 0 ≤ w i)
    (hw : HasSum w 1) {a : β} (ha : IsMaxOn (fun y ↦ ∑' i, w i * f i y) s a) :
    θ ≤ ∑' i, w i * f i a := by
  -- Shift by M so the tail beyond each finite triangle is nonnegative.
  have ht := hw.tendsto_sum_nat.mul_const (θ + M)
  rw [one_mul] at ht
  apply le_of_add_le_add_right (a := M)
  refine le_of_tendsto ht (Eventually.of_forall fun j ↦ ?_)
  have hs := (hw.summable.mul_of_abs_le (fun i ↦ hb i j)).hasSum.add (hw.mul_right M)
  rw [one_mul] at hs
  refine le_trans ?_ (add_le_add_left (ha (hx j)) M)
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (sum_le_hasSum (Finset.range j) ?_ hs)
  · intro i hi
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (hle i j (Finset.mem_range.mp hi).le) _) (hw₀ i)
  · intro i _
    rw [← mul_add]
    exact mul_nonneg (hw₀ i) (neg_le_iff_add_nonneg.mp (abs_le.mp (hb i j)).1)

/-- On a set where every functional attains its real-part supremum, if uniformly bounded
functionals have real parts at least `θ` on and above the diagonal, then at some point
of the set their real parts exceed `r < θ` infinitely often. -/
theorem exists_mem_frequently_lt_re_apply_of_dual_triangular
    (hmax : ∀ g : StrongDual 𝕜 E, ∃ a ∈ A, IsMaxOn (fun y ↦ re (g y)) A a)
    {x : ℕ → E} {f : ℕ → StrongDual 𝕜 E} {C θ r : ℝ} (hx : ∀ j, x j ∈ A)
    (hf : ∀ i, ‖f i‖ ≤ C) (hle : ∀ i j, i ≤ j → θ ≤ re (f i (x j)))
    (hr : r < θ) : ∃ a ∈ A, ∃ᶠ i in atTop, r < re (f i a) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isBounded_of_forall_exists_isMaxOn_re hmax)
  have hbound (i : ℕ) (y : E) (hy : y ∈ A) : |re (f i y)| ≤ C * M :=
    (abs_re_le_norm _).trans (((f i).le_of_opNorm_le (hf i) y).trans
      (mul_le_mul_of_nonneg_left (hM y hy) ((norm_nonneg _).trans (hf i))))
  have hatt (w : ℕ → ℝ) (hw : HasSum w 1) :
      ∃ a ∈ A, IsMaxOn (fun y ↦ ∑' i, w i * re (f i y)) A a := by
    have heval (y : E) : ∑' i, w i * re (f i y) = re ((∑' i, (w i : 𝕜) • f i) y) := by
      simpa only [dual_def] using
        ((inclusionInDoubleDual 𝕜 E y).hasSum_mul_re_apply hw.summable hf).tsum_eq
    simp_rw [heval]
    exact hmax _
  obtain ⟨a, ha, hfreq⟩ := exists_frequently_sub_lt_of_isMaxOn_tsum (s := A)
    (x := fun i y ↦ re (f i y)) (c := θ) hbound (fun w _ ↦ hatt w) (fun w hw₀ hw ↦ by
      obtain ⟨a, ha, ham⟩ := hatt w hw
      exact ⟨a, ha, le_tsum_of_isMaxOn_triangular (f := fun i y ↦ re (f i y)) hx hle
        (fun i j ↦ hbound i _ (hx j)) hw₀ hw ham⟩) (sub_pos.mpr hr)
  exact ⟨a, ha, by simpa using hfreq⟩

/-- A set where every functional attains its real-part supremum is relatively
weakly compact if each sequence in the dual unit ball has a subsequence converging on the
set to a continuous linear functional. -/
theorem isCompact_closure_toWeakSpace_of_tendsto_subseq_of_forall_exists_isMaxOn_re
    [CompleteSpace E]
    (hseq : ∀ f : ℕ → StrongDual 𝕜 E, (∀ i, ‖f i‖ ≤ 1) →
      ∃ (σ : ℕ → ℕ) (g : StrongDual 𝕜 E), StrictMono σ ∧
        ∀ a ∈ A, Tendsto (fun i ↦ f (σ i) a) atTop (𝓝 (g a)))
    (hmax : ∀ g : StrongDual 𝕜 E, ∃ a ∈ A, IsMaxOn (fun y ↦ re (g y)) A a) :
    IsCompact (closure (toWeakSpace 𝕜 E '' A)) := by
  by_contra hn
  have hb := isBounded_of_forall_exists_isMaxOn_re hmax
  obtain ⟨θ, x, f, hθ, hx, hf, hle, hz⟩ :=
    exists_seq_dual_triangular_of_not_isCompact_closure_toWeakSpace hb hn
  obtain ⟨σ, g, hσ, hg⟩ := hseq f hf
  -- The pointwise limit vanishes on the whole sequence of columns, so subtracting it
  -- preserves the triangular bounds after passing to matching rows and columns.
  have hgx (j : ℕ) : g (x j) = 0 := by
    have ht : Tendsto (fun i ↦ f (σ i) (x j)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' <| (hσ.tendsto_atTop.eventually (eventually_gt_atTop j)).mono
        fun i hi ↦ (hz _ j hi).symm
    exact tendsto_nhds_unique (hg _ (hx j)) ht
  obtain ⟨a, ha, hfreq⟩ := exists_mem_frequently_lt_re_apply_of_dual_triangular hmax
    (f := fun i ↦ f (σ i) - g) (C := 1 + ‖g‖) (fun j ↦ hx (σ j))
    (fun i ↦ (norm_sub_le _ _).trans (add_le_add_left (hf _) _))
    (fun i j hij ↦ by simpa [hgx] using hle _ _ (hσ.monotone hij))
    (half_lt_self hθ)
  have ht : Tendsto (fun i ↦ re ((f (σ i) - g) a)) atTop (𝓝 0) := by
    simpa [comp_def] using (continuous_re.tendsto _).comp (tendsto_sub_nhds_zero_iff.mpr (hg a ha))
  exact hfreq <| (ht.eventually (ge_mem_nhds (half_pos hθ))).mono fun _ hi ↦ not_lt.mpr hi

/-- **James's compactness theorem for separable sets.** A nonempty norm-closed
real-convex separable set in a real or complex Banach space is weakly compact exactly when
every continuous linear functional attains its real-part supremum on the set. -/
theorem james_of_isSeparable [CompleteSpace E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (hne : A.Nonempty) (hc : IsClosed A) (hconv : Convex ℝ A)
    (hsep : IsSeparable A) :
    IsCompact (toWeakSpace 𝕜 E '' A) ↔
      ∀ f : StrongDual 𝕜 E, ∃ a ∈ A, IsMaxOn (fun b ↦ re (f b)) A a := by
  constructor
  · exact fun hA f ↦ f.exists_isMaxOn_re_of_isCompact_toWeakSpace hne hA
  · intro hmax
    have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' 𝕜
    rw [← (hconv.isClosed_toWeakSpace_image 𝕜 hc).closure_eq]
    refine isCompact_closure_toWeakSpace_of_tendsto_subseq_of_forall_exists_isMaxOn_re ?_ hmax
    intro f hf
    obtain ⟨σ, hσ, g, -, hg⟩ := exists_strictMono_tendsto_apply_of_isSeparable hf hsep
    exact ⟨σ, g, hσ, fun a ha ↦ hg a <|
      Submodule.le_topologicalClosure _ (Submodule.subset_span ha)⟩

end TauCeti
