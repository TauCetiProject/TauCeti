/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Convex.Simons
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Helly
import TauCeti.Analysis.Normed.Module.WeakDual.SeqCompact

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
functionals can converge pointwise on `A` to a continuous linear functional. Indeed, subtract
the putative limit, which vanishes on the vectors `x j`. The triangular bounds persist, so
Simons's inequality gives a point of `A` where the real parts stay away from zero infinitely
often. This yields James's compactness theorem for norm-separable sets, without separability
of the ambient space (`TauCeti.james_of_isSeparable`).

## References

* R. C. James, *Weakly compact sets*, Trans. Amer. Math. Soc. **113** (1964), 129–140.
* R. E. Megginson, *An Introduction to Banach Space Theory*, §2.9.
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

/-- A bidual point outside the canonical image of a complete space is uniformly detectable
by unit-ball functionals annihilating any prescribed finite family of vectors. -/
theorem exists_pos_forall_finset_exists_dual_of_notMem_range_inclusionInDoubleDual
    [CompleteSpace E] {φ : StrongDual 𝕜 (StrongDual 𝕜 E)}
    (hφ : φ ∉ range (inclusionInDoubleDual 𝕜 E)) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ s : Finset E, ∃ f : StrongDual 𝕜 E,
      ‖f‖ ≤ 1 ∧ θ < re (φ f) ∧ ∀ x ∈ s, f x = 0 := by
  let J := inclusionInDoubleDual 𝕜 E
  let R := LinearMap.range J.toLinearMap
  have hR : IsClosed (R : Set (StrongDual 𝕜 (StrongDual 𝕜 E))) :=
    (inclusionInDoubleDualLi 𝕜 (E := E)).isometry.isUniformInducing.isComplete_range.isClosed
  have hd := (hR.notMem_iff_infDist_pos R.nonempty).mp hφ
  obtain ⟨Φ, hΦR, hΦ, hΦφ⟩ := Submodule.exists_dual_eq_infDist (𝕜 := 𝕜) R φ
  refine ⟨infDist φ (R : Set _) / 4, by positivity, fun s ↦ ?_⟩
  -- Helly interpolation in the dual keeps the annihilation conditions exact.
  let t : Set (StrongDual 𝕜 (StrongDual 𝕜 E)) := insert φ (J '' (s : Set E))
  have : Finite t := ((s.finite_toSet.image J).insert φ).to_subtype
  obtain ⟨g, hg, ht⟩ := Φ.exists_norm_lt_and_forall_apply_eq ((↑) : t → _) one_pos
  refine ⟨(RCLike.ofReal (2⁻¹ : ℝ) : 𝕜) • g, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [norm_smul, norm_ofReal, abs_of_pos (by positivity)]
    linarith
  · have heq : φ g = Φ φ := ht ⟨φ, mem_insert _ _⟩
    rw [map_smul, smul_eq_mul, heq, hΦφ, re_ofReal_mul, ofReal_re]
    linarith
  · have heq : J x g = Φ (J x) := ht ⟨J x, mem_insert_of_mem _ (mem_image_of_mem J hx)⟩
    have hz : g x = 0 := by simpa [J, dual_def] using heq.trans (hΦR (J x) ⟨x, rfl⟩)
    simp [hz]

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
  obtain ⟨θ, hθ, sep⟩ :=
    exists_pos_forall_finset_exists_dual_of_notMem_range_inclusionInDoubleDual hout
  -- A history records only the earlier vectors and the tests already above threshold.
  let F := {f : StrongDual 𝕜 E // θ < re (φ f)}
  have step (n : ℕ) (p : Fin n → E × F) : ∃ q : E × F,
      q.1 ∈ A ∧ ‖q.2.val‖ ≤ 1 ∧ θ < re (q.2.val q.1) ∧
      (∀ i, θ < re ((p i).2.val q.1)) ∧ ∀ i, q.2.val (p i).1 = 0 := by
    obtain ⟨f, hf, hfφ, hf0⟩ := sep (Finset.univ.image fun i ↦ (p i).1)
    let t := insert (⟨f, hfφ⟩ : F) (Finset.univ.image fun i ↦ (p i).2)
    let U := ⋂ g ∈ t, {ψ : WeakDual 𝕜 (StrongDual 𝕜 E) | θ < re (ψ g.val)}
    have hU : IsOpen U := isOpen_biInter_finset fun g _ ↦
      isOpen_lt continuous_const (continuous_re.comp (WeakDual.continuous_eval continuous_id g.val))
    have hmem : φ ∈ U := mem_iInter₂.mpr fun g _ ↦ g.property
    obtain ⟨_, hxU, _, ⟨x, hx, rfl⟩, rfl⟩ := mem_closure_iff.mp hφ U hU hmem
    have hx' (g : F) (hg : g ∈ t) : θ < re (g.val x) := by
      simpa [inclusionInDoubleDualWeak_apply, dual_def] using mem_iInter₂.mp hxU g hg
    exact ⟨(x, ⟨f, hfφ⟩), hx, hf, hx' _ (Finset.mem_insert_self _ _),
      fun i ↦ hx' (p i).2 (by simp [t]), fun i ↦ hf0 _ (by simp)⟩
  choose next hnext using step
  let p : ℕ → E × F := Nat.strongRec fun n prev ↦ next n (fun i ↦ prev i i.isLt)
  have hp (n : ℕ) : p n = next n (fun i : Fin n ↦ p i) := Nat.strongRec_eq _ n
  have h (n : ℕ) := hp n ▸ hnext n (fun i : Fin n ↦ p i)
  refine ⟨θ, fun j ↦ (p j).1, fun i ↦ (p i).2.val, hθ, fun j ↦ (h j).1,
    fun i ↦ (h i).2.1, fun i j hij ↦ ?_, fun i j hji ↦ (h i).2.2.2.2 ⟨j, hji⟩⟩
  rcases hij.eq_or_lt with rfl | hij
  · exact (h i).2.2.1.le
  · exact ((h j).2.2.2.1 ⟨i, hij⟩).le

/-- At a maximizer, a countable convex combination of triangular rows is at least the
common lower bound on and above the diagonal. -/
private theorem le_tsum_of_isMaxOn_triangular {x : ℕ → E} {f : ℕ → StrongDual 𝕜 E}
    {θ : ℝ} (hx : ∀ j, x j ∈ A) (hle : ∀ i j, i ≤ j → θ ≤ re (f i (x j)))
    (hz : ∀ i j, j < i → f i (x j) = 0) {w : ℕ → ℝ} (hw₀ : ∀ i, 0 ≤ w i)
    (hw : HasSum w 1) {a : E} (ha : IsMaxOn (fun y ↦ ∑' i, w i * re (f i y)) A a) :
    θ ≤ ∑' i, w i * re (f i a) := by
  have ht := (hw.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).mul_const θ
  rw [one_mul] at ht
  refine le_of_tendsto ht (Eventually.of_forall fun j ↦ le_trans ?_ (ha (hx j)))
  simp only [comp_apply, Finset.sum_mul]
  rw [tsum_eq_sum (s := Finset.range (j + 1))]
  · exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      (hle i j (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (hw₀ i)
  · intro i hi
    simp [hz i j (by simp at hi; omega)]

/-- On a bounded set where every functional attains its real-part supremum, a triangular
array of bounded functionals has a row sequence staying above any strict lower threshold
infinitely often at some point of the set. -/
theorem exists_mem_frequently_lt_re_apply_of_dual_triangular
    (hb : IsBounded A) (hmax : ∀ g : StrongDual 𝕜 E, ∃ a ∈ A, IsMaxOn (fun y ↦ re (g y)) A a)
    {x : ℕ → E} {f : ℕ → StrongDual 𝕜 E} {C θ r : ℝ} (hx : ∀ j, x j ∈ A)
    (hf : ∀ i, ‖f i‖ ≤ C) (hle : ∀ i j, i ≤ j → θ ≤ re (f i (x j)))
    (hz : ∀ i j, j < i → f i (x j) = 0) (hr : r < θ) :
    ∃ a ∈ A, ∃ᶠ i in atTop, r < re (f i a) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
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
      exact ⟨a, ha, le_tsum_of_isMaxOn_triangular hx hle hz hw₀ hw ham⟩) (sub_pos.mpr hr)
  exact ⟨a, ha, by simpa using hfreq⟩

/-- A bounded set where every functional attains its real-part supremum is relatively
weakly compact if each sequence in the dual unit ball has a subsequence converging on the
set to a continuous linear functional. -/
theorem isCompact_closure_toWeakSpace_of_tendsto_subseq_of_forall_exists_isMaxOn_re
    [CompleteSpace E] (hb : IsBounded A)
    (hseq : ∀ f : ℕ → StrongDual 𝕜 E, (∀ i, ‖f i‖ ≤ 1) →
      ∃ (σ : ℕ → ℕ) (g : StrongDual 𝕜 E), StrictMono σ ∧
        ∀ a ∈ A, Tendsto (fun i ↦ f (σ i) a) atTop (𝓝 (g a)))
    (hmax : ∀ g : StrongDual 𝕜 E, ∃ a ∈ A, IsMaxOn (fun y ↦ re (g y)) A a) :
    IsCompact (closure (toWeakSpace 𝕜 E '' A)) := by
  by_contra hn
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
  obtain ⟨a, ha, hfreq⟩ := exists_mem_frequently_lt_re_apply_of_dual_triangular hb hmax
    (f := fun i ↦ f (σ i) - g) (C := 1 + ‖g‖) (fun j ↦ hx (σ j))
    (fun i ↦ (norm_sub_le _ _).trans (add_le_add_left (hf _) _))
    (fun i j hij ↦ by simpa [hgx] using hle _ _ (hσ.monotone hij))
    (fun i j hji ↦ by simp [hz _ _ (hσ hji), hgx]) (half_lt_self hθ)
  have ht : Tendsto (fun i ↦ re ((f (σ i) - g) a)) atTop (𝓝 0) := by
    simpa [comp_def] using (continuous_re.tendsto _).comp (tendsto_sub_nhds_zero_iff.mpr (hg a ha))
  exact hfreq <| (ht.eventually (ge_mem_nhds (half_pos hθ))).mono fun _ hi ↦ not_lt.mpr hi

/-- **James's compactness theorem for separable sets.** A nonempty norm-closed bounded
real-convex separable set in a real or complex Banach space is weakly compact exactly when
every continuous linear functional attains its real-part supremum on the set. -/
theorem james_of_isSeparable [CompleteSpace E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (hne : A.Nonempty) (hc : IsClosed A) (hb : IsBounded A) (hconv : Convex ℝ A)
    (hsep : IsSeparable A) :
    IsCompact (toWeakSpace 𝕜 E '' A) ↔
      ∀ f : StrongDual 𝕜 E, ∃ a ∈ A, IsMaxOn (fun b ↦ re (f b)) A a := by
  constructor
  · exact fun hA f ↦ f.exists_isMaxOn_re_of_isCompact_toWeakSpace hne hA
  · intro hmax
    have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' 𝕜
    rw [← (hconv.isClosed_toWeakSpace_image 𝕜 hc).closure_eq]
    refine isCompact_closure_toWeakSpace_of_tendsto_subseq_of_forall_exists_isMaxOn_re hb ?_ hmax
    intro f hf
    obtain ⟨σ, hσ, g, -, hg⟩ := exists_strictMono_tendsto_apply_of_isSeparable hf hsep
    exact ⟨σ, g, hσ, fun a ha ↦ hg a <|
      Submodule.le_topologicalClosure _ (Submodule.subset_span ha)⟩

end TauCeti
