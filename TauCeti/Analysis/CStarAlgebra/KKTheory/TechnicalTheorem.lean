/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Quasicentral.Graded.Partition
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval
import TauCeti.Analysis.Normed.Ring.Commutator

/-!
# Kasparov's technical theorem

Let `J` be a σ-unital C⋆-algebra, `A₁` and `A₂` σ-unital C⋆-subalgebras of the multiplier algebra
`𝓜(ℂ, J)` with `A₁ * A₂ ⊆ J`, and `Δ` a separable subset of `𝓜(ℂ, J)` deriving `A₁`. Kasparov's
technical theorem produces positive `M, N ∈ 𝓜(ℂ, J)` with `M + N = 1`, `M * A₁ ⊆ J`,
`N * A₂ ⊆ J` and `[M, Δ] ⊆ J` (Blackadar, *K-Theory for Operator Algebras*, Theorem 12.4.2). In the
graded form, `J` is `ℤ/2`-graded, `A₁` is invariant under the induced multiplier grading, and
the elements of `Δ` are homogeneous and derive `A₁` for the graded commutator. Then `M` and `N`
can be chosen even.

The element `N` is the strict sum `∑ n, d n * u n * d n`, where `u` is a sequence of even elements
of `A₁` which approximately commute with `Δ`, and `d n ^ 2` are the increments of an even
approximate unit of `J` which is quasicentral for everything involved.

## Main declarations

* `TauCeti.StarGrading.exists_add_eq_one_of_gradedDerives`: the technical theorem, graded form.
* `TauCeti.CStarAlgebra.exists_add_eq_one_of_commutator_mem`: the technical theorem, ungraded form.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Theorem 12.4.2.
* Nigel Higson, *On a technical theorem of Kasparov*, J. Funct. Anal. 73 (1987), 107–112.
-/

public section

open Filter Topology
open scoped MultiplierAlgebra

namespace TauCeti.StarGrading

open DoubleCentralizer TauCeti.CStarAlgebra

section Multiplier

variable {J : Type*} [NonUnitalCStarAlgebra J]

variable [PartialOrder 𝓜(ℂ, J)] [StarOrderedRing 𝓜(ℂ, J)]

/-- Assembly of Kasparov's partition of unity: from the elements `u n` and the square roots `d n`
of the increments of a quasicentral approximate unit, with summable error terms, the strict sum
`∑ n, d n * u n * d n` is the required multiplier. -/
private theorem exists_of_blocks (γ : StarGrading J) {u d y : ℕ → 𝓜(ℂ, J)}
    {h₁ h₂ : 𝓜(ℂ, J)} {C : ℝ} (hu0 : ∀ n, 0 ≤ u n) (hun : ∀ n, ‖u n‖ ≤ 1)
    (hueven : ∀ n, γ.multiplier (u n) = u n) (hd0 : ∀ n, 0 ≤ d n)
    (hd1 : ∀ n, ‖d n‖ ≤ 1) (hdJ : ∀ n, d n ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J)
    (hdeven : ∀ n, γ.multiplier (d n) = d n) (hsum : ∀ s : Finset ℕ, ‖∑ n ∈ s, d n * d n‖ ≤ 1)
    (hdx : ∀ x : J, HasSum (fun n => d n * d n * (x : 𝓜(ℂ, J))) x)
    (hdh₁ : ∀ n, ‖d n * h₁ - h₁ * d n‖ ≤ (1 / 2) ^ n)
    (hdh₂ : ∀ n, ‖d n * h₂ - h₂ * d n‖ ≤ (1 / 2) ^ n)
    (hdy : ∀ j n, j ≤ n → ‖d n * y j - y j * d n‖ ≤ (1 / 2) ^ n)
    (huh : ∀ n, ‖h₁ - u n * h₁‖ ≤ (1 / 2) ^ n)
    (huy : ∀ j n, j ≤ n → ‖u n * y j - y j * u n‖ ≤ (1 / 2) ^ n)
    (hdu : ∀ n, 1 ≤ n → ‖d n * (u n * h₂)‖ ≤ C * (1 / 2) ^ n) :
    ∃ N : 𝓜(ℂ, J), γ.multiplier N = N ∧ 0 ≤ N ∧ N ≤ 1 ∧
      N * h₂ ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J ∧
      (1 - N) * h₁ ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J ∧
      ∀ j, N * y j - y j * N ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J := by
  set I := DoubleCentralizer.coeTwoSidedIdeal ℂ J
  have hdsa : ∀ n, IsSelfAdjoint (d n) := fun n => .of_nonneg (hd0 n)
  have hu1 : ∀ n, u n ≤ 1 := fun n =>
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hu0 n)).mp (hun n)
  have hdu' : ∀ n, ‖d n - d n * u n‖ ≤ 1 := fun n => by
    have h : ‖1 - u n‖ ≤ 1 := by
      simpa only [map_one] using
        ((hu0 n).isSelfAdjoint.nonneg_iff_norm_algebraMap_sub_le (hun n)).mp (hu0 n)
    rw [show d n - d n * u n = d n * (1 - u n) by rw [mul_sub, mul_one]]
    exact (TauCeti.norm_mul_le_of_norm_le_one_left (hd1 n) _).trans h
  set f : ℕ → 𝓜(ℂ, J) := fun n => d n * u n * d n
  have hfI : ∀ n, f n ∈ I := fun n => I.mul_mem_left _ _ (hdJ n)
  have hft : ∀ n, f n ≤ d n * d n := fun n => by
    have h := (hdsa n).conjugate_le_conjugate (hu1 n)
    rwa [mul_one] at h
  have hf0 : ∀ n, 0 ≤ f n := fun n => (hdsa n).conjugate_nonneg (hu0 n)
  have hf : ∀ s : Finset ℕ, ‖∑ n ∈ s, f n‖ ≤ 1 := fun s =>
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg (Finset.sum_le_sum fun n _ => hft n)
      (Finset.sum_nonneg fun n _ => hf0 n)).trans (hsum s)
  obtain ⟨N, hN0, hN1, hN⟩ := exists_nonneg_hasSum hf0 hft hf fun x => (hdx x).summable
  have hM : ∀ x : J, HasSum (fun n => (d n * d n - f n) * (x : 𝓜(ℂ, J))) ((1 - N) * x) :=
    fun x => by simpa only [sub_mul, one_mul] using (hdx x).sub (hN x)
  have hgeom : Summable fun n : ℕ => ((1 : ℝ) / 2) ^ n := summable_geometric_two
  refine ⟨N, multiplier_apply_eq_of_hasSum γ (fun n => by simp only [f, map_mul, hdeven, hueven])
    hN,
    hN0, (CStarAlgebra.norm_le_one_iff_of_nonneg _ hN0).mp hN1, ?_, ?_, fun j => ?_⟩
  · refine mul_mem_coeTwoSidedIdeal_of_summable (fun n => I.mul_mem_right _ _ (hfI n)) hN ?_
    refine .of_norm_bounded_eventually_nat (g := fun n => (1 + C) * (1 / 2) ^ n)
      (hgeom.mul_left _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [add_mul, one_mul]
    exact (norm_mul_mul_mul_le_norm_commutator_add (hd1 n) (hun n)).trans (add_le_add
      (hdh₂ n) (hdu n hn))
  · refine mul_mem_coeTwoSidedIdeal_of_summable
      (fun n => I.mul_mem_right _ _ (I.sub_mem (I.mul_mem_left _ _ (hdJ n)) (hfI n))) hM ?_
    refine .of_norm_bounded (g := fun n => 2 * (1 / 2) ^ n) (hgeom.mul_left _) fun n => ?_
    rw [two_mul]
    exact (norm_mul_self_sub_mul_mul_mul_le (hd1 n) (hdu' n)).trans (add_le_add (hdh₁ n) (huh n))
  · refine commutator_mem_coeTwoSidedIdeal_of_summable
      (fun n => I.sub_mem (I.mul_mem_right _ _ (hfI n)) (I.mul_mem_left _ _ (hfI n))) hN ?_
    refine .of_norm_bounded_eventually_nat (g := fun n => 3 * (1 / 2) ^ n) (hgeom.mul_left _) ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    refine (norm_commutator_mul_mul_le (hd1 n) (hun n)).trans ?_
    linarith [hdy j n hn, huy j n hn]

variable [PartialOrder J] [StarOrderedRing J]

omit [StarOrderedRing J] in
/-- **Kasparov's technical theorem**, graded form (Blackadar, Theorem 12.4.2). Let `J`
be a σ-unital graded C⋆-algebra, and `A₁` and `A₂` σ-unital C⋆-subalgebras of `𝓜(ℂ, J)` with
`A₁ * A₂ ⊆ J`, where `A₁` is stable under the grading. Let `Δ` be a separable set of homogeneous
elements graded-deriving `A₁`. Then there are even positive multipliers `M` and `N` with
`M + N = 1`, `M * A₁ ⊆ J`, `N * A₂ ⊆ J` and `M * d - d * M ∈ J` for `d ∈ Δ`. -/
theorem exists_add_eq_one_of_gradedDerives (γ : StarGrading J)
    (hJ : ∃ k : J, CStarAlgebra.IsStrictlyPositive k)
    (A₁ A₂ : NonUnitalStarSubalgebra ℂ 𝓜(ℂ, J)) [IsClosed (A₁ : Set 𝓜(ℂ, J))]
    [IsClosed (A₂ : Set 𝓜(ℂ, J))] (h₁ : ∃ h : A₁, CStarAlgebra.IsStrictlyPositive h)
    (h₂ : ∃ h : A₂, CStarAlgebra.IsStrictlyPositive h)
    (hγ : ∀ a ∈ A₁, γ.multiplier a ∈ A₁)
    (h₁₂ : ∀ a ∈ A₁, ∀ b ∈ A₂, a * b ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J)
    {Δ : Set 𝓜(ℂ, J)} (hΔ : TopologicalSpace.IsSeparable Δ)
    (hd : ∀ d ∈ Δ, γ.multiplier.GradedDerives A₁ d) :
    ∃ M N : 𝓜(ℂ, J), M ∈ γ.multiplier.even ∧ N ∈ γ.multiplier.even ∧ 0 ≤ M ∧ 0 ≤ N ∧
      M + N = 1 ∧ (∀ a ∈ A₁, M * a ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J) ∧
      (∀ a ∈ A₂, N * a ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J) ∧
      ∀ d ∈ Δ, M * d - d * M ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J := by
  classical
  obtain ⟨k, hk⟩ := hJ
  obtain ⟨h₁, hh₁⟩ := h₁
  obtain ⟨h₂, hh₂⟩ := h₂
  obtain ⟨c, hcΔ, hc, hΔc⟩ := hΔ.exists_countable_dense_subset
  obtain ⟨y, hy⟩ := (hc.insert (0 : 𝓜(ℂ, J))).exists_eq_range (Set.insert_nonempty _ _)
  have hyd : ∀ n, γ.multiplier.GradedDerives A₁ (y n) := fun n => by
    rcases (hy ▸ Set.mem_range_self n : y n ∈ insert 0 c) with h | h
    · exact h ▸ gradedDerives_zero (zero_mem A₁)
    · exact hd _ (hcΔ h)
  choose u huA hueven hu0 hu1 huh hucomm using fun n : ℕ =>
    γ.multiplier.exists_mem_even_norm_mul_sub_lt_norm_commutator_lt A₁ hγ
      ((Finset.range (n + 1)).image y)
      {(h₁ : 𝓜(ℂ, J))} (Finset.forall_mem_image.mpr fun j _ => hyd j)
      (fun b hb => Finset.mem_singleton.mp hb ▸ h₁.property)
      (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have hmem : ∀ j n, j ≤ n → y j ∈ (Finset.range (n + 1)).image y := fun j n hj =>
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  obtain ⟨d, hd0, hdJ, hd1, hdeven, hsum, hdx, hdX, hdz⟩ :=
    exists_seq_even_hasSum_mul_self_mul_coe γ hk
    (fun n => {(h₁ : 𝓜(ℂ, J)), (h₂ : 𝓜(ℂ, J))} ∪ (Finset.range (n + 1)).image y)
    (fun n => u n * h₂) (fun n => h₁₂ _ (huA n) _ h₂.property)
  have hdu : ∀ n, 1 ≤ n → ‖d n * (u n * h₂)‖ ≤
      Real.sqrt (5 * ‖(h₂ : 𝓜(ℂ, J))‖) * (1 / 2) ^ n := fun n hn => by
    refine (hdz n hn).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by positivity))
    have h := TauCeti.norm_mul_le_of_norm_le_one_left (hu1 n) (h₂ : 𝓜(ℂ, J))
    linarith
  obtain ⟨N, hNeven, hN0, hN1, hNh₂, hMh₁, hNy⟩ := exists_of_blocks γ (h₁ := h₁) (h₂ := h₂) hu0
    hu1 (fun n => mem_even.mp (hueven n)) hd0 hd1 hdJ hdeven hsum hdx
    (fun n => hdX n _ (by simp)) (fun n => hdX n _ (by simp))
    (fun j n hj => hdX n _ (Finset.mem_union_right _ (hmem j n hj)))
    (fun n => by rw [norm_sub_rev]; exact (huh n _ (Finset.mem_singleton_self _)).le)
    (fun j n hj => (hucomm n _ (hmem j n hj)).le) hdu
  have : IsClosed (DoubleCentralizer.coeTwoSidedIdeal ℂ J : Set 𝓜(ℂ, J)) :=
    DoubleCentralizer.isClosed_coeTwoSidedIdeal
  refine ⟨1 - N, N, ?_, mem_even.mpr hNeven, sub_nonneg.mpr hN1, hN0, sub_add_cancel _ _,
    fun a ha => hh₁.mul_mem_of_mul_mem hMh₁ ha,
    fun a ha => hh₂.mul_mem_of_mul_mem hNh₂ ha, fun a ha => ?_⟩
  · rw [mem_even, map_sub, map_one, hNeven]
  · set I := DoubleCentralizer.coeTwoSidedIdeal ℂ J
    have hcl : IsClosed {z | (1 - N) * z - z * (1 - N) ∈ I} :=
      DoubleCentralizer.isClosed_coeTwoSidedIdeal.preimage
        ((continuous_const_mul _).sub (continuous_mul_const _))
    refine closure_minimal (s := insert 0 c) ?_ hcl (closure_mono (Set.subset_insert _ _) (hΔc ha))
    rw [hy]
    rintro _ ⟨j, rfl⟩
    rw [Set.mem_ofPred_eq, show (1 - N) * y j - y j * (1 - N) = -(N * y j - y j * N) by
      rw [sub_mul, mul_sub, one_mul, mul_one]; abel]
    exact I.neg_mem (hNy j)

end Multiplier

end TauCeti.StarGrading

namespace TauCeti.CStarAlgebra

variable {J : Type*} [NonUnitalCStarAlgebra J] [PartialOrder J]
  [PartialOrder 𝓜(ℂ, J)] [StarOrderedRing 𝓜(ℂ, J)]

/-- **Kasparov's technical theorem** (Blackadar, Theorem 12.4.2). Let `J` be a σ-unital
C⋆-algebra, and `A₁` and `A₂` σ-unital C⋆-subalgebras of `𝓜(ℂ, J)` with `A₁ * A₂ ⊆ J`. Let `Δ` be a
separable set of multipliers deriving `A₁`. Then there are positive multipliers `M` and `N` with
`M + N = 1`, `M * A₁ ⊆ J`, `N * A₂ ⊆ J` and `M * d - d * M ∈ J` for `d ∈ Δ`. -/
theorem exists_add_eq_one_of_commutator_mem
    (hJ : ∃ k : J, TauCeti.CStarAlgebra.IsStrictlyPositive k)
    (A₁ A₂ : NonUnitalStarSubalgebra ℂ 𝓜(ℂ, J)) [IsClosed (A₁ : Set 𝓜(ℂ, J))]
    [IsClosed (A₂ : Set 𝓜(ℂ, J))] (h₁ : ∃ h : A₁, TauCeti.CStarAlgebra.IsStrictlyPositive h)
    (h₂ : ∃ h : A₂, TauCeti.CStarAlgebra.IsStrictlyPositive h)
    (h₁₂ : ∀ a ∈ A₁, ∀ b ∈ A₂, a * b ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J)
    {Δ : Set 𝓜(ℂ, J)} (hΔ : TopologicalSpace.IsSeparable Δ)
    (hd : ∀ d ∈ Δ, ∀ a ∈ A₁, d * a - a * d ∈ A₁) :
    ∃ M N : 𝓜(ℂ, J), 0 ≤ M ∧ 0 ≤ N ∧ M + N = 1 ∧
      (∀ a ∈ A₁, M * a ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J) ∧
      (∀ a ∈ A₂, N * a ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J) ∧
      ∀ d ∈ Δ, M * d - d * M ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J := by
  obtain ⟨M, N, -, -, h⟩ := (StarGrading.trivial J).exists_add_eq_one_of_gradedDerives hJ A₁ A₂
    h₁ h₂ (fun a ha => by simpa using ha) h₁₂ hΔ fun d hd' => by
      rw [StarGrading.multiplier_trivial]
      exact StarGrading.gradedDerives_trivial.mpr (hd d hd')
  exact ⟨M, N, h⟩

end TauCeti.CStarAlgebra
