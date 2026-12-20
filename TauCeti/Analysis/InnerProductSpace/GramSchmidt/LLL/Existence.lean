/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.LLL.Basic
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.LLL.Potential
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Swap
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular

/-!
# Size reduction and the existence of LLL-reduced bases

Every ordered family `b` in a real inner product space can be *size-reduced*: subtracting from each
vector an integer combination of the earlier ones, one reaches a family with the same `ℤ`-span and
the same Gram–Schmidt residuals whose Gram–Schmidt coefficients satisfy `|μᵢⱼ| ≤ 1/2` for `j < i`.
Consequently the `ℤ`-span of every linearly independent `b : Fin n → E` has an LLL-reduced basis.

The existence proof uses the two steps of the algorithm of Lenstra, Lenstra and Lovász, the size
reduction and the exchange of two adjacent vectors, but replaces its termination by a minimality
argument, so that no integrality of the Gram matrix is needed.

## Main results

* `InnerProductSpace.exists_sizeReduced`: size reduction of an ordered family.
* `InnerProductSpace.exists_isLLLReduced`: existence of LLL-reduced bases.

## References

* J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, Algorithm 16.10, p. 478, and
  Theorem 16.11, p. 480.
* A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534: (1.15)–(1.23), pp. 518–522.

The existence proof is adapted from B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>), `POLY/FactorizationAlgorithms/LLLExistence.lean`.
-/

public section

open Finset Submodule

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section SizeReduction

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- Every vector `x` can be changed by an integer combination of the `f i`, `i ∈ s`, so that its
coordinates along the Gram–Schmidt residuals of `f` with index in `s` are at most `1/2` in absolute
value. -/
private theorem exists_sub_mem_span_int_abs_inner_div_le (f : ι → E) (s : Finset ι) (x : E) :
    ∃ y, x - y ∈ span ℤ (f '' s) ∧
      ∀ j ∈ s, |inner ℝ y (gramSchmidt ℝ f j) / ‖gramSchmidt ℝ f j‖ ^ 2| ≤ 1 / 2 := by
  induction s using Finset.induction_on_max generalizing x with
  | empty => exact ⟨x, by simp⟩
  | insert a s ha ih =>
    -- Reduce first against the last vector, then against the earlier ones.
    set g := gramSchmidt ℝ f a with hgdef
    set q := inner ℝ x g / ‖g‖ ^ 2
    obtain ⟨y, hy, hys⟩ := ih (x - round q • f a)
    have hmono : span ℤ (f '' s) ≤ span ℤ (f '' ↑(insert a s)) := by
      gcongr
      exact subset_insert a s
    refine ⟨y, ?_, fun j hj ↦ ?_⟩
    · have hxy : x - y = (x - round q • f a - y) + round q • f a := by abel
      rw [hxy]
      exact add_mem (hmono hy) (smul_mem _ _ (subset_span ⟨a, by simp, rfl⟩))
    rcases mem_insert.mp hj with rfl | hjs
    · by_cases hg : g = 0
      · simp [← hgdef, hg]
      -- The later changes lie in the span of the vectors before `a`, so they are orthogonal to `g`.
      have horth : inner ℝ (x - round q • f j - y) g = 0 :=
        (mem_orthogonal _ _).mp (gramSchmidt_mem_orthogonal_span_Iio (𝕜 := ℝ) f j) _
          (span_mono (Set.image_mono fun i hi ↦ ha i hi) (span_subset_span ℤ ℝ _ hy))
      have hself : inner ℝ (f j) g = ‖g‖ ^ 2 := by
        rw [real_inner_comm, inner_gramSchmidt_eq_norm_sq, RCLike.ofReal_real_eq_id, id]
      have hyg : inner ℝ y g / ‖g‖ ^ 2 = q - round q := by
        rw [inner_sub_left, inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
          hself, sub_eq_zero] at horth
        rw [← horth, sub_div, mul_div_cancel_right₀ _ (by positivity)]
      rw [hyg]
      exact abs_sub_round q
    · exact hys j hjs

/-- **Size reduction**: for every ordered family `b` there is a family `b'` with the same `ℤ`-span
and the same Gram–Schmidt residuals whose Gram–Schmidt coefficients below the diagonal are at most
`1/2` in absolute value. By `InnerProductSpace.linearIndependent_iff_of_gramSchmidt_eq`, `b'` is
linearly independent exactly when `b` is. -/
theorem exists_sizeReduced (b : ι → E) :
    ∃ b' : ι → E, span ℤ (Set.range b') = span ℤ (Set.range b) ∧
      gramSchmidt ℝ b' = gramSchmidt ℝ b ∧ ∀ i j, j < i → |lllCoefficient b' i j| ≤ 1 / 2 := by
  choose b' hsub hb' using fun i ↦ exists_sub_mem_span_int_abs_inner_div_le b (Iio i) (b i)
  simp only [coe_Iio] at hsub
  have hgs : gramSchmidt ℝ b' = gramSchmidt ℝ b :=
    gramSchmidt_eq_iff_sub_mem_span_Iio.mpr fun i ↦ by
      rw [← neg_sub]
      exact neg_mem (span_subset_span ℤ ℝ _ (hsub i))
  refine ⟨b', le_antisymm (span_le.mpr ?_) (span_le.mpr ?_), hgs, fun i j hji ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← sub_sub_cancel (b i) (b' i)]
    exact sub_mem (subset_span ⟨i, rfl⟩) (span_mono (Set.image_subset_range _ _) (hsub i))
  · rintro _ ⟨i, rfl⟩
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [SetLike.mem_coe, ← sub_add_cancel (b i) (b' i)]
      refine add_mem (span_le.mpr ?_ (hsub i)) (subset_span ⟨i, rfl⟩)
      rintro _ ⟨j, hj, rfl⟩
      exact ih j hj
  · rw [lllCoefficient_def, hgs]
    exact hb' i j (mem_Iio.mpr hji)

end SizeReduction

variable {n : ℕ}

/-- The vectors of a size-reduced family are at most as long as the sum of the lengths of its
Gram–Schmidt residuals. -/
private theorem norm_le_sum_norm_gramSchmidt {c : Fin n → E}
    (hμ : ∀ i j, j < i → |lllCoefficient c i j| ≤ 1 / 2) (k : Fin n) :
    ‖c k‖ ≤ ∑ i, ‖gramSchmidt ℝ c i‖ := by
  rw [← gramSchmidt_add_sum_lllCoefficient_smul c k]
  calc ‖gramSchmidt ℝ c k + ∑ j ∈ Iio k, lllCoefficient c k j • gramSchmidt ℝ c j‖
      ≤ ‖gramSchmidt ℝ c k‖ + ∑ j ∈ Iio k, ‖lllCoefficient c k j • gramSchmidt ℝ c j‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ ≤ ‖gramSchmidt ℝ c k‖ + ∑ j ∈ Iio k, ‖gramSchmidt ℝ c j‖ := by
        gcongr with j hj
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _)
          ((hμ k j (mem_Iio.mp hj)).trans (by norm_num))
    _ = ∑ j ∈ insert k (Iio k), ‖gramSchmidt ℝ c j‖ := by rw [sum_insert notMem_Iio_self]
    _ ≤ ∑ i, ‖gramSchmidt ℝ c i‖ :=
        sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _

/-- **Existence of LLL-reduced bases**: the `ℤ`-span of a linearly independent family
`b : Fin n → E` in a real inner product space is the `ℤ`-span of an LLL-reduced family. -/
theorem exists_isLLLReduced {b : Fin n → E} (hb : LinearIndependent ℝ b) :
    ∃ b' : Fin n → E, span ℤ (Set.range b') = span ℤ (Set.range b) ∧ IsLLLReduced b' := by
  -- Among the size-reduced bases with bounded residuals, a finite set, choose one that minimizes
  -- the sequence of the lengths of the residuals lexicographically.
  set M : ℝ := ∑ k, ‖gramSchmidt ℝ b k‖
  set B : Set (Fin n → E) := {c | LinearIndependent ℝ c ∧
    span ℤ (Set.range c) = span ℤ (Set.range b) ∧
      (∀ i j, j < i → |lllCoefficient c i j| ≤ 1 / 2) ∧ ∀ k, ‖gramSchmidt ℝ c k‖ ≤ M}
  have hfin : B.Finite := by
    refine (Set.Finite.pi' fun _ : Fin n ↦ hb.finite_inter_span_int
      (Metric.isBounded_closedBall (x := (0 : E)) (r := ∑ _i : Fin n, M))).subset ?_
    rintro c ⟨-, hspan, hμ, hM⟩ k
    exact ⟨mem_closedBall_zero_iff.mpr
      ((norm_le_sum_norm_gramSchmidt hμ k).trans (sum_le_sum fun i _ ↦ hM i)),
      hspan ▸ subset_span ⟨k, rfl⟩⟩
  have hne : B.Nonempty := by
    obtain ⟨b₀, hspan, hgs, hμ⟩ := exists_sizeReduced b
    exact ⟨b₀, (linearIndependent_iff_of_gramSchmidt_eq hgs).mpr hb, hspan, hμ,
      fun k ↦ hgs ▸ single_le_sum (fun i _ ↦ norm_nonneg (gramSchmidt ℝ b i)) (mem_univ k)⟩
  obtain ⟨c, ⟨hc, hspan, hμ, hM⟩, hmin⟩ :=
    Set.exists_min_image B (fun c ↦ toLex fun k ↦ ‖gramSchmidt ℝ c k‖) hfin hne
  refine ⟨c, hspan, hc, fun {i j} ↦ hμ i j, fun {i j} hji ↦ ?_⟩
  by_contra! hviol
  -- The exchange at a failing Lovász condition, followed by size reduction, gives a smaller member.
  have hcov : j ⋖ i := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hji)
  obtain ⟨d, hdspan, hdgs, hdμ⟩ := exists_sizeReduced (c ∘ Equiv.swap j i)
  have hj : ‖gramSchmidt ℝ d j‖ < ‖gramSchmidt ℝ c j‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [hdgs, norm_gramSchmidt_comp_swap_left_sq c hcov]
    linarith [sq_nonneg ‖gramSchmidt ℝ c j‖]
  have hother (l : Fin n) (hlj : l ≠ j) (hli : l ≠ i) : gramSchmidt ℝ d l = gramSchmidt ℝ c l := by
    rw [hdgs, gramSchmidt_comp_swap_of_ne c hcov hlj hli]
  have hd : d ∈ B := by
    refine ⟨(linearIndependent_iff_of_gramSchmidt_eq hdgs).mpr
      (hc.comp _ (Equiv.swap j i).injective), ?_, hdμ, fun l ↦ ?_⟩
    · rw [hdspan, EquivLike.range_comp, hspan]
    · rcases eq_or_ne l j with rfl | hlj
      · exact hj.le.trans (hM l)
      rcases eq_or_ne l i with rfl | hli
      · rw [hdgs]
        exact (norm_gramSchmidt_comp_swap_right_le c hcov.le).trans (hM j)
      · rw [hother l hlj hli]
        exact hM l
  refine (hmin d hd).not_gt ⟨j, fun l hl ↦ ?_, hj⟩
  exact congrArg norm (hother l hl.ne (hl.trans hcov.lt).ne)

end InnerProductSpace
