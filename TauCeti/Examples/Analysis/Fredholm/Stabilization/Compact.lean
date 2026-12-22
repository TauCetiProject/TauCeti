/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Stabilization.Compact

/-!
# A Fredholm family whose kernel jumps, and its stabilization

The family `T t : ℝ → ℝ`, `x ↦ t x`, of operators on the real line is the simplest family whose
kernel and cokernel jump: both are zero for `t ≠ 0` and both are the whole line at `t = 0`
(`TauCeti.FredholmRankJumpExample.finrank_ker_rankJump`,
`TauCeti.FredholmRankJumpExample.finrank_quotient_range_rankJump`). The index stays `0`. This file
checks the statements of `TauCeti.Analysis.Fredholm.Stabilization.Compact` on it.

* **No bundle of unstabilized kernels.** The kernels of `T t` have no continuous local frames of
  any fixed size along the line, since their dimension jumps
  (`TauCeti.FredholmRankJumpExample.not_hasLocalSubbundleFrames_ker_rankJump`).
* **The stabilizer at the jump is the whole line.** A subspace `S` of the target makes
  `(x, σ) ↦ T 0 x + σ` onto only when `S = ℝ`
  (`TauCeti.FredholmRankJumpExample.surjective_coprod_rankJump_zero_iff`). So any stabilizer of the
  family near the compact interval `[-1, 1]`, such as the one of
  `ContinuousLinearMap.exists_stabilization_of_isCompact`, is the whole line
  (`TauCeti.FredholmRankJumpExample.eq_top_of_eventually_surjective_coprod_rankJump`).
* **A line bundle of stabilized kernels.** Stabilized by the whole line, every `T t` becomes onto
  with a one-dimensional kernel, and these kernels have continuous local frames with one member
  along the whole line
  (`TauCeti.FredholmRankJumpExample.hasLocalSubbundleFrames_ker_coprod_rankJump`): a line bundle
  across the jump, of rank `index + dim S = 0 + 1`.
-/

public section

open Bundle Filter Function Module Set Topology

namespace TauCeti.FredholmRankJumpExample

/-- The family of operators `x ↦ t x` on the real line. -/
noncomputable def rankJump (t : ℝ) : ℝ →L[ℝ] ℝ :=
  t • ContinuousLinearMap.id ℝ ℝ

@[simp]
theorem rankJump_apply (t x : ℝ) : rankJump t x = t * x :=
  (rfl)

theorem continuous_rankJump : Continuous rankJump :=
  continuous_id.smul continuous_const

theorem rankJump_zero : rankJump 0 = 0 := by
  ext
  simp

/-- The kernel of `x ↦ t x` is the whole line at `t = 0` and zero otherwise. -/
theorem ker_rankJump (t : ℝ) : (rankJump t).ker = if t = 0 then ⊤ else ⊥ := by
  by_cases ht : t = 0
  · subst ht
    simp [rankJump_zero]
  · simp only [ht, ↓reduceIte]
    ext x
    simp [ht]

/-- The range of `x ↦ t x` is zero at `t = 0` and the whole line otherwise. -/
theorem range_rankJump (t : ℝ) : (rankJump t).range = if t = 0 then ⊥ else ⊤ := by
  by_cases ht : t = 0
  · subst ht
    simp [rankJump_zero]
  · simp only [ht, ↓reduceIte]
    refine LinearMap.range_eq_top.2 fun y ↦ ⟨y / t, ?_⟩
    simp [mul_div_cancel₀ _ ht]

/-- The kernel of `x ↦ t x` jumps from dimension `0` to dimension `1` at `t = 0`. -/
theorem finrank_ker_rankJump (t : ℝ) : finrank ℝ (rankJump t).ker = if t = 0 then 1 else 0 := by
  have h := ker_rankJump t
  by_cases ht : t = 0
  · subst ht
    simp only [↓reduceIte] at h ⊢
    rw [h, finrank_top, finrank_self]
  · simp only [ht, ↓reduceIte] at h ⊢
    rw [h, finrank_bot]

/-- The cokernel of `x ↦ t x` jumps from dimension `0` to dimension `1` at `t = 0`. -/
theorem finrank_quotient_range_rankJump (t : ℝ) :
    finrank ℝ (ℝ ⧸ (rankJump t).range) = if t = 0 then 1 else 0 := by
  have h := range_rankJump t
  by_cases ht : t = 0
  · subst ht
    simp only [↓reduceIte] at h ⊢
    rw [h, (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq, finrank_self]
  · simp only [ht, ↓reduceIte] at h ⊢
    rw [h]
    exact finrank_zero_of_subsingleton

/-- Every operator `x ↦ t x` is Fredholm. -/
theorem isFredholm_rankJump (t : ℝ) : (rankJump t).IsFredholm :=
  ContinuousLinearMap.isFredholm_of_finiteDimensional _

/-- Every operator `x ↦ t x` has index `0`, although its kernel and cokernel jump at `t = 0`. -/
theorem index_rankJump (t : ℝ) : (rankJump t).index = 0 := by
  rw [ContinuousLinearMap.index_eq_finrank_sub, finrank_ker_rankJump,
    finrank_quotient_range_rankJump]
  split_ifs <;> rfl

/-- **The unstabilized kernels form no bundle.** The kernels of `x ↦ t x` have no continuous local
frames of any fixed size `r` along the line: such frames would make all kernels `r`-dimensional,
while the kernel at `0` is a line and the kernel at `1` is zero. -/
theorem not_hasLocalSubbundleFrames_ker_rankJump (r : ℕ) :
    ¬HasLocalSubbundleFrames ℝ (Fin r) (E := Trivial ℝ ℝ) fun t ↦ (rankJump t).ker := by
  intro h
  have h₀ := h.finrank_eq 0
  have h₁ := h.finrank_eq 1
  simp only [finrank_ker_rankJump, Fintype.card_fin] at h₀ h₁
  simp at h₀ h₁
  omega

/-- **The stabilizer at the jump is the whole line.** A subspace `S` of the line makes
`(x, σ) ↦ 0 · x + σ` onto exactly when `S` is the whole line. -/
theorem surjective_coprod_rankJump_zero_iff (S : Submodule ℝ ℝ) :
    Surjective ((rankJump 0).coprod S.subtypeL) ↔ S = ⊤ := by
  rw [rankJump_zero]
  refine ⟨fun h ↦ eq_top_iff.2 fun y _ ↦ ?_, ?_⟩
  · obtain ⟨⟨x, σ⟩, hσ⟩ := h y
    simp only [ContinuousLinearMap.coprod_apply, zero_apply, zero_add,
      Submodule.subtypeL_apply] at hσ
    exact hσ ▸ σ.property
  · rintro rfl y
    exact ⟨(0, ⟨y, Submodule.mem_top⟩), by simp⟩

/-- Any subspace stabilizing the family `x ↦ t x` near the compact interval `[-1, 1]` is the whole
line, since it stabilizes the operator at the jump `t = 0`. -/
theorem eq_top_of_eventually_surjective_coprod_rankJump {S : Submodule ℝ ℝ}
    (h : ∀ᶠ t in 𝓝ˢ (Icc (-1) 1), Surjective ((rankJump t).coprod S.subtypeL)) : S = ⊤ :=
  (surjective_coprod_rankJump_zero_iff S).1 (h.self_of_nhdsSet 0 ⟨by norm_num, by norm_num⟩)

/-- Stabilized by the whole line, every operator `x ↦ t x` is onto. -/
theorem surjective_coprod_rankJump (t : ℝ) :
    Surjective ((rankJump t).coprod (⊤ : Submodule ℝ ℝ).subtypeL) := fun y ↦
  ⟨(0, ⟨y, Submodule.mem_top⟩), by simp⟩

/-- Stabilized by the whole line, every operator `x ↦ t x` has a one-dimensional kernel, although
the kernels of the operators themselves jump. -/
theorem finrank_ker_coprod_rankJump (t : ℝ) :
    finrank ℝ ((rankJump t).coprod (⊤ : Submodule ℝ ℝ).subtypeL).ker = 1 := by
  have h := ContinuousLinearMap.finrank_ker_coprod_eq_index_add_of_surjective _ _
    (surjective_coprod_rankJump t)
  rw [index_rankJump, finrank_top, finrank_self] at h
  exact_mod_cast h

/-- **A line bundle of stabilized kernels across the jump.** Stabilized by the whole line, the
kernels of the operators `x ↦ t x` have continuous local frames with one member along the whole
line, as subspaces of the fibres of the trivial bundle with fibre `ℝ × ℝ`. -/
theorem hasLocalSubbundleFrames_ker_coprod_rankJump :
    letI : TopologicalSpace
        (TotalSpace (ℝ × (⊤ : Submodule ℝ ℝ)) (Trivial (univ : Set ℝ) (ℝ × (⊤ : Submodule ℝ ℝ)))) :=
      Trivial.topologicalSpace _ _
    HasLocalSubbundleFrames (ℝ × (⊤ : Submodule ℝ ℝ)) (Fin 1)
      (E := Trivial (univ : Set ℝ) (ℝ × (⊤ : Submodule ℝ ℝ)))
      fun t : (univ : Set ℝ) ↦ ((rankJump t).coprod (⊤ : Submodule ℝ ℝ).subtypeL).ker :=
  hasLocalSubbundleFrames_ker_coprod_of_surjective continuous_rankJump.continuousOn isOpen_univ
    subset_rfl (fun t _ ↦ isFredholm_rankJump t) (fun t _ ↦ surjective_coprod_rankJump t)
    fun t _ ↦ by simp [index_rankJump]

end TauCeti.FredholmRankJumpExample
