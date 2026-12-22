/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Bases

/-!
# Block bases of Schauder bases

A sequence of nonzero vectors supported on successive finite intervals of a Schauder basis
is a Schauder basis of its closed linear span. We express support in `[u i, u (i+1))` by
requiring the initial projection at the left endpoint to kill the vector and the one at the
right endpoint to fix it. Neither normalization nor a separate growth condition on `u` is needed.

The initial projections of `SchauderBasis.blockBasis` are restrictions of the ambient projections
at the block boundaries. Thus passing to blocks does not increase the basis constant in a Banach
space. As in the single-vector case `SchauderBasis.subsequence`, the closed-span argument uses
`ContinuousLinearMap.eqOn_closure_span` and conditional convergence, not unconditionality.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Chapter 1 (basic sequences).
-/

public section

noncomputable section

open Filter Set

namespace SchauderBasis

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (b : SchauderBasis 𝕜 E) (v : ℕ → E) (u : ℕ → ℕ) (hv : ∀ i, v i ≠ 0)
  (hs : ∀ i, b.proj (u i) (v i) = 0 ∧ b.proj (u (i + 1)) (v i) = v i)

include hv hs in
private theorem strictMono_blockEndpoints : StrictMono u := by
  refine strictMono_nat_of_lt_succ fun i ↦ lt_of_not_ge fun h ↦ hv i ?_
  have he := b.proj_comp (u (i + 1)) (u i) (v i)
  rw [(hs i).1, map_zero, min_eq_left h, (hs i).2] at he
  exact he.symm

include hv hs in
private theorem proj_apply_block (n i : ℕ) :
    b.proj (u n) (v i) = if i < n then v i else 0 := by
  have hu := (b.strictMono_blockEndpoints v u hv hs).monotone
  split_ifs with h
  · have he := b.proj_comp (u n) (u (i + 1)) (v i)
    rwa [(hs i).2, min_eq_right (hu h), (hs i).2] at he
  · have he := b.proj_comp (u n) (u i) (v i)
    rw [(hs i).1, map_zero, min_eq_left (hu (not_lt.mp h))] at he
    exact he.symm

include hv hs in
private theorem exists_blockCoord (i : ℕ) :
    ∃ f : StrongDual 𝕜 E, ∀ j, f (v j) = (Pi.single j (1 : 𝕜) : ℕ → 𝕜) i := by
  -- A nonzero coordinate detects the block. First project onto its interval so that the
  -- functional vanishes on all the other blocks.
  have h := (hs i).2.trans_ne (hv i)
  rw [proj_apply] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hki : b.coord k (v i) ≠ 0 := left_ne_zero_of_smul hk
  refine ⟨(b.coord k (v i))⁻¹ • (b.coord k).comp (b.proj (u (i + 1)) - b.proj (u i)), fun j ↦ ?_⟩
  rcases lt_trichotomy j i with hji | rfl | hij
  · simp [b.proj_apply_block v u hv hs, hji, hji.trans (Nat.lt_succ_self i), hji.ne.symm]
  · simp [b.proj_apply_block v u hv hs, hki]
  · simp [b.proj_apply_block v u hv hs, hij.not_gt, hij.not_ge, hij.ne]

include hv hs in
private theorem exists_blockBasis :
    ∃ c : SchauderBasis 𝕜 (Submodule.span 𝕜 (range v)).topologicalClosure,
      (∀ i, (c i : E) = v i) ∧ ∀ n x, (c.proj n x : E) = b.proj (u n) (x : E) := by
  choose f hf using b.exists_blockCoord v u hv hs
  have hsum (n : ℕ) (x : (Submodule.span 𝕜 (range v)).topologicalClosure) :
      ∑ i ∈ Finset.range n, f i x • v i = b.proj (u n) x := by
    have he : EqOn (∑ i ∈ Finset.range n, (f i).smulRight (v i) : E →L[𝕜] E)
        (b.proj (u n)) (range v) := by
      rintro _ ⟨j, rfl⟩
      simp [_root_.sum_apply, hf, Pi.single_apply, b.proj_apply_block v u hv hs]
    simpa only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply] using
      ContinuousLinearMap.eqOn_closure_span he x.property
  let c : SchauderBasis 𝕜 (Submodule.span 𝕜 (range v)).topologicalClosure :=
    { basis := fun i ↦ ⟨v i, Submodule.le_topologicalClosure _
        (Submodule.subset_span (mem_range_self i))⟩
      coord := fun i ↦ (f i).comp (Submodule.subtypeL _)
      ortho := fun i j ↦ by simp [hf, Pi.single_apply]
      expansion := fun x ↦ by
        rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
        apply tendsto_subtype_rng.mpr
        have hu := b.strictMono_blockEndpoints v u hv hs
        simpa only [Function.comp_def, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hsum] using
          (b.tendsto_proj (x : E)).comp hu.tendsto_atTop }
  refine ⟨c, fun _ ↦ rfl, fun n x ↦ ?_⟩
  rw [proj_apply, Submodule.coe_sum]
  simpa only [c, Submodule.coe_smul_of_tower, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply] using hsum n x

/-- The basis of the closed span of nonzero blocks `v i` of `b` supported in the successive
intervals `[u i, u (i+1))`. The blocks may have gaps and arbitrary nonzero scalings. -/
def blockBasis : SchauderBasis 𝕜 (Submodule.span 𝕜 (range v)).topologicalClosure :=
  (b.exists_blockBasis v u hv hs).choose

/-- The vectors of the block basis are the given blocks. -/
@[simp]
theorem coe_blockBasis_apply (i : ℕ) : (b.blockBasis v u hv hs i : E) = v i :=
  (b.exists_blockBasis v u hv hs).choose_spec.1 i

/-- Cutting off before block `n` agrees with cutting off the original expansion at `u n`. -/
@[simp↓] -- Restrict the projection before `proj_apply` expands it into a sum.
theorem coe_blockBasis_proj (n : ℕ) (x : (Submodule.span 𝕜 (range v)).topologicalClosure) :
    ((b.blockBasis v u hv hs).proj n x : E) = b.proj (u n) (x : E) :=
  (b.exists_blockBasis v u hv hs).choose_spec.2 n x

/-- The component along a block is the difference of the ambient endpoint projections. -/
theorem blockBasis_coord_smul (i : ℕ) (x : (Submodule.span 𝕜 (range v)).topologicalClosure) :
    (b.blockBasis v u hv hs).coord i x • v i =
      b.proj (u (i + 1)) (x : E) - b.proj (u i) (x : E) := by
  rw [← b.coe_blockBasis_proj v u hv hs, ← b.coe_blockBasis_proj v u hv hs]
  simp only [proj_apply, Finset.sum_range_succ, Submodule.coe_add, Submodule.coe_smul_of_tower,
    coe_blockBasis_apply, add_sub_cancel_left]

/-- On the block span, every ambient coordinate in the `i`-th interval is a fixed multiple
of the `i`-th block coordinate. -/
theorem coord_eq_blockBasis_coord_mul (i k : ℕ) (hk : k ∈ Ico (u i) (u (i + 1)))
    (x : (Submodule.span 𝕜 (range v)).topologicalClosure) :
    b.coord k (x : E) = (b.blockBasis v u hv hs).coord i x * b.coord k (v i) := by
  have h := congrArg (b.coord k) (b.blockBasis_coord_smul v u hv hs i x)
  simpa [proj_apply, b.ortho, Pi.single_apply, hk.2, not_lt.mpr hk.1] using h.symm

/-- Any nonzero coordinate in a block recovers the block coefficient by division. -/
theorem blockBasis_coord_apply (i k : ℕ) (hne : b.coord k (v i) ≠ 0)
    (x : (Submodule.span 𝕜 (range v)).topologicalClosure) :
    (b.blockBasis v u hv hs).coord i x = b.coord k (x : E) / b.coord k (v i) := by
  have hk : k ∈ Ico (u i) (u (i + 1)) := by
    simpa [proj_apply, b.ortho, Pi.single_apply, hne, Ne.symm hne] using
      And.intro (congrArg (b.coord k) (hs i).1) (congrArg (b.coord k) (hs i).2)
  exact (eq_div_iff hne).2 (b.coord_eq_blockBasis_coord_mul v u hv hs i k hk x).symm

/-- Restricting the endpoint projection to the block span cannot increase its norm. -/
theorem norm_blockBasis_proj_le (n : ℕ) :
    ‖(b.blockBasis v u hv hs).proj n‖ ≤ ‖b.proj (u n)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simpa only [← Submodule.norm_coe, coe_blockBasis_proj] using
    (b.proj (u n)).le_opNorm (x : E)

/-- The basis constant of a block basis does not exceed that of the original basis. -/
theorem blockBasis_nnNormProjBound_le [CompleteSpace E] :
    (b.blockBasis v u hv hs).nnNormProjBound ≤ b.nnNormProjBound := by
  apply ciSup_le
  intro n
  exact_mod_cast (b.norm_blockBasis_proj_le v u hv hs n).trans
    (b.norm_proj_le_nnNormProjBound (u n))

end SchauderBasis
