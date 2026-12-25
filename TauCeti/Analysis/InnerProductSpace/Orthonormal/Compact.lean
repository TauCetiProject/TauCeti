/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Closedness and compactness of orthonormal families

For an inner product space `E` over `𝕜`, `{f : ι → E | Orthonormal 𝕜 f}` is closed in the product
topology (`TauCeti.isClosed_setOfPred_orthonormal`), and compact when `E` is finite-dimensional
(`TauCeti.isCompact_setOfPred_orthonormal`). By compactness, a bilinear form which is arbitrarily
small on orthonormal `ι`-tuples vanishes on one of them
(`LinearMap.BilinForm.exists_orthonormal_forall_apply_eq_zero`). If the form is nondegenerate, the
tuple has at most half as many members as the dimension
(`LinearMap.BilinForm.Nondegenerate.two_mul_card_le_finrank_of_forall_exists_orthonormal`).

## References

* N. Bourbaki, *Topological Vector Spaces*, Chapters 1–5, Springer (1987), Chapter V, §2.
-/

public section

open Filter Set
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 ι E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The set of orthonormal `ι`-tuples is closed in the product topology. -/
theorem isClosed_setOfPred_orthonormal : IsClosed {f : ι → E | Orthonormal 𝕜 f} := by
  have heq : {f : ι → E | Orthonormal 𝕜 f} = (⋂ i : ι, {f : ι → E | ‖f i‖ = 1}) ∩
      (⋂ (i : ι) (j : ι) (_ : i ≠ j), {f : ι → E | ⟪f i, f j⟫_𝕜 = 0}) := by
    ext f; simp only [mem_ofPred_eq, Orthonormal, mem_inter_iff, mem_iInter]; rfl
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_eq (continuous_norm.comp (continuous_apply i))
    continuous_const).inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (Continuous.inner (continuous_apply i) (continuous_apply j)) continuous_const)

/-- On a finite-dimensional inner product space, the set of orthonormal `ι`-tuples is compact. -/
theorem isCompact_setOfPred_orthonormal [FiniteDimensional 𝕜 E] :
    IsCompact {f : ι → E | Orthonormal 𝕜 f} := by
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  exact (isCompact_univ_pi fun _ : ι ↦ isCompact_closedBall (0 : E) 1).of_isClosed_subset
    isClosed_setOfPred_orthonormal fun f hf i _ ↦ by simp [(hf.1 i).le]

end TauCeti

namespace LinearMap.BilinForm

variable {𝕜 ι E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {B : LinearMap.BilinForm 𝕜 E}

/-- **A bilinear form which is arbitrarily small on orthonormal `ι`-tuples vanishes on one of
them.** The space is finite-dimensional, so the set of orthonormal `ι`-tuples is compact. -/
theorem exists_orthonormal_forall_apply_eq_zero
    (h : ∀ ε > 0, ∃ f : ι → E, Orthonormal 𝕜 f ∧ ∀ i j, ‖B (f i) (f j)‖ ≤ ε) :
    ∃ f : ι → E, Orthonormal 𝕜 f ∧ ∀ i j, B (f i) (f j) = 0 := by
  let t (n : ℕ) : Set (ι → E) :=
    {f | Orthonormal 𝕜 f} ∩ {f | ∀ i j, ‖B (f i) (f j)‖ ≤ 1 / ((n : ℝ) + 1)}
  have htcl (n : ℕ) : IsClosed (t n) := by
    refine TauCeti.isClosed_setOfPred_orthonormal.inter ?_
    simp only [ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
    exact (B.toContinuousBilinearMap.continuous₂.comp (f := fun f : ι → E ↦ (f i, f j))
      (by fun_prop)).norm
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun n ↦ inter_subset_inter_right _ fun f hf i j ↦
      (hf i j).trans (by exact_mod_cast Nat.one_div_le_one_div n.le_succ))
    (fun n ↦ h _ Nat.one_div_pos_of_nat)
    (TauCeti.isCompact_setOfPred_orthonormal.of_isClosed_subset (htcl 0) inter_subset_left) htcl
  rw [mem_iInter] at hf
  exact ⟨f, (hf 0).1, fun i j ↦ norm_le_zero_iff.1 <|
    ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ (hf n).2 i j⟩

/-- **Orthonormal tuples on which a nondegenerate bilinear form is arbitrarily small have at most
half as many members as the dimension.** The form vanishes on the span of one such tuple. -/
theorem Nondegenerate.two_mul_card_le_finrank_of_forall_exists_orthonormal [Fintype ι]
    (hB : B.Nondegenerate)
    (h : ∀ ε > 0, ∃ f : ι → E, Orthonormal 𝕜 f ∧ ∀ i j, ‖B (f i) (f j)‖ ≤ ε) :
    2 * Fintype.card ι ≤ Module.finrank 𝕜 E := by
  obtain ⟨f, hf, h0⟩ := exists_orthonormal_forall_apply_eq_zero h
  rw [← finrank_span_eq_card hf.linearIndependent]
  exact two_mul_finrank_le_finrank_of_le_orthogonal hB fun w hw ↦
    mem_orthogonal_iff.2 fun v hv ↦ apply_eq_zero_of_mem_span (by simpa using h0) hv hw

end LinearMap.BilinForm
