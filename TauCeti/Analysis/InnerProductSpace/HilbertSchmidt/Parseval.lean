/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# The Hilbert–Schmidt energy in a Parseval family

The Hilbert–Schmidt energy `∑' i, ‖T bᵢ‖ₑ²` of a bounded operator `T` does not depend on the Hilbert
basis `b`. More generally, it can be computed in every family `(eₙ)` that satisfies Parseval's
identity `∑ₙ |⟪eₙ, x⟫|² = ‖x‖²`. Such a family need not be orthonormal, and it may contain zero
vectors: an orthonormal basis padded by zeros to a sequence is an example.

## Main results

* `ContinuousLinearMap.tsum_enorm_sq_apply_eq_hilbertSchmidtEnergy`: `∑' n, ‖T eₙ‖ₑ²` is the
  Hilbert–Schmidt energy of `T`.
* `ContinuousLinearMap.hasSum_sq_norm_apply_of_hasSum_sq_norm_inner`: for an operator of finite
  energy, `∑ₙ ‖T eₙ‖² = ‖T‖_HS²` as a real `HasSum`.
-/

public section

open scoped InnerProductSpace ENNReal

namespace ContinuousLinearMap

variable {𝕜 E F ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **The Hilbert–Schmidt energy in a Parseval family.** If `∑ₙ |⟪eₙ, x⟫|² = ‖x‖²` for every `x`,
then `∑' n, ‖T eₙ‖ₑ²` is the Hilbert–Schmidt energy of `T`. The family `(eₙ)` need not be
orthonormal: an orthonormal basis padded by zeros is an example. -/
theorem tsum_enorm_sq_apply_eq_hilbertSchmidtEnergy (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    {e : κ → E} (he : ∀ x, HasSum (fun n ↦ ‖⟪e n, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2)) :
    ∑' n, ‖T (e n)‖ₑ ^ 2 = T.hilbertSchmidtEnergy b := by
  have := b.completeSpace
  rw [← hilbertSchmidtEnergy_toComplL_comp T b]
  obtain ⟨w, c, -⟩ := exists_hilbertBasis 𝕜 (UniformSpace.Completion F)
  set T' := (UniformSpace.Completion.toComplL : F →L[𝕜] UniformSpace.Completion F) ∘L T with hT'
  have he' (x : E) : ∑' n, ‖⟪e n, x⟫_𝕜‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (he x).summable, (he x).tsum_eq]
  calc ∑' n, ‖T (e n)‖ₑ ^ 2 = ∑' n, ∑' j, ‖⟪c j, T' (e n)⟫_𝕜‖ₑ ^ 2 := by
        simp [c.tsum_eNorm_inner_sq, hT']
    _ = ∑' j, ∑' n, ‖⟪e n, adjoint T' (c j)⟫_𝕜‖ₑ ^ 2 := by
        rw [_root_.tsum_comm]
        simp_rw [adjoint_inner_right, ← ofReal_norm, norm_inner_symm]
    _ = T'.hilbertSchmidtEnergy b := by
        simp_rw [he', ← hilbertSchmidtEnergy_def, hilbertSchmidtEnergy_adjoint _ b c]

/-- For an operator of finite energy and a family `(eₙ)` with `∑ₙ |⟪eₙ, x⟫|² = ‖x‖²` for every `x`,
the squared norms `‖T eₙ‖²` sum in `ℝ` to the squared Hilbert–Schmidt norm. -/
theorem hasSum_sq_norm_apply_of_hasSum_sq_norm_inner [CompleteSpace E] (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) (h : T.hilbertSchmidtEnergy b ≠ ∞) {e : κ → E}
    (he : ∀ x, HasSum (fun n ↦ ‖⟪e n, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2)) :
    HasSum (fun n ↦ ‖T (e n)‖ ^ 2) (T.hilbertSchmidtNorm ^ 2) := by
  have hfin (n : κ) : ‖T (e n)‖ₑ ^ 2 ≠ ∞ := by simp
  rw [← T.tsum_enorm_sq_apply_eq_hilbertSchmidtEnergy b he] at h
  have hs := ENNReal.summable_toReal h
  rw [T.sq_hilbertSchmidtNorm b, ← T.tsum_enorm_sq_apply_eq_hilbertSchmidtEnergy b he,
    ENNReal.tsum_toReal_eq hfin]
  simp_rw [ENNReal.toReal_pow, toReal_eNorm] at hs ⊢
  exact hs.hasSum

end ContinuousLinearMap
