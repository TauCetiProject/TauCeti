/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Regularity read through a local diffeomorphism

Let `φ` be a `Cᵐ` map, `m ≠ 0`, whose derivative at `a` is invertible. If `f ∘ φ` is `Cⁿ` at `a`
for some `n ≤ m`, then `f` is `Cⁿ` at `φ a` (`ContDiffAt.of_comp_right`): near `φ a`, `f` is
`f ∘ φ` composed with the local inverse of `φ`, which is `Cᵐ` by the inverse function theorem
(`ContDiffAt.to_localInverse`). This is how smoothness of a map defined on a surface is read off in
a chart that covers its domain only up to a periodicity, such as the cylindrical chart of an end.
Together with the chain rule, `f ∘ φ` is then `Cⁿ` at `a` exactly when `f` is `Cⁿ` at `φ a`
(`ContDiffAt.contDiffAt_comp_iff`).

The same holds for differentiability at a point, over any nontrivially normed field and for a
complete domain `E`: if `φ` has a strict derivative at `a` that is a continuous linear equivalence,
then `f ∘ φ` is differentiable at `a` exactly when `f` is differentiable at `φ a`
(`HasStrictFDerivAt.differentiableAt_comp_iff`).
-/

public section

namespace ContDiffAt

variable {𝕂 : Type*} [RCLike 𝕂]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕂 G]

/-- **Regularity read through a local diffeomorphism.** If `φ` is `Cᵐ` at `a`, `m ≠ 0`, with an
invertible derivative there, and `f ∘ φ` is `Cⁿ` at `a` for some `n ≤ m`, then `f` is `Cⁿ` at
`φ a`. -/
theorem of_comp_right {f : F → G} {φ : E → F} {L : E ≃L[𝕂] F} {a : E} {m n : WithTop ℕ∞}
    (hf : ContDiffAt 𝕂 n (f ∘ φ) a) (hφ : ContDiffAt 𝕂 m φ a)
    (hφ' : HasFDerivAt φ (L : E →L[𝕂] F) a) (hm : m ≠ 0) (hnm : n ≤ m) :
    ContDiffAt 𝕂 n f (φ a) := by
  rw [← hφ.localInverse_apply_image hφ' hm] at hf
  refine (hf.comp _ ((hφ.to_localInverse hφ' hm).of_le hnm)).congr_of_eventuallyEq ?_
  filter_upwards [(hφ.hasStrictFDerivAt hφ' hm).eventually_right_inverse] with w hw
  exact congrArg f hw.symm

/-- **Precomposition with a local diffeomorphism.** If `φ` is `Cⁿ` at `a`, `n ≠ 0`, with an
invertible derivative there, then `f ∘ φ` is `Cⁿ` at `a` exactly when `f` is `Cⁿ` at `φ a`. -/
theorem contDiffAt_comp_iff {f : F → G} {φ : E → F} {L : E ≃L[𝕂] F} {a : E} {n : WithTop ℕ∞}
    (hφ : ContDiffAt 𝕂 n φ a) (hφ' : HasFDerivAt φ (L : E →L[𝕂] F) a) (hn : n ≠ 0) :
    ContDiffAt 𝕂 n (f ∘ φ) a ↔ ContDiffAt 𝕂 n f (φ a) :=
  ⟨fun hf ↦ hf.of_comp_right hφ hφ' hn le_rfl, fun hf ↦ hf.comp a hφ⟩

end ContDiffAt

namespace HasStrictFDerivAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Differentiability read through a local diffeomorphism.** If `φ` has a strict derivative at `a`
that is a continuous linear equivalence, then `f ∘ φ` is differentiable at `a` exactly when `f` is
differentiable at `φ a`. -/
theorem differentiableAt_comp_iff {f : F → G} {φ : E → F} {L : E ≃L[𝕜] F} {a : E}
    (hφ : HasStrictFDerivAt φ (L : E →L[𝕜] F) a) :
    DifferentiableAt 𝕜 (f ∘ φ) a ↔ DifferentiableAt 𝕜 f (φ a) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp a hφ.differentiableAt⟩
  -- Near `φ a`, `f` is `f ∘ φ` composed with the local inverse of `φ`.
  rw [← hφ.localInverse_apply_image] at hf
  refine (hf.comp _ hφ.to_localInverse.differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [hφ.eventually_right_inverse] with w hw
  exact congrArg f hw.symm

end HasStrictFDerivAt

namespace HasStrictDerivAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Precomposition with a nonzero strict scalar derivative preserves and reflects
differentiability of a normed-space-valued function. -/
theorem differentiableAt_comp_iff {F : 𝕜 → E} {Q : 𝕜 → 𝕜} {a q' : 𝕜}
    (hQ : HasStrictDerivAt Q q' a) (hq' : q' ≠ 0) :
    DifferentiableAt 𝕜 (F ∘ Q) a ↔ DifferentiableAt 𝕜 F (Q a) :=
  (hQ.hasStrictFDerivAt_equiv hq').differentiableAt_comp_iff

/-- The totalized derivative chain rule under a nonzero strict scalar derivative. -/
theorem deriv_comp {F : 𝕜 → E} {Q : 𝕜 → 𝕜} {a q' : 𝕜}
    (hQ : HasStrictDerivAt Q q' a) (hq' : q' ≠ 0) :
    deriv (F ∘ Q) a = q' • deriv F (Q a) := by
  by_cases hF : DifferentiableAt 𝕜 F (Q a)
  · exact (hF.hasDerivAt.scomp a hQ.hasDerivAt).deriv
  · rw [deriv_zero_of_not_differentiableAt hF, smul_zero,
      deriv_zero_of_not_differentiableAt (mt (hQ.differentiableAt_comp_iff hq').mp hF)]

end HasStrictDerivAt
