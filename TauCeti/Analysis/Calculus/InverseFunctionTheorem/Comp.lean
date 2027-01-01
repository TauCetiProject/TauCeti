/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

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
(`HasStrictFDerivAt.differentiableAt_comp_iff`). The chain rule for `f ∘ φ` at `a` therefore holds
for every `f`, differentiable or not (`HasStrictFDerivAt.fderiv_comp_of_equiv`). For a function `h`
of one variable with a nonzero strict derivative `h'` at `x` it reads `(f ∘ h)′(x) = h' • f′(h x)`
(`HasStrictDerivAt.deriv_scomp_of_ne_zero`).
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

/-- **The chain rule for a local diffeomorphism.** If `φ` has a strict derivative `L` at `a` that is
a continuous linear equivalence, then the derivative of `f ∘ φ` at `a` is that of `f` at `φ a`
composed with `L`, for every `f`: if `f` is not differentiable at `φ a`, then `f ∘ φ` is not
differentiable at `a` and both sides are `0`. -/
theorem fderiv_comp_of_equiv {φ : E → F} {L : E ≃L[𝕜] F} {a : E}
    (hφ : HasStrictFDerivAt φ (L : E →L[𝕜] F) a) (f : F → G) :
    fderiv 𝕜 (f ∘ φ) a = (fderiv 𝕜 f (φ a)).comp (L : E →L[𝕜] F) := by
  by_cases hf : DifferentiableAt 𝕜 f (φ a)
  · exact (hf.hasFDerivAt.comp a hφ.hasFDerivAt).fderiv
  · rw [fderiv_zero_of_not_differentiableAt hf, ContinuousLinearMap.zero_comp,
      fderiv_zero_of_not_differentiableAt (mt hφ.differentiableAt_comp_iff.1 hf)]

end HasStrictFDerivAt

/-- **The chain rule for a locally invertible function of one variable.** If `h` has a nonzero
strict derivative `h'` at `x`, then `(f ∘ h)′(x) = h' • f′(h x)` for every `f`: if `f` is not
differentiable at `h x`, then `f ∘ h` is not differentiable at `x` and both sides are `0`. -/
theorem HasStrictDerivAt.deriv_scomp_of_ne_zero {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {h : 𝕜 → 𝕜} {h' x : 𝕜}
    (hh : HasStrictDerivAt h h' x) (h0 : h' ≠ 0) (f : 𝕜 → F) :
    deriv (f ∘ h) x = h' • deriv f (h x) := by
  rw [← fderiv_apply_one_eq_deriv, (hh.hasStrictFDerivAt_equiv h0).fderiv_comp_of_equiv f]
  simp
