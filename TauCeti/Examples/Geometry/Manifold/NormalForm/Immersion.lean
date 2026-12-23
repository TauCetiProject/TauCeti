/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Analysis.Normed.Lp.Shift
public import TauCeti.Examples.Analysis.Normed.Lp.Diagonal.HarmonicDiagonal
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.NormalForm.Immersion

/-!
# Checks of the immersion theorem on Banach manifolds

Two operators test `ContMDiff.isImmersionOfComplement_iff` between infinite-dimensional spaces.

* **An injective derivative is not enough.** The diagonal map `j = diag(1/(n + 1))` of `ℓ²(ℕ, 𝕜)`
  (`TauCeti.Examples.HarmonicDiagonal.j`) is analytic and its derivative, which is `j` at every
  point, is injective. It is not an immersion at any point, for instance at `0`, since the
  derivative of an immersion has a continuous left inverse.
* **The unilateral shift.** The shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)` of `ℓᵖ(ℕ, 𝕜)`,
  `1 ≤ p ≤ ∞`, is an immersion whose complement is the line spanned by `e₀`.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Proposition 3.3(2) and Remarks 3.6(2).
-/

public section

noncomputable section

open Function Manifold
open scoped ENNReal Manifold lp

namespace TauCeti.Examples.HarmonicDiagonal

variable {𝕜 : Type*} [RCLike 𝕜] {n : WithTop ℕ∞}

/-- `j` is `C^n` for every `n`. -/
theorem contMDiff_j : ContMDiff 𝓘(𝕜, L2 𝕜) 𝓘(𝕜, L2 𝕜) n (j 𝕜) :=
  (j 𝕜).contDiff.contMDiff

/-- The derivative of `j` is injective at every point. -/
theorem injective_mfderiv_j (u : L2 𝕜) :
    Injective (mfderiv 𝓘(𝕜, L2 𝕜) 𝓘(𝕜, L2 𝕜) (j 𝕜) u) := by
  rw [ContinuousLinearMap.mfderiv_eq]
  exact injective_j

/-- `j` is not an immersion at any point, although it is `C^n` for every `n` (`contMDiff_j`) and
its derivative is injective at every point (`injective_mfderiv_j`). -/
theorem not_isImmersionAt_j (hn : n ≠ 0) (u : L2 𝕜) :
    ¬ IsImmersionAt 𝓘(𝕜, L2 𝕜) 𝓘(𝕜, L2 𝕜) n (j 𝕜) u := fun h ↦ by
  have hj := isDiffImmersionAt_iff.1 (h.isDiffImmersionAt hn)
  rw [ContinuousLinearMap.mfderiv_eq] at hj
  exact not_hasLeftInverse_j hj

end TauCeti.Examples.HarmonicDiagonal

namespace TauCeti.Examples.UnilateralShift

variable (𝕜 : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The line spanned by `e₀` is a topological complement of the range of the unilateral shift. -/
theorem isTopCompl_span_single_range_rightShift [NontriviallyNormedField 𝕜] :
    (𝕜 ∙ (lp.single p 0 1 : ℓ^p(ℕ, 𝕜))).IsTopCompl (lp.rightShift 𝕜 𝕜 p).range := by
  have hspan : (𝕜 ∙ (lp.single p 0 1 : ℓ^p(ℕ, 𝕜))) =
      (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ ↦ 𝕜) p 0).range := by
    ext f
    simp [Submodule.mem_span_singleton, ← lp.single_smul]
  have h := ((lp.rightShift 𝕜 𝕜 p).isTopCompl_range_ker_of_leftInverse (lp.leftShift 𝕜 𝕜 p)
    (lp.leftInverse_leftShift_rightShift 𝕜 𝕜 p)).symm
  rwa [lp.ker_leftShift, ← hspan] at h

/-- The unilateral shift of `ℓᵖ(ℕ, 𝕜)` is a `C^n` immersion for every `n`, with complement the
line spanned by `e₀`. -/
theorem isImmersionOfComplement_rightShift [RCLike 𝕜] {n : WithTop ℕ∞} :
    IsImmersionOfComplement (𝕜 ∙ (lp.single p 0 1 : ℓ^p(ℕ, 𝕜)))
      𝓘(𝕜, ℓ^p(ℕ, 𝕜)) 𝓘(𝕜, ℓ^p(ℕ, 𝕜)) n (lp.rightShift 𝕜 𝕜 p) := by
  refine IsImmersionOfComplement.of_le (m := ⊤) (((lp.rightShift 𝕜 𝕜 p).contDiff.contMDiff
    |>.isImmersionOfComplement_iff le_top).2 fun x ↦ ?_) le_top
  rw [ContinuousLinearMap.mfderiv_eq]
  exact ⟨⟨lp.leftShift 𝕜 𝕜 p, lp.leftInverse_leftShift_rightShift 𝕜 𝕜 p⟩, _,
    isTopCompl_span_single_range_rightShift 𝕜 p, ⟨.refl 𝕜 _⟩⟩

end TauCeti.Examples.UnilateralShift
