/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.Distribution
import TauCeti.Geometry.Manifold.VectorBundle.ConstantRank

/-!
# The kernel of a vector-valued one-form of full rank

Let `α` be a smooth one-form on a manifold `M` modelled on a finite-dimensional space `E`, with
values in a normed space `F`. Through `TauCeti.SmoothForm.degreeOneEquiv`, `α` is a smooth bundle
map from the tangent bundle to the trivial bundle with fibre `F`. If `α_x` is onto `F` at every
point, its kernels form a smooth distribution of rank `dim E - dim F`
(`TauCeti.SmoothForm.isContMDiffDistribution_ker_degreeOneEquiv`): the kernels of a fibrewise
surjective smooth bundle map have smooth local frames
(`TauCeti.exists_isSubbundleFrameOn_ker_of_surjective`).

For example the horizontal distribution of a connection form on a principal bundle is the kernel
of a one-form with values in the Lie algebra which is onto at every point.

## Main results

* `TauCeti.SmoothForm.isContMDiffDistribution_ker_degreeOneEquiv`: the kernel of a smooth
  `F`-valued one-form which is onto at every point is a `C^n` distribution of rank
  `dim E - dim F`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Theorem 10.34 (kernels of constant-rank bundle homomorphisms).
-/

public section

open Bundle Function Module
open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The kernel of a one-form which is onto at every point is a smooth distribution.** If a smooth
`F`-valued one-form `α` maps every tangent space onto `F`, its kernels `x ↦ ker α_x` form a `C^n`
distribution of rank `dim E - dim F`, for every `n ≤ ∞` such that `M` is `C^(n + 1)`. -/
theorem isContMDiffDistribution_ker_degreeOneEquiv {n : ℕ∞ω} [ENat.LEInfty n]
    [IsManifold I (n + 1) M] {α : SmoothForm I M F 1} (hα : ∀ x, Surjective (degreeOneEquiv α x)) :
    IsContMDiffDistribution I n (finrank ℝ E - finrank ℝ F) fun x ↦ (degreeOneEquiv α x).ker := by
  let : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine isContMDiffDistribution_iff.2 fun x₀ ↦ ?_
  obtain ⟨U, -, hU, hx₀U, X, hX, hXs⟩ := exists_isSubbundleFrameOn_ker_of_surjective
    (I := I) (E₂ := Trivial M F) isOpen_univ
    ((degreeOneEquiv α).contMDiff.of_le (ENat.LEInfty.out (m := n))).contMDiffOn
    (fun x _ ↦ hα x) (Set.mem_univ x₀)
  exact ⟨U, hU, hx₀U, X, ⟨hXs, hX.linearIndependent, hX.span_eq⟩⟩

end TauCeti.SmoothForm
