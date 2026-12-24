/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.CovariantDerivative

/-!
# The linear Coulomb slice at a smooth principal connection

Let `M` be a compact Riemannian manifold modelled on `ℝⁿ`, `P → M` a principal `G`-bundle with
connection form `Θ`, and `F` a representation of `G` by linear isometries of an inner product
space. The induced connection `d_Θ` on the associated bundle `P ×_G F` is a metric connection, so
the Coulomb splitting of
`TauCeti/Geometry/Manifold/VectorBundle/Sobolev/DifferentialOperator/CovariantDerivative.lean`
applies to it: for every real `s`

`H^s(T*M ⊗ P ×_G F) = d_Θ H^(s + 1)(P ×_G F) ⊕ ker d_Θ*`

as a topological direct sum
(`TauCeti.AssociatedBundle.isTopCompl_range_ker_sobolevCovariantDerivativeCLM`). For the adjoint
representation, on the Lie algebra of `G` with an `Ad`-invariant inner product, this is the
decomposition

`H^s(T*M ⊗ ad P) = d_Θ H^(s + 1)(ad P) ⊕ ker d_Θ*`

of the tangent space at `Θ` to the space of `H^s` connections. The sections `ξ` of
`H^(s + 1)(ad P)` are the infinitesimal gauge transformations, and the range of `d_Θ` is the space
of the variations `d_Θ ξ` of `Θ` that they induce, the tangent space to the gauge orbit of `Θ`. The
kernel of `d_Θ` on `H^(s + 1)(ad P)` is the space of infinitesimal gauge transformations fixing `Θ`,
and `Θ + ker d_Θ*` is the affine Coulomb slice.

## Main results

* `TauCeti.AssociatedBundle.isTopCompl_range_ker_sobolevCovariantDerivativeCLM`: the splitting for
  the connection induced by a principal connection on an associated bundle.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2 (the slice `A + ker d_A*` and the splitting
  `Ω¹(Σ, ad P) = im d_A ⊕ ker d_A*`).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (Coulomb slices for the action of the gauge group on Sobolev spaces of connections).
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped Manifold ContDiff

namespace TauCeti.AssociatedBundle

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F] [IsIsometricSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]
  [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) 𝓘(ℝ, CoordinateSpace n)]
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}

local instance instIsContMDiffRiemannianBundleOneTangentSpaceSobolevAssociated :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- **The linear Coulomb slice at a smooth principal connection.** Let `Θ` be a connection form on a
principal `G`-bundle `P` over a compact Riemannian manifold `M`, and `F` a representation of `G` by
isometries. For the covariant derivative `d_Θ` induced on `P ×_G F` and every real order `s`,
`H^s(T*M ⊗ P ×_G F) = d_Θ H^(s + 1)(P ×_G F) ⊕ ker d_Θ*` as a topological direct sum. For the
adjoint representation, `TauCeti.Lie.AdjointModule`, with an `Ad`-invariant inner product, this
splits the `ad P`-valued one-forms of class `H^s` into the variations `d_Θ ξ` of `Θ` under the
infinitesimal gauge transformations `ξ ∈ H^(s + 1)(ad P)`, the tangent space to the gauge orbit of
`Θ`, and the direction `ker d_Θ*` of the Coulomb slice `Θ + ker d_Θ*`. The smooth vector bundle
structure is supplied by `TauCeti.AssociatedBundle.contMDiffVectorBundle`. -/
theorem isTopCompl_range_ker_sobolevCovariantDerivativeCLM
    (hΘ : PrincipalBundle.IsConnectionForm Θ)
    (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
      (fun x ↦ AssociatedBundle G P F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] F) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AssociatedBundle G P F x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) (s : ℝ) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ ⊤
    ((covariantDerivative (F := F) Θ).sobolevCovariantDerivativeCLM A B
        (le_refl (s + 1))).range.IsTopCompl
      ((covariantDerivative (F := F) Θ).sobolevFormalAdjointCLM A B
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M)
        (sub_add_cancel s 1).le).ker := by
  have : ContMDiffSMul IG 𝓘(ℝ, F) 1 G F := ContMDiffSMul.of_le (M := F) (m := ∞) (by simp)
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ ⊤
  exact (isMetricCompatible_covariantDerivative
    hΘ).isTopCompl_range_ker_sobolevCovariantDerivativeCLM A B s

end TauCeti.AssociatedBundle
