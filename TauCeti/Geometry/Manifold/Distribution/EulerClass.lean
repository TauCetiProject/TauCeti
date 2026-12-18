/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.VectorBundle
public import TauCeti.Topology.VectorBundle.Orientation.FiberwiseEquiv

/-!
# Naturality of the Euler class of an oriented distribution

A continuous distribution `D` of rank `k` on a real manifold `M`, with the topology of a subspace
of the tangent bundle, is a vector bundle with model fibre `Fin k → ℝ`
(`TauCeti.IsContMDiffDistribution.fiberBundle`), so an orientation of it has an Euler class. This
file shows that the Euler class is natural under `C¹` maps whose differential matches two oriented
distributions. Let `f : M → N` be `C¹`, let `D` and `D'` be distributions on `M` and `N`, and let
`L x : D x ≃ D' (f x)` be linear isomorphisms which are restrictions of the differentials,
`L x v = df_x v`, carrying the orientation of `D` at `x` to that of `D'` at `f x`. Then `f` pulls
the Euler class of `D'` back to the Euler class of `D`
(`TauCeti.IsContMDiffDistribution.eulerClass_eq_singularCohomologyMap_of_mfderiv`), in
singular cohomology with integral coefficients, every torsion class kept.

The maps `L x` form a continuous bundle map `D → D'` over `f`: read in the tangent bundles, which
contain the distributions as subspaces, it is the tangent map of `f`, which is continuous because
`f` is `C¹`. So the naturality of the Euler class under orientation-preserving bundle maps
(`TauCeti.VectorBundleOrientation.eulerClass_eq_singularCohomologyMap_of_fiberwise`) applies. This
is how the Euler class of the vertical bundle of a mapping torus is transported along a map of
mapping tori over the circle.

## Main results

* `TauCeti.IsContMDiffDistribution.eulerClass_eq_singularCohomologyMap_of_mfderiv`: a `C¹` map
  whose differential restricts to orientation-preserving isomorphisms between two oriented
  distributions pulls the Euler class of the second back to the Euler class of the first.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (naturality of the Euler class).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti

namespace IsContMDiffDistribution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {n n' : ℕ∞ω} {k k' m : ℕ}
  {D : Π x : M, Submodule ℝ (TangentSpace I x)} {D' : Π y : N, Submodule ℝ (TangentSpace J y)}

/-- **Naturality of the Euler class of an oriented distribution.** Let `f : M → N` be `C¹`, and
let `L x : D x ≃ D' (f x)` be linear isomorphisms between the fibres of two continuous
distributions which are restrictions of the differentials of `f`, carrying the orientation `o` of
`D` to the orientation `o'` of `D'`. Then the Euler class of `(D, o)` is the pull-back along `f` of
the Euler class of `(D', o')`. -/
theorem eulerClass_eq_singularCohomologyMap_of_mfderiv (hD : IsContMDiffDistribution I n k D)
    (hD' : IsContMDiffDistribution J n' k' D') {f : M → N} (hf : ContMDiff I J 1 f)
    (L : ∀ x, D x ≃ₗ[ℝ] D' (f x))
    (hL : ∀ x (v : D x), (L x v : TangentSpace J (f x)) = mfderiv I J f x v)
    (o : letI := hD.fiberBundle; haveI := hD.vectorBundle
      VectorBundleOrientation (Fin k → ℝ) (fun x ↦ D x) (Fin (m + 1)))
    (o' : letI := hD'.fiberBundle; haveI := hD'.vectorBundle
      VectorBundleOrientation (Fin k' → ℝ) (fun y ↦ D' y) (Fin (m + 1)))
    (hk : finrank ℝ (Fin k → ℝ) = m + 1) (hk' : finrank ℝ (Fin k' → ℝ) = m + 1)
    (ho : ∀ x, Orientation.map (Fin (m + 1)) (L x) (o x) = o' (f x)) :
    letI := hD.fiberBundle; haveI := hD.vectorBundle
    letI := hD'.fiberBundle; haveI := hD'.vectorBundle
    o.eulerClass hk =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) (m + 1)
        (o'.eulerClass hk') := by
  let := hD.fiberBundle
  have := hD.vectorBundle
  let := hD'.fiberBundle
  have := hD'.vectorBundle
  -- The maps `L x` form a continuous bundle map over `f`: read in the tangent bundles, which carry
  -- the distributions as subspaces, it is the tangent map of `f`.
  have hcont : Continuous fun v : TotalSpace (Fin k → ℝ) (fun x ↦ D x) ↦
      TotalSpace.mk' (Fin k' → ℝ) (E := fun y ↦ D' y) (f v.proj)
        ((L v.proj).toContinuousLinearEquiv v.snd) := by
    refine (isEmbedding_totalSpace_subbundle E' (Fin k' → ℝ) D').continuous_iff.2 ?_
    refine ((hf.continuous_tangentMap le_rfl).comp
      (isEmbedding_totalSpace_subbundle E (Fin k → ℝ) D).continuous).congr fun v ↦ ?_
    -- Both sides lie over `f v.proj`; their vectors are `df (v.snd)` and `L v.snd`.
    exact congrArg (TotalSpace.mk (f v.proj)) (hL v.proj v.snd).symm
  exact o'.eulerClass_eq_singularCohomologyMap_of_fiberwise hk' o hk hcont fun x ↦ by
    rw [LinearEquiv.toLinearEquiv_toContinuousLinearEquiv]
    exact ho x

end IsContMDiffDistribution

end TauCeti
