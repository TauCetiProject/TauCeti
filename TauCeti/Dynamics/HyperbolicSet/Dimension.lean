/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Closed
public import TauCeti.Topology.VectorBundle.ClosedComplementRank
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.LocallyConstant.Basic

/-!
# The dimensions of the stable and unstable subspaces are locally constant

Let `Λ` be a closed set, mapped into itself by `f` and by `f⁻¹`, carrying a hyperbolic splitting
of a `C¹` diffeomorphism `f` of a manifold modelled on a finite-dimensional space, for a continuous
Riemannian metric. The stable and unstable bundles over `Λ` are closed in the tangent bundle
(`TauCeti.HyperbolicSplitting.isClosed_stableBundle`,
`TauCeti.HyperbolicSplitting.isClosed_unstableBundle`) and complementary at every point, so
`x ↦ dim E^s_x` and `x ↦ dim E^u_x` are locally constant on `Λ`
(`TauCeti.HyperbolicSplitting.isLocallyConstant_finrank_stable`,
`TauCeti.HyperbolicSplitting.isLocallyConstant_finrank_unstable`), by
`TauCeti.eventually_finrank_eq_of_isClosed_of_isCompl`. This holds in particular on every
hyperbolic set of a diffeomorphism of a Hausdorff manifold
(`TauCeti.IsHyperbolicSet.isLocallyConstant_finrank_stable`).

The dimension need not be constant: for a saddle and a sink in two components it takes two
values.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

open Bundle Filter Function Module Set
open scoped Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

namespace HyperbolicSplitting

variable {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M} (S : HyperbolicSplitting I f Λ)

/-- Near each point of a closed set with a hyperbolic splitting that `f⁻¹` maps into itself,
`dim E^s` is constant. -/
theorem eventually_finrank_stable_eq (hΛ : IsClosed Λ) (hf : MapsTo f.symm Λ Λ) (x : Λ) :
    ∀ᶠ y in 𝓝 (x : M), ∀ hy : y ∈ Λ,
      finrank ℝ (S.stable ⟨y, hy⟩) = finrank ℝ (S.stable x) :=
  eventually_finrank_eq_of_isClosed_of_isCompl
    (S.stableBundle_eq_subspaceFamilySet ▸ S.isClosed_stableBundle hΛ)
    (S.unstableBundle_eq_subspaceFamilySet ▸ S.isClosed_unstableBundle hΛ hf) S.isCompl x

/-- Near each point of a closed set with a hyperbolic splitting that `f⁻¹` maps into itself,
`dim E^u` is constant. -/
theorem eventually_finrank_unstable_eq (hΛ : IsClosed Λ) (hf : MapsTo f.symm Λ Λ) (x : Λ) :
    ∀ᶠ y in 𝓝 (x : M), ∀ hy : y ∈ Λ,
      finrank ℝ (S.unstable ⟨y, hy⟩) = finrank ℝ (S.unstable x) :=
  eventually_finrank_eq_of_isClosed_of_isCompl
    (S.unstableBundle_eq_subspaceFamilySet ▸ S.isClosed_unstableBundle hΛ hf)
    (S.stableBundle_eq_subspaceFamilySet ▸ S.isClosed_stableBundle hΛ)
    (fun y ↦ (S.isCompl y).symm) x

/-- **Local constancy of `dim E^s`.** On a closed set with a hyperbolic splitting that `f⁻¹` maps
into itself, `x ↦ dim E^s_x` is locally constant. -/
theorem isLocallyConstant_finrank_stable (hΛ : IsClosed Λ) (hf : MapsTo f.symm Λ Λ) :
    IsLocallyConstant fun x : Λ ↦ finrank ℝ (S.stable x) :=
  IsLocallyConstant.of_eventually_subtype (S.eventually_finrank_stable_eq hΛ hf)

/-- **Local constancy of `dim E^u`.** On a closed set with a hyperbolic splitting that `f⁻¹` maps
into itself, `x ↦ dim E^u_x` is locally constant. -/
theorem isLocallyConstant_finrank_unstable (hΛ : IsClosed Λ) (hf : MapsTo f.symm Λ Λ) :
    IsLocallyConstant fun x : Λ ↦ finrank ℝ (S.unstable x) :=
  IsLocallyConstant.of_eventually_subtype (S.eventually_finrank_unstable_eq hΛ hf)

end HyperbolicSplitting

variable [T2Space M] {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}

/-- On a hyperbolic set of a diffeomorphism of a Hausdorff manifold modelled on a
finite-dimensional space, `x ↦ dim E^s_x` is locally constant. -/
theorem IsHyperbolicSet.isLocallyConstant_finrank_stable (h : IsHyperbolicSet I f Λ)
    (S : HyperbolicSplitting I f Λ) : IsLocallyConstant fun x : Λ ↦ finrank ℝ (S.stable x) :=
  S.isLocallyConstant_finrank_stable h.isCompact.isClosed h.mapsTo_symm

/-- On a hyperbolic set of a diffeomorphism of a Hausdorff manifold modelled on a
finite-dimensional space, `x ↦ dim E^u_x` is locally constant. -/
theorem IsHyperbolicSet.isLocallyConstant_finrank_unstable (h : IsHyperbolicSet I f Λ)
    (S : HyperbolicSplitting I f Λ) : IsLocallyConstant fun x : Λ ↦ finrank ℝ (S.unstable x) :=
  S.isLocallyConstant_finrank_unstable h.isCompact.isClosed h.mapsTo_symm

end TauCeti
