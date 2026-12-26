/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.Covering.SimplyConnected

/-!
# Proper holomorphic maps between Riemann surfaces

A map is *proper* (Mathlib's `IsProperMap`) when it is continuous and closed with compact fibres;
into a Hausdorff Riemann surface this means that preimages of compact sets are compact. For a
holomorphic map `f : X → Y` between Riemann surfaces which is constant near no point, the fibres of
a proper map are finite and the number of preimages of a point counted with local multiplicity is
locally constant; over a connected `Y` it is the degree of `f`
(`TauCeti.RiemannSurface.fiberMultiplicitySum_eq_degree_of_isProperMap` in
`TauCeti.Analysis.Complex.RiemannSurface.Degree`, which also proves multiplicativity of the degree
and the characterisation of degree one for proper maps). This file collects further properties of
proper maps with arbitrary source, which is the setting of a holomorphic map between two domains of
the Riemann sphere `f : U → V` with `U` not the whole sphere: such a source is never compact.

* **Nonconstancy.** A proper holomorphic map from a connected noncompact Riemann surface is
  constant near no point.
* **Degree.** The degree of a proper holomorphic map to a connected surface which is constant near
  no point is positive when the source is nonempty, bounds every local multiplicity, and is the
  number of points of a fibre exactly when every local multiplicity on that fibre is `1`.
* **Unbranched maps.** A proper holomorphic map all of whose local multiplicities are `1` is a
  covering map. If moreover the source is connected and the target simply connected, its degree
  is one.

## Main results

* `TauCeti.RiemannSurface.not_eventuallyConst_of_isProperMap`: nonconstancy for a connected
  noncompact source.
* `TauCeti.RiemannSurface.degree_pos_of_isProperMap`,
  `TauCeti.RiemannSurface.localMultiplicity_le_degree_of_isProperMap` and
  `TauCeti.RiemannSurface.ncard_preimage_singleton_eq_degree_iff_of_isProperMap`.
* `TauCeti.RiemannSurface.isCoveringMap_of_isProperMap_of_forall_localMultiplicity_eq_one` and,
  also in the namespace `TauCeti.RiemannSurface`,
  `degree_eq_one_of_isProperMap_of_forall_localMultiplicity_eq_one_of_simplyConnectedSpace`.

## References

* J. Milnor, *Dynamics in One Complex Variable*, third edition, Annals of Mathematics Studies 160,
  Princeton University Press, 2006, Appendix E.
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §4.
-/

public noncomputable section

open Filter Function Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] {f : X → Y}

/-! ### Nonconstancy -/

/-- **A proper map from a noncompact connected surface is nowhere constant.** A proper holomorphic
map from a connected noncompact Riemann surface is constant near no point. -/
theorem not_eventuallyConst_of_isProperMap [PreconnectedSpace X] [NoncompactSpace X]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f) (x : X) :
    ¬ EventuallyConst f (𝓝 x) := fun hx ↦ by
  have huniv : f ⁻¹' {f x} = univ :=
    eq_univ_of_forall fun x' ↦ apply_eq_of_eventuallyConst hf hx x'
  exact noncompact_univ X (huniv ▸ hp.isCompact_preimage isCompact_singleton)

/-! ### The degree of a proper map -/

section Degree

variable [T2Space X] [PreconnectedSpace Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
  (hp : IsProperMap f) (hne : ∀ x, ¬ EventuallyConst f (𝓝 x))
include hf hp hne

/-- Every local multiplicity of a proper holomorphic map to a connected Riemann surface which is
constant near no point is at most its degree. -/
theorem localMultiplicity_le_degree_of_isProperMap (x : X) : localMultiplicity f x ≤ degree f :=
  (localMultiplicity_le_fiberMultiplicitySum
    (finite_preimage_singleton_of_isProperMap hf hp hne (f x)) rfl).trans_eq
    (fiberMultiplicitySum_eq_degree_of_isProperMap hf hp hne (f x))

/-- **Positivity of the degree of a proper map.** A proper holomorphic map from a nonempty Riemann
surface to a connected Riemann surface which is constant near no point has positive degree. -/
theorem degree_pos_of_isProperMap [Nonempty X] : 0 < degree f :=
  ((localMultiplicity_pos_iff (.of_forall fun z ↦ hf z)).2 (hne (Classical.arbitrary X))).trans_le
    (localMultiplicity_le_degree_of_isProperMap hf hp hne _)

/-- **The fibres of a proper map.** A fibre of a proper holomorphic map to a connected Riemann
surface which is constant near no point has exactly `degree f` points if and only if every local
multiplicity on it is `1`. -/
theorem ncard_preimage_singleton_eq_degree_iff_of_isProperMap (y : Y) :
    (f ⁻¹' {y}).ncard = degree f ↔ ∀ x ∈ f ⁻¹' {y}, localMultiplicity f x = 1 := by
  have hfin := finite_preimage_singleton_of_isProperMap hf hp hne y
  rw [← fiberMultiplicitySum_eq_degree_of_isProperMap hf hp hne y, fiberMultiplicitySum_eq_sum hfin,
    ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_ones,
    Finset.sum_eq_sum_iff_of_le fun x _ ↦
      (localMultiplicity_pos_iff (.of_forall fun z ↦ hf z)).2 (hne x)]
  simp [eq_comm]

end Degree

/-! ### Unbranched proper maps -/

section Unbranched

variable [T2Space X] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f)
  (h1 : ∀ x, localMultiplicity f x = 1)
include hf hp h1

/-- **An unbranched proper map is a covering map.** A proper holomorphic map between Riemann
surfaces all of whose local multiplicities are `1` is a covering map. -/
theorem isCoveringMap_of_isProperMap_of_forall_localMultiplicity_eq_one : IsCoveringMap f :=
  IsLocalHomeomorph.isCoveringMap_of_isProperMap
    (IsLocalDiffeomorph.isLocalHomeomorph (I := 𝓘(ℂ)) (J := 𝓘(ℂ)) (n := 1) fun x ↦
      (localMultiplicity_eq_one_iff_isLocalDiffeomorphAt (.of_forall fun z ↦ hf z)).1 (h1 x)) hp

/-- **An unbranched proper map onto a simply connected surface has degree one.** A proper
holomorphic map from a connected Riemann surface to a simply connected one, all of whose local
multiplicities are `1`, has degree one; it is then a biholomorphism
(`TauCeti.RiemannSurface.biholomorphOfDegreeEqOneOfIsProperMap`). -/
theorem degree_eq_one_of_isProperMap_of_forall_localMultiplicity_eq_one_of_simplyConnectedSpace
    [ConnectedSpace X] [SimplyConnectedSpace Y] : degree f = 1 := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ Y
  have hne (x : X) : ¬ EventuallyConst f (𝓝 x) :=
    (localMultiplicity_pos_iff (.of_forall fun z ↦ hf z)).1 ((h1 x).symm ▸ one_pos)
  exact (degree_eq_one_iff_injective_of_isProperMap hf hp hne).2
    (isCoveringMap_of_isProperMap_of_forall_localMultiplicity_eq_one hf hp
      h1).isHomeomorph_of_connectedSpace.injective

end Unbranched

end TauCeti.RiemannSurface

end
