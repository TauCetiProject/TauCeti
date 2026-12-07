/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Existence
public import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Topology.Homotopy.Monodromy.Functoriality

/-!
# Monodromy of the cover attached to a subgroup of the fundamental group

Let `X` be locally path-connected and semilocally simply connected, and `H` a subgroup of
`π₁(X, x₀)`. A point of the cover `UniversalCover x₀ / H` attached to `H`
(`TauCeti.UniversalCover.SubgroupQuotient`) over `x` is the class of a homotopy class `q` of paths
from `x₀` to `x`. Transporting it along a path class `γ` from `x` to `y`, by the monodromy of the
covering map `TauCeti.UniversalCover.subgroupQuotientProj`, gives the class of the concatenation
`q · γ` (`TauCeti.UniversalCover.monodromy_subgroupQuotientProj_mk`).

The quotient map from the universal cover is a map of covers over `X`, so it intertwines their
monodromies (`IsCoveringMap.fiberMap_monodromy`), and on the universal cover monodromy appends the
path (`TauCeti.UniversalCover.monodromy_mk`).

## Main results

* `TauCeti.UniversalCover.monodromy_subgroupQuotientProj_mk`: monodromy along `γ` sends the class
  of `[q]` to the class of `[q · γ]`.
-/

public section

namespace TauCeti.UniversalCover

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X] (x₀ : X) (H : Subgroup (FundamentalGroup X x₀))

/-- **Monodromy of the cover attached to a subgroup.** Transporting the class of `[q]`, for a path
class `q` from `x₀` to `x`, along a path class `γ` from `x` to `y` gives the class of the
concatenation `[q · γ]`. -/
theorem monodromy_subgroupQuotientProj_mk {x y : X} (q : Path.Homotopic.Quotient x₀ x)
    (γ : Path.Homotopic.Quotient x y) :
    ((isCoveringMap_subgroupQuotientProj x₀ H).monodromy γ
        ⟨Quotient.mk'' (mk x q), subgroupQuotientProj_mk x₀ H _⟩ : SubgroupQuotient x₀ H) =
      Quotient.mk'' (mk y (q.trans γ)) := by
  -- The quotient map from the universal cover is a map of covers over `X`.
  let f : C(UniversalCover x₀, SubgroupQuotient x₀ H) :=
    ⟨subgroupQuotientMap x₀ H,
      (isQuotientCoveringMap_subgroupQuotientMap x₀ H).isCoveringMap.continuous⟩
  have hf : subgroupQuotientProj x₀ H ∘ f = proj :=
    subgroupQuotientProj_comp_subgroupQuotientMap x₀ H
  have h := IsCoveringMap.fiberMap_monodromy (isCoveringMap x₀)
    (isCoveringMap_subgroupQuotientProj x₀ H) f hf γ ⟨mk x q, rfl⟩
  have hx : Function.fiberMap f hf x ⟨mk x q, rfl⟩ =
      ⟨(Quotient.mk'' (mk x q) : SubgroupQuotient x₀ H), subgroupQuotientProj_mk x₀ H _⟩ :=
    Subtype.ext ((Function.fiberMap_apply_coe _ _ x _).trans (subgroupQuotientMap_apply x₀ H _))
  rw [hx] at h
  rw [← h, Function.fiberMap_apply_coe, monodromy_mk]
  exact subgroupQuotientMap_apply x₀ H _

end TauCeti.UniversalCover
