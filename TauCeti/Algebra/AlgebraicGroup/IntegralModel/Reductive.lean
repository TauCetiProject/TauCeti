/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange

/-!
# Reductive models and hyperspecial subgroups

Let `O` be a local ring with residue field `κ`, with an algebra map to a field `K`, and let `𝒢`
be a smooth affine `O`-model of an affine `K`-group `G`. The model is reductive when its two
selected base changes, the generic fiber `G` over `K` and the special fiber over `κ`, are
connected reductive groups. When `O` is a discrete valuation ring with fraction field `K`, these
are the generic and special fibers of `Spec O[𝒢] → Spec O`, and the model is reductive exactly
when `O[𝒢]` is a reductive group scheme over `O` in the sense of
`TauCeti.reductiveCommHopfAlgPropertyOver`, whose every geometric fiber is connected reductive. For
general `O` other fibers are not tested, so reductivity of the model is weaker than reductivity of
the group scheme, which always implies it.

The predicate `IsHyperspecialSubgroup O P` says that a subgroup `P` of `G(K)` is the group of
integral points of some reductive model over `O`. It is a generalization, to an arbitrary local
ring `O` with an algebra map to `K`, of the hyperspecial subgroups of a reductive group over a
local field `K` with valuation ring `O`.

## Main declarations

* `TauCeti.IntegralModel.SmoothModel.IsReductive`: the condition on the two selected base changes.
* `TauCeti.IntegralModel.SmoothModel.isReductive_of_reductiveCommHopfAlgPropertyOver`: a reductive
  group scheme over `O` gives a reductive model.
* `TauCeti.IntegralModel.SmoothModel.isReductive_iff_reductiveCommHopfAlgPropertyOver` and
  `TauCeti.IntegralModel.SmoothModel.isReductive_iff_fibers`: over a discrete valuation ring, a
  model is reductive exactly when it is a reductive group scheme, that is, when all its geometric
  fibers are connected reductive.
* `TauCeti.IntegralModel.IsHyperspecialSubgroup`: the integral points of some reductive model.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984),
  4.6.31, pp. 136–137.
* J. Tits, *Reductive groups over local fields*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), §3.8.1.
* B. Conrad, *Reductive group schemes* (2014), Definition 3.1.1.
-/

public section

namespace TauCeti.IntegralModel

universe u

variable {O K : Type u} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K]

namespace SmoothModel

variable {H : FiniteTypeCommHopfAlgCat.{u, u} K} (𝒢 : SmoothModel O K H)

/-- A smooth model is reductive when its two selected base changes, the generic fiber `G` over `K`
and the special fiber over the residue field of `O`, are connected reductive groups. When `O` is a
discrete valuation ring with fraction field `K` these are its generic and special fibers
([Bruhat–Tits II], 4.6.31). For general `O` this tests only these two base changes, unlike
[Conrad], Definition 3.1.1, which asks every geometric fiber to be connected reductive. -/
def IsReductive : Prop :=
  reductiveCommHopfAlgProperty K H ∧
    reductiveCommHopfAlgProperty (IsLocalRing.ResidueField O) 𝒢.specialFiber

/-- Unfolding lemma for `SmoothModel.IsReductive`. -/
theorem isReductive_iff :
    𝒢.IsReductive ↔ reductiveCommHopfAlgProperty K H ∧
      reductiveCommHopfAlgProperty (IsLocalRing.ResidueField O) 𝒢.specialFiber :=
  Iff.rfl

variable {𝒢}

/-- The generic fiber of a reductive model is a connected reductive group. -/
theorem IsReductive.genericFiber (h𝒢 : 𝒢.IsReductive) : reductiveCommHopfAlgProperty K H :=
  h𝒢.1

/-- The special fiber of a reductive model is a connected reductive group. -/
theorem IsReductive.specialFiber (h𝒢 : 𝒢.IsReductive) :
    reductiveCommHopfAlgProperty (IsLocalRing.ResidueField O) 𝒢.specialFiber :=
  h𝒢.2

/-- A reductive model has connected fibers. -/
theorem IsReductive.hasConnectedFibers (h𝒢 : 𝒢.IsReductive) : 𝒢.HasConnectedFibers :=
  (hasConnectedFibers_iff 𝒢).2 ⟨h𝒢.1.geometricallyConnected, h𝒢.2.geometricallyConnected⟩

/-- A smooth model whose coordinate algebra is a reductive group scheme over `O` is a reductive
model. -/
theorem isReductive_of_reductiveCommHopfAlgPropertyOver
    (h𝒢 : reductiveCommHopfAlgPropertyOver O 𝒢.coord) : 𝒢.IsReductive :=
  ⟨(reductiveCommHopfAlgProperty K).prop_of_iso 𝒢.genericFiberIso (h𝒢.fiber K),
    h𝒢.fiber (IsLocalRing.ResidueField O)⟩

section DimensionLEOne

variable [Ring.DimensionLEOne O] [IsFractionRing O K]

/-- **A model over a discrete valuation ring is reductive exactly when it is a reductive group
scheme.** Let `O` be a local domain of dimension at most one with fraction field `K`, for instance a
discrete valuation ring. A smooth model has connected reductive generic and special fibers exactly
when its coordinate algebra is a reductive group scheme over `O` in the sense of [Conrad],
Definition 3.1.1. -/
theorem isReductive_iff_reductiveCommHopfAlgPropertyOver :
    𝒢.IsReductive ↔ reductiveCommHopfAlgPropertyOver O 𝒢.coord := by
  refine ⟨fun h ↦ (reductiveCommHopfAlgPropertyOver_iff O 𝒢.coord).mpr ⟨𝒢.smooth, fun k _ _ _ ↦ ?_⟩,
    isReductive_of_reductiveCommHopfAlgPropertyOver⟩
  exact FiniteTypeCommHopfAlgCat.baseChange_of_fractionField_of_residueField
    (P := fun k _ ↦ reductiveCommHopfAlgProperty k)
    (fun _ _ _ _ _ _ _ hG ↦ reductiveCommHopfAlgProperty.baseChange hG)
    ((reductiveCommHopfAlgProperty K).prop_of_iso 𝒢.genericFiberIso.symm h.genericFiber)
    h.specialFiber k

/-- **A model over a discrete valuation ring is reductive exactly when all its geometric fibers are
connected reductive.** The base may be any local domain of dimension at most one with fraction
field `K`. -/
theorem isReductive_iff_fibers :
    𝒢.IsReductive ↔ ∀ (k : Type u) [Field k] [Algebra O k] [IsAlgClosed k],
      reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.baseChange (K := k) 𝒢.coord) := by
  rw [isReductive_iff_reductiveCommHopfAlgPropertyOver, reductiveCommHopfAlgPropertyOver_iff]
  exact and_iff_right 𝒢.smooth

end DimensionLEOne

end SmoothModel

variable (O) in
/-- A subgroup `P` of `G(K)` is hyperspecial over the local ring `O` when it is the group of
integral points of a reductive model of `G` over `O`. This generalizes to an arbitrary local ring
`O` with an algebra map to `K` the hyperspecial subgroups of a reductive group over a local field
`K` with valuation ring `O` ([Tits], §3.8.1). -/
def IsHyperspecialSubgroup {H : FiniteTypeCommHopfAlgCat.{u, u} K}
    (P : Subgroup (WithConv (H →ₐ[K] K))) : Prop :=
  ∃ 𝒢 : SmoothModel O K H, 𝒢.IsReductive ∧ 𝒢.integralPoints = P

variable (O) in
/-- Unfolding lemma for `IsHyperspecialSubgroup`. -/
theorem isHyperspecialSubgroup_iff {H : FiniteTypeCommHopfAlgCat.{u, u} K}
    (P : Subgroup (WithConv (H →ₐ[K] K))) :
    IsHyperspecialSubgroup O P ↔ ∃ 𝒢 : SmoothModel O K H, 𝒢.IsReductive ∧ 𝒢.integralPoints = P :=
  Iff.rfl

/-- The integral points of a reductive model satisfy `IsHyperspecialSubgroup`. -/
theorem SmoothModel.IsReductive.isHyperspecialSubgroup {H : FiniteTypeCommHopfAlgCat.{u, u} K}
    {𝒢 : SmoothModel O K H} (h𝒢 : 𝒢.IsReductive) :
    IsHyperspecialSubgroup O 𝒢.integralPoints :=
  ⟨𝒢, h𝒢, rfl⟩

end TauCeti.IntegralModel
