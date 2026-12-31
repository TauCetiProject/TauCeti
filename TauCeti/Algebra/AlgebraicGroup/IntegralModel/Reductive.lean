/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange

/-!
# Reductive models and hyperspecial subgroups

Let `O` be a local ring with residue field `κ`, with an algebra map to a field `K`, and let `𝒢`
be a smooth affine `O`-model of an affine `K`-group `G`. The model is reductive when its two
selected base changes, the generic fiber `G` over `K` and the special fiber over `κ`, are
connected reductive groups. When `O` is a discrete valuation ring with fraction field `K`, these
are the generic and special fibers of `Spec O[𝒢] → Spec O`. For general `O` other fibers are not
tested, so this is weaker than asking `O[𝒢]` to be a reductive group scheme over `O` in the sense
of `TauCeti.reductiveCommHopfAlgPropertyOver`, whose every geometric fiber is connected reductive;
such a group scheme gives a reductive model. The two notions agree when `O` has dimension at most
one and `K` is its fraction field, because then there are no other fibers.

The predicate `IsHyperspecialSubgroup O P` says that a subgroup `P` of `G(K)` is the group of
integral points of some reductive model over `O`. It is a generalization, to an arbitrary local
ring `O` with an algebra map to `K`, of the hyperspecial subgroups of a reductive group over a
local field `K` with valuation ring `O`.

## Main declarations

* `TauCeti.IntegralModel.SmoothModel.IsReductive`: the condition on the two selected base changes.
* `TauCeti.IntegralModel.SmoothModel.isReductive_of_reductiveCommHopfAlgPropertyOver`: a reductive
  group scheme over `O` gives a reductive model.
* `TauCeti.IntegralModel.SmoothModel.isReductive_iff_reductiveCommHopfAlgPropertyOver`: over a
  local ring of dimension at most one with fraction field `K`, these are the same.
* `TauCeti.IntegralModel.IsHyperspecialSubgroup`: the integral points of some reductive model.
* `TauCeti.IntegralModel.IsHyperspecialSubgroup.comap_mapDomain`,
  `TauCeti.IntegralModel.IsHyperspecialSubgroup.map_conj`: hyperspecial subgroups are carried to
  hyperspecial subgroups by isomorphisms of algebraic groups, in particular by conjugation.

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

/-- Reductivity of a model does not depend on the identification of its generic fiber. -/
@[simp]
theorem isReductive_ofIso_iff {H' : FiniteTypeCommHopfAlgCat.{u, u} K} (e : H ≅ H') :
    (𝒢.ofIso e).IsReductive ↔ 𝒢.IsReductive := by
  rw [isReductive_iff, isReductive_iff, (reductiveCommHopfAlgProperty K).prop_iff_of_iso e,
    specialFiber, ofIso_coord]

/-- A smooth model whose coordinate algebra is a reductive group scheme over `O` is a reductive
model. -/
theorem isReductive_of_reductiveCommHopfAlgPropertyOver
    (h𝒢 : reductiveCommHopfAlgPropertyOver O 𝒢.coord) : 𝒢.IsReductive :=
  ⟨(reductiveCommHopfAlgProperty K).prop_of_iso 𝒢.genericFiberIso (h𝒢.fiber K),
    h𝒢.fiber (IsLocalRing.ResidueField O)⟩

/-- **Reductivity of a model is tested on its generic and special fibers.** Let `O` be a local ring
of dimension at most one with fraction field `K`, such as a discrete valuation ring. A smooth model
over `O` is reductive exactly when its coordinate algebra is a reductive group scheme over `O`, that
is, when every geometric fiber is connected reductive ([Conrad], Definition 3.1.1). -/
theorem isReductive_iff_reductiveCommHopfAlgPropertyOver [Ring.DimensionLEOne O]
    [IsFractionRing O K] (𝒢 : SmoothModel O K H) :
    𝒢.IsReductive ↔ reductiveCommHopfAlgPropertyOver O 𝒢.coord := by
  refine ⟨fun h ↦ (reductiveCommHopfAlgPropertyOver_iff O _).2 ⟨𝒢.smooth, fun k _ _ _ ↦ ?_⟩,
    isReductive_of_reductiveCommHopfAlgPropertyOver⟩
  have := (IsFractionRing.injective O K).isDomain (algebraMap O K)
  have hprime : (RingHom.ker (algebraMap O k)).IsPrime := RingHom.ker_isPrime _
  by_cases hker : RingHom.ker (algebraMap O k) = ⊥
  · have hinj : Function.Injective (algebraMap O k) := (RingHom.injective_iff_ker_eq_bot _).2 hker
    let : Algebra K k := (IsFractionRing.lift hinj).toAlgebra
    have : IsScalarTower O K k := .of_algebraMap_eq fun x ↦
      (IsFractionRing.lift_algebraMap hinj x).symm
    have hK : reductiveCommHopfAlgProperty K
        (FiniteTypeCommHopfAlgCat.baseChange (K := K) 𝒢.coord) :=
      (reductiveCommHopfAlgProperty K).prop_of_iso 𝒢.genericFiberIso.symm h.genericFiber
    exact (reductiveCommHopfAlgProperty k).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso O k 𝒢.coord) (hK.baseChange (K := k))
  · have hmax := IsLocalRing.eq_maximalIdeal (hprime.isMaximal hker)
    have : IsLocalHom (algebraMap O k) := ⟨fun a ha ↦ by
      rwa [← IsLocalRing.notMem_maximalIdeal, ← hmax, RingHom.mem_ker, ← ne_eq,
        ← isUnit_iff_ne_zero]⟩
    let : Algebra (IsLocalRing.ResidueField O) k :=
      (IsLocalRing.ResidueField.lift (algebraMap O k)).toAlgebra
    have : IsScalarTower O (IsLocalRing.ResidueField O) k :=
      .of_algebraMap_eq fun x ↦ (IsLocalRing.ResidueField.lift_residue_apply _ x).symm
    exact (reductiveCommHopfAlgProperty k).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso O k 𝒢.coord)
      (h.specialFiber.baseChange (K := k))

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

/-- **Hyperspecial subgroups are preserved by isomorphisms of algebraic groups.** If `P` is a
hyperspecial subgroup of `G(K)` and `e : H ≅ H'` is an isomorphism of coordinate Hopf algebras,
corresponding to an isomorphism `φ : G' ≅ G`, then `φ⁻¹(P)` is a hyperspecial subgroup of
`G'(K)`. -/
theorem IsHyperspecialSubgroup.comap_mapDomain {H H' : FiniteTypeCommHopfAlgCat.{u, u} K}
    {P : Subgroup (WithConv (H →ₐ[K] K))} (hP : IsHyperspecialSubgroup O P) (e : H ≅ H') :
    IsHyperspecialSubgroup O (P.comap
      (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom e.hom) :
        WithConv (H' →ₐ[K] K) →* WithConv (H →ₐ[K] K))) := by
  obtain ⟨𝒢, h𝒢, rfl⟩ := (isHyperspecialSubgroup_iff O P).1 hP
  exact (isHyperspecialSubgroup_iff O _).2
    ⟨𝒢.ofIso e, (SmoothModel.isReductive_ofIso_iff e).2 h𝒢, 𝒢.integralPoints_ofIso e⟩

/-- **Conjugates of hyperspecial subgroups are hyperspecial.** -/
theorem IsHyperspecialSubgroup.map_conj {H : FiniteTypeCommHopfAlgCat.{u, u} K}
    {P : Subgroup (WithConv (H →ₐ[K] K))} (hP : IsHyperspecialSubgroup O P)
    (g : WithConv (H →ₐ[K] K)) :
    IsHyperspecialSubgroup O (P.map (MulAut.conj g).toMonoidHom) := by
  -- `gPg⁻¹` is the preimage of `P` under conjugation by `g⁻¹`, an automorphism of the group `G`.
  convert hP.comap_mapDomain (CategoryTheory.ObjectProperty.isoMk _
    (CommHopfAlgCat.innerConjugationIso H.obj g⁻¹)) using 1
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_comap, FiniteTypeCommHopfAlgCat.toBialgHom,
    CategoryTheory.ObjectProperty.isoMk_hom, CategoryTheory.ObjectProperty.homMk_hom,
    CommHopfAlgCat.innerConjugationIso_hom_hom,
    HopfAlgebra.mapDomain_pointConjugationBialgEquiv_self]
  simp

end TauCeti.IntegralModel
