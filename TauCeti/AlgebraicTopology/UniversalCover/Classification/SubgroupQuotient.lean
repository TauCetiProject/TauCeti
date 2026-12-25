/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.AlgebraicTopology.UniversalCover.Action

/-!
# Quotients of the universal cover by subgroups

For a subgroup `H` of the fundamental group of `X`, this file defines the orbit quotient
`UniversalCover x₀ / H`. It equips that quotient with its canonical map from the universal
cover and proves that this map is a quotient covering map. The class of the constant path
supplies its distinguished point.

This is the first construction step in the subgroup-to-cover direction of the classification of
covering spaces. This file descends `UniversalCover.proj` to the quotient;
`Classification.RecoveredSubgroup` identifies the subgroup recovered by that map, and
`Classification.Existence` proves that the descended map is a covering map.

## Main declarations

* `TauCeti.UniversalCover.SubgroupQuotient`: the orbit quotient by a subgroup of the
  fundamental group.
* `TauCeti.UniversalCover.SubgroupQuotient.basepoint`: the class of the constant based path.
* `TauCeti.UniversalCover.subgroupQuotientMap`: the quotient map.
* `TauCeti.UniversalCover.SubgroupQuotient.mk_eq_mk_iff`: two path classes give the same point of
  the quotient exactly when the loop along one and back along the other is in the subgroup.
* `TauCeti.UniversalCover.isQuotientCoveringMap_subgroupQuotientMap`: the quotient map is a
  quotient covering map, and hence a covering map.
* `TauCeti.UniversalCover.subgroupQuotientProj`: the endpoint projection descended to the
  subgroup quotient.
* `TauCeti.UniversalCover.range_subgroupQuotientProj`: its range is the path component of `x₀`.
* `TauCeti.UniversalCover.SubgroupQuotient.basepointFiber`: the distinguished point, bundled in
  the fibre over the basepoint.
* `TauCeti.UniversalCover.subgroupQuotientBotHomeomorph`: the quotient by the trivial subgroup is
  the universal cover itself.

## References

This file reuses the fundamental-group action adapted from Kim Morrison's work in
[mathlib4#38292](https://github.com/leanprover-community/mathlib4/pull/38292) and Mathlib's
quotient-covering-map interface due to Junyan Xu.
-/

public section
noncomputable section

open scoped unitInterval
open Topology

variable {X : Type*} [TopologicalSpace X] (x₀ : X)

namespace TauCeti.UniversalCover

/-- The orbit quotient of the universal cover by a subgroup of the fundamental group. -/
abbrev SubgroupQuotient (H : Subgroup (FundamentalGroup X x₀)) : Type _ :=
  MulAction.orbitRel.Quotient H (UniversalCover x₀)

namespace SubgroupQuotient

/-- The distinguished point in the subgroup quotient, represented by the constant path at the
basepoint. -/
def basepoint (H : Subgroup (FundamentalGroup X x₀)) : SubgroupQuotient x₀ H :=
  Quotient.mk'' (mk x₀ (Path.Homotopic.Quotient.refl x₀))

/-- The distinguished point is the quotient class of the constant path at the basepoint. -/
@[simp]
theorem basepoint_eq_mk (H : Subgroup (FundamentalGroup X x₀)) :
    basepoint x₀ H = Quotient.mk'' (mk x₀ (Path.Homotopic.Quotient.refl x₀)) :=
  (rfl)

end SubgroupQuotient

/-- The canonical map from the universal cover to its orbit quotient by `H`. -/
def subgroupQuotientMap (H : Subgroup (FundamentalGroup X x₀)) :
    UniversalCover x₀ → SubgroupQuotient x₀ H :=
  @Quotient.mk' _ (MulAction.orbitRel H (UniversalCover x₀))

/-- The subgroup quotient map sends a representative to its quotient class. -/
@[simp]
theorem subgroupQuotientMap_apply (H : Subgroup (FundamentalGroup X x₀)) (e : UniversalCover x₀) :
    subgroupQuotientMap x₀ H e = Quotient.mk'' e :=
  (rfl)

/-- Two points have the same image in the subgroup quotient exactly when they lie in the same
`H`-orbit. -/
theorem subgroupQuotientMap_eq_iff (H : Subgroup (FundamentalGroup X x₀))
    {e₁ e₂ : UniversalCover x₀} :
    subgroupQuotientMap x₀ H e₁ = subgroupQuotientMap x₀ H e₂ ↔
      e₁ ∈ MulAction.orbit H e₂ := by
  rw [subgroupQuotientMap_apply, subgroupQuotientMap_apply, Quotient.eq'',
    MulAction.orbitRel_apply]

/-- Two path classes with the same endpoint define the same point of the subgroup quotient exactly
when the loop along one and back along the other is in `H`. -/
theorem SubgroupQuotient.mk_eq_mk_iff (H : Subgroup (FundamentalGroup X x₀)) {x : X}
    (p q : Path.Homotopic.Quotient x₀ x) :
    (Quotient.mk'' (mk x p) : SubgroupQuotient x₀ H) = Quotient.mk'' (mk x q) ↔
      FundamentalGroup.fromPath (p.trans q.symm) ∈ H := by
  rw [← subgroupQuotientMap_apply, ← subgroupQuotientMap_apply, subgroupQuotientMap_eq_iff]
  constructor
  · rintro ⟨g, hg⟩
    have hg' : g.val⁻¹.toPath.trans q = p := eq_of_heq ((mk.injEq _ _ _ _).mp hg).2
    rw [← hg', Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    exact H.inv_mem g.property
  · refine fun h ↦ ⟨⟨_, H.inv_mem h⟩, (Subgroup.mk_smul _ (H.inv_mem h) (mk x q)).trans ?_⟩
    rw [inv_smul_mk, FundamentalGroup.toPath_fromPath, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

/-- The quotient map by any subgroup of the fundamental group is a quotient covering map. -/
theorem isQuotientCoveringMap_subgroupQuotientMap [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (H : Subgroup (FundamentalGroup X x₀)) :
    IsQuotientCoveringMap (subgroupQuotientMap x₀ H) H where
  __ := isQuotientMap_quotient_mk'
  continuous_const_smul g := continuous_const_smul g.val
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint e := by
    obtain ⟨U, heU, hU⟩ := exists_nhds_smul_disjoint e
    exact ⟨U, heU, fun g hg => Subtype.ext (hU g hg)⟩

/-- The endpoint projection is invariant under the orbit relation defining the subgroup quotient. -/
private theorem proj_eq_of_orbitRel (H : Subgroup (FundamentalGroup X x₀))
    {e₁ e₂ : UniversalCover x₀} (h : MulAction.orbitRel H (UniversalCover x₀) e₁ e₂) :
    proj e₁ = proj e₂ := by
  rw [MulAction.orbitRel_apply] at h
  obtain ⟨g, rfl⟩ := h
  exact proj_smul g.val _

/-- The endpoint projection descended to the subgroup quotient. -/
def subgroupQuotientProj (H : Subgroup (FundamentalGroup X x₀)) :
    SubgroupQuotient x₀ H → X :=
  Quotient.lift proj fun _ _ h => proj_eq_of_orbitRel x₀ H h

/-- The descended endpoint projection evaluates on an orbit representative as `proj`. -/
@[simp]
theorem subgroupQuotientProj_mk (H : Subgroup (FundamentalGroup X x₀)) (e : UniversalCover x₀) :
    subgroupQuotientProj x₀ H (Quotient.mk'' e) = proj e :=
  (rfl)

/-- The endpoint projection factors through the quotient by every subgroup. -/
theorem subgroupQuotientProj_comp_subgroupQuotientMap (H : Subgroup (FundamentalGroup X x₀)) :
    subgroupQuotientProj x₀ H ∘ subgroupQuotientMap x₀ H = proj := by
  ext e
  exact subgroupQuotientProj_mk x₀ H e

/-- The descended endpoint projection has range the path component of `x₀`, like
`UniversalCover.proj`: its fibres over the other path components are empty. -/
@[simp]
theorem range_subgroupQuotientProj (H : Subgroup (FundamentalGroup X x₀)) :
    Set.range (subgroupQuotientProj x₀ H) = pathComponent x₀ := by
  rw [← range_proj x₀, ← subgroupQuotientProj_comp_subgroupQuotientMap x₀ H]
  exact ((Quotient.mk'_surjective (s := MulAction.orbitRel H _)).range_comp _).symm

/-- The distinguished point of the subgroup quotient lies over the basepoint. -/
theorem subgroupQuotientProj_basepoint (H : Subgroup (FundamentalGroup X x₀)) :
    subgroupQuotientProj x₀ H (SubgroupQuotient.basepoint x₀ H) = x₀ :=
  subgroupQuotientProj_mk x₀ H _

namespace SubgroupQuotient

/-- The distinguished point of the subgroup quotient, regarded as a point of the fibre over the
basepoint. -/
def basepointFiber (H : Subgroup (FundamentalGroup X x₀)) :
    subgroupQuotientProj x₀ H ⁻¹' {x₀} :=
  ⟨basepoint x₀ H, by
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using
      subgroupQuotientProj_basepoint x₀ H⟩

/-- The underlying quotient point of `basepointFiber` is the distinguished point. -/
@[simp]
theorem basepointFiber_coe (H : Subgroup (FundamentalGroup X x₀)) :
    (basepointFiber x₀ H : SubgroupQuotient x₀ H) = basepoint x₀ H :=
  (rfl)

end SubgroupQuotient

/-- The descended endpoint projection is continuous. -/
theorem continuous_subgroupQuotientProj (H : Subgroup (FundamentalGroup X x₀)) :
    Continuous (subgroupQuotientProj x₀ H) := by
  rw [isQuotientMap_quotient_mk'.continuous_iff]
  have h := subgroupQuotientProj_comp_subgroupQuotientMap x₀ H
  simp only [subgroupQuotientMap] at h
  rw [h]
  exact continuous_proj x₀

/-- The descended endpoint projection is surjective when the base is path connected. -/
theorem subgroupQuotientProj_surjective [PathConnectedSpace X]
    (H : Subgroup (FundamentalGroup X x₀)) :
    Function.Surjective (subgroupQuotientProj x₀ H) := by
  unfold subgroupQuotientProj
  exact Quotient.lift_surjective proj _ (proj_surjective (x₀ := x₀))

/-- The descended endpoint projection is injective on the orbit quotient by the whole fundamental
group, because the orbits of that action are exactly the fibres of the endpoint projection. -/
theorem subgroupQuotientProj_top_injective :
    Function.Injective (subgroupQuotientProj x₀ (⊤ : Subgroup (FundamentalGroup X x₀))) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | h e₁ =>
    induction b using Quotient.inductionOn with
    | h e₂ =>
      rw [← Quotient.mk''_eq_mk] at hab ⊢
      rw [subgroupQuotientProj_mk, subgroupQuotientProj_mk] at hab
      obtain ⟨g, hg⟩ := proj_eq_iff_mem_orbit.mp hab
      rw [← subgroupQuotientMap_apply x₀ ⊤ e₁, ← subgroupQuotientMap_apply x₀ ⊤ e₂]
      exact (subgroupQuotientMap_eq_iff x₀ ⊤).mpr ⟨⟨g, Subgroup.mem_top g⟩, hg⟩

/-- The descended endpoint projection is bijective for a subgroup equal to the whole fundamental
group, when the base is path connected. -/
theorem subgroupQuotientProj_bijective_of_eq_top [PathConnectedSpace X]
    {H : Subgroup (FundamentalGroup X x₀)} (hH : H = ⊤) :
    Function.Bijective (subgroupQuotientProj x₀ H) := by
  subst hH
  exact ⟨subgroupQuotientProj_top_injective x₀, subgroupQuotientProj_surjective x₀ ⊤⟩

/-- **The quotient of the universal cover by the trivial subgroup is the universal cover.** The
underlying map is the quotient map `subgroupQuotientMap x₀ ⊥`, so the identification is one over
`X`. -/
def subgroupQuotientBotHomeomorph [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] :
    UniversalCover x₀ ≃ₜ SubgroupQuotient x₀ (⊥ : Subgroup (FundamentalGroup X x₀)) :=
  Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective (subgroupQuotientMap x₀ ⊥) (by
      have h : subgroupQuotientMap x₀ (⊥ : Subgroup (FundamentalGroup X x₀)) =
          ⇑(TauCeti.MulAction.orbitRelQuotientBotEquiv
            (G := FundamentalGroup X x₀) (X := UniversalCover x₀)).symm := by
        funext e
        simp
      rw [h]
      exact (TauCeti.MulAction.orbitRelQuotientBotEquiv
        (G := FundamentalGroup X x₀) (X := UniversalCover x₀)).symm.bijective))
    (isQuotientCoveringMap_subgroupQuotientMap x₀ ⊥).isCoveringMap.continuous
    (isQuotientCoveringMap_subgroupQuotientMap x₀ ⊥).isCoveringMap.isLocalHomeomorph.isOpenMap

@[simp]
theorem coe_subgroupQuotientBotHomeomorph [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] :
    ⇑(subgroupQuotientBotHomeomorph x₀) =
      subgroupQuotientMap x₀ (⊥ : Subgroup (FundamentalGroup X x₀)) :=
  (rfl)

end TauCeti.UniversalCover
