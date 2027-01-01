/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.PinnedAction
public import TauCeti.NumberTheory.LocalField.Unramified.ReductiveGroup
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.SplittingField
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Inertia acts trivially on the dual group of an unramified group

Let `G` be a connected reductive group over a nonarchimedean local field `k`, with absolute root
data `D`. The absolute Galois group of `k` acts on the based root datum of `G`, and through it on
the dual group by automorphisms preserving a pinning.

If `G` splits over an unramified extension of `k`, then the inertia subgroup acts trivially on the
based root datum and on the dual group. This uses neither a Borel subgroup over `k` nor any relation
between the maximal torus of `D` and the split maximal torus over the unramified extension. So the
action on the dual group factors through the quotient by inertia, and a Frobenius element has a
well-defined action on it. Unramified Langlands parameters are stated in terms of this action.

Conversely, suppose that `k` has characteristic zero and that the torus of `D` lies in a Borel
subgroup over `k`. If inertia acts trivially on the based root datum, then the torus of `D` is
unramified, and so is `G`. The Borel subgroup is needed here: for every inner form of a split group
the Galois action on the based root datum is trivial, but a nonsplit one is not quasi-split.

## Main results

* `TauCeti.AbsoluteRootData.inertiaSubgroup_le_ker_galoisAction`: inertia acts trivially on the
  based root datum of a group which splits over an unramified extension.
* `TauCeti.AbsoluteRootData.comap_inertiaSubgroup_le_ker_pinnedAction_coordinate`: it acts trivially
  on the dual group.
* `TauCeti.AbsoluteRootData.isUnramified_torusObj_iff`: the torus of `D` is unramified exactly when
  inertia acts trivially on its root datum.
* `TauCeti.AbsoluteRootData.isUnramifiedReductive_iff_inertiaSubgroup_le_ker_galoisAction`: if the
  torus of `D` lies in a Borel subgroup over `k`, then the group is unramified exactly when inertia
  acts trivially on the based root datum.

## References

* A. Borel, *Automorphic L-functions*, in *Automorphic Forms, Representations, and L-functions*
  (Corvallis 1977), Part 2, §§1, 6 and 7.
* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II* (1984), 4.1.2.
-/

public section

open CategoryTheory

namespace TauCeti.AbsoluteRootData

universe u v

variable {k : Type v} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {G : FiniteTypeCommHopfAlgCat.{v, v} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y)

/-- **Inertia acts trivially on the based root datum** of a reductive group which splits over an
unramified extension. -/
theorem inertiaSubgroup_le_ker_galoisAction (hG : G.SplitsOverUnramified) :
    inertiaSubgroup k ≤ D.galoisAction.ker := by
  obtain ⟨L, -, hle, r, ⟨S⟩⟩ := FiniteTypeCommHopfAlgCat.splitsOverUnramified_iff.mp hG
  exact fun σ hσ ↦ D.galoisAction_eq_one_of_splitMaximalTorus S fun x ↦
    mem_inertiaSubgroup_iff.mp hσ _ (hle x.property)

/-- **The torus of `D` is unramified exactly when inertia acts trivially on its root datum.** -/
theorem isUnramified_torusObj_iff :
    D.torusObj.IsUnramified ↔ inertiaSubgroup k ≤ D.torusGaloisAction.ker := by
  rw [TorusCommHopfAlgCat.isUnramified_iff_forall_mem_inertiaSubgroup_smul_eq]
  refine forall₂_congr fun σ _ ↦ ?_
  -- The characters of `D.torusObj` are those of the quotient by `D.torus` only after unfolding
  -- `torusObj`, so rewriting with this equivalence fails.
  exact (MonoidHom.mem_ker.trans
    D.torusGaloisAction_eq_one_iff_forall_geometricCharacterGroup).symm

/-- If the torus of `D` is unramified, then the group splits over an unramified extension. -/
theorem splitsOverUnramified_of_isUnramified_torusObj (hT : D.torusObj.IsUnramified) :
    G.SplitsOverUnramified := by
  obtain ⟨L, hfin, hle, hs⟩ := TorusCommHopfAlgCat.isUnramified_iff.mp hT
  -- The torus `D.torusObj` is the quotient by `D.torus` only after unfolding `torusObj`, so `hs`
  -- has the type expected here by definition.
  obtain ⟨r, S, -⟩ :=
    HopfIdeal.exists_splitMaximalTorus_of_splitTorus_baseChange D.isMaximalTorus_baseChange hs
  exact FiniteTypeCommHopfAlgCat.splitsOverUnramified_iff.mpr ⟨L, hfin, hle, r, ⟨S⟩⟩

section Borel

variable [CharZero k] {B : HopfIdeal k G.obj}

/-- **The unramified groups among the quasi-split groups are detected by inertia.** If the torus of
`D` lies in a Borel subgroup over `k`, then the group is an unramified reductive group exactly when
inertia acts trivially on the based root datum. -/
theorem isUnramifiedReductive_iff_inertiaSubgroup_le_ker_galoisAction
    (hB : HopfIdeal.IsBorel k G.obj B) (hBT : B ≤ D.torus) :
    G.IsUnramifiedReductive ↔ inertiaSubgroup k ≤ D.galoisAction.ker := by
  refine ⟨fun h ↦ D.inertiaSubgroup_le_ker_galoisAction h.splitsOverUnramified, fun h ↦
    ⟨D.reductive, ⟨B, hB⟩, D.splitsOverUnramified_of_isUnramified_torusObj ?_⟩⟩
  rwa [isUnramified_torusObj_iff, ← D.ker_galoisAction_eq_ker_torusGaloisAction hB hBT]

/-- In an unramified reductive group, every maximal torus which lies in a Borel subgroup over `k`
is unramified. -/
theorem isUnramified_torusObj (hG : G.SplitsOverUnramified) (hB : HopfIdeal.IsBorel k G.obj B)
    (hBT : B ≤ D.torus) : D.torusObj.IsUnramified := by
  rw [isUnramified_torusObj_iff, ← D.ker_galoisAction_eq_ker_torusGaloisAction hB hBT]
  exact D.inertiaSubgroup_le_ker_galoisAction hG

end Borel

section DualGroup

variable {W : Type*} [Group W] {f : W →* Field.absoluteGaloisGroup k}
  {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {H : _root_.CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ} {p : Pinning R H r}
  {N : p.torus.RootModel p.borel D.base.flip}
  (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp f))

/-- **Inertia acts trivially on the dual group** of a reductive group which splits over an
unramified extension. Here `W → Γ_k` is a homomorphism, for example from the Weil group of `k`, and
`W` acts on the dual group through it. -/
theorem comap_inertiaSubgroup_le_ker_pinnedAction_coordinate (hG : G.SplitsOverUnramified) :
    (inertiaSubgroup k).comap f ≤ L.coordinate.ker := by
  rw [D.ker_pinnedAction_coordinate_eq_comap L]
  exact Subgroup.comap_mono (D.inertiaSubgroup_le_ker_galoisAction hG)

/-- If the torus of `D` lies in a Borel subgroup over `k` and the image of `W` in the absolute
Galois group contains inertia, then the group is unramified exactly when inertia acts trivially on
the dual group. -/
theorem isUnramifiedReductive_iff_comap_inertiaSubgroup_le_ker_pinnedAction_coordinate [CharZero k]
    {B : HopfIdeal k G.obj} (hB : HopfIdeal.IsBorel k G.obj B) (hBT : B ≤ D.torus)
    (hf : inertiaSubgroup k ≤ f.range) :
    G.IsUnramifiedReductive ↔ (inertiaSubgroup k).comap f ≤ L.coordinate.ker := by
  rw [D.isUnramifiedReductive_iff_inertiaSubgroup_le_ker_galoisAction hB hBT,
    D.ker_pinnedAction_coordinate_eq_comap L, Subgroup.comap_le_comap_of_le_range hf]

end DualGroup

end TauCeti.AbsoluteRootData
