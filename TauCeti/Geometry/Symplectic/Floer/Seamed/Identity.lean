/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Seamed.Refl
public import TauCeti.Geometry.Symplectic.Floer.Seamed.TorusClassCover
public import TauCeti.Geometry.Symplectic.Floer.SphericalPeriodGroup

/-!
# The period group of the constant-loop sector of the identity

For the identity of a space `F`, the seamed paths are the free loops of `F` and the mapping torus
is `F × S¹`. The fixed-point Floer theory of the identity, after a Hamiltonian perturbation, is
Hamiltonian Floer theory, whose contractible sector lives on the path component `C` of a constant
loop `x`. Its reference-cylinder cover (`TauCeti.Floer.ReferenceCylinderCover`) is attached to the
period group `Γ_a ⊆ ℝ × ℤ` of two transgressions `Iω, Ic : H₂(F × S¹; ℤ) → ℝ, ℤ`
(`TauCeti.Floer.seamedPeriodGroup`), while the capped theory of the contractible sector uses the
period group `Γ = TauCeti.Floer.SphericalPeriodGroup ω c` of the spherical classes of `F`, for
`ω, c : H₂(F; ℤ) → ℝ, ℤ`. This file compares the two when the transgressions are read on `F`,
`Iω = ω ∘ p_*` and `Ic = c ∘ p_*` for the projection `p : F × S¹ → F`
(`TauCeti.MappingTorus.reflFiberProj`): the transgressions pulled back from `F`.

The projections to `F` of the tori swept out by loops of seamed paths at the constant path at `x`
are exactly the Hurewicz classes of `π₂(F, x)`
(`TauCeti.Floer.map_seamedTorusClassGroup_const_refl`). So the period group of `C` is the image of
the Hurewicz classes under `(ω, c)` (`TauCeti.Floer.seamedPeriodGroup_const_refl`), and when `F`
is path-connected it is the image of `Γ` under its injective period map
(`TauCeti.Floer.seamedPeriodGroup_const_refl_eq_range_periods`): the period group of the
constant-loop sector is isomorphic to `Γ`
(`TauCeti.Floer.sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl`). So when the sector is
locally path-connected and semilocally simply connected, `Γ` is the deck group of its
reference-cylinder cover (`TauCeti.Floer.referenceCylinderCoverDeckEquiv`).

In particular, when `ω` and `c` vanish on spherical classes, so that `Γ = 0`, the period group of
the constant-loop sector is zero (`TauCeti.Floer.seamedPeriodGroup_const_refl_eq_bot_iff`), every
loop of the sector lies in the subgroup of the cover
(`TauCeti.Floer.referenceCylinderCoverSubgroup_const_refl_eq_top`), and the reference-cylinder
cover is the sector itself: its projection is bijective
(`TauCeti.Floer.referenceCylinderCoverProj_bijective_const_refl`), and a homeomorphism when the
sector is locally path-connected and semilocally simply connected
(`TauCeti.Floer.referenceCylinderCoverConstReflHomeomorph`). These are the general vanishing
results of `TauCeti.Floer.referenceCylinderCoverSubgroup_eq_top_iff` and
`TauCeti.Floer.referenceCylinderCoverHomeomorphOfSeamedPeriodGroupEqBot`, the latter built on
`TauCeti.UniversalCover.subgroupQuotientHomeomorphOfEqTop`. So on this component the reference
cylinders carry no more data than the generators, as the caps of contractible loops carry none when
`Γ = 0`. This uses that the base point is a constant loop: the transgressions need not vanish on
the tori swept out in other components. For the torus `F = ℝ² / ℤ²` with `ω` its area, the loop
`s ↦ (t ↦ (t, s))` of free loops sweeps out the fundamental class of `F`, of area `1`.

## Main definitions

* `TauCeti.Floer.sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl`: the period group of the
  spherical classes of `F` is the period group of the constant-loop sector of the identity.
* `TauCeti.Floer.referenceCylinderCoverConstReflHomeomorph`: when that group is zero, the
  reference-cylinder cover of the sector is the sector.

## Main results

* `TauCeti.Floer.map_seamedTorusClassGroup_const_refl`: the swept classes of the constant-loop
  sector project to the Hurewicz classes of `π₂(F, x)`.
* `TauCeti.Floer.seamedPeriodGroup_const_refl`,
  `TauCeti.Floer.seamedPeriodGroup_const_refl_eq_range_periods`: the period group of the sector is
  the image of the spherical classes, that is of `Γ`.
* `TauCeti.Floer.seamedPeriodGroup_const_refl_eq_bot_iff`: it is zero exactly when `ω` and `c`
  vanish on the Hurewicz classes of `π₂(F, x)`.
* `TauCeti.Floer.referenceCylinderCoverSubgroup_const_refl_eq_top`,
  `TauCeti.Floer.referenceCylinderCoverProj_bijective_const_refl`: then the cover is trivial.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the covering space of capped loops.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology HomotopyGroup TauCeti.UniversalCover

namespace TauCeti.Floer

variable {F : Type} [TopologicalSpace F] (x : F)
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of F) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of F) →+ ℤ}

/-- **The swept classes of the constant-loop sector of the identity project to the Hurewicz
classes.** For the identity of `F`, the projections to `H₂(F; ℤ)` of the classes swept out by loops
of seamed paths at the constant path at `x` are exactly the Hurewicz classes of `π₂(F, x)`. -/
theorem map_seamedTorusClassGroup_const_refl :
    (seamedTorusClassGroup (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)).map
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom =
      (hurewiczIntHom F x 1).range := by
  rw [← SeamedPath.range_singularHomologyMap_reflFiberProj_comp_torusClassHom_const]
  ext A
  simp only [AddSubgroup.mem_map, mem_seamedTorusClassGroup_iff, AddMonoidHom.mem_range,
    AddMonoidHom.coe_comp, Function.comp_apply, seamedTorusClassHom_apply]
  refine ⟨fun ⟨_, ⟨a, rfl⟩, hA⟩ ↦ ⟨_, hA⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  -- Loops at the constant path are loops of its path component.
  obtain ⟨a, ha⟩ := (bijective_map_subtypeVal_of_pathComponent_subset (N := Fin 1)
    (x := pathComponentSelf (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl))
    subset_rfl rfl).2 b.toMul
  exact ⟨_, ⟨Additive.ofMul a, rfl⟩, by rw [toMul_ofMul, ha, ofMul_toMul, hb]⟩

/-- **The period group of the constant-loop sector of the identity.** For transgressions read on
`F` through the projection `p : F × S¹ → F`, the period group of the path component of the constant
path at `x` is the image of the Hurewicz classes of `π₂(F, x)` under `(ω, c)`. -/
theorem seamedPeriodGroup_const_refl :
    seamedPeriodGroup (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
        (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
        (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom) =
      (hurewiczIntHom F x 1).range.map (ω.prod c) := by
  rw [← map_seamedTorusClassGroup, ← map_seamedTorusClassGroup_const_refl, AddSubgroup.map_map]
  refine congrArg (fun f ↦ AddSubgroup.map f _) (AddMonoidHom.ext fun A ↦ ?_)
  simp

/-- **The period group of the constant-loop sector of the identity is that of the spherical
classes.** On a path-connected space `F`, the period group of the path component of the constant
path at `x`, for transgressions read on `F`, is the image of the period group
`Γ = SphericalPeriodGroup ω c` of the spherical classes of `F` under its period map. -/
theorem seamedPeriodGroup_const_refl_eq_range_periods [PathConnectedSpace F] :
    seamedPeriodGroup (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
        (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
        (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom) =
      (PeriodGroup.periods (ω.comp (sphericalClasses F 1).subtype)
        (c.comp (sphericalClasses F 1).subtype)).range := by
  rw [seamedPeriodGroup_const_refl, ← sphericalClasses_eq_range x]
  ext p
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range]
  refine ⟨fun ⟨A, hA, hp⟩ ↦ ⟨((⟨A, hA⟩ : sphericalClasses F 1) : SphericalPeriodGroup ω c), ?_⟩,
    fun ⟨γ, hγ⟩ ↦ ?_⟩
  · simp [← hp]
  · induction γ using QuotientAddGroup.induction_on with
    | H A =>
      refine ⟨A, A.property, ?_⟩
      simp [← hγ]

variable (ω c) in
/-- **The period group of the constant-loop sector of the identity is the spherical period
group.** On a path-connected space `F`, the period group `Γ` of the spherical classes is
isomorphic, through its period map, to the period group of the path component of the constant path
at `x`, for transgressions read on `F`. When that component is locally path-connected and
semilocally simply connected, `TauCeti.Floer.referenceCylinderCoverDeckEquiv` then identifies `Γ`
with the deck group of its reference-cylinder cover. -/
def sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl [PathConnectedSpace F] :
    SphericalPeriodGroup ω c ≃+
      seamedPeriodGroup (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
        (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
        (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom) :=
  (AddMonoidHom.ofInjective (PeriodGroup.periods_injective _ _)).trans
    (AddEquiv.addSubgroupCongr (seamedPeriodGroup_const_refl_eq_range_periods x).symm)

/-- The isomorphism sends a class of `Γ` to its pair of periods. -/
@[simp]
theorem coe_sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl_apply [PathConnectedSpace F]
    (γ : SphericalPeriodGroup ω c) :
    (sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl x ω c γ : ℝ × ℤ) =
      PeriodGroup.periods _ _ γ :=
  (rfl)

/-- **The period group of the constant-loop sector of the identity vanishes exactly when the
periods of spheres do.** For transgressions read on `F`, the period group of the path component of
the constant path at `x` is zero exactly when `ω` and `c` vanish on the Hurewicz classes of
`π₂(F, x)`. -/
theorem seamedPeriodGroup_const_refl_eq_bot_iff :
    seamedPeriodGroup (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
        (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
        (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom) = ⊥ ↔
      ∀ a : Additive (HomotopyGroup (Fin 2) F x),
        ω (hurewiczIntHom F x 1 a) = 0 ∧ c (hurewiczIntHom F x 1 a) = 0 := by
  rw [seamedPeriodGroup_const_refl, AddSubgroup.map_eq_bot_iff, AddMonoidHom.range_le_ker_iff]
  simp [DFunLike.ext_iff, Prod.ext_iff]

section Aspherical

variable (hωc : ∀ a : Additive (HomotopyGroup (Fin 2) F x),
  ω (hurewiczIntHom F x 1 a) = 0 ∧ c (hurewiczIntHom F x 1 a) = 0)

include hωc

/-- **Every loop of the constant-loop sector has zero period** when `ω` and `c` vanish on the
Hurewicz classes of `π₂(F, x)`: the subgroup of the reference-cylinder cover is the whole
fundamental group of the sector. -/
theorem referenceCylinderCoverSubgroup_const_refl_eq_top :
    referenceCylinderCoverSubgroup (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
        (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
        (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom) = ⊤ :=
  (referenceCylinderCoverSubgroup_eq_top_iff _).2
    ((seamedPeriodGroup_const_refl_eq_bot_iff x).2 hωc)

/-- **The reference-cylinder cover of the constant-loop sector is the sector** when `ω` and `c`
vanish on the Hurewicz classes of `π₂(F, x)`: its projection is bijective. -/
theorem referenceCylinderCoverProj_bijective_const_refl :
    Function.Bijective (referenceCylinderCoverProj
      (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
        (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
        (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)) :=
  referenceCylinderCoverProj_bijective_of_seamedPeriodGroup_eq_bot _
    ((seamedPeriodGroup_const_refl_eq_bot_iff x).2 hωc)

variable [LocallyPathConnectedSpace
    (pathComponent (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl))]
  [SemilocallySimplyConnectedSpace
    (pathComponent (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl))]

/-- **The reference-cylinder cover of the constant-loop sector is the sector**, as a space, when
`ω` and `c` vanish on the Hurewicz classes of `π₂(F, x)` and the sector is locally path-connected
and semilocally simply connected: the projection of the cover is a homeomorphism. It is
`TauCeti.Floer.referenceCylinderCoverHomeomorphOfSeamedPeriodGroupEqBot`, itself the trivial cover
`TauCeti.UniversalCover.subgroupQuotientHomeomorphOfEqTop` of the whole fundamental group. -/
def referenceCylinderCoverConstReflHomeomorph :
    ReferenceCylinderCover (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
        (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
        (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom) ≃ₜ
      pathComponent (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl) :=
  referenceCylinderCoverHomeomorphOfSeamedPeriodGroupEqBot _
    ((seamedPeriodGroup_const_refl_eq_bot_iff x).2 hωc)

/-- The homeomorphism is the projection of the reference-cylinder cover. -/
@[simp]
theorem coe_referenceCylinderCoverConstReflHomeomorph :
    ⇑(referenceCylinderCoverConstReflHomeomorph x hωc) = referenceCylinderCoverProj _ _ _ :=
  coe_referenceCylinderCoverHomeomorphOfSeamedPeriodGroupEqBot _ _

end Aspherical

end TauCeti.Floer
