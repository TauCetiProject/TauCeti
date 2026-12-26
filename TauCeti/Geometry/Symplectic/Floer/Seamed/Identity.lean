/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Seamed.Refl
public import TauCeti.Geometry.Symplectic.Floer.Seamed.TorusClassCover
public import TauCeti.Geometry.Symplectic.Floer.SphericalPeriodGroup
public import TauCeti.Geometry.Symplectic.Floer.Cap.Cover
public import TauCeti.Topology.PathSpace.Seamed.Component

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

For any `ω` and `c`, the reference-cylinder cover of the constant-loop sector is the cap cover of
capped Hamiltonian Floer theory (`TauCeti.Floer.CapCover`). On a path-connected `F` the sector is
the space `𝓛₀F` of contractible free loops (`TauCeti.SeamedPath.constReflPathComponentHomeomorph`).
A loop of the sector sweeps out a torus in `F × S¹` whose projection to `F` is the torus swept out
by the same loop of free loops
(`TauCeti.Floer.singularHomologyMap_reflFiberProj_seamedTorusClassHom_const_refl`), so the
isomorphism `Γ ≃ Γ_a` sends the period class of a loop of contractible free loops to its period
class as a loop of seamed paths
(`sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl_ofContractibleLoopsHomotopyGroup`),
and the subgroups attached to the two covers correspond
(`TauCeti.Floer.mapOfEq_constReflPathComponentHomeomorph_mem_capCoverSubgroup_iff`). Hence the
reference-cylinder cover of the sector is homeomorphic to the cap cover over `𝓛₀F`
(`TauCeti.Floer.referenceCylinderCoverCapCoverHomeomorph`): a reference cylinder from a seamed path
of the identity to the constant path at `x` is a cap of the same path read as a free loop. The
homeomorphism intertwines the deck actions of `Γ_a` and `Γ` through `Γ ≃ Γ_a`
(`TauCeti.Floer.referenceCylinderCoverCapCoverHomeomorph_vadd`), and restricts to equivariant
bijections of fibres (`TauCeti.Floer.referenceCylinderCoverCapCoverFiberEquiv`). Over a free loop
that is a loop based at `x` with a raw cap, `TauCeti.Floer.SphericalCapClass.capCoverFiberEquiv`
reads such a fibre as cap classes. So on the constant-loop sector the reference cylinders of the
Floer theory of the identity are exactly the caps of the capped theory, with the same recapping by
`Γ`.

## Main definitions

* `TauCeti.Floer.sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl`: the period group of the
  spherical classes of `F` is the period group of the constant-loop sector of the identity.
* `TauCeti.Floer.referenceCylinderCoverConstReflHomeomorph`: when that group is zero, the
  reference-cylinder cover of the sector is the sector.
* `TauCeti.Floer.referenceCylinderCoverCapCoverHomeomorph`: the reference-cylinder cover of the
  sector is the cap cover.
* `TauCeti.Floer.referenceCylinderCoverCapCoverFiberEquiv`: its fibres are the fibres of the cap
  cover.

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
* `TauCeti.Floer.singularHomologyMap_reflFiberProj_seamedTorusClassHom_const_refl`: the torus
  class of a loop of the sector projects to its torus class as a loop of contractible free loops.
* `TauCeti.Floer.mapOfEq_constReflPathComponentHomeomorph_mem_capCoverSubgroup_iff`: the subgroup
  of the reference-cylinder cover corresponds to that of the cap cover.
* `TauCeti.Floer.referenceCylinderCoverCapCoverHomeomorph_vadd`,
  `TauCeti.Floer.referenceCylinderCoverCapCoverFiberEquiv_vadd`: the identification with the cap
  cover intertwines the actions of the two period groups.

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

/-! ### The reference-cylinder cover of the constant-loop sector is the cap cover -/

section CapCover

variable [PathConnectedSpace F]

/-- **The projected torus class of a loop of the constant-loop sector is the torus class of the
loop of contractible free loops.** For a loop `a` of seamed paths of the identity at the constant
path at `x`, the push-forward to `H₂(F; ℤ)` of its torus class in `H₂(F × S¹; ℤ)` is the torus
class of the same loop read in the contractible free loops through
`TauCeti.SeamedPath.constReflPathComponentHomeomorph`. -/
theorem singularHomologyMap_reflFiberProj_seamedTorusClassHom_const_refl
    (a : HomotopyGroup (Fin 1) (pathComponent (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl))
      (pathComponentSelf _)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom MappingTorus.reflFiberProj)).hom
        (seamedTorusClassHom (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
          (Additive.ofMul a)) =
      freeLoopTorusClassHom F (ContinuousMap.const Circle x)
        (Additive.ofMul (contractibleLoopsHomotopyGroupMulEquiv x
          (HomotopyGroup.map (SeamedPath.constReflPathComponentHomeomorph x).toContinuousMap
            (SeamedPath.constReflPathComponentHomeomorph_pathComponentSelf x) a))) := by
  rw [seamedTorusClassHom_apply, SeamedPath.singularHomologyMap_reflFiberProj_torusClassHom _
    (SeamedPath.reflFreeLoopHomeomorph_const x), contractibleLoopsHomotopyGroupMulEquiv_apply]
  -- Both loops of free loops are the image of `a` under the same map to the free loops.
  refine congrArg (fun b ↦ freeLoopTorusClassHom F _ (Additive.ofMul b)) ?_
  simp only [toMul_ofMul]
  refine (HomotopyGroup.map_comp_apply _ _ _ _ a).trans <|
    (HomotopyGroup.map_congr ?_ _ _ a).trans (HomotopyGroup.map_comp_apply
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(contractibleLoops F, C(Circle, F))) _
    (SeamedPath.constReflPathComponentHomeomorph x).toContinuousMap _ a).symm
  ext γ : 1
  exact (SeamedPath.coe_constReflPathComponentHomeomorph_apply x γ).symm

variable (ω c) in
/-- **The period class of a loop of the constant-loop sector is its period class as a loop of
contractible free loops.** Through the isomorphism
`TauCeti.Floer.sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl` of the spherical period group
`Γ` with the period group of the sector, the class in `Γ` of the torus swept out by a loop of
contractible free loops is the period class of the same loop read as a loop of seamed paths of
the identity, for the transgressions read on `F`. -/
theorem sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl_ofContractibleLoopsHomotopyGroup
    (a : HomotopyGroup (Fin 1) (pathComponent (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl))
      (pathComponentSelf _)) :
    sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl x ω c
        (SphericalPeriodGroup.ofContractibleLoopsHomotopyGroup ω c x (Additive.ofMul
          (HomotopyGroup.map (SeamedPath.constReflPathComponentHomeomorph x).toContinuousMap
            (SeamedPath.constReflPathComponentHomeomorph_pathComponentSelf x) a))) =
      seamedPeriodClass (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
        (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
        (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom) (Additive.ofMul a) := by
  refine Subtype.ext ?_
  simp [PeriodGroup.periods_apply, seamedPeriodHom_eq_comp,
    singularHomologyMap_reflFiberProj_seamedTorusClassHom_const_refl]

/-- **The constant-loop sector carries the subgroup of the reference-cylinder cover onto the
subgroup of the cap cover.** A loop of seamed paths of the identity at the constant path at `x`
sweeps out a torus on which the transgressions read on `F` vanish exactly when, read as a loop of
contractible free loops, it sweeps out a torus of zero area and zero first Chern number. -/
theorem mapOfEq_constReflPathComponentHomeomorph_mem_capCoverSubgroup_iff
    (g : FundamentalGroup (pathComponent (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl))
      (pathComponentSelf _)) :
    FundamentalGroup.mapOfEq (SeamedPath.constReflPathComponentHomeomorph x).toContinuousMap
        (SeamedPath.constReflPathComponentHomeomorph_pathComponentSelf x) g ∈
      capCoverSubgroup ω c x ↔
      g ∈ referenceCylinderCoverSubgroup (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
        (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
        (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom) := by
  obtain ⟨a, rfl⟩ := HomotopyGroup.pi1MulEquivFundamentalGroup.surjective g
  -- `erw`: the constant path at `x` carries the proof `rfl` of `Function.IsFixedPt (refl F) x`,
  -- which is not type-correct at reducible transparency, so `rw` cannot abstract the motive.
  erw [← HomotopyGroup.pi1MulEquivFundamentalGroup_map]
  rw [mem_capCoverSubgroup_iff, MulEquiv.symm_apply_apply,
    ← (sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl x ω c).map_eq_zero_iff,
    sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl_ofContractibleLoopsHomotopyGroup,
    ← ZeroMemClass.coe_eq_zero, coe_seamedPeriodClass]
  erw [mem_referenceCylinderCoverSubgroup_iff, MulEquiv.symm_apply_apply]

variable (ω c) in
/-- **The reference-cylinder cover of the constant-loop sector of the identity is the cap cover.**
On a path-connected space `F`, the constant-loop sector of the identity is the space `𝓛₀F` of
contractible free loops (`TauCeti.SeamedPath.constReflPathComponentHomeomorph`), and it carries the
subgroup of the reference-cylinder cover, for transgressions read on `F`, onto the subgroup of the
cap cover. So the class of a path of seamed paths of the identity from the constant path at `x`
goes to the class of the same path of contractible free loops: reference cylinders of the
constant-loop sector are caps of contractible loops. The two deck actions correspond through
`TauCeti.Floer.sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl`
(`TauCeti.Floer.referenceCylinderCoverCapCoverHomeomorph_vadd`). -/
def referenceCylinderCoverCapCoverHomeomorph :
    ReferenceCylinderCover (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
        (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
        (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom) ≃ₜ
      CapCover ω c x :=
  SubgroupQuotient.congr (SeamedPath.constReflPathComponentHomeomorph x)
    (SeamedPath.constReflPathComponentHomeomorph_pathComponentSelf x)
    (mapOfEq_constReflPathComponentHomeomorph_mem_capCoverSubgroup_iff x)

/-- The homeomorphism sends the class of a path of seamed paths of the identity to the class of the
same path of contractible free loops. -/
@[simp]
theorem referenceCylinderCoverCapCoverHomeomorph_mk
    (u : UniversalCover (pathComponentSelf (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl))) :
    referenceCylinderCoverCapCoverHomeomorph x ω c (Quotient.mk'' u) =
      Quotient.mk'' (UniversalCover.map
        (SeamedPath.constReflPathComponentHomeomorph x).toContinuousMap
        (SeamedPath.constReflPathComponentHomeomorph_pathComponentSelf x) u) :=
  SubgroupQuotient.congr_mk _ _ _ u

/-- The inverse homeomorphism sends the class of a path of contractible free loops to the class of
the same path of seamed paths of the identity. -/
@[simp]
theorem referenceCylinderCoverCapCoverHomeomorph_symm_mk
    (u : UniversalCover (constContractibleLoop x)) :
    (referenceCylinderCoverCapCoverHomeomorph x ω c).symm (Quotient.mk'' u) =
      Quotient.mk'' (UniversalCover.map
        (SeamedPath.constReflPathComponentHomeomorph x).symm.toContinuousMap
        ((SeamedPath.constReflPathComponentHomeomorph x).symm_apply_eq.mpr
          (SeamedPath.constReflPathComponentHomeomorph_pathComponentSelf x).symm) u) :=
  SubgroupQuotient.congr_symm_mk _ _ _ u

/-- **The homeomorphism lies over the identification of the constant-loop sector with the
contractible free loops.** -/
@[simp]
theorem capCoverProj_referenceCylinderCoverCapCoverHomeomorph
    (p : ReferenceCylinderCover (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
      (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
      (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)) :
    capCoverProj ω c x (referenceCylinderCoverCapCoverHomeomorph x ω c p) =
      SeamedPath.constReflPathComponentHomeomorph x (referenceCylinderCoverProj _ _ _ p) :=
  subgroupQuotientProj_congr _ _ _ p

/-- The homeomorphism sends the constant reference cylinder at the constant path at `x` to the
constant cap of the constant loop at `x`. -/
theorem referenceCylinderCoverCapCoverHomeomorph_basepoint :
    referenceCylinderCoverCapCoverHomeomorph x ω c (SubgroupQuotient.basepoint _ _) =
      SubgroupQuotient.basepoint _ _ := by
  rw [referenceCylinderCoverCapCoverHomeomorph]
  exact SubgroupQuotient.congr_basepoint _ _ _

variable (ω c) in
/-- **The fibres of the reference-cylinder cover of the constant-loop sector are fibres of the cap
cover.** The reference cylinders of a seamed path `γ` of the identity in the sector of the constant
path at `x` are the points of the cap cover over `γ` read as a contractible free loop. When that
free loop is a loop based at `x` with a raw cap, composing with
`TauCeti.Floer.SphericalCapClass.capCoverFiberEquiv` makes them its cap classes. -/
def referenceCylinderCoverCapCoverFiberEquiv
    (γ : pathComponent (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)) :
    referenceCylinderCoverProj (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
        (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
        (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom) ⁻¹' {γ} ≃
      capCoverProj ω c x ⁻¹' {SeamedPath.constReflPathComponentHomeomorph x γ} :=
  (referenceCylinderCoverCapCoverHomeomorph x ω c).toEquiv.subtypeEquiv fun p ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Homeomorph.coe_toEquiv,
      capCoverProj_referenceCylinderCoverCapCoverHomeomorph,
      (SeamedPath.constReflPathComponentHomeomorph x).injective.eq_iff]

/-- The fibre equivalence is the homeomorphism of the covers. -/
@[simp]
theorem coe_referenceCylinderCoverCapCoverFiberEquiv_apply
    (γ : pathComponent (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl))
    (p : referenceCylinderCoverProj (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
        (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
        (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom) ⁻¹' {γ}) :
    (referenceCylinderCoverCapCoverFiberEquiv x ω c γ p : CapCover ω c x) =
      referenceCylinderCoverCapCoverHomeomorph x ω c p :=
  (rfl)

variable [LocallyPathConnectedSpace (contractibleLoops F)]
  [SemilocallySimplyConnectedSpace (contractibleLoops F)]

/-- **The homeomorphism intertwines the deck actions.** Moving a reference cylinder of the
constant-loop sector by a class `g` of its period group moves the corresponding cap by the class of
the spherical period group `Γ` with the same periods, its image under the inverse of
`TauCeti.Floer.sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl`. -/
theorem referenceCylinderCoverCapCoverHomeomorph_vadd
    (g : seamedPeriodGroup (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
      (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
      (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom))
    (p : ReferenceCylinderCover (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
      (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
      (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)) :
    referenceCylinderCoverCapCoverHomeomorph x ω c (g +ᵥ p) =
      (sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl x ω c).symm g +ᵥ
        referenceCylinderCoverCapCoverHomeomorph x ω c p := by
  obtain ⟨a, rfl⟩ := seamedPeriodClass_surjective _ g
  induction a using Additive.rec with | ofMul a =>
  induction p using Quotient.ind with | _ u =>
  rw [(AddEquiv.symm_apply_eq _).2
      (sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl_ofContractibleLoopsHomotopyGroup x ω c
        a).symm,
    ← Quotient.mk''_eq_mk, seamedPeriodClass_vadd_mk, referenceCylinderCoverCapCoverHomeomorph_mk,
    referenceCylinderCoverCapCoverHomeomorph_mk, ofContractibleLoopsHomotopyGroup_vadd_mk]
  -- `erw`, for the proof `rfl` in the constant path at `x`, as in
  -- `mapOfEq_constReflPathComponentHomeomorph_mem_capCoverSubgroup_iff`.
  erw [UniversalCover.map_smul, HomotopyGroup.pi1MulEquivFundamentalGroup_map]

/-- **The fibre equivalence intertwines the torsor structures**: moving a reference cylinder by a
class `g` of the period group of the sector moves the corresponding point of the cap cover by the
class of `Γ` with the same periods. -/
theorem referenceCylinderCoverCapCoverFiberEquiv_vadd
    (γ : pathComponent (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl))
    (g : seamedPeriodGroup (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
      (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
      (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom))
    (p : referenceCylinderCoverProj (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x rfl)
        (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
        (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom) ⁻¹' {γ}) :
    referenceCylinderCoverCapCoverFiberEquiv x ω c γ (g +ᵥ p) =
      (sphericalPeriodGroupEquivSeamedPeriodGroupConstRefl x ω c).symm g +ᵥ
        referenceCylinderCoverCapCoverFiberEquiv x ω c γ p :=
  Subtype.ext <| by
    rw [coe_referenceCylinderCoverCapCoverFiberEquiv_apply, ReferenceCylinderCover.coe_vadd_fiber,
      referenceCylinderCoverCapCoverHomeomorph_vadd, CapCover.coe_vadd_fiber,
      coe_referenceCylinderCoverCapCoverFiberEquiv_apply]

end CapCover

end TauCeti.Floer
