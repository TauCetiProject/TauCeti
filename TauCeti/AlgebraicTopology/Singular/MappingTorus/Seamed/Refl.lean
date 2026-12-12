/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Seamed.TorusClass
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph

/-!
# Torus classes of loops of seamed paths of the identity

For the identity of a space `F`, a seamed path is a closed path, that is a free loop of `F`
(`TauCeti.SeamedPath.reflFreeLoopHomeomorph`), and the mapping torus is the product `F × S¹`, with
projection `TauCeti.MappingTorus.reflFiberProj` onto `F`. The free loop of the section of a seamed
path `γ` projects to the free loop `γ` itself
(`TauCeti.SeamedPath.reflFiberProj_comp_sectionLoop`). So a loop `s ↦ γ_s` of seamed paths sweeps
out the torus `(t, s) ↦ [γ_s t, t]` in `F × S¹`, whose projection to `F` is the torus
`(t, s) ↦ γ_s t` swept out by the corresponding loop of free loops of `F`: the push-forward to
`H₂(F; ℤ)` of the torus class of a loop of seamed paths is the torus class
`TauCeti.freeLoopTorusClassHom` of the loop of free loops
(`TauCeti.SeamedPath.singularHomologyMap_reflFiberProj_torusClassHom`).

At the constant path at a point `x`, the torus classes of loops of free loops are the Hurewicz
classes of `π₂(F, x)` (`TauCeti.range_freeLoopTorusClassHom_const`). Hence the classes in
`H₂(F; ℤ)` of the tori swept out by loops of seamed paths at the constant path at `x`, projected to
`F`, are exactly the Hurewicz classes of `π₂(F, x)`
(`TauCeti.SeamedPath.range_singularHomologyMap_reflFiberProj_comp_torusClassHom_const`). The torus
classes in `H₂(F × S¹; ℤ)` themselves are more: they also contain the classes swept out by loops of
constant sections, which project to zero in `H₂(F; ℤ)` (see
`TauCeti.Floer.constSectionTorusClass`).

## Main results

* `TauCeti.SeamedPath.singularHomologyMap_reflFiberProj_torusClassHom`: the torus class of a loop
  of seamed paths of the identity projects to the torus class of the loop of free loops.
* `TauCeti.SeamedPath.range_singularHomologyMap_reflFiberProj_comp_torusClassHom_const`: at the
  constant path at `x`, the projected torus classes are the Hurewicz classes of `π₂(F, x)`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology HomotopyGroup
open scoped unitInterval

namespace TauCeti.SeamedPath

variable {F : Type} [TopologicalSpace F]

/-- **The projected torus class of a loop of seamed paths of the identity.** The torus class in
`H₂(F × S¹; ℤ)` of a loop `s ↦ γ_s` of seamed paths of the identity, pushed forward to `H₂(F; ℤ)`
along the projection, is the torus class of the loop of free loops `s ↦ γ_s` of `F`. -/
theorem singularHomologyMap_reflFiberProj_torusClassHom (γ : SeamedPath ⇑(Homeomorph.refl F))
    {δ : C(Circle, F)} (hδ : reflFreeLoopHomeomorph F γ = δ)
    (a : Additive (HomotopyGroup (Fin 1) (SeamedPath ⇑(Homeomorph.refl F)) γ)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom MappingTorus.reflFiberProj)).hom (torusClassHom (Homeomorph.refl F) γ a) =
      freeLoopTorusClassHom F δ (Additive.ofMul (HomotopyGroup.map
        ⟨reflFreeLoopHomeomorph F, (reflFreeLoopHomeomorph F).continuous⟩ hδ a.toMul)) := by
  subst hδ
  rw [torusClassHom_apply, ← freeLoopTorusClassHom_map MappingTorus.reflFiberProj
    (reflFiberProj_comp_sectionLoop γ), HomotopyGroup.map_comp_apply]
  refine congrArg _ (congrArg _ (HomotopyGroup.map_congr ?_ _ _ _))
  ext γ' : 1
  exact reflFiberProj_comp_sectionLoop γ'

/-- **The projected torus classes at a constant path are the Hurewicz classes.** For the identity
of `F`, the classes in `H₂(F; ℤ)` of the projections of the tori swept out by loops of seamed paths
at the constant path at `x` are exactly the Hurewicz classes of `π₂(F, x)`. -/
theorem range_singularHomologyMap_reflFiberProj_comp_torusClassHom_const (x : F) :
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom.comp
          (torusClassHom (Homeomorph.refl F) (const (φ := ⇑(Homeomorph.refl F)) x rfl))).range =
      (hurewiczIntHom F x 1).range := by
  rw [← range_freeLoopTorusClassHom_const x]
  ext A
  simp only [AddMonoidHom.mem_range, AddMonoidHom.coe_comp, Function.comp_apply,
    LinearMap.toAddMonoidHom_coe, singularHomologyMap_reflFiberProj_torusClassHom _
      (reflFreeLoopHomeomorph_const x)]
  -- The homeomorphism with the free loops is bijective on fundamental groups.
  have hsurj := (HomotopyGroup.homeomorphEquivOfEq (N := Fin 1) (reflFreeLoopHomeomorph F)
    (reflFreeLoopHomeomorph_const x)).surjective
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨_, ha⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hsurj b.toMul
  exact ⟨Additive.ofMul a, by rw [toMul_ofMul, ← HomotopyGroup.homeomorphEquivOfEq_apply, ha,
    ofMul_toMul, hb]⟩

end TauCeti.SeamedPath
