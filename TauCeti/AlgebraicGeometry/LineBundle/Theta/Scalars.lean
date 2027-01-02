/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Group
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.UnitSection

/-!
# The scalars in the theta group

Let `G` be a group scheme over `S` and `M` a sheaf of modules on `G`. The units of `Γ(S, 𝒪_S)` map
to the theta group of `M`, a unit `u` acting on `M` by multiplication (`unitsToThetaGroup`). The
image of this map is central. For a line bundle `M` the map is injective, because `G` has a section
over `S`. If moreover every global function on `G` comes from `S`, its image is that of the
automorphisms of `M`, which are therefore central (`autToThetaGroup_mem_center`).

## Main definitions

* `TauCeti.AlgebraicGeometry.unitsToThetaGroup M`: the scalars in the theta group.

## Main results

* `TauCeti.AlgebraicGeometry.thetaGroupHom_unitsToThetaGroup_comp`: the scalars commute with the
  morphisms of pairs `(G', M') ⟶ (G, M)`.
* `TauCeti.AlgebraicGeometry.unitsToThetaGroup_mem_center`: the scalars are central.
* `TauCeti.AlgebraicGeometry.unitsToThetaGroup_injective`: the scalars embed in the theta group of a
  line bundle.
* `TauCeti.AlgebraicGeometry.range_unitsToThetaGroup` and
  `TauCeti.AlgebraicGeometry.mem_range_unitsToThetaGroup_iff`: when every global function on `G`
  comes from `S`, the scalars are the automorphisms of a line bundle, and the elements over the unit
  point.
* `TauCeti.AlgebraicGeometry.autToThetaGroup_mem_center`: the automorphisms of a line bundle are
  central when the global functions on `G` come from `S`, and
  `TauCeti.AlgebraicGeometry.autToThetaGroup_mem_center_of_isIntegral` for a proper integral group
  scheme over a field.

## References

* D. Mumford, *Abelian Varieties*, §23, *The theta group*.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, the introduction to Chapter I,
  §5, for the theta group over a base.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open Pseudofunctor
open scoped Pseudofunctor.CoGrothendieck

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open _root_.TauCeti.AlgebraicGeometry.SheafOfModules

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {M : G.left.Modules}

variable (M) in
/-- **The scalars in the theta group** of `M`: a unit `u` on `S` is sent to `(1, u)`, where `u` acts
on `M` by multiplication. -/
noncomputable def unitsToThetaGroup : Γ(S, ⊤)ˣ →* thetaGroup M :=
  (autToThetaGroup M).comp (M.unitsToAut.comp (Units.map G.hom.appTop.hom.toMonoidHom))

/-- The scalar `u` in the theta group is the automorphism of `M` given by the pullback of `u`
to `G`. -/
theorem unitsToThetaGroup_apply (u : Γ(S, ⊤)ˣ) :
    unitsToThetaGroup M u =
      autToThetaGroup M (M.unitsToAut (Units.map G.hom.appTop.hom.toMonoidHom u)) :=
  (rfl)

/-- The scalar `u` is the automorphism of `(G, M)` over the identity given by the multiplication by
`u⁻¹`. -/
@[simp]
theorem thetaGroupHom_unitsToThetaGroup (u : Γ(S, ⊤)ˣ) :
    thetaGroupHom (unitsToThetaGroup M u) =
      (CoGrothendieck.ι Descent.modulesPseudofunctor.{u} G.left).map
        (M.globalSectionsSmul (G.hom.appTop ↑u⁻¹)) := by
  rw [unitsToThetaGroup_apply, thetaGroupHom_autToThetaGroup, Scheme.Modules.unitsToAut_apply_inv,
    ← map_inv, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

/-- The point of a scalar is the unit point. -/
@[simp]
theorem thetaGroupPoint_unitsToThetaGroup (u : Γ(S, ⊤)ˣ) :
    thetaGroupPoint (unitsToThetaGroup M u) = 1 := by
  rw [unitsToThetaGroup_apply, thetaGroupPoint_autToThetaGroup]

section Invertible

variable [isInvertible G.left M]

variable (M) in
/-- The scalars embed in the theta group of a line bundle: a function on `S` is determined by its
pullback to `G`, since `G` has the unit section. -/
theorem unitsToThetaGroup_injective : Function.Injective (unitsToThetaGroup M) := by
  have := Over.isSplitEpi_hom_of_monObj G
  rw [unitsToThetaGroup, ← Scheme.Modules.toMonoidHom_unitsGlobalSectionsMulEquivAut]
  exact autToThetaGroup_injective.comp ((MulEquiv.injective _).comp
    (Units.map_injective G.hom.appTop_injective_of_epi))

/-- Two scalars in the theta group of a line bundle are equal exactly when the units are. -/
@[simp]
theorem unitsToThetaGroup_inj {u v : Γ(S, ⊤)ˣ} :
    unitsToThetaGroup M u = unitsToThetaGroup M v ↔ u = v :=
  (unitsToThetaGroup_injective M).eq_iff

/-- If every global function on `G` comes from `S`, the automorphisms of a line bundle `M` are the
scalars. -/
theorem range_unitsToThetaGroup (hG : Function.Surjective G.hom.appTop) :
    (unitsToThetaGroup M).range = (autToThetaGroup M).range := by
  have := Over.isSplitEpi_hom_of_monObj G
  have : IsIso G.hom.appTop :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨G.hom.appTop_injective_of_epi, hG⟩
  have hu : Function.Surjective (Units.map G.hom.appTop.hom.toMonoidHom) :=
    IsLocalRing.surjective_units_map_of_local_ringHom _ hG inferInstance
  have h : Function.Surjective
      ((Scheme.Modules.unitsGlobalSectionsMulEquivAut M : Γ(G.left, ⊤)ˣ →* Aut M).comp
        (Units.map G.hom.appTop.hom.toMonoidHom)) := by
    rw [MonoidHom.coe_comp]
    exact (MulEquiv.surjective _).comp hu
  rw [unitsToThetaGroup, ← Scheme.Modules.toMonoidHom_unitsGlobalSectionsMulEquivAut,
    MonoidHom.range_comp_of_surjective _ _ h]

/-- If every global function on `G` comes from `S`, the scalars are the elements of the theta group
of a line bundle over the unit point. -/
theorem mem_range_unitsToThetaGroup_iff (hG : Function.Surjective G.hom.appTop)
    {a : thetaGroup M} : a ∈ (unitsToThetaGroup M).range ↔ thetaGroupPoint a = 1 := by
  rw [thetaGroupPoint_eq_one_iff, range_unitsToThetaGroup hG]

end Invertible

/-- The scalars commute with the morphisms of pairs `q : (G', M') ⟶ (G, M)` over `f : S' ⟶ S`. -/
theorem thetaGroupHom_unitsToThetaGroup_comp {S' : Scheme.{u}} {f : S' ⟶ S} {G' : Over S'}
    [GrpObj G'] {M' : G'.left.Modules}
    (q : (⟨G'.left, M'⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u}) ⟶ ⟨G.left, M⟩)
    (hq : q.base ≫ G.hom = G'.hom ≫ f) (u : Γ(S, ⊤)ˣ) :
    thetaGroupHom (unitsToThetaGroup M' (Units.map f.appTop.hom.toMonoidHom u)) ≫ q =
      q ≫ thetaGroupHom (unitsToThetaGroup M u) := by
  rw [thetaGroupHom_unitsToThetaGroup, thetaGroupHom_unitsToThetaGroup, ← map_inv, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  -- Both sides multiply by functions on `G'` which agree, since `q` lies over `f`.
  have hr : G'.hom.appTop (f.appTop ↑u⁻¹) = q.base.appTop (G.hom.appTop ↑u⁻¹) := by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop, hq]
  have key (ψ : M' ⟶ (Scheme.Modules.pullback q.base).obj M) :
      M'.globalSectionsSmul (G'.hom.appTop (f.appTop ↑u⁻¹)) ≫ ψ =
        ψ ≫ (Scheme.Modules.pullback q.base).map
          (M.globalSectionsSmul (G.hom.appTop ↑u⁻¹)) := by
    rw [Scheme.Modules.pullback_map_globalSectionsSmul, hr,
      Scheme.Modules.globalSectionsSmul_naturality]
  -- `key` is stated for `Scheme.Modules.pullback q.base`, which is the functor of
  -- `Descent.modulesPseudofunctor` at `q.base` by definition
  -- (`Descent.modulesPseudofunctor_map_toFunctor`). The equality is not rewritten, because the
  -- type of `q.fiber` also contains that functor.
  exact CoGrothendieck.ι_map_comp_eq_comp_ι_map q (key _)

/-- The scalars are central in the theta group. -/
theorem unitsToThetaGroup_mem_center (u : Γ(S, ⊤)ˣ) :
    unitsToThetaGroup M u ∈ Subgroup.center (thetaGroup M) := by
  refine Subgroup.mem_center_iff.2 fun a ↦ thetaGroupHom_injective ?_
  have h := thetaGroupHom_unitsToThetaGroup_comp (f := 𝟙 S) (thetaGroupHom a)
    (by rw [thetaGroupHom_base, Over.w, Category.comp_id]) u
  rw [thetaGroupHom_mul, thetaGroupHom_mul, ← h]
  simp

/-- **Automorphisms of a line bundle are central.** If every global function on `G` is pulled back
from `S`, the automorphisms of a line bundle `L` on `G`, which are the multiplications by global
units, are central in the theta group of `L`. -/
theorem autToThetaGroup_mem_center (hG : Function.Surjective G.hom.appTop)
    (L : InvertibleSheaf G.left) (φ : Aut L.obj) :
    autToThetaGroup L.obj φ ∈ Subgroup.center (thetaGroup L.obj) := by
  have : isInvertible G.left L.obj := L.property
  obtain ⟨u, hu⟩ : autToThetaGroup L.obj φ ∈ (unitsToThetaGroup L.obj).range :=
    (range_unitsToThetaGroup (M := L.obj) hG).ge ⟨φ, rfl⟩
  exact hu ▸ unitsToThetaGroup_mem_center u

/-- **Automorphisms of a line bundle are central over a field.** For a line bundle `L` on an
integral group scheme `G` that is universally closed over a field `K`, for instance an abelian
variety, the automorphisms of `L` are central in the theta group of `L`: the unit section makes the
global functions on `G` constant. -/
theorem autToThetaGroup_mem_center_of_isIntegral {K : Type u} [Field K]
    {G : Over (Spec (.of K))} [GrpObj G] [IsIntegral G.left] [UniversallyClosed G.hom]
    (L : InvertibleSheaf G.left) (φ : Aut L.obj) :
    autToThetaGroup L.obj φ ∈ Subgroup.center (thetaGroup L.obj) :=
  autToThetaGroup_mem_center
    (appTop_bijective_of_section (s := η[G].left) (Over.w η[G])).2 L φ

end TauCeti.AlgebraicGeometry
